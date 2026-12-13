"""Rebuild the root domain and replay every Cs certificate through v5.

For standalone use, set LJ8_ARCHIVE_ROOT to the unpacked certificate archive.
"""

import argparse
from collections import Counter, defaultdict
from contextlib import contextmanager, redirect_stdout
import csv
from fractions import Fraction as F
import json
from multiprocessing import get_context
import os
from pathlib import Path
from threading import Event, Thread
import sys
from time import monotonic
from traceback import print_exc

archive = Path(os.environ.get("LJ8_ARCHIVE_ROOT", Path(__file__).resolve().parent.parent))
sys.path.append(str((archive / "lj8_cs_localize_v5").resolve()))

from cs_v5 import (FRONTIER, LOG, RECEIPT, TREE, U, V3_RECEIPT, V4_RECEIPT, bounds,
                   checkpoint, environment, local_input, memory_limit, read, read_tree,
                   require, rss_kib, save, source, unpack, unpack_trial, verify_rigidity,
                   walk, with_overlay)
from cs_v3 import SOURCE as V2_TREE, add_distance_limit, base_partition, load, merged, seed_bounds
from force_curvature import problem, replay_curved
from force_sdp import force_objective
from gram_ball import gram_cutoff, replay as replay_gram
from local_krawczyk import bridge
from sdp_certificate import check_support, exact_box_upper, intersect
import cs_checkpoint
import verify_cs_localize as v1
import verify_cs_v2 as v2
import verify_cs_v3 as v3
import verify_cs_v4 as v4

assert "clarabel" not in sys.modules

PARENT_MIB = 1450
WORKER_MIB = 640
PHASES = ("MaxTime", "AlmostSolved")


class MemorySamples:
    def __init__(self):
        self.children = ()
        self.peak = self.hwm = 0
        self.stop = Event()
        self.thread = Thread(target=self.run, daemon=True)

    def measure(self):
        pids = (os.getpid(), *(proc.pid for proc in self.children))
        self.peak = max(self.peak, rss_kib(pids, "VmRSS"))
        self.hwm = max(self.hwm, rss_kib(pids, "VmHWM"))

    def run(self):
        while not self.stop.wait(0.25):
            self.measure()


def worker_setup(initializer, initargs):
    memory_limit(WORKER_MIB)
    if initializer is not None:
        initializer(*initargs)
    assert "clarabel" not in sys.modules


@contextmanager
def exact_pool(processes, initializer=None, initargs=()):
    with get_context("spawn").Pool(
            processes, worker_setup, (initializer, initargs)) as pool:
        MEMORY.children = tuple(pool._pool)
        try:
            yield pool
        finally:
            MEMORY.measure()
            MEMORY.children = ()


def verify_through_v2(workers):
    # Keep the legacy proof rules. Process startup and the checkpoint reader
    # are supplied here so seven workers do not retain the parent's tree.
    previous = cs_checkpoint.read, v2.restrict, v2.Pool, v1.Pool
    cs_checkpoint.read = read_tree
    v2.restrict = lambda workers: environment()
    v2.Pool = v1.Pool = exact_pool
    try:
        return v2.verify(argparse.Namespace(workers=workers, checkpoint=V2_TREE, replay_domain=True))
    finally:
        cs_checkpoint.read, v2.restrict, v2.Pool, v1.Pool = previous


def verify_v3_job(job):
    origin, seed, nodes = job
    v3.SEEDS, v3.SUBTREES = {origin: seed}, {origin: nodes}
    try:
        return v3.verify_subtree(origin)
    finally:
        v3.SEEDS = v3.SUBTREES = None


def require_receipt_equal(replayed, receipt, fields):
    require(all(replayed[key] == receipt[key] for key in fields),
            f"independent replay differs from the source receipt in "
            f"{[key for key in fields if replayed[key] != receipt[key]]}")


def verify_through_v3(base, workers):
    require(base["verification_failures"] == 0 and base["root_domain_replay"] != "not_run",
            "v1–v2 exact replay failed")
    ref, local, _ = local_input()
    tables, inherited, root, support, tree = base_partition(ref)
    overlay = load(tree, base)
    full = merged(tree, overlay)
    initial = seed_bounds(base)
    subtrees, origins = defaultdict(list), {}
    for i, raw, parent, node, _ in walk(full, ref, root, inherited):
        if i in initial or parent in origins:
            origin = i if i in initial else origins[parent]
            origins[i] = origin
            subtrees[origin].append((i, raw, parent, node))
    require(subtrees.keys() == initial.keys() and
            len(origins) == len(initial)+len(overlay["added_nodes"]), "v3 frontier cover differs")
    jobs = ((i, initial[i], subtrees[i]) for i in sorted(subtrees, key=lambda i: -len(subtrees[i])))
    counts, rows = Counter(), []
    args = ref, local, tables, support, F(base["rigidity"]["D_max"]), None, None
    with exact_pool(workers, v3.init_worker, args) as pool:
        for i, (done, frontier) in enumerate(pool.imap_unordered(verify_v3_job, jobs), 1):
            counts.update(done)
            rows.extend(frontier)
            if i % 10 == 0 or i == len(subtrees):
                print(f"Replayed {i}/{len(subtrees)} v3 subtrees", flush=True)
    rows.sort(key=lambda row: (F(row["E_lb"]), row["node"]))
    splits = base["counts"]["splits"]+counts["splits"]
    excluded = base["excluded_leaves"]+sum(n for k, n in counts.items() if k.startswith("excluded_"))
    krawczyk = base["krawczyk_leaves"]+counts["localized"]
    rigid = base["rigidity_ball_leaves"]+counts["rigidity_ball"]+counts["box_glued"]
    require(len(full["nodes"]) == 2*splits+1 and splits+1 == excluded+krawczyk+rigid+len(rows)
            and len(rows) == counts["open"] and krawczyk+rigid > 0, "v3 partition accounting differs")
    result = {
        "verification_failures": 0, "mask": ref["mask"], "threshold": str(U),
        "nodes": len(full["nodes"]), "leaves": splits+1, "splits": splits,
        "excluded_leaves": excluded, "krawczyk_leaves": krawczyk, "rigidity_ball_leaves": rigid,
        "box_glued_leaves": counts["box_glued"]+sum(
            row["proof"] == "box_secant_dual" for row in base["rigidity_leaves"]),
        "open_leaves": len(rows), "frontier": rows, "rigidity": base["rigidity"],
        "v2_counts": base["counts"], "v3_counts": dict(counts),
        "energy_certificates": base["counts"]["energy_certificates"]+counts["energy_certificates"],
        "distance_certificates": base["counts"]["distance_certificates"]+counts["distance_certificates"],
        "root_edge_certificates": base["root_edge_certificates"],
        "root_domain_replay": base["root_domain_replay"],
        "stage5_subcluster_improvements_replayed": base["stage5_subcluster_improvements_replayed"],
    }
    require_receipt_equal(result, read(V3_RECEIPT), tuple(result))
    return result


def verify_through_v4(base, workers):
    previous = v4.Pool
    v4.Pool = exact_pool
    try:
        result = v4.verify_overlay(base, workers)
    finally:
        v4.Pool = previous
    require_receipt_equal(result, read(V4_RECEIPT), (
        "verification_failures", "mask", "threshold", "nodes", "leaves", "splits",
        "excluded_leaves", "krawczyk_leaves", "rigidity_ball_leaves", "box_glued_leaves",
        "open_leaves", "frontier", "original_subtrees", "v2_counts", "v3_counts", "v4_counts",
        "energy_certificates", "distance_certificates", "gram_certificates",
        "root_domain_replay", "rigidity",
    ))
    return result


def replay_energy(proof, box, upper):
    ref = v3.REF
    require(proof.get("force_curvature") is True and proof.get("quadratic") is True,
            "missing curved force flags on energy proof")
    restricted = proof.get("inherited_distance_cut", False)
    require(restricted is (upper < exact_box_upper(box, ref["labeled_dist"])[0]),
            "energy cut does not match the preceding distance bound")
    if not restricted:
        return replay_curved("energy", proof, box, v3.TABLES, ref)
    lift, coeff, constant = problem("energy", box, v3.TABLES, ref)
    add_distance_limit(lift.model, ref["labeled_dist"], upper)
    check_support(lift.model, box, ref["order"])
    cert = proof["certificate"]
    bound = force_objective(lift, coeff, constant, cert)
    require(bound == F(proof["objective_lower"]), "restricted energy objective differs")
    if cert["phase_one"]:
        require(bound > 0 and proof["rational_lower"] is None, "invalid restricted energy Farkas proof")
        return None, True
    require(bound == F(proof["rational_lower"]), "restricted rational energy bound differs")
    return bound, False


def check_v5_node(clipped, prior, record, counts):
    ref, radius = v3.REF, v3.D_MAX
    reference = ref["labeled_dist"]
    energy, upper = prior
    empty_record = record.keys() <= {"terminal"}
    if clipped is None:
        require(empty_record, "certificate on empty root support")
        return "excluded_root_box", energy, upper
    box_upper = exact_box_upper(clipped, reference)[0]
    if box_upper <= radius:
        require(empty_record, "certificate on directly glued box")
        return "box_glued", energy, box_upper
    tested = v3.checked_model_box(clipped, reference, upper)
    if tested is None:
        require(empty_record, "certificate on empty distance support")
        return "excluded_distance_box", energy, upper
    upper = min(upper, box_upper, exact_box_upper(tested, reference)[0])
    if upper <= radius:
        require(empty_record, "certificate after inherited rigidity closure")
        return "rigidity_ball", energy, upper

    attempts = record.get("distances", ())
    require(len(attempts) <= 2 and (len(attempts) < 2 or attempts[0]["status"] in PHASES),
            "unexpected distance-polish sequence")
    narrower = tested
    for j, attempt in enumerate(attempts, 1):
        require(attempt.keys() <= {"status", "proof"} and isinstance(attempt["status"], str),
                "invalid distance trial")
        if "proof" in attempt:
            proof = unpack_trial(attempt)
            require(proof.get("force_curvature") is True and proof.get("quadratic") is True and
                    "inherited_distance_cut" not in proof, "distance proof uses the wrong relaxation")
            empty, value = replay_curved("distance", proof, narrower, v3.TABLES, ref)
            counts["distance_certificates"] += 1
            if empty:
                require(j == len(attempts) and "energy" not in record and "gram" not in record,
                        "certificate after distance exclusion")
                counts["excluded_distance_farkas" if proof["certificate"]["phase_one"] else
                       "excluded_distance_nonnegativity"] += 1
                return "excluded_distance", energy, upper
            upper = min(upper, value)
        if upper <= radius:
            require(j == len(attempts) and "energy" not in record and "gram" not in record,
                    "certificate after distance rigidity closure")
            return "rigidity_ball", energy, upper
        narrower = v3.checked_model_box(clipped, reference, upper)
        if narrower is None:
            require(j == len(attempts) and "energy" not in record and "gram" not in record,
                    "certificate after distance-box exclusion")
            return "excluded_distance_box", energy, upper

    decoded = unpack(record)
    if "energy" in decoded:
        value, phase = replay_energy(decoded["energy"], narrower, upper)
        counts["energy_certificates"] += 1
        if value is not None:
            energy = max(energy, value)
        if phase or energy > U:
            require("gram" not in record, "Gram certificate after energy exclusion")
            return "excluded_energy", energy, upper
    claim = record.get("terminal")
    if claim in ("localized", "excluded_stationarity"):
        localized = bridge(narrower, ref, v3.LOCAL)
        outcome = "localized" if claim == "localized" else "no_stationary_point"
        require("gram" not in record and localized is not None and localized["outcome"] == outcome,
                "v5 Krawczyk bridge does not replay")
        return claim, energy, upper
    if "gram" in decoded:
        require(upper <= 2*radius, "Gram certificate is outside the Gram replay domain")
        kind = replay_gram(decoded["gram"], narrower, upper, v3.TABLES, ref, v4.GRAM_MAX)
        counts["gram_certificates"] += 1
        require(kind != "open", "Gram certificate does not close")
        return kind, energy, upper
    return "open", energy, upper


def verify_v5_subtree(job):
    origin, initial, source_row, nodes = job
    counts, terminals, frontier = Counter(), Counter(), []
    ledger = {}
    for i, raw, parent, node in nodes:
        require(node.keys() <= {"split", "children", "v5"}, f"unexpected v5 node fields at {i}")
        record = node.get("v5", {})
        require(record.keys() <= {"distances", "energy", "gram", "suggestion", "terminal", "K_min"},
                f"unexpected v5 proof fields at {i}")
        prior = initial if i == origin else ledger[parent]
        clipped = intersect(raw, v3.SUPPORT)
        if "v5" in node:
            try:
                kind, energy, upper = check_v5_node(clipped, prior, record, counts)
            except Exception as error:
                raise ValueError(f"v5 node {i}: {error}") from error
        else:
            require("children" not in node, f"split without v5 evidence at {i}")
            kind, (energy, upper) = "open", prior
        ledger[i] = energy, upper
        if "children" in node:
            require(kind == "open" and "terminal" not in record, f"closed internal node {i}")
            require(record.get("suggestion") == node["split"], f"split evidence differs at {i}")
            counts["splits"] += 1
            continue
        require(record.get("terminal", "open") == kind, f"terminal label at {i} fails ({kind})")
        terminals[kind] += 1
        if kind == "open":
            frontier.append({"node": i, "v4_leaf": origin, **{key: source_row[key]
                             for key in ("v3_leaf", "v2_leaf", "v1_leaf")},
                             "E_lb": str(energy), "D_ref_ub": str(upper), "K_min": record.get("K_min")})
    assert "clarabel" not in sys.modules
    return counts, terminals, frontier


def verify_v5(base_v3, base_v4, workers):
    ref, local, _ = local_input()
    rigidity = verify_rigidity(ref, local)
    radius = F(rigidity["D_max"])
    tables, inherited, root, support, full, start, original = source(
        ref, rigidity, base_v3, base_v4, proofs=False)
    overlay = checkpoint(full, start, ref, radius)
    actual = with_overlay(full, overlay)
    subtrees, origins, original_of = defaultdict(list), {}, {}
    for i, raw, parent, node, _ in walk(actual, ref, root, inherited):
        if i in original:
            original_of[i] = i
        elif parent in original_of:
            original_of[i] = original_of[parent]
        if i in start:
            require(start[i]["v1_leaf"] == original_of.get(i),
                    f"original subtree does not match at v4 leaf {i}")
        if i in start or parent in origins:
            origin = i if i in start else origins[parent]
            origins[i] = origin
            subtrees[origin].append((i, raw, parent, node))
    require(subtrees.keys() == start.keys() and
            len(origins) == len(start)+len(overlay["added_nodes"]), "v5 frontier cover differs")
    jobs = ((i, bounds(start[i]), start[i], subtrees[i])
            for i in sorted(subtrees, key=lambda i: (-len(subtrees[i]), i)))
    counts, terminals, rows = Counter(), Counter(), []
    with exact_pool(workers, v4.init_worker,
                    (ref, local, tables, support, radius, gram_cutoff(rigidity))) as pool:
        for i, (done, closed, frontier) in enumerate(pool.imap_unordered(verify_v5_subtree, jobs), 1):
            counts.update(done)
            terminals.update(closed)
            rows.extend(frontier)
            if i % 50 == 0 or i == len(start):
                print(f"Replayed {i}/{len(start)} v5 starting leaves", flush=True)
    rows.sort(key=lambda row: (F(row["E_lb"]), row["node"]))
    splits = base_v4["splits"]+counts["splits"]
    excluded_by_type = Counter()
    for stage in ("v2_counts", "v3_counts", "v4_counts"):
        excluded_by_type.update({kind: total for kind, total in base_v4[stage].items()
                                 if kind.startswith("excluded_")})
    require(sum(excluded_by_type.values()) == base_v4["excluded_leaves"],
            "v4 excluded leaves do not reconcile by type")
    excluded_by_type.update({kind: total for kind, total in terminals.items() if kind.startswith("excluded_")})
    excluded = sum(excluded_by_type.values())
    krawczyk = base_v4["krawczyk_leaves"]+terminals["localized"]
    rigid = base_v4["rigidity_ball_leaves"]+sum(terminals[key] for key in
                                               ("rigidity_ball", "box_glued", "gram_rigidity_ball"))
    open_count = len(rows)
    require(open_count == terminals["open"] == overlay["open_leaves"] and
            len(actual["nodes"]) == 2*splits+1 and splits+1 == excluded+krawczyk+rigid+open_count
            and krawczyk+rigid > 0, "final partition accounting differs")
    phase1 = sum("v5" in actual["nodes"][i] for i in start)
    phase1_closed = sum("terminal" in actual["nodes"][i].get("v5", {}) for i in start)
    calls = overlay["calls"]
    require(calls.get("phase1_assessments", 0) == phase1 and
            calls.get("phase1_in_place_closed", 0) == phase1_closed,
            "in-place phase 1 counts differ")
    v1_open = len({row["v1_leaf"] for row in rows})
    return {
        "status": "partial" if rows else "verified", "graph_localization_proved": not rows,
        "verification_failures": 0, "clarabel_imported": "clarabel" in sys.modules,
        "mask": ref["mask"], "threshold": str(U), "open_leaves": open_count,
        "nodes": len(actual["nodes"]), "leaves": splits+1, "splits": splits,
        "phase1": {"frontier": len(start), "assessed": phase1, "in_place_closed": phase1_closed},
        "excluded_leaves": excluded, "excluded_leaves_by_type": dict(excluded_by_type),
        "uniqueness_glued_leaves": krawczyk+rigid, "krawczyk_leaves": krawczyk,
        "rigidity_ball_leaves": rigid,
        "box_glued_leaves": base_v4["box_glued_leaves"]+terminals["box_glued"],
        "gram_glued_leaves": base_v4["gram_glued_leaves"]+terminals["gram_rigidity_ball"],
        "original_subtrees": {"total": len(original), "closed": len(original)-v1_open, "open": v1_open},
        "v5_terminal_counts": dict(terminals), "v5_replay_counts": dict(counts),
        "energy_certificates": base_v4["energy_certificates"]+counts["energy_certificates"],
        "distance_certificates": base_v4["distance_certificates"]+counts["distance_certificates"],
        "gram_certificates": base_v4["gram_certificates"]+counts["gram_certificates"],
        "root_edge_certificates": base_v4["root_edge_certificates"],
        "root_domain_replay": base_v4["root_domain_replay"],
        "stage5_subcluster_improvements_replayed": base_v4["stage5_subcluster_improvements_replayed"],
        "rigidity": {key: value for key, value in rigidity.items() if key != "P"},
        "verified_from_root": True, "search_seconds": overlay["search_seconds"],
        "search_attempts": overlay["attempts"], "search_calls": calls,
        "combined_search_rss_peak_kib": overlay["combined_search_rss_peak_kib"],
        "combined_search_rss_hwm_kib": overlay["combined_search_rss_hwm_kib"],
        "frontier": rows,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, choices=range(1, 8), default=7)
    args = parser.parse_args()
    environment()
    memory_limit(PARENT_MIB)
    require(TREE.is_file(), "missing v5 search checkpoint")
    started = monotonic()
    global MEMORY
    MEMORY = MemorySamples()
    MEMORY.thread.start()
    with LOG.open("a", buffering=1) as log, redirect_stdout(log):
        try:
            print(f"Starting root-to-leaf exact replay with {args.workers} workers", flush=True)
            timings = {}
            step_started = monotonic()
            through_v2 = verify_through_v2(args.workers)
            timings["v1_v2_seconds"] = monotonic()-step_started
            step_started = monotonic()
            through_v3 = verify_through_v3(through_v2, args.workers)
            timings["v3_seconds"] = monotonic()-step_started
            step_started = monotonic()
            through_v4 = verify_through_v4(through_v3, args.workers)
            timings["v4_seconds"] = monotonic()-step_started
            step_started = monotonic()
            result = verify_v5(through_v3, through_v4, args.workers)
            timings["v5_seconds"] = monotonic()-step_started
            assert "clarabel" not in sys.modules and result["verification_failures"] == 0
            if result["frontier"]:
                with FRONTIER.open("w", newline="") as stream:
                    writer = csv.DictWriter(stream, fieldnames=tuple(result["frontier"][0]), dialect="excel-tab")
                    writer.writeheader()
                    writer.writerows(result["frontier"])
        except Exception as error:
            print_exc(file=log)
            save(RECEIPT, {"status": "failed", "graph_localization_proved": False,
                           "verification_failures": 1, "error": str(error),
                           "clarabel_imported": "clarabel" in sys.modules,
                           "verification_seconds": monotonic()-started})
            raise
        finally:
            MEMORY.stop.set()
            MEMORY.thread.join()
            MEMORY.measure()
        result.update(verification_seconds=monotonic()-started, replay_stage_seconds=timings,
                      verification_workers=args.workers, combined_verify_rss_peak_kib=MEMORY.peak,
                      combined_verify_rss_hwm_kib=MEMORY.hwm)
        save(RECEIPT, result)
        print(json.dumps({key: value for key, value in result.items()
                          if key not in ("frontier", "root_domain_replay", "rigidity")}), flush=True)


if __name__ == "__main__":
    main()
