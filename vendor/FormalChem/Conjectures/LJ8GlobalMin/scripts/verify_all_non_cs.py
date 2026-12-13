#!/usr/bin/env python3
"""Replay the LJ8 certificates from their raw proof files.

Run with python -B, nice -n 10 and the four thread limits set to one.
Set LJ8_ARCHIVE_ROOT to the unpacked certificate archive containing lj8_stage2
and the sibling stage directories. New reports are written to scripts/results;
the reference manifest and archived reports are in ../manifest.

Within Stages 2–4, L6 must precede L7 because L7 can consume the newly
verified L6 bounds. Stage 2 starts with L5. Stage 5 replays both sizes
against the frozen Stage 4 tables before installing either update.
An exactly certified empty subcluster box has the vacuous lower bound
F(0) in the tables. A missing certificate leaves the prior bound in place.
"""

import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as F
import gzip
import importlib
from hashlib import file_digest
from itertools import combinations, permutations
import json
from math import comb, cos, factorial, pi, sin, sqrt
from multiprocessing import TimeoutError as PoolTimeout, get_context
import os
from pathlib import Path
from random import Random
import resource
import re
import sys
from tempfile import TemporaryDirectory
from time import monotonic
from traceback import format_exc
import zlib

HERE = Path(__file__).resolve().parent
BASE = Path(os.environ.get("LJ8_ARCHIVE_ROOT", HERE.parent)).resolve()
OUT = HERE / "results"
MASK_CS = 223711232
RMIN = F(9013, 10000)
U = F("-19.82148919215")
THREADS = ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "RAYON_NUM_THREADS")
MIB = 2**20
KIB_PER_MIB = 1024
RSS_LIMIT_MIB = 8192
PARENT_MIB = 768
WORKER_MIB = 912
MANIFEST = HERE.parent / "manifest" / "master_non_cs_manifest.json"
FULL_REPORT = OUT / "master_full_lj8_report.json"
TABLE_CONVENTIONS = {
    "replay_order": {"2": [5, 6, 7], "3": [6, 7], "4": [6, 7]},
    "same_stage_L7_uses_verified_L6": [2, 3, 4],
    "stage5_frozen_input_stage": 4,
    "vacuous_certified_empty_box_bound": str(F(0)),
    "missing_certificate": "retain the prior bound",
}


class NoClarabel:
    def find_spec(self, fullname, path=None, target=None):
        if fullname.split(".")[0] == "clarabel":
            raise ImportError("The master verifier does not permit Clarabel")


sys.meta_path.insert(0, NoClarabel())


def restrict(workers):
    if not sys.dont_write_bytecode or not __debug__:
        raise RuntimeError("Run with python -B and assertions enabled")
    if os.getpriority(os.PRIO_PROCESS, 0) < 10 or any(os.environ.get(k) != "1" for k in THREADS):
        raise RuntimeError("Use nice -n 10 and set all four thread limits to 1")
    assert 1 <= workers <= 8
    assert PARENT_MIB + workers * WORKER_MIB <= RSS_LIMIT_MIB
    assert "clarabel" not in sys.modules
    # Keep the supervising processes and all inherited worker affinities
    # inside the same eight logical CPUs as the computational workers.
    allowed = sorted(os.sched_getaffinity(0))
    if len(allowed) > 8:
        os.sched_setaffinity(0, allowed[:8])
    sys.set_int_max_str_digits(50000)
    memory_cap(PARENT_MIB)


def memory_cap(mib):
    _, hard = resource.getrlimit(resource.RLIMIT_AS)
    resource.setrlimit(resource.RLIMIT_AS, (mib * MIB, hard))


def load_checkers():
    # The stage modules use sibling bare imports through their existing paths.
    sys.path[:0] = [str(BASE / f"lj8_stage{i}") for i in (6, 8, 2)]
    global np, scan, stage2, separation, forces, stage3, stage4, stage6, tree_store, orders
    import numpy as np
    import verify as stage2
    import scan
    import separation
    import force_cases as forces
    import verify_stage6 as stage6
    import replay_stage3 as stage3
    import replay4 as stage4
    import tree_store
    from model import orders
    assert scan.U == separation.U == stage3.U == stage4.U == stage6.U == U
    assert stage3.RMIN == stage4.RMIN == RMIN
    assert forces.RANGE[1] == RMIN
    assert separation.L6 == scan.EXACT_L[6] and separation.L7 == scan.EXACT_L[7]
    assert forces.L5 == scan.EXACT_L[5]
    assert "clarabel" not in sys.modules


def results(stage):
    return BASE / f"lj8_stage{stage}" / "results"


def read(path):
    if path.suffix == ".gz":
        with gzip.open(path, "rt") as stream:
            return json.load(stream)
    return json.loads(path.read_text())


def read_rows(path):
    with path.open() as stream:
        return [json.loads(line) for line in stream]


def write(path, report):
    assert path.parent.resolve() == OUT
    with TemporaryDirectory(dir=OUT) as directory:
        draft = Path(directory) / path.name
        draft.write_text(json.dumps(report, indent=2, allow_nan=False) + "\n")
        draft.replace(path)


def say(*args):
    print(*args, flush=True)


def census():
    started = monotonic()
    edges = list(combinations(range(8), 2))
    edge_index = {edge: i for i, edge in enumerate(edges)}
    size = factorial(8)
    actions = np.array(
        [[edge_index[tuple(sorted((p[i], p[j])))] for i, j in edges]
         for p in permutations(range(8))], dtype=np.uint8
    )
    assert actions.shape == (size, 28)
    powers = np.left_shift(np.uint32(1), actions)
    by_edges = {}
    level = {0}
    inventory = {}
    for m in range(11):
        # Edge addition reaches every isomorphism class, since deleting any
        # edge gives a representative covered at the previous level.
        if m:
            level = {scan.canonical(8, mask | (1 << e)) for mask in level
                     for e in range(28) if not (mask >> e) & 1}
        orbit_keys = set()
        labeled = 0
        for mask in sorted(level):
            occupied = [e for e in range(28) if mask >> e & 1]
            assert len(occupied) == m
            images = np.sum(powers[:, occupied], axis=1, dtype=np.uint32)
            key = int(images.min())
            assert key not in orbit_keys
            orbit_keys.add(key)
            aut = int(np.count_nonzero(images == mask))
            assert aut > 0 and size % aut == 0
            inventory[mask] = aut
            labeled += size // aut
        assert labeled == comb(28, m)
        by_edges[m] = {"unlabeled": len(level), "orbit_size_sum": labeled,
                       "binomial": comb(28, m)}
    unfiltered = inventory
    inventory = {}
    filtered = []
    limits = [int((F(28 - comb(8-k, 2)) + U - scan.EXACT_L[8-k]) // F(3, 4))
              for k in (1, 2, 3)]
    assert limits == [4, 7, 9]
    deleted_sets = [(k, deleted, sum(1 << e for e, (i, j) in enumerate(edges)
                                     if i in deleted or j in deleted))
                    for k in (1, 2, 3) for deleted in combinations(range(8), k)]
    elimination_counts = Counter()
    for mask, aut in unfiltered.items():
        for k, deleted, incident in deleted_sets:
            count = (mask & incident).bit_count()
            if count <= limits[k - 1]:
                continue
            lower = scan.EXACT_L[8-k] - (28 - comb(8-k, 2)) + F(3, 4)*count
            assert lower > U
            filtered.append({"mask": mask, "automorphism_order": aut,
                             "deleted_vertices": deleted, "incident_weak_edges": count,
                             "certified_lower_bound": str(lower)})
            elimination_counts[k] += 1
            break
        else:
            inventory[mask] = aut
    assert len(inventory) == 1056 and MASK_CS in inventory
    accepted_by_edges = Counter(mask.bit_count() for mask in inventory)
    accepted_labeled = Counter()
    for mask, aut in inventory.items():
        accepted_labeled[mask.bit_count()] += size // aut
    for m, row in by_edges.items():
        row["after_incident_filters_unlabeled"] = accepted_by_edges[m]
        row["after_incident_filters_labeled"] = accepted_labeled[m]
    stage_inventory = read(results(2) / "inventory.json")
    pruned = [row["mask"] for row in stage_inventory["pruned"]]
    remaining = stage_inventory["remaining"]
    stage2_census_match = (
        len(set(pruned + remaining)) == len(pruned) + len(remaining) == len(inventory)
        and set(pruned + remaining) == inventory.keys()
        and stage_inventory["source_count"] == len(inventory)
        and stage_inventory["source_by_edges"]
        == {str(m): row["after_incident_filters_unlabeled"] for m, row in by_edges.items()}
        and stage_inventory["targets"]["Cs"] == MASK_CS
    )
    assert stage2_census_match

    # The identity V(q) = (q^-3 - 1)^2 - 1 gives the universal
    # bound -1. On either weak branch the square is at least 3/4.
    many_weak = [-F(28 - m) - F(m, 4) for m in range(11, 29)]
    assert min(many_weak) == -F(79, 4) > U
    report = {
        "unlabeled_graphs_before_filters": len(unfiltered),
        "unlabeled_graphs": len(inventory),
        "incident_edge_caps": dict(enumerate(limits, 1)),
        "incident_filter_exclusions_by_deletion_size": dict(sorted(elimination_counts.items())),
        "incident_filter_exclusions": filtered,
        "labeled_graphs": sum(row["orbit_size_sum"] for row in by_edges.values()),
        "by_edges": by_edges,
        "stage2_census_match": stage2_census_match,
        "stage2_deletion_filter_count": len(pruned),
        "stage2_root_count": len(remaining),
        "m_at_least_11_lower": str(min(many_weak)),
        "m_at_least_11_margin": str(min(many_weak) - U),
        "seconds": monotonic() - started,
    }
    return inventory, stage_inventory, report


def witness():
    path = BASE / "lj8_proto" / "benchmarks.json"
    coordinates = [tuple(map(F, row)) for row in read(path)["Cs"]["coordinates_rational_center"]]
    assert len(coordinates) == 8 and all(len(row) == 3 for row in coordinates)
    distances = [sum((x - y)**2 for x, y in zip(a, b)) for a, b in combinations(coordinates, 2)]
    assert min(distances) > RMIN**2
    qlo, qhi = F(scan.QLOW), F(scan.QHIGH)
    assert RMIN**2 < 1 < qlo < qhi and 4 < qlo**3
    assert (qlo**3 - 4)**2 < 12 < (qhi**3 - 4)**2
    assert all(q < qlo or q > qhi for q in distances)
    assert scan.canonical(8, sum(1 << e for e, q in enumerate(distances) if q > qhi)) == MASK_CS
    energy = sum((q**-3 - 1)**2 - 1 for q in distances)
    assert energy < U
    return path, {"mask": MASK_CS, "exact_energy": str(energy), "energy_display": float(energy),
                  "margin_below_U_exact": str(U - energy), "margin_below_U_display": float(U - energy)}


def init_worker(state):
    global STATE
    memory_cap(WORKER_MIB)
    STATE = state
    assert "clarabel" not in sys.modules


def checked(job):
    function, item = job
    started = monotonic()
    try:
        answer = function(item)
        assert "clarabel" not in sys.modules
        return answer, monotonic() - started, os.getpid(), peak_rss(), None
    except Exception:
        return item, monotonic() - started, os.getpid(), peak_rss(), format_exc()


def peak_rss():
    with open("/proc/self/status") as stream:
        return next(int(line.split()[1]) for line in stream if line.startswith("VmHWM:"))


def sampled_rss(pid):
    """Sum current Linux RSS over a process and its live child processes."""
    try:
        with open(f"/proc/{pid}/status") as stream:
            rss = next((int(line.split()[1]) for line in stream if line.startswith("VmRSS:")), 0)
    except (FileNotFoundError, ProcessLookupError):
        return 0
    children = set()
    for task in Path(f"/proc/{pid}/task").glob("*/children"):
        try:
            children.update(task.read_text().split())
        except (FileNotFoundError, ProcessLookupError):
            continue
    return rss+sum(sampled_rss(child) for child in children)


def batch(label, function, items, state, workers, resource_log):
    items = list(items)
    started = monotonic()
    peaks = {}
    answers = []
    if not items:
        return answers, 0.0
    count = min(workers, len(items))
    recycle = 24 if label == "graph exclusions" else None
    sampled_peak = 0
    next_sample = 0.0
    with get_context("fork").Pool(count, init_worker, (state,), maxtasksperchild=recycle) as pool:
        answers_iter = pool.imap_unordered(checked, ((function, x) for x in items), chunksize=1)
        while len(answers) < len(items):
            if monotonic() >= next_sample:
                sampled_peak = max(sampled_peak, sampled_rss(os.getpid()))
                next_sample = monotonic()+0.25
            try:
                answer, seconds, pid, rss, error = answers_iter.next(timeout=0.25)
            except PoolTimeout:
                continue
            peaks[pid] = max(peaks.get(pid, 0), rss)
            if error:
                identity = (answer.get("mask", answer.get("case", "?")) if isinstance(answer, dict)
                            else str(answer)[:300])
                raise RuntimeError(f"{label}, item {identity}\n{error}")
            answers.append((answer, seconds))
            i = len(answers)
            if label == "graph exclusions" and seconds >= 10:
                proof = answer[0]
                say("verified graph", f"{i}/{len(items)}", f"stage={proof.stage}",
                    f"mask={proof.mask}", f"{seconds:.2f}s")
            if i % 100 == 0 or i == len(items):
                say(label, f"{i}/{len(items)}", f"{monotonic()-started:.2f}s")
    elapsed = monotonic() - started
    resource_log[label] = {"workers": count, "worker_peak_rss_kib": dict(sorted(peaks.items())),
                           "sum_worker_peaks_kib": sum(sorted(peaks.values(), reverse=True)[:count]),
                           "sampled_peak_rss_kib": sampled_peak,
                           "seconds": elapsed}
    return answers, elapsed


def separation_case(record):
    return forces.replay_case(record)


def check_separation_identities():
    started = monotonic()
    rng = Random(20261210)
    interval = separation.Interval
    source = BASE / "lj8_stage2" / "separation_cases.json"
    records = {forces.case_from_record(row): row for row in read(source)["cases"]}
    assert set(records) == set(forces.configs()) and len(records) == 36
    shifts = {F(row["parameters"][0]) for row in records.values()} | {F(31, 20)}
    for shift in sorted(shifts):
        inv_scale = 2*(1+shift)/(2+shift)
        factor = (2+shift)**2/(4*(1+shift))
        # Compare the y² and y coefficients, with y = r^-6.
        assert factor*inv_scale**2 == 1+shift
        assert 2*factor*inv_scale == 2+shift

    triangle_count = tail_count = configurations = profiles = 0
    smallest_profile_slack = smallest_background_slack = float("inf")
    largest_identity_error = 0.0
    for case, record in records.items():
        parameters = tuple(map(F, record["parameters"]))
        sigma, left, right = map(float, parameters)
        background = float(forces.background(case, parameters[0]))
        for i in range(64):
            # Exact geometric triangle. Its transverse coordinate has square
            # x²-u², so the axial dot products and energy are rational.
            x = F(rng.randint(1000, 2000 if i % 2 else 5000), 1000)
            t = F(rng.randrange(1001), 1000)
            z = x+t
            u = (1+x*x-z*z)/2
            assert x*x >= u*u and x >= 1 and z >= x
            y = F(rng.randint(85455, 89600), 100000)**-6
            shift, force, mix = F(31, 20), F(303, 100), F(i % 3, 2)
            first, second = y/x**6, y/z**6
            base = lambda p: p*p-2*p
            virial = lambda p: p*p-p
            direct = ((base(y)+shift*virial(y))/6
                      + (1-mix/2)*sum(base(p)+shift*virial(p) for p in (first, second))
                      + force*(virial(y)/3+u*virial(first)/x**2+(1-u)*virial(second)/z**2))
            pad = F(1, 10000)
            a, b = separation.triangle_coefficients(
                interval(x-pad, x+pad), interval(max(F(0), t-pad), t+pad), shift, force, mix
            )
            assert a.lo*y*y+b.lo*y <= direct <= a.hi*y*y+b.hi*y
            if x >= 2:
                tail_a = (1+shift+2*force)/6 + min(F(0), (1-mix/2)*(1+shift)-force/2)/2048
                tail_b = -(2+shift+2*force)/6-((1-mix/2)*(2+shift)+force/2)/32
                assert tail_a*y*y+tail_b*y <= direct
                tail_count += 1
            triangle_count += 1

            # Cover each stored radius segment and case with actual 3D
            # neighbors. Only retain configurations whose closest pair is 01.
            band = record["intervals"][i % 4]
            rlo, rhi = map(float, map(F, band["radius_interval"]))
            r = rng.uniform(rlo, rhi)
            for _ in range(128):
                points = force_sample(r, case, rng)
                pairs = np.array([points[a]-points[b] for a, b in combinations(range(8), 2)])
                squared = np.einsum("ij,ij->i", pairs, pairs)
                if np.min(squared[1:]) >= r*r:
                    break
            else:
                raise AssertionError(f"could not sample closest pair in {case}")
            distances = np.sum((points[None, :]-points[:, None])**2, axis=2)
            p, q = distances[0, 2:]**-3, distances[1, 2:]**-3
            with np.errstate(divide="raise", invalid="raise"):
                u0 = points[2:, 0]/r
                u1 = (r-points[2:, 0])/r
                first_force = (p*p-p)*points[2:, 0]*r/distances[0, 2:]
                second_force = (q*q-q)*(r-points[2:, 0])*r/distances[1, 2:]
            y = r**-6
            profile = ((y*y-2*y)+(sigma+left+right)*(y*y-y))/6
            profile = (profile + (1+sigma)*(p*p+q*q)-(2+sigma)*(p+q)
                       + left*first_force+right*second_force)
            start = 0
            for ((side, low, high), count), floor in zip(case, map(float, map(F, band["profile_floors"]))):
                for k in range(start, start+count):
                    actual_side = 1 if p[k] > 1 and u0[k] < -0.45 else (
                        2 if q[k] > 1 and u1[k] < -0.45 else 0)
                    assert actual_side == side, (case, actual_side, side)
                    if side:
                        depth = -float((u0 if side == 1 else u1)[k])
                        assert float(low) <= depth <= (float(high) if high else 1.12)
                    slack = float(profile[k])-floor
                    assert slack >= -1e-11, (case, side, slack)
                    smallest_profile_slack = min(smallest_profile_slack, slack)
                    profiles += 1
                start += count

            inv6 = squared**-3
            neighbor = np.array([a >= 2 for a, _ in combinations(range(8), 2)])
            shifted = (1+sigma)*inv6**2-(2+sigma)*inv6
            actual_background = float(sum(shifted[neighbor]))
            slack = actual_background-background
            assert slack >= -1e-11, (case, slack)
            smallest_background_slack = min(smallest_background_slack, slack)
            direct_force = []
            for endpoint in (0, 1):
                others = [j for j in range(8) if j != endpoint]
                ds = distances[endpoint, others]
                axis = points[endpoint]-points[1-endpoint]
                dot = (points[endpoint]-points[others]) @ axis
                direct_force.append(float((ds**-4-ds**-7) @ dot))
            error = abs(actual_background+sum(profile)-sum(shifted)
                        +left*direct_force[0]+right*direct_force[1])
            assert error <= 1e-11, (case, error)
            largest_identity_error = max(largest_identity_error, float(error))
            configurations += 1

    assert triangle_count == configurations == 64*36 and profiles == 6*configurations
    return {"rational_shift_identities": len(shifts), "case_domains": len(records),
            "exact_triangles": triangle_count, "exact_tail_triangles": tail_count,
            "physical_configurations": configurations, "force_profile_checks": profiles,
            "minimum_profile_slack": smallest_profile_slack,
            "minimum_background_slack": smallest_background_slack,
            "max_force_identity_error": largest_identity_error, "violations": 0,
            "seconds": monotonic()-started}


def force_sample(r, case, rng):
    points = [(0., 0., 0.), (r, 0., 0.)]
    for (side, lo, hi), count in case:
        offset = rng.uniform(0, 2*pi)
        for j in range(count):
            angle = offset+2*pi*j/count+rng.uniform(-0.003, 0.003)
            if side:
                radius = rng.uniform(.9997, .99999)
                if hi is None:
                    upper = float(lo)+.001
                else:
                    upper = min(float(hi), radius/r-.0001)
                depth = rng.uniform(float(lo), upper)
                axis = -r*depth if side == 1 else r*(1+depth)
                transverse = sqrt(radius*radius-(r*depth)**2)
            else:
                axis = r*rng.uniform(.3, .7)
                transverse = r*rng.uniform(1.4, 3.5)
            points.append((axis, transverse*cos(angle), transverse*sin(angle)))
    return np.asarray(points)


def separation_proof(workers, resource_log):
    started = monotonic()
    short_potential_square = (RMIN**-6 - 1)**2
    # RMIN < 1 and lies strictly inside the well V < -1/4.
    inside_strong_branch = RMIN < 1 and short_potential_square < F(3, 4)
    assert inside_strong_branch
    path = BASE / "lj8_stage2" / "separation_cases.json"
    data = read(path)
    assert F(data["rmin"]) == RMIN and F(data["lower_band_start"]) == forces.RANGE[0]
    actual = [forces.case_from_record(row) for row in data["cases"]]
    expected = set(forces.configs())
    assert len(actual) == len(expected) == 36 and set(actual) == expected
    replayed, _ = batch("separation force profiles", separation_case, data["cases"], None,
                        workers, resource_log)
    boxes = sum(result[1] for result, _ in replayed)
    margin = min(result[0] for result, _ in replayed)
    assert boxes == data["boxes"] and margin > 0
    lower = separation.interval_proof(forces.RANGE[0], F(31, 20), F(303, 100))
    assert F(lower["strict_rmin_bound"]) == forces.RANGE[0] and F(lower["energy_margin"]) > 0
    # Recompute the exact diameter margin. The upstream helper exports a float.
    diameter = scan.DIAMETER
    step = (diameter - 2) / 1024
    field = min(forces.v(1 + j*step) + forces.v(diameter - 1 - (j+1)*step) for j in range(1024))
    dia_margin = max(scan.EXACT_L[6] + forces.v(diameter) + 6*field,
                     scan.EXACT_L[7] + forces.v(diameter) + 3*field) - U
    assert dia_margin > 0
    return {
        "strict_rmin_bound": str(RMIN), "inside_strong_branch": inside_strong_branch,
        "potential_plus_one_at_rmin": str(short_potential_square),
        "upper_band_cases": len(actual), "upper_band_profile_boxes": boxes,
        "upper_band_minimum_margin": str(margin), "lower_band": lower,
        "strict_diameter_bound": str(diameter), "diameter_margin": str(dia_margin),
        "seconds": monotonic() - started,
    }


def row_stats(row):
    return Counter(dual_certificates=int(row["dual_certificate"] is not None),
                   farkas_certificates=int(row["infeasibility"] is not None))


def stage2_table_row(row):
    assert row["n"] == STATE["n"] and row["branch"] is None
    stats = row_stats(row)
    assert stage2.replay_row(row, STATE["tables"], RMIN) == stats.total()
    return row["mask"], F(row["bound"]), stats


def table_tree(item):
    stage, n, mask, path = item
    tables = STATE["tables"]
    prior = tables[n][mask]
    tree = read(path)
    if stage == 3:
        raw = stage3.check_tree(tree, n, mask, tables, prior)
    else:
        raw = stage4.tree_replay(tree, n, mask, tables, prior)
    bound = F(tree["bound"]) if tree["bound"] is not None else F(0)
    return mask, max(prior, bound), normalize(raw)


def table_sdp(item):
    n, mask, path = item
    record = read(path)
    bound, empty = stage6.verify_record(record, n, mask, stage6.box_for(n, mask), STATE)
    stats = record_stats(record)
    value = F(0) if empty else bound
    prior = STATE[n][mask]
    return n, mask, max(prior, value if value is not None else prior), stats


def normalize(stats):
    return Counter(dual_certificates=stats.get("dual", 0),
                   farkas_certificates=stats.get("infeasible", 0),
                   binary_splits=stats.get("splits", 0))


def record_stats(record):
    cert = record["certificate"]
    result = Counter()
    if cert is not None:
        result["farkas_certificates" if cert["phase_one"] else "dual_certificates"] += 1
    if "unpolished_certificate" in record:
        result["dual_certificates"] += 1
    if cert is not None and record.get("order_rlt", False):
        result["order_rlt_certificates"] += 1
    return result


def checkpoint_files(stage, subdir):
    return {int(path.name.removesuffix(".json.gz")): path
            for path in sorted((results(stage) / subdir).glob("*.json.gz"))}


def verify_table_snapshot(tables, path):
    stored = {int(n): {int(m): F(v) for m, v in group.items()} for n, group in read(path).items()}
    agreed = tables == stored
    assert agreed, path
    return agreed


def collect_table_pass(replayed):
    stats = Counter()
    table = {}
    for (mask, bound, counts), _ in replayed:
        assert mask not in table
        table[mask] = bound
        stats.update(counts)
    return table, stats


def squared_distances(points):
    return [sum((a-b)**2 for a, b in zip(x, y)) for x, y in combinations(points, 2)]


def graph_mask(distances):
    mask = 0
    for e, q in enumerate(distances):
        assert RMIN**2 <= q <= scan.DIAMETER**2
        assert q < scan.QLOW or q > scan.QHIGH
        if q > scan.QHIGH:
            mask |= 1 << e
    return mask


def order_points(points, distances, mask, ordered):
    from relaxation import edge_permutations

    n = len(points)
    labeled = graph_mask(distances)
    weak = [e for e in range(len(distances)) if mask >> e & 1]
    actions = edge_permutations(n)
    labels = np.asarray([labeled >> e & 1 for e in range(len(distances))], dtype=bool)
    candidates = np.flatnonzero(np.count_nonzero(labels[actions[:, weak]], axis=1) == len(weak))
    assert len(candidates) > 0 and mask == scan.canonical(n, labeled)
    index = max(candidates, key=lambda k: tuple(distances[actions[k, e]] for e in weak)) if ordered else candidates[0]
    vertex_order = tuple(permutations(range(n)))[int(index)]
    ordered_points = [points[i] for i in vertex_order]
    ordered_distances = [distances[e] for e in actions[index]]
    assert graph_mask(ordered_distances) == mask
    return ordered_points, ordered_distances


def physical_lift(model, distances, inverse_sixths):
    g = model.g
    products = [distances[i]*distances[j] for i, j in zip(g.u, g.v)]
    energy = [p*p-2*p for p in inverse_sixths]
    shifted = [3*p*p-4*p for p in inverse_sixths] if model.virial else []
    return distances+products+energy+shifted


def orbit_average(model, values):
    sums = [0]*model.num_vars
    counts = [0]*model.num_vars
    for orbit, value in zip(model.orbits, values):
        sums[orbit] += value
        counts[orbit] += 1
    return [sums[orbit]/counts[orbit] for orbit in model.orbits]


def exact_cones(model, values):
    g = model.g
    s, w = values[:g.m], values[g.m:g.ee]
    tensor = g.tensor12.tocsr()
    k = [sum(F(int(tensor.data[a]), 12)*values[tensor.indices[a]]
             for a in range(tensor.indptr[i], tensor.indptr[i+1])) for i in range(g.m**2)]
    d = [[F(0) for _ in range(g.n)] for _ in range(g.n)]
    for q, (i, j) in zip(s, g.pairs):
        d[i][j] = d[j][i] = q
    means = [sum(row)/g.n for row in d]
    mean = sum(means)/g.n
    gram = [[(means[i]+means[j]-mean-d[i][j])/2 for j in range(g.n)] for i in range(g.n)]
    shor = [[F(1), *s], *[[s[i], *[values[j] for j in g.w[i]]] for i in range(g.m)]]
    assert len(w) == g.m*(g.m+1)//2
    return [k[i:i+g.m] for i in range(0, len(k), g.m)], gram, shor


def exact_psd(matrix):
    work = [row.copy() for row in matrix]
    for i, row in enumerate(work):
        assert all(row[j] == work[j][i] for j in range(len(work)))
        diagonal = row[i]
        if diagonal < 0:
            return False
        if not diagonal:
            if any(row[i+1:]):
                return False
            continue
        for j in range(i+1, len(work)):
            multiplier = row[j]/diagonal
            for k in range(j, len(work)):
                work[j][k] -= multiplier*row[k]
                work[k][j] = work[j][k]
    return True


def coordinate_cones(points, distances):
    n = len(points)
    edges = [[a-b for a, b in zip(x, y)] for x, y in combinations(points, 2)]
    tensors = [[v[i]*v[j]-(q/3 if i == j else 0) for i in range(3) for j in range(3)]
               for v, q in zip(edges, distances)]
    center = [sum(axis)/n for axis in zip(*points)]
    coordinates = [[a-b for a, b in zip(point, center)] for point in points]
    shor = [F(1), *distances]
    def gram(vectors):
        return [[sum(a*b for a, b in zip(x, y)) for y in vectors] for x in vectors]
    return gram(tensors), gram(coordinates), [[a*b for b in shor] for a in shor]


def dilated_row_residual(terms, rhs, lower, upper, model, scale_lo, scale_hi):
    # The squared-distance scale is algebraic. Bound its degree-2 polynomial
    # after collecting terms, so homogeneous equalities stay exact.
    s = w = F(0)
    residual = -rhs
    for index, coefficient in terms.items():
        if index < model.g.m:
            s += coefficient*lower[index]
        elif index < model.g.ee:
            w += coefficient*lower[index]
        else:
            residual += coefficient*(upper if coefficient > 0 else lower)[index]
    return residual+s*(scale_hi if s > 0 else scale_lo)+w*(scale_hi if w > 0 else scale_lo)**2


def check_row_family_soundness(tables):
    from problem import cone_maps, exact_linear_row, make_model
    from scipy.sparse import csr_matrix
    from spectral import EIGEN_SCALE, TRANSFORM_SCALE, CENTER_SCALE

    started = monotonic()
    data = read(BASE / "lj8_proto" / "benchmarks.json")
    rng = Random(872100)
    cases = {}
    coverage = Counter()
    peak = 0.0
    witnesses = {name: [tuple(map(F, row)) for row in data[name]["coordinates_rational_center"]]
                 for name in ("Cs", "D2d")}
    # These six octahedral vertices exercise the all-short subcluster rows.
    witnesses["octahedron with seventh point"] = [
        tuple(F(sign*69, 100) if axis == j else F(0) for j in range(3))
        for axis in range(3) for sign in (-1, 1)
    ]+[(F(1), F(1), F(1))]
    for name, witness_points in witnesses.items():
        for n in range(7, len(witness_points)+1):
            points = witness_points[:n]
            distances = squared_distances(points)
            mask = scan.canonical(n, graph_mask(distances))
            assert n != 8 or (mask == MASK_CS) == (name == "Cs")
            box = stage6.box_for(n, mask)
            profile = "uw" if n == 8 else "plain"
            configs = ((False, False), (True, False), (True, True)) if n == 8 else ((False, False),)
            transform = [[TRANSFORM_SCALE*int(i == j) for j in range(n)] for i in range(4)]
            cuts = [{"kind": "trace", "transform": transform},
                    {"kind": "frobenius", "transform": transform,
                     "center": [[(3-i)*CENTER_SCALE*int(i == j) for j in range(4)] for i in range(4)],
                     "eigenvalue_uppers": [i*EIGEN_SCALE+1 for i in (3, 2, 1)]}]
            random_points = [[tuple(float(x)+rng.uniform(-.007, .007) for x in point)
                              for point in points] for _ in range(16)]
            for symmetry, order_rlt in configs:
                model = make_model(n, mask, box, tables, profile, symmetry, cuts, order_rlt)
                label = f"{name} n={n} symmetry={symmetry} order_rlt={order_rlt}"
                stage4.check_order(n, mask, model.order)
                stage6.check_support(model, box, model.order)
                assert not order_rlt or "order_RLT" in model.tags
                coords, q = order_points(points, distances, mask, symmetry)
                assert all(lo <= s <= hi for s, (lo, hi) in zip(q, box))
                p = [s**-3 for s in q]
                raw = physical_lift(model, q, p)
                exact_values = [raw, orbit_average(model, raw)]
                assert exact_cones(model, raw) == coordinate_cones(coords, q)
                for values in exact_values:
                    for cone in exact_cones(model, values):
                        assert exact_psd(cone), label
                        coverage["exact_psd_checks"] += 1

                if model.virial:
                    a, b = sum(v*v for v in p), sum(p)
                    assert a != b  # Rounded witness centers have a nonzero dilation derivative.
                    inv_scale = b/a
                    virial_residual = inv_scale**2*a-inv_scale*b
                    assert virial_residual == 0
                    shifted_p = [v*inv_scale for v in p]
                    scale_lo, scale_hi = F(0), F(2)
                    assert scale_lo**3 < a/b < scale_hi**3
                    for _ in range(96):
                        mid = (scale_lo+scale_hi)/2
                        if mid**3 < a/b:
                            scale_lo = mid
                        else:
                            scale_hi = mid
                    assert all(lo <= s*scale_lo <= s*scale_hi <= hi for s, (lo, hi) in zip(q, box))
                    normalized = physical_lift(model, q, shifted_p)
                    # Keep the exact enclosures small even when the rational
                    # dilation gives 80,000-bit energy denominators.
                    unit = 2**96
                    lo = normalized[:model.g.ee]+[F((v*unit).__floor__(), unit)
                                                 for v in normalized[model.g.ee:]]
                    hi = normalized[:model.g.ee]+[F((v*unit).__ceil__(), unit)
                                                 for v in normalized[model.g.ee:]]
                    normalized_intervals = [(lo, hi), (orbit_average(model, lo), orbit_average(model, hi))]
                    virial_row = {int(j): -1 for j in model.base} | {int(j): 1 for j in model.shifted}
                    virial_signs = set()
                    # The cones remain PSD after multiplying by the positive
                    # factors c², c and diag(1,c,…,c) on both Shor sides.
                    assert scale_lo > 0
                    coverage["normalized_psd_checks_by_scaling"] += 6

                float_data, float_rows, float_columns, float_rhs = [], [], [], []
                tags = Counter()
                for i, tag in enumerate(model.tags):
                    terms, rhs = exact_linear_row(model, i)
                    terms = {int(j): F(c.item() if isinstance(c, np.generic) else c) for j, c in terms.items() if c}
                    rhs = F(rhs)
                    tags[tag] += 1
                    if tag == "virial_equality":
                        assert model.virial
                        sign = terms[int(model.shifted[0])]
                        assert sign in (-1, 1) and sign not in virial_signs
                        assert terms == {j: sign*v for j, v in virial_row.items()}
                        assert 2*sign*virial_residual <= rhs == 0
                        virial_signs.add(sign)
                        coverage["virial_normalized_exact_rows"] += len(exact_values)
                        coverage["raw_rows_requiring_virial"] += len(exact_values)
                    else:
                        for values in exact_values:
                            residual = sum(c*values[j] for j, c in terms.items())-rhs
                            assert residual <= 0, (label, i, tag, float(residual))
                            coverage["exact_rows"] += 1
                        for j, c in terms.items():
                            float_rows.append(len(float_rhs))
                            float_columns.append(j)
                            float_data.append(float(c))
                        float_rhs.append(float(rhs))
                        if model.virial:
                            for lower, upper in normalized_intervals:
                                residual = dilated_row_residual(terms, rhs, lower, upper, model, scale_lo, scale_hi)
                                assert residual <= 0, (label, i, tag, "virial normalized", float(residual))
                                coverage["virial_normalized_exact_rows"] += 1
                if model.virial:
                    assert virial_signs == {-1, 1}

                rows = csr_matrix((float_data, (float_rows, float_columns)), shape=(len(float_rhs), model.size))
                row_rhs = np.asarray(float_rhs)
                maps = cone_maps(n, profile)
                model_peak = 0.0
                for cloud in random_points:
                    _, sample = order_points(cloud, squared_distances(cloud), mask, symmetry)
                    assert all(float(lo) <= s <= float(hi) for s, (lo, hi) in zip(sample, box))
                    lift = physical_lift(model, sample, [s**-3 for s in sample])
                    for values in (lift, orbit_average(model, lift)):
                        v = np.asarray(values)
                        error = max(0., float(np.max(rows @ v-row_rhs)))
                        for k, (cone, cone_map) in enumerate(zip(model.g.matrices(v), maps)):
                            dim = len(cone)
                            i, j = np.triu_indices(dim)
                            permutation = np.argsort(j*dim+i)
                            native = cone_map @ v
                            if k == 2:
                                native[0] += 1
                            error = max(error, float(np.max(np.abs(native-cone[i[permutation], j[permutation]]))),
                                        -float(np.linalg.eigvalsh(cone)[0]))
                            coverage["random_psd_checks"] += 1
                        assert error <= 1e-11, (label, error)
                        model_peak = max(model_peak, error)
                        coverage["random_row_checks"] += rows.shape[0]
                peak = max(peak, model_peak)
                cases[label] = {"mask": mask, "rows": len(model.rows), "rows_by_family": dict(tags),
                                "native_variables": model.size, "orbit_variables": model.num_vars,
                                "random_configurations": len(random_points), "max_random_violation": model_peak}
    assert coverage["raw_rows_requiring_virial"] == 24
    assert any("all_short_subcluster" in entry["rows_by_family"] for entry in cases.values())
    return {"models": cases, **coverage, "random_unique_configurations": 80,
            "virial_rows_on_raw_witnesses": "Require stationarity. Replayed after exact dilation normalization.",
            "max_random_violation": peak, "violations": 0, "seconds": monotonic()-started}


def table_proof(inventory, workers, resource_log):
    started = monotonic()
    tables = {}
    versions = {}
    report = {}
    agreements = []
    for n in (5, 6, 7):
        label = f"Stage 2 L{n}"
        rows = read_rows(results(2) / f"L{n}.jsonl")
        expected = set(scan.table_jobs(inventory, n))
        assert len(rows) == len(expected) and {row["mask"] for row in rows} == expected
        replayed, elapsed = batch(label, stage2_table_row, rows, {"n": n, "tables": tables},
                                  workers, resource_log)
        tables[n], counts = collect_table_pass(replayed)
        report[label] = {"entries": len(rows), **counts, "seconds": elapsed}
    versions[2] = {n: group.copy() for n, group in tables.items()}

    for stage in (3, 4):
        for n in (6, 7):
            label = f"Stage {stage} L{n}"
            paths = checkpoint_files(stage, f"L{n}")
            assert paths.keys() <= tables[n].keys()
            jobs = [(stage, n, mask, path) for mask, path in paths.items()]
            replayed, elapsed = batch(label, table_tree, jobs, {"tables": tables},
                                      workers, resource_log)
            proven, counts = collect_table_pass(replayed)
            tables[n].update(proven)
            report[label] = {"checkpoints": len(paths), **counts, "seconds": elapsed}
        agreements.append(verify_table_snapshot(tables, results(stage) / "tables.json"))
        versions[stage] = {n: group.copy() for n, group in tables.items()}

    jobs = [(n, mask, path) for n in (6, 7)
            for mask, path in checkpoint_files(5, f"L{n}").items()]
    assert len(jobs) == 328 and all(mask in tables[n] for n, mask, _ in jobs)
    replayed, elapsed = batch("Stage 5 SDP tables", table_sdp, jobs, versions[4], workers, resource_log)
    counts_by_size = {n: Counter() for n in tables}
    for (n, mask, value, counts), _ in replayed:
        tables[n][mask] = value
        counts_by_size[n].update(counts)
    agreements.append(verify_table_snapshot(tables, results(5) / "tables_sdp.json"))
    assert len(agreements) == 3
    report["Stage 5 SDP tables"] = {
        "checkpoints": len(jobs), "entries_by_size": {n: len(t) for n, t in tables.items()},
        "certificates_by_size": {n: dict(c) for n, c in counts_by_size.items()}, "seconds": elapsed,
    }
    versions[5] = tables
    return versions, {
        "input_global_lj_lower_bounds": {n: str(bound) for n, bound in scan.EXACT_L.items()},
        "passes": report, "stage5_entries": sum(map(len, tables.values())),
        "exact_agreement": bool(agreements) and all(agreements),
        "failures": sum(not ok for ok in agreements), "seconds": monotonic() - started,
    }


@dataclass
class Exclusion:
    stage: int
    mask: int
    method: str
    lower: F | None
    files: tuple
    counts: Counter
    seconds: float = 0.0


def stage2_graph_row(row):
    assert row["n"] == 8
    counts = row_stats(row)
    assert stage2.replay_row(row, STATE, RMIN) == counts.total()
    return counts


def add_proof(proofs, proof):
    assert proof.mask != MASK_CS and proof.mask not in proofs
    assert proof.lower is None or proof.lower > U
    proofs[proof.mask] = proof


def deletion_proofs(stage, pending, tables, path, rows, proofs):
    mapping = {row["mask"]: row for row in rows}
    assert len(mapping) == len(rows)
    assert mapping.keys() <= pending
    found = set()
    for mask in sorted(pending):
        value, source = stage3.deletion(8, mask, tables)
        claim = mapping.get(mask)
        if claim is not None:
            assert value == F(claim["bound"]) and source == claim["source"], (stage, mask)
            assert claim.get("excluded", True) is (value > U)
        if value > U:
            assert claim is not None, (stage, mask)
            found.add(mask)
            add_proof(proofs, Exclusion(stage, mask, "subcluster_deletion", value,
                                        (path,), Counter(deletion_certificates=1)))
    return found


def row_key(row):
    return row["mask"], tuple(row["branch"] or [])


def stage2_proofs(inventory, target, tables, proofs, workers, resource_log):
    started = monotonic()
    base = results(2)
    eliminated = deletion_proofs(2, set(inventory), tables, base / "inventory.json",
                                 target["pruned"], proofs)
    remaining = set(inventory) - eliminated
    assert remaining == set(target["remaining"])

    root_file = base / "roots.jsonl"
    roots = {row["mask"]: row for row in read_rows(root_file)}
    assert roots.keys() == remaining and all(row["branch"] is None for row in roots.values())
    refinement_files = [base / f"{name}.jsonl" for name in
                        ("refinements", "low_refinements", "matching_refinements")]
    refined = {}
    for path in refinement_files:
        for row in read_rows(path):
            k = row_key(row)
            assert k not in refined and row["mask"] in remaining
            refined[k] = row, path

    # Replay all scan/development rows as well as every row used for the
    # authoritative cover. Only the latter contribute to the exclusion counts.
    example_rows = read_rows(base / "branches.jsonl")
    rows = [*roots.values(), *(row for row, _ in refined.values()), *example_rows]
    replayed, elapsed = batch(
        "Stage 2 graph rows", stage2_graph_job, enumerate(rows), tables, workers, resource_log
    )
    counts = {id(rows[index]): (stats, seconds) for (index, stats), seconds in replayed}
    for mask, row in roots.items():
        if row["excluded"]:
            stats, seconds = counts[id(row)]
            bound = None if row["infeasibility"] else F(row["bound"])
            add_proof(proofs, Exclusion(2, mask, "root_lp", bound, (root_file,), stats, seconds))

    from finalize import piecewise_cover
    branches = {}
    for row, path in refined.values():
        if row["branch"] is not None:
            branches.setdefault(row["mask"], []).append((row, path))
    covered = {}
    for mask, pairs in branches.items():
        branch_rows = [row for row, _ in pairs]
        cover = piecewise_cover(roots[mask], branch_rows)
        covered[mask] = cover
        if cover["excluded"] and mask not in proofs:
            stats = Counter()
            seconds = 0.0
            used_files = dict.fromkeys([root_file, *(path for _, path in pairs)])
            for row in (roots[mask], *branch_rows):
                checked_counts, checked_seconds = counts[id(row)]
                stats.update(checked_counts)
                seconds += checked_seconds
            stats["interval_pieces"] = len(cover["intervals"])
            lower = cover["lower_fraction"]
            add_proof(proofs, Exclusion(2, mask, "max_weak_edge_cover",
                                        F(lower) if lower is not None else None,
                                        tuple(used_files), stats, seconds))
    baseline = {m: F(row["bound"]) for m, row in roots.items() if m not in proofs}
    for mask, cover in covered.items():
        if mask in baseline:
            assert not cover["excluded"]
            baseline[mask] = max(baseline[mask], F(cover["lower_fraction"]))
    return baseline, covered, {"replayed_rows": len(rows), "row_replay_seconds": elapsed,
                               "seconds": monotonic() - started}


def stage2_graph_job(item):
    index, row = item
    return index, stage2_graph_row(row)


def stage3_4_matching(covered, tables, proofs, workers, resource_log):
    """Reconstruct the regional replay from Stage 2's checked partition.

    Its regional lower bounds can seed the corresponding next-stage boxes.
    """
    from matching import exact_region
    report = {}
    for mask, root_cover in covered.items():
        if mask in proofs:
            continue
        anchor = (mask & -mask).bit_length() - 1
        # The Stage 2 cover checked that the weak edges are transitive.
        region_plan = [(F(row["lo"]), F(row["hi"]),
                        None if row["infeasible"] else F(row["bound"]))
                       for row in root_cover["intervals"]]
        assert region_plan[0][0] == 0 and region_plan[-1][1] == scan.DIAMETER
        for stage in (3, 4):
            paths = checkpoint_files(stage, "matching")
            jobs = []
            next_regions = region_plan.copy()
            for index, path in paths.items():
                a, b, inherited = region_plan[index]
                assert inherited is not None and inherited <= U
                region = exact_region(mask, anchor, a, b)
                jobs.append((stage, mask, index, path, region, inherited, anchor))
            replayed, elapsed = batch(f"Stage {stage} matching regions", matching_region, jobs,
                                      tables[stage], workers, resource_log)
            stats = Counter()
            for (index, bound, counts), _ in replayed:
                a, b, _ = next_regions[index]
                next_regions[index] = a, b, bound
                stats.update(counts)
            region_plan = next_regions
            lower = min((value for _, _, value in region_plan if value is not None), default=None)
            report[stage] = {"checked_regions": len(jobs), "seconds": elapsed, **stats,
                             "certified_lower_bound": str(lower) if lower is not None else None}
            if lower is None or lower > U:
                # Include all raw proofs needed for this composite certificate.
                previous = results(2)
                files = (previous / "roots.jsonl", previous / "refinements.jsonl",
                         previous / "low_refinements.jsonl", previous / "matching_refinements.jsonl",
                         *checkpoint_files(3, "matching").values())
                if stage == 4:
                    files += tuple(paths.values())
                add_proof(proofs, Exclusion(stage, mask, "max_weak_edge_cover",
                                            lower, files, stats, elapsed))
                break
    return report


def matching_region(job):
    stage, mask, index, path, region, inherited, anchor = job
    tree = read(path)
    if stage == 3:
        raw = stage3.check_tree(tree, 8, mask, STATE, inherited, region_box=region, max_weak=anchor)
    else:
        order = orders(8, mask)
        assert all((anchor, e) in order for e in range(28) if e != anchor and mask >> e & 1)
        raw = stage4.tree_replay(tree, 8, mask, STATE, inherited, region=region, order_override=order)
    lower = tree_lower(tree)
    return index, lower, normalize(raw)


def tree_lower(tree):
    return F(tree["bound"]) if tree["bound"] is not None else None


def claimed_tree(path, stage):
    if stage >= 8:
        return tree_store.metadata(path)["excluded"] is True
    # Legacy JSON has the graph's exclusion flag after the potentially large
    # node array. Keep only the tail when choosing candidates for full replay.
    with gzip.open(path, "rb") as stream:
        tail = b""
        while chunk := stream.read(2**20):
            tail = (tail + chunk)[-32768:]
    flags = re.findall(rb'"excluded":\s*(true|false)', tail)
    assert len(flags) == 1, path
    return flags[0] == b"true"


GRAPH_GROUPS = {
    3: ("roots", "quick", "deep", "quick_retry", "deep_retry"),
    4: ("roots", "tier1", "tier2", "focus", "root_polish"),
    5: ("roots", "rank", "branch"),
    6: ("trees",), 7: ("trees",), 8: ("trees",), 9: ("trees",), 10: ("trees",), 11: ("trees",),
}


def tree_claim_job(item):
    stage, mask, method, path = item
    if stage == 5 and method != "branch":
        row = read(path)
        assert row["n"] == 8 and row["mask"] == mask
        cert = row["certificate"]
        bound = row["rational_lower"]
        claim = cert is not None and (cert["phase_one"] or (bound is not None and F(bound) > U))
    else:
        claim = claimed_tree(path, stage)
    return item, bool(claim)


def choose_graph_jobs(inventory, tables, proofs, workers, resource_log):
    jobs = []
    remaining = set(inventory) - proofs.keys()
    names = {3: "deletion.json", 4: "deletions.json", 5: "deletions.json"}
    for stage, groups in GRAPH_GROUPS.items():
        if stage in names:
            p = results(stage) / names[stage]
            rows = read(p)
            if stage == 5:
                rows = [{"mask": int(m), "bound": row["lower"], "source": row["source"],
                         "excluded": row["excluded"]} for m, row in rows.items()]
            # Stages 4 and 5 store a row for every graph still under consideration.
            assert set(r["mask"] for r in rows) <= remaining
            remaining -= deletion_proofs(stage, remaining, tables[stage], p, rows, proofs)
        candidates = [(stage, mask, group, path)
                      for group in groups for mask, path in checkpoint_files(stage, group).items()]
        assert all(mask in inventory and mask in remaining | {j[1] for j in jobs if j[0] == stage}
                   | {m for m, p in proofs.items() if p.stage == stage}
                   for _, mask, _, _ in candidates), stage
        shortlisted = [job for job in candidates if job[1] in remaining]
        if stage <= 7:
            replayed, _ = batch(f"Stage {stage} certificate inventory", tree_claim_job,
                                shortlisted, None, workers, resource_log)
            flags = {job: claim for (job, claim), _ in replayed}
        else:
            flags = dict(map(tree_claim_job, shortlisted))
        for job in shortlisted:
            _, mask, method, path = job
            if not flags[job]:
                continue
            assert mask != MASK_CS, (stage, method, path)
            if mask in remaining:
                jobs.append(job)
                remaining.remove(mask)
    assert remaining == {MASK_CS}, ("missing exclusion certificates", sorted(remaining - {MASK_CS}))
    return jobs


def pack_legacy_node(node):
    # Keep exact certificates at internal nodes too. Only structural metadata
    # and compressed record bytes remain resident between leaf replays.
    record = node.pop("record")
    fields = ("n", "mask", "profile", "symmetry", "rank_cuts", "order_rlt", "certificate",
              "rational_lower", "unpolished_certificate")
    node["proof"] = zlib.compress(tree_store.encode({k: record[k] for k in fields if k in record}), 1)
    return node


def load_conic_tree(path, compact):
    if compact:
        return tree_store.load(path)
    # The same streaming JSON reader handles the older header and trailer.
    # Its default callback discards internal records, which Stages 5–7 use.
    original = tree_store.compact
    tree_store.compact = pack_legacy_node
    try:
        return tree_store.load(path)
    finally:
        tree_store.compact = original


def conic_tree(tree, mask, tables, compact):
    """Replay a full root partition, with certified ancestor bounds when present."""
    assert tree["n"] == 8 and tree["mask"] == mask and tree["excluded"] is True
    nodes = tree["nodes"]
    root = stage6.box_for(8, mask)
    initial = F(tree["initial"])
    # The saved initial floor may depend on numerical-stage checkpoints.
    # Any floor <= U is safe for replay bookkeeping: it cannot prove a
    # surviving leaf's bound > U. Every such leaf must have an exact dual on
    # its path stronger than U. A Farkas certificate is independent of it.
    assert initial <= U
    stack = [(0, root, initial)]
    visited = set()
    bounds = []
    counts = Counter()
    while stack:
        index, box, inherited = stack.pop()
        assert type(index) is int and 0 <= index < len(nodes) and index not in visited
        visited.add(index)
        node = nodes[index]
        children = node.get("children")
        assert ("split" in node) == (children is not None)
        if compact and children is not None:
            assert "record" not in node and "proof" not in node
            bound = initial
        else:
            record = (tree_store.leaf_record(node) if compact
                      else json.loads(zlib.decompress(node["proof"])))
            if compact:
                assert record["certificate"] is not None
            value, empty = stage6.verify_record(record, 8, mask, box, tables)
            counts.update(record_stats(record))
            bound = max(inherited, value) if value is not None else inherited
            assert node["infeasible"] is empty
            if not (compact and empty):
                assert F(node["bound"]) == bound
            if empty:
                assert children is None
                counts["farkas_leaves"] += 1
                continue
        if children is None:
            assert bound > U
            bounds.append(bound)
            counts["finite_leaves"] += 1
            continue

        edge, cut = node["split"]
        left, right = children
        assert type(edge) is int and 0 <= edge < len(box)
        assert type(left) is type(right) is int and index < left < right < len(nodes)
        lo, hi = box[edge]
        cut = F(cut)
        assert lo < cut < hi
        a = box[:edge] + ((lo, cut),) + box[edge + 1:]
        b = box[:edge] + ((cut, hi),) + box[edge + 1:]
        stack.extend(((right, b, bound), (left, a, bound)))
        counts["binary_splits"] += 1

    assert len(visited) == len(nodes)
    assert counts["finite_leaves"] + counts["farkas_leaves"] == counts["binary_splits"] + 1
    lower = min(bounds, default=None)
    assert lower == tree_lower(tree)
    if compact:
        assert tree["node_count"] == len(nodes)
    return lower, counts


def graph_job(job):
    stage, mask, group, path = job
    all_tables, stage2_baseline = STATE
    tables = all_tables[min(stage, 5)]
    if stage <= 4:
        tree = read(path)
        assert tree["excluded"] is True
        lower = tree_lower(tree)
        if stage == 3:
            stats = normalize(stage3.check_tree(tree, 8, mask, tables, stage2_baseline[mask]))
        else:
            # A stored inherited floor at or below U cannot be the source
            # of any leaf lower bound strictly exceeding U.
            inherited = F(tree["old"])
            assert inherited <= U
            stats = normalize(stage4.tree_replay(tree, 8, mask, tables, inherited))
        method = f"lp_{group}"
    elif stage == 5 and group != "branch":
        record = read(path)
        lower, empty = stage6.verify_record(record, 8, mask, stage6.box_for(8, mask), tables)
        assert empty == (lower is None)
        stats = record_stats(record)
        method = f"sdp_{group}"
    else:
        compact = stage >= 8
        tree = load_conic_tree(path, compact)
        lower, stats = conic_tree(tree, mask, tables, compact)
        method = "sdp_binary_partition"
    assert lower is None or lower > U
    return Exclusion(stage, mask, method, lower, (path,), stats)


AUDIT_FIELDS = ("deletion_certificates", "dual_certificates", "farkas_certificates",
                "binary_splits", "interval_pieces", "order_rlt_certificates")


def summarize_stages(proofs, stage_windows):
    result = {}
    for stage in GRAPH_GROUPS.keys() | {2}:
        rows = [proof for proof in proofs.values() if proof.stage == stage]
        counts = Counter()
        minimum = min((row.lower for row in rows if row.lower is not None), default=None)
        for row in rows:
            counts.update(row.counts)
        result[stage] = {
            "graphs": len(rows), "methods": dict(sorted(Counter(row.method for row in rows).items())),
            "infeasible_graphs": sum(row.lower is None for row in rows),
            **{k: counts[k] for k in AUDIT_FIELDS},
            "min_certified_lower_bound": str(minimum) if minimum is not None else None,
            "min_margin_above_U": str(minimum - U) if minimum is not None else None,
            "replay_wall_seconds": stage_windows.get(stage, 0.0),
            "sum_graph_replay_seconds": sum(row.seconds for row in rows),
            "failures": 0,
        }
    return dict(sorted(result.items()))


def certificate_entry(path, digests):
    if path not in digests:
        with path.open("rb") as stream:
            digests[path] = file_digest(stream, "sha256").hexdigest()
    return {"path": str(path.relative_to(BASE)), "sha256": digests[path]}


def manifest(inventory, proofs, witness_file):
    digests = {}
    rows = {}
    for mask, aut in sorted(inventory.items()):
        row = {"mask": mask, "edges": mask.bit_count(), "automorphism_order": aut,
               "labeled_orbit_size": factorial(8) // aut}
        if mask == MASK_CS:
            row.update(stage=None, method="rational_upper_bound_witness",
                       status="reserved_for_cs_localization", certified_lower_bound=None,
                       certificate_files=[certificate_entry(witness_file, digests)])
        else:
            proof = proofs[mask]
            row.update(stage=proof.stage, method=proof.method, status="excluded",
                       certified_lower_bound=str(proof.lower) if proof.lower is not None else None,
                       infeasible=proof.lower is None,
                       certificate_files=[certificate_entry(path, digests) for path in proof.files])
        rows[mask] = row
    return rows, len(digests)


def replay_subprocess(command):
    import subprocess

    started = monotonic()
    peak = 0
    with subprocess.Popen(command) as process:
        while True:
            peak = max(peak, sampled_rss(os.getpid()))
            try:
                code = process.wait(timeout=0.25)
            except subprocess.TimeoutExpired:
                continue
            if code:
                raise subprocess.CalledProcessError(code, command)
            return code, monotonic()-started, peak


def localize_cs(directory, workers):
    verifier = HERE / "verify_cs_v5.py"
    if not verifier.is_file():
        raise FileNotFoundError(f"Missing localization verifier: {verifier}")
    rigidity = BASE / "lj8_cs_localize_v4" / "rigidity_ball_v4.py"
    command = [sys.executable, "-B", str(Path(__file__).resolve())]
    say("rigidity replay", rigidity, "--verify")
    rigidity_code, rigidity_seconds, rigidity_peak = replay_subprocess(
        [*command, "--rigidity-child", str(rigidity)]
    )
    # v5's native CLI supports one through seven workers.
    cs_workers = min(workers, 7)
    say("Cs v5 root replay", verifier, "--workers", cs_workers)
    _, cs_seconds, cs_peak = replay_subprocess([*command, "--cs-child", str(directory.resolve()), "--workers", str(cs_workers)])
    receipt = read(OUT / "master_cs_localization_receipt.json")
    assert receipt["status"] == "verified"
    assert receipt["verification_failures"] == 0
    assert receipt["verified_from_root"] is True
    assert receipt["graph_localization_proved"] is True and receipt["open_leaves"] == 0
    assert receipt["verification_workers"] == cs_workers
    assert receipt["excluded_leaves"]+receipt["uniqueness_glued_leaves"] == receipt["leaves"]
    assert receipt["uniqueness_glued_leaves"] > 0
    assert F(receipt["threshold"]) == U and receipt["mask"] == MASK_CS
    assert receipt["clarabel_imported"] is False
    return receipt, cs_seconds, rigidity_seconds, cs_peak, rigidity_peak, rigidity_code == 0


def cs_child(directory, workers):
    """Use the v5 CLI with solver imports blocked and master-owned outputs."""
    # The v5 parent's limit also bounds multiprocessing's resource tracker.
    parent_mib, worker_mib = 1450, 640
    assert PARENT_MIB + 2*parent_mib + workers*worker_mib <= RSS_LIMIT_MIB
    resource.setrlimit(resource.RLIMIT_AS, (parent_mib*MIB, parent_mib*MIB))
    verifier = HERE / "verify_cs_v5.py"
    sys.path[:0] = [str(HERE), str(directory)]
    module = importlib.import_module(verifier.stem)
    assert Path(module.__file__).resolve() == verifier
    assert module.PARENT_MIB == parent_mib and module.WORKER_MIB == worker_mib
    module.LOG = Path("/dev/stdout")
    module.RECEIPT = OUT / "master_cs_localization_receipt.json"
    module.FRONTIER = OUT / "master_cs_frontier.tsv"
    module.save = write
    sys.argv = [str(verifier), "--workers", str(workers)]
    module.main()
    assert "clarabel" not in sys.modules


def rigidity_child(verifier):
    import runpy

    sys.path.insert(0, str(verifier.parent))
    sys.argv = [str(verifier), "--verify"]
    runpy.run_path(str(verifier), run_name="__main__")
    assert "clarabel" not in sys.modules
    say("rigidity replay verified", "peak RSS KiB", peak_rss())


def full_replay(workers, expected_manifest):
    started = monotonic()
    resource_log = {}
    checkpoints = {}
    inventory, stage2_inventory, census_report = census()
    checkpoints["combinatorial_completeness"] = census_report
    say("census", census_report["unlabeled_graphs_before_filters"], "unfiltered;",
        len(inventory), "surviving incident-edge tests;",
        census_report["labeled_graphs"], "labeled graphs")

    witness_file, witness_result = witness()
    say("Cs rational witness", witness_result["energy_display"],
        "margin below cutoff", witness_result["margin_below_U_display"])
    checkpoints["cs_upper_bound_witness"] = witness_result
    checks = checkpoints["separation_identities"] = check_separation_identities()
    say("separation physical checks", checks["exact_triangles"], "exact triangles;",
        checks["physical_configurations"], "3D configurations;", checks["violations"], "violations")
    checkpoints["separation"] = separation_proof(workers, resource_log)
    say("separation", checkpoints["separation"]["upper_band_cases"], "cases;",
        checkpoints["separation"]["upper_band_profile_boxes"], "upper-band boxes;",
        checkpoints["separation"]["lower_band"]["boxes"], "lower-band boxes")
    tables, checkpoints["subcluster_tables"] = table_proof(inventory, workers, resource_log)
    say("tables", checkpoints["subcluster_tables"]["stage5_entries"], "entries; exact agreement")
    checks = checkpoints["row_family_soundness"] = check_row_family_soundness(tables[5])
    say("row-family soundness", checks["exact_rows"], "raw exact rows;",
        checks["virial_normalized_exact_rows"], "normalized exact rows;",
        checks["random_row_checks"], "random rows; max random violation", checks["max_random_violation"])

    proofs = {}
    baseline, covered, stage2_report = stage2_proofs(
        inventory, stage2_inventory, tables[2], proofs, workers, resource_log
    )
    checkpoints["stage2_graph_scan"] = stage2_report
    checkpoints["regional_lp_checks"] = stage3_4_matching(covered, tables, proofs, workers, resource_log)
    jobs = choose_graph_jobs(inventory, tables, proofs, workers, resource_log)
    say("proof assignments", dict(sorted(Counter(
        [p.stage for p in proofs.values()] + [job[0] for job in jobs]
    ).items())))

    # Start the largest partitions first so the same pool can also replay
    # the numerous short LP and root SDP proofs.
    jobs.sort(key=lambda job: job[3].stat().st_size, reverse=True)
    stage_windows = {2: stage2_report["seconds"]}
    first = {}
    last = {}
    replayed, _ = batch("graph exclusions", timed_graph_job, jobs, (tables, baseline), workers,
                        resource_log)
    for (proof, begin, end), seconds in replayed:
        proof.seconds = seconds
        add_proof(proofs, proof)
        stage = proof.stage
        first[stage] = min(first.get(stage, begin), begin)
        last[stage] = max(last.get(stage, end), end)
    stage_windows.update({stage: last[stage] - begin for stage, begin in first.items()})
    all_non_cs_excluded = (
        set(proofs) == set(inventory) - {MASK_CS}
        and len(proofs) == 1055
        and all(p.lower is None or p.lower > U for p in proofs.values())
    )
    assert all_non_cs_excluded

    per_stage = summarize_stages(proofs, stage_windows)
    minimum = min(p.lower for p in proofs.values() if p.lower is not None)
    ledger, digests = manifest(inventory, proofs, witness_file)
    assert len(ledger) == 1056
    assert ledger == expected_manifest and digests == 459
    say("manifest", digests, "distinct files verified against the recorded SHA-256s")
    clarabel_imported = "clarabel" in sys.modules
    assert not clarabel_imported
    parent_peak = peak_rss()
    combined_peak_upper = parent_peak + max(
        (row["sum_worker_peaks_kib"] for row in resource_log.values()), default=0
    )
    sampled_peak = max(parent_peak, *(row["sampled_peak_rss_kib"] for row in resource_log.values()))
    assert combined_peak_upper <= RSS_LIMIT_MIB * KIB_PER_MIB
    report = {
        "status": "verified", "scope": "LJ8 non-Cs exclusion for stationary competitors",
        "threshold": str(U), **checkpoints,
        "subcluster_table_conventions": TABLE_CONVENTIONS,
        "manifest_sha256_files_verified": digests,
        "stages": per_stage,
        "verified_non_cs_graphs": len(proofs), "missing_graphs": 0, "unverified_graphs": 0,
        "all_non_cs_excluded": all_non_cs_excluded,
        "min_certified_lower_bound": str(minimum), "min_margin_above_U": str(minimum - U),
        "min_bound_masks": sorted(p.mask for p in proofs.values() if p.lower == minimum),
        "total_failures": 0, "clarabel_imported": clarabel_imported,
        "resources": {
            "worker_limit": workers, "priority_nice": os.getpriority(os.PRIO_PROCESS, 0),
            "logical_cpu_affinity": sorted(os.sched_getaffinity(0)),
            "thread_limits": {key: os.environ[key] for key in THREADS},
            "parent_peak_rss_kib": parent_peak, "combined_peak_rss_upper_bound_kib": combined_peak_upper,
            "combined_sampled_peak_rss_kib": sampled_peak,
            "address_space_limit_mib": PARENT_MIB + workers * WORKER_MIB,
            "batch_peaks": resource_log,
        },
        "wall_seconds": monotonic() - started,
    }
    return report


def timed_graph_job(job):
    started = monotonic()
    proof = graph_job(job)
    return proof, started, monotonic()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, choices=range(1, 9), default=8)
    parser.add_argument("--include-cs", type=Path, help="also replay a completed Cs v5 checkpoint")
    parser.add_argument("--cs-child", type=Path, help=argparse.SUPPRESS)
    parser.add_argument("--rigidity-child", type=Path, help=argparse.SUPPRESS)
    args = parser.parse_args()
    restrict(args.workers)
    if args.cs_child:
        cs_child(args.cs_child, args.workers)
        return
    if args.rigidity_child:
        rigidity_child(args.rigidity_child)
        return

    OUT.mkdir(exist_ok=True)
    started = monotonic()
    say("command", " ".join(sys.orig_argv))
    try:
        load_checkers()
        baseline_manifest = {int(mask): row for mask, row in read(MANIFEST).items()}
        report = full_replay(args.workers, baseline_manifest)
        if args.include_cs is None:
            write(OUT / "master_non_cs_report.json", report)
    except Exception:
        error = format_exc()
        failed = {"status": "failed", "total_failures": 1, "clarabel_imported": "clarabel" in sys.modules,
                  "wall_seconds": monotonic() - started, "error": error}
        write(FULL_REPORT if args.include_cs is not None else OUT / "master_non_cs_report.json", failed)
        say(error)
        raise
    for stage, result in report["stages"].items():
        say(f"Stage {stage}", json.dumps(result))
    say("verified", report["verified_non_cs_graphs"], "non-Cs exclusions;",
        "minimum", report["min_certified_lower_bound"], "margin", report["min_margin_above_U"],
        "failures", report["total_failures"], "clarabel_imported", report["clarabel_imported"],
        "wall", f"{report['wall_seconds']:.2f}s")

    if args.include_cs is not None:
        globally_verified = False
        try:
            receipt, cs_seconds, rigidity_seconds, cs_peak, rigidity_peak, rigidity_verified = localize_cs(
                args.include_cs, args.workers
            )
            assert "clarabel" not in sys.modules
            resources = report["resources"]
            # v5 reports its parent plus the replay workers. Cover its idle
            # resource tracker by its inherited address-space cap.
            tracker_kib = 1450 * KIB_PER_MIB
            peak_upper = max(resources["combined_peak_rss_upper_bound_kib"],
                             peak_rss()+receipt["combined_verify_rss_hwm_kib"]+tracker_kib,
                             peak_rss()+PARENT_MIB*KIB_PER_MIB)
            assert peak_upper <= RSS_LIMIT_MIB*KIB_PER_MIB
            cs_localization_proved = (
                receipt["status"] == "verified"
                and receipt["verification_failures"] == 0
                and receipt["verified_from_root"] is True
                and receipt["graph_localization_proved"] is True
                and receipt["open_leaves"] == 0
            )
            global_optimality_proved = (
                report["all_non_cs_excluded"] and cs_localization_proved and rigidity_verified
                and F(report["cs_upper_bound_witness"]["margin_below_U_exact"]) > 0
            )
            global_uniqueness_proved = global_optimality_proved and receipt["uniqueness_glued_leaves"] > 0
            globally_verified = global_optimality_proved and global_uniqueness_proved
            assert globally_verified
        except Exception:
            write(FULL_REPORT, {
                **report, "status": "failed", "total_failures": 1,
                "clarabel_imported": "clarabel" in sys.modules,
                "lj8_global_optimality_and_uniqueness_verified": globally_verified,
                "wall_seconds": monotonic()-started, "error": format_exc(),
            })
            raise
        unified = {
            **report, "status": "verified",
            "scope": "LJ8 global optimality and uniqueness modulo isometries and relabeling",
            "cs_localization": receipt, "cs_localization_proved": cs_localization_proved,
            "rigidity_ball_v4_verified": rigidity_verified,
            "global_optimality_proved": global_optimality_proved,
            "global_uniqueness_proved": global_uniqueness_proved,
            "lj8_global_optimality_and_uniqueness_verified": globally_verified,
            "non_cs_wall_seconds": report["wall_seconds"], "cs_v5_wall_seconds": cs_seconds,
            "rigidity_wall_seconds": rigidity_seconds, "wall_seconds": monotonic()-started,
            "unified_peak_rss_upper_bound_kib": peak_upper,
            "unified_sampled_peak_rss_kib": max(resources["combined_sampled_peak_rss_kib"],
                                               cs_peak, rigidity_peak),
            "cs_phase_sampled_peak_rss_kib": cs_peak, "rigidity_phase_sampled_peak_rss_kib": rigidity_peak,
        }
        write(FULL_REPORT, unified)
        say("unified replay verified", "non-Cs", f"{unified['non_cs_wall_seconds']:.2f}s",
            "Cs v5", f"{cs_seconds:.2f}s", "rigidity", f"{rigidity_seconds:.2f}s",
            "total", f"{unified['wall_seconds']:.2f}s",
            "sampled peak RSS KiB", unified["unified_sampled_peak_rss_kib"], "upper bound KiB", peak_upper)
    assert "clarabel" not in sys.modules


if __name__ == "__main__":
    main()
