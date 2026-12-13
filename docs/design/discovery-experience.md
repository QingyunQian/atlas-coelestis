# Discovery in Atlas Coelestis · 在星图中亲历发现

Atlas invites readers to encounter an established theory as a question before opening its proof. The existing four spaces remain the entrances. The atlas is a database of known theories and formalizations today, with a longer-term ambition to host new proofs and reviewed contributions.

## Design commitments · 设计原则

- An answer is always available on request. Hints unfold deliberately and never award points or ranks.
- A scientific claim, its assumptions, a counterexample and a Lean declaration need explicit, traceable evidence. An unrecorded case remains unknown.
- “Not formalized in Atlas”, “not yet found in the survey”, and “an open research question” are distinct. An unfinished catalogue entry does not establish that a problem is open.
- Personal notes and conjectures stay local by default. Offer export and import, explain that browser storage can be cleared, and do not silently publish them.
- A reader's proposed path is personal reasoning. Catalogue edges and Lean dependencies have distinct meanings and require separate evidence.
- Match the existing manuscript, star chart and study. Support keyboard, screen readers, small screens and reduced motion.

## Four rooms · 四个空间

The star chart can reveal incomplete formalizations and let readers compare their own connections with recorded ones. The almanac can present a historically sourced question before its later resolution. The library holds manuscripts, hints, sources and assumption experiments. The study holds private thoughts, counterexamples, failed proofs and revisions.

## Delivery · 实施顺序

**P0 — Unfinished manuscripts and research journal.** Offer Read, Explore and Reconstruct only for carefully authored examples with assumptions, staged hints and an accessible complete answer. Let readers write without accounts. A journal must support multiple entries, explicit categories, revision or retention of earlier thoughts, and portable export/import.

**P1 — Assumptions, uncharted stars and personal paths.** Start with a small curated collection of cases, not an automatic inference engine. Each assumption change needs a documented result or counterexample and its source; otherwise say unknown. An uncharted-star record should explain the known theory, formalization status, evidence and a realistic starting point. A path is a reader's ordered sequence plus reasons; revealing catalogue relations is an optional comparison, not automatic grading.

**P2 — Historical context and Lean practice.** Build historical prompts from reviewed sources with dates and source links. Start Lean practice with curated exercises, a clearly labelled editable proof and links to the complete declaration. Static publication can store and export drafts but cannot verify arbitrary Lean code by itself. A future execution service must pin Lean and Mathlib versions, isolate jobs, limit resources, and return actual compiler diagnostics. Never present an illustrative or unexecuted proof as verified.

**P3 — Socratic companion.** The future companion asks about the reader's argument, makes the relevant assumptions visible, offers progressively more direct hints and allows immediate answers. It must identify uncertainty, separate generated text from checked sources and Lean output, and avoid claiming verification without it. Require an explicit action before sending private notes to any external service. The model, data policy, cost controls and service deployment are future decisions. A static interface alone cannot supply live AI.

## Verification · 验证

Check both languages, desktop and narrow layouts, keyboard navigation, empty and unknown states, direct-answer access, source links, local-storage failure and journal export/import. For every worked scientific example, check the actual hypotheses and counterexample independently of the UI. Record what is implemented separately from what remains a proposal.
