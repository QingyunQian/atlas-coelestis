# Atlas Coelestis user manual

Welcome to the observatory. This manual is a companion for readers exploring the interactive star chart—covering how to launch the site locally, move among its four rooms, read a theory alongside its Lean proof, and distinguish what a visualization illustrates from what a formal proof establishes. For the project overview, see [README.md](../../README.md); for a concise index of every instrument, see [the site guide](../../site/README.md).

[中文手册](user-manual.zh-CN.md)

## Quick task index

[Find a full Lean proof](#task-1)　·　[Compare two entries](#task-2)　·　[Export notes](#task-3)

## 1. Start the atlas

The repository includes the data needed to browse the current chart. Open it through a local server. When `site/index.html` is opened directly, the browser may be unable to read its data. From the repository root, run:

```bash
python3 -m http.server 8731 --bind 127.0.0.1 --directory site
```

Keep the terminal open while browsing. Visit [the English chart](http://127.0.0.1:8731/?lang=en) or [the Chinese chart](http://127.0.0.1:8731/?lang=zh). Stop the local server with Ctrl+C. Binding to `127.0.0.1` makes it available to this computer only. If port 8731 is busy, choose another port and use it in the address. No package installation or account is needed for ordinary browsing.

The `star` address parameter opens a catalogue ID, for example `?lang=en&star=SS-01`. The `space` parameter opens `atlas`, `almanac`, `library` or `study`. A link can select a public catalogue entry, but it does not contain your notes or browsing history.

![The interactive star chart](../assets/sky-en.jpg)

Open [A first reading](http://127.0.0.1:8731/?lang=en&guide=1) to explore diffraction in four steps.

1. Choose **Try searching SS-01** and select the first result or press Enter. **Open directly** skips the search.
2. Distinguish the theory SS-01 from the proposition SS-01.2. Choose **Compare formula & Lean**.
3. Select λ in the formula or use the λ key. Look for the highlighted `lam` in the Lean declaration.
4. Find the positive wavelength assumption `hlam : 0 < lam`. **Full proof** opens the source. **Finish guide** leaves the formula open.

Skip at any time or replay via **? → Start the SS-01 guide**. The guide also offers shortcuts to proof filters, tool search, publication years, papers and personal notes.

## 2. First reading: one theory, several questions

Every star on the chart is a doorway into a manuscript folio. Search by catalogue ID (such as `SS-01`), title, or author, and select a star to open its folio. Begin with the setting and explicit hypotheses; then inspect its formal status, cited literature, catalogue relations, and any linked Lean source.

Use the crescent or **Observatory** to carry your chosen entry across four rooms: **The Celestial Atlas** for the sky chart and dependency ripples, **The Celestial Almanac** for publication chronology and project history, **Bibliotheca** for source texts and formalization tools, and **The Study** for private reading notes, favorites, and your trail. Search in the Observatory to locate tools by name or description. The **?** guide explains controls in context. On desktop, hover or press Tab to inspect unfamiliar controls; Escape closes most overlays. On touch screens, tap **?** before tapping an illustrated object if you want its description rather than opening it.

Selected folios offer **Read**, **Explore** and **Reconstruct**. Write a draft, open hints one at a time, or reveal the answer and complete Lean source directly. Drafts stay in the current browser and can be lost when its data is cleared. Selected folios also offer Lean practice with copy and `.lean` download. Check a draft locally using the repository toolchain. The page runs neither Lean nor AI, and its hints are written in advance.

![The manuscript folio with a formula and source excerpt](../assets/folio-en.jpg)

<a id="task-1"></a>

### From diffraction to a complete proof

1. Select the open folio in [Bibliotheca](http://127.0.0.1:8731/?lang=en&space=library&star=SS-01) for the Lean proof room. You can also open [SS-01](http://127.0.0.1:8731/?lang=en&star=SS-01) directly on the chart.
2. Open **Formula & Lean** and check that the selected ID is `SS-01`. Select λ to highlight `lam`. Follow the theorem name or line number to the full source.
3. Find `bragg_iff_laue` in the [source reader](http://127.0.0.1:8731/source.html?lang=en&id=SS-01). Read the positivity assumptions on spacing and wavelength (`hd` and `hlam`) and compare the equations on either side of `↔`. Check the [FormalChem file in this repository](../../vendor/FormalChem/ChemPaperLib/MaterialsAndSolidState/Crystallography.lean#L88). The upstream proof establishes algebraic equivalence of the two conditions.
4. Return to the folio and open **Ripples of thought** to inspect prerequisites and dependents. To run Lean, follow the [build instructions](../../README.md#build).

![The open manuscript, second from the left, leads to the Lean proof room.](../assets/shelves-en.jpg)

*Figure 1 · The open manuscript, second from the left, leads to the Lean proof room.*

## 3. Read the chart and its relationships

The sky places the 55 research directions in one chart. Search and select a star to highlight its catalogue neighbours. Drag the rim to rotate the chart, drag inside to pan, and use the wheel or pinch gesture to zoom. **Whole sky** restores the initial view. At close zoom, catalogue IDs appear. The chart can also switch between its charted and organic layouts and offer guided motion; palette choices change appearance. When the map has keyboard focus, arrow keys pan, `[` and `]` rotate, and `+` and `-` zoom. The focusable theory selector beside search lists all stars by ID; choose one to open it.

The glyph, rather than color alone, indicates broad formalization coverage: a ray denotes a local proof (including a wrapper), a solid disc an upstream proof, a dotted ring partial coverage, a statement or disputed entry, and a square open work. Read the folio for the exact catalogue status and contribution. A wrapper reuses or adapts another result and does not mean the underlying proof was independently developed here.

Two different kinds of lines must be kept distinct:

- **Catalogue relations** are curated records such as `depends`, `generalizes`, `approximates` and `equivalent`. Ripples of thought follows `depends` to explore prerequisites and dependents. A shortest route may traverse several relation types in either direction; it is a route through the catalogue, not necessarily a derivation.
- **Lean references** are declarations referenced by compiled proof terms. Views such as **Within a proof** follow those references. They answer a different question from the curated theory graph.

The constellation outlines are for orientation. They are not evidence of a mathematical relation. See [the chart guide](../../site/README.md#reading-the-chart) for glyph and scale details.

<a id="task-2"></a>

Open **Gemini**, choose `CB-01` on the left and `MF-02` on the right. Switch from **Side by side** to **Genealogy**. Both IDs should stay selected.

![Both entries lead back to QM-02 in the catalogue. Check shared Lean references separately.](../assets/pair-en.jpg)

*Figure 2 · Both entries lead back to QM-02 in the catalogue. Check shared Lean references separately.*

### Compare entries and explore open work

Use **Gemini** to compare two entries, including their assumptions, sources, formalization status and shared direct prerequisites. **Genealogy** follows farther back through prerequisite links and can show shared Lean references separately. **Terra Incognita** ranks unfinished entries by the number of unfinished descendants recorded in the catalogue. These counts describe the current graph; they are not estimates of theorem importance or proof difficulty. **Open ground** helps inspect prerequisite coverage and isolated entries.

## 4. Read formulas, experiments and proofs carefully

In Bibliotheca, the laboratory pairs mathematical symbols with their physical meanings and available Lean declarations. Select a theory and then a symbol, or focus its symbol key with the keyboard. A source link opens the local text, pinned upstream location, or external reference. Where present, the reader jumps by declaration or line and lets you download the `.lean` file. Vendored sources preserve their original attribution and pinned revision. A source link alone does not prove that a catalogue claim is covered by that file—always inspect the declaration and the exact theorem statement.

**Experimentum** offers interactive numerical models with adjustable parameters. Use them to build intuition and test limiting cases, remembering that they are illustrations—neither formal proofs nor experimental measurements. Where a model has a paired **Quid Si** view, it lifts a stated hypothesis while keeping your slider values intact, letting you watch the boundary of a theorem give way. Compare the theorem's hypotheses to judge whether the model remains within its scope.

For every claim, keep four questions distinct: what the cited paper asserts; what the catalogue statement formalizes; what Lean’s kernel checks; and what the numerical model illustrates. Lean verifies the encoded proposition in its formal context; it does not by itself judge whether that proposition faithfully captures nature, or who discovered it first.

In the `QM-02` folio, expand **Reading notes → Related concepts**. Follow `DF-05.1` under ground-state energy to visit another folio. These links indicate shared topics. Concept definitions, explanations and propositions have separate reviews. When a draft label appears, check the source and Lean declaration. Explanations preserve TeX source.

Choose **Trace references** beside [`MB-05.1`](http://127.0.0.1:8731/?lang=en&star=MB-05.1). Expand **Numbered proofs citing this directly** and choose `MB-06.1` to see the natural-orbitals proof that uses this result. This list covers direct references captured in the snapshot. For reading order, see the folio’s prerequisites.

The snapshot follows theorems and axioms and stops at definitions. An empty list means the snapshot found no numbered proof citing this result directly. If the snapshot has no matching proof, use the source link beside the proposition ID to inspect the declaration.

In **The limits of assumptions**, record a conjecture before revealing a curated result, or open it directly. Unrecorded cases remain unknown. **Uncharted stars** distinguish missing catalogue formalizations from questions that remain open in science.

## 5. Read dates and provenance

The Almanac’s **Historical learning paths** offer two publication sequences with questions, hints, answers, papers and catalogue entries. The prompts use modern notation and do not claim to reproduce historical reasoning verbatim.

The Almanac maps theories along two different currents: the river of cited publication years and the graph of recorded dependencies. A star’s displayed year is the earliest dated publication among its cited references (undated items remain undated)—not necessarily the year the idea was first conceived or first formalized. Scientific history rarely moves in deductive order: a later textbook often codifies a principle used decades earlier in research papers, so logical light can flow backward against historical time.

**Project history** records when an entry appears in this project's catalogue revisions. It is distinct from publication chronology and cannot establish when an upstream library first formalized a result. The scholars view follows credited authors on cited editions; two authors appearing on one entry does not by itself mean they coauthored the same work. Consult the linked bibliography and source records for attribution.

![Publication chronology and its relation to the chart](../assets/river-en.jpg)

<a id="task-3"></a>

## 6. Keep notes and browsing data private

Enter The Study and select the quill. Under **Research entries**, choose **Open question**, add your question and select **Save entry**. The entry can refer to any number of theory or proposition IDs. You can also leave the IDs blank. Use **Filter by category** to find conjectures, open questions, failed proof attempts, counterexamples, connections between theories and changes of mind. **Reading annotations & trail** shows your per-theory annotations, favorites and recent visits. [Open The Study](http://127.0.0.1:8731/?lang=en&space=study&star=SS-01)

![Select the quill or its label below the picture to open the journal.](../assets/study-en.jpg)

*Figure 3 · Select the quill or its label below the picture to open the journal.*

Favorites, reading history, selected preferences, routes and journal notes are stored by the site in this browser's `localStorage`. They remain in the browser profile on this device; the site does not synchronize them to an account. Anyone with access to the same browser profile may be able to see them. Browser private mode, storage restrictions or clearing site data can prevent saving or erase saved information. Favorites, routes, manuscript drafts and journals require Web Locks for automatic saving. If locks are unavailable, edits stay on the current page; copy manuscript drafts or export your route or journal before closing. The updated site keeps the older storage keys intact. If an older tab changes them, saving stops to protect both copies: refresh old tabs and back up the data before reconciling. Two old tabs can still conflict with each other.

Under **Back up and export**, choose **Back up JSON** before clearing browser data or changing devices. **Import JSON** adds the backup's research entries and reading annotations to the open journal, keeps local entries, and keeps both versions when they differ. **Export Markdown** downloads `Atlas-Observationes.md` with your notes and reading trail.

If the journal reports unreadable data, it protects the original browser copy and keeps edits on the current page. **Download original data** saves the original text for recovery. **Back up this page as JSON** saves readable entries and annotations, including edits from this page, in the importable format.

A shared route link includes its selected IDs, title and preface, and includes connection reasons only when explicitly selected. Direct entry links may include IDs and view parameters. Neither includes your journal. External references and official music videos open on other sites with their own privacy practices. The local server command above listens only on this computer.

In My Atlas, write a reason for each directed connection between adjacent stops and optionally reveal direct catalogue relations. Reasons stay locally and can be included in JSON backups, SVG and print documents. Shared links omit reasons by default. If you explicitly include them, recipients of the link can read them.

## 7. Keyboard, motion and small screens

Use Tab to move focus among controls and Enter or Space to activate a focused control. Escape closes a visible gloss or overlay and often returns to the previous view. Use arrow keys in the book spread and Almanac where indicated. Touch users can swipe through the open book; on narrow screens, the spread switches between **Text** and **Sources & links**. The guide's hover glosses have keyboard focus equivalents.

The chart responds to the operating system's reduced-motion preference. Rotation and some playback stop or are suppressed when reduced motion is enabled; controls remain available. On a small screen, ⤢ expands the folio. Select ✧ to hide navigation, press Escape or select ↩ to restore it and use **Whole sky** to reset the chart.

## 8. Common questions

**A theory has a formula but no proof link.** The formula may be an editorial explanation or a statement awaiting review or proof. Check the status and the source list in the folio.

**Why does an arrow or date seem to run backward?** Catalogue relations describe recorded mathematical structure, while dates refer to cited publications. Neither establishes historical influence or priority.

**A note or favorite disappeared.** It may have been saved in another browser profile, blocked by storage settings, or removed when site data was cleared. Export notes regularly; local data is not synchronized.

**The reader does not show a source.** Some entries have only an upstream or external link. A pinned source may also be unavailable if the static snapshot does not contain it. Follow the folio's source link and attribution.

**Where are detailed tool instructions?** See the bilingual [interactive sky guide](../../site/README.md). For project status and contribution instructions, see [README.md](../../README.md).

## Screenshots

The screenshots are included in this repository and can be opened at full size: [chart](../assets/sky-en.jpg), [folio](../assets/folio-en.jpg), [shelves](../assets/shelves-en.jpg), [private study](../assets/study-en.jpg), [comparison](../assets/pair-en.jpg), [Almanac](../assets/river-en.jpg), [project history](../assets/history-en.jpg), and [Observatory](../assets/hall-en.jpg).
