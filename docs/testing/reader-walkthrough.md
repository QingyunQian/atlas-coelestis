# Reader walkthrough · SS-01

Tested 12 December 2026 against the local site in headless Chrome, using Playwright: desktop at 1320 × 840 and a touch-enabled mobile viewport at 390 × 844. This is a browser emulation, not a physical-device or screen-reader test.

Starting at the English home page, searching `SS-01` returned “Reciprocal lattice, Laue condition, Bragg law.” Selecting it opened the folio, which labels the work **Upstream proofs**, **Unchanged copy**, and **FormalChem:M3-Crystallography**. “Read full Lean here” opened the local source reader in a new tab, with the source text, declaration navigation, provenance and download link. Closing that tab returned to the folio.

From the folio, Observation journal selected SS-01. A note was entered and exported to `Atlas-Observationes.md`; the downloaded file contained the SS-01 title, note and reading trail. After a reload and reopening SS-01, the note was still present. The mobile run used touch taps for navigation and export. No page errors or console errors were observed during either completed run.

## First visit and accessibility

The first-visit card initially covered part of the phone legend and clipped the landscape actions. After repositioning it, a fresh Chrome profile could skip the guide, reload without seeing it again, replay it from **?**, open SS-01, select λ and finish. Search results hid the card. Its contents fit without internal scrolling at 390 × 844 (Chinese), 1280 × 800 and 844 × 390 (English). The desktop replay used Tab and Enter to open the folio. The local reader displayed `bragg_iff_laue` at line 88.

The four-space walkthrough covered the Study, Almanac and project history, Bibliotheca, Experimentum and Gemini. At desktop and emulated phone sizes, enabling reduced motion during year playback paused it. The right arrow still advanced the year slider. The comparison retained CB-01 and MF-02 across views and showed QM-02 as a shared prerequisite.

Checks covered the local reader and journal export. External GitHub navigation, the Lean file download, physical touch devices, screen readers and a full colour-contrast audit remain untested.
