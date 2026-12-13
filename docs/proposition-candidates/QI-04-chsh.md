# QI-04.2 · Two-sided CHSH bound

The local result is indexed as QI-04.2. **Independent human scientific review is pending.**

- Statement: `CoelestisStatements.QuantumInformation.chsh_abs_le_two`
- Proof: `Coelestis.QuantumInformation.chsh_abs_le_two`
- Model: Lean-QIT finite two-setting, binary-outcome probability behaviors, with `IsLocal` requiring a finite convex mixture of deterministic local strategies.
- Conclusion: `|QIT.Bell.CHSH.value p| ≤ 2` for every local `p`.
- Scope: the bound is not asserted for arbitrary quantum or no-signaling behaviors.
- Proof source: Atlas Coelestis.
- Provenance: the proof uses Lean-QIT's deterministic and local upper bounds, proves a deterministic lower bound by flipping Alice's outputs, and extends it over the finite mixture. QI-04.1 retains the original Lean-QIT upper bound.
- Tests: `CoelestisTest/QuantumInformation/CHSH.lean` checks non-emptiness and deterministic behaviors attaining both endpoints.
- Verification: targeted Lean build and local unsandboxed comparator passed. Sandboxed comparator verification remains pending.
