# GAC.Persistence

| Source | Revision | License |
| --- | --- | --- |
| [openai/math](https://github.com/openai/math/tree/1581d4cbdd69a0faf34b2089614fe2a814316a6a) | `1581d4cbdd69a0faf34b2089614fe2a814316a6a` | Apache-2.0 |
| [BitMiracle-AI/detailed-balance-gac](https://github.com/BitMiracle-AI/detailed-balance-gac/tree/c0598eb557a17198f5dc84eb8791dc47beca4e27) | `c0598eb557a17198f5dc84eb8791dc47beca4e27` | Apache-2.0 |

BitMiracle adapted the module paths, namespaces and declaration names from openai/math.
The 71 Lean files here are copies of that adaptation, with the local changes listed below. See [NOTICE](NOTICE),
[LICENSE](LICENSE) and the [file-by-file source map for the BitMiracle revision](lean/docs/SOURCE_MAP.md).

| File | Local change for Lean 4.36.0 |
| --- | --- |
| `lean/GAC/Persistence/Approximation/Layers/Certificates.lean` | `Nat.strong_induction_on` case label `h` → `ind` |
