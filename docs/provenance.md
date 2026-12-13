# Proof provenance and releases · 证明来源与版本归档

A star records a theory in a specified setting. It may contain several [individually numbered propositions](proposition-candidates/). Its status describes coverage. Its Lean files can have different histories. A local wrapper and the upstream result it calls belong on the same page, with separate credits.

一颗星对应特定设定下的一条理论，可以包含多条[独立编号的命题](proposition-candidates/)。形式化状态说明覆盖程度，贡献类型说明本项目做了什么，源码比对说明文件是否改过。这三件事分开记录。历史文献的作者、Lean 代码的作者和星图整理者也分别署名。

## Local declarations · 本库声明

| Catalogue field | Meaning / 含义 |
|---|---|
| `status = "proved"` | A local proof declaration, including wrappers. 本库有证明声明，可能调用上游已经证明的同一结果。 |
| `contribution = "direct"` | A direct proof developed here, without a claim to mathematical priority. 在本项目直接编写证明，不据此主张数学首创。 |
| `derived` | Derives a further result from earlier formalizations. 由已有形式化推导新的结论。 |
| `wrapper` | Restates or adapts an existing proof. 转换定义、接口或表述，复用已有证明。 |
| `prior-project` | Carries over a proof from earlier work. 沿用先前项目的证明。 |

Record the attribution in `by` and the upstream entry in `from` where applicable. Missing contribution metadata is displayed as unclassified. Imported coverage can be complete for the stated scope, partial, or statement-only. A repository link alone conveys no evidence of a local build.

- [QM-02](../Coelestis/QuantumFoundations/Variational.lean) proves that two definitions of ground energy agree. The variational bound and attainment come from [FormalChem](../vendor/FormalChem/ChemPaperLib/QuantumChemistry/VariationalPrinciple.lean), specifically `rayleigh_ge_groundEnergy` and `groundEnergy_attained`. 本库完成基态能量定义的等价转换，上界和取等证明归于 FormalChem。
- EM-02's proof, from MAS_QAS project E task T4, was previously held back (git `fa55326`) and has since been provisionally reinstated. Statement review and the sandboxed comparator remain pending. EM-02 证明此前暂缓入库，现已暂时重新收录，命题审核与沙箱比较器仍待完成。

## File comparison · 文件比对

The reader shows a local copy and the pinned upstream link where both exist. The upstream [FormalChem tree](https://api.github.com/repos/FormalChem/FormalChem/git/trees/6a2891c97fc0e9b5d9a153b64e7c3cad4e5c516d?recursive=1) supplies the Git blob IDs in [formalchem-blobs.json](formalchem-blobs.json). The exporter checks each local Lean file against its path and exact bytes. When updating the pin, refresh the manifest from the complete, untruncated tree and review [porting notes](../vendor/FormalChem/PORTING.md). The reader lists each file separately for a multi-file source.

“原样收录”只表示本地 Lean 文件与固定版本的上游内容逐字节相同。目录下有文件发生变化时标为“含本地修改”，在目录中可查看每个文件的情况。未能比对时标为待核。仅有上游链接的库（如 lean_dft）不计作本地归档。见[引入说明](imports.md)。

## Suggested Zenodo release · Zenodo 归档建议

1. Freeze a reviewed revision. Include the Lean sources, reviewed statements, tests, catalogue and bibliography, scripts, `lean-toolchain`, Lake configuration and `lake-manifest.json`. Record the exact commit and which checks passed. 固定仓库版本，保留命题、证明、测试、目录、工具链及依赖锁定文件，注明实际验证范围。
2. Keep vendored code under its original path, with its licences, notices, citations and modification history. Include the file comparison manifest. List link-only dependencies by repository and commit. 保留第三方原始署名、许可证和修改说明，单列只引用而未打包的代码。不要把第三方证明计作本库新成果。
3. Regenerate the star map and source reader together. Include the map as a companion to the Lean sources. The browser bundle alone cannot rebuild the project. 星图和源码阅读器随同一版本导出。发布前在干净环境复核构建、命题测试与 comparator，并记录仍需联网取得的依赖。
4. Use [Zenodo versions](https://help.zenodo.org/docs/deposit/manage-versions/) for successive snapshots. Cite the specific version DOI with the theorem ID, Lean declaration and source path. 论文引用具体版本的 DOI，另注明定理编号、声明名与路径。后续更新另发版本。
