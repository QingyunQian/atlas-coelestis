# Archive rehearsal · 存档预演

Atlas Coelestis is a work in progress. This is a **local review copy**. The script reads the local Git history and explicitly selected files. It makes no upload, creates no Zenodo record and reserves no DOI.

天穹图谱仍在编写。以下操作只生成**本地核对稿**。脚本只读取本地 Git 历史与明确指定的附档，不会上传、建立 Zenodo 记录或预留 DOI。

## Prepare · 准备

From the repository root, choose a fresh output directory for each run. Python 3.11 and Git suffice for a source selection.

在仓库根目录执行，每次选择尚不存在的输出目录。只导出源码选集需要 Python 3.11 和 Git。

```sh
work=$(mktemp -d)
python3.11 scripts/prepare_archive.py "$work/source"
```

To include the static site, inspect the fresh build before adding it with `--site`.

如需一并核对网站，先检查新构建的目录，再用 `--site` 附上。

```sh
bash scripts/build_pages.sh "$work/web"
python3.11 scripts/prepare_archive.py "$work/illustrated" \
  --site "$work/web"
(cd "$work/illustrated" && shasum -a 256 -c SHA256SUMS)
```

- **source/** — Git HEAD only. Selected project Lean files, catalogue, references, explanations, toolchain and dependency records, project licence and upstream notices. This is a review selection, not a standalone build or verification package: external implementations and verification scripts are omitted, as are `docs/formalchem-blobs.json` and `vendor/FormalChem/formalization.yaml`. It cannot independently verify FormalChem source mappings. Return to the recorded commit in the original repository for a build and mapping checks. Statements and proofs have distinct admission rules in [contribution guide](../CONTRIBUTING.md).
- **attachments/** — The optional site comes from the supplied build directory and may include uncommitted changes. The site allowlist rejects extra paths and symlinks.
- **REVIEW.json** — Inside and beside the ZIP. `source_commit` identifies the files under `source/`. When a site is present, `attachments.site` records its unknown source revision and unverified correspondence to the selected sources. The manifest lists payload paths, sizes and SHA-256 digests. Empty deposit metadata fields are prompts for review. Keep edits in a separate working copy. **SHA256SUMS** checks the ZIP bytes.

源码只取 Git HEAD 中选定的本库 Lean 文件、目录、引文、解说、工具链、依赖记录和许可声明。上游实现和验证脚本不随包复制，`docs/formalchem-blobs.json` 与 `vendor/FormalChem/formalization.yaml` 也不在选集中，因此此包不能独立构建或核验 FormalChem 来源映射。进行构建和映射检查时，请回到原仓库检出记录的提交。命题与证明的准入区别见 [contribution guide](../CONTRIBUTING.md)。

站点附档来自指定的本地构建目录，可能包含未提交改动。站点目录会拒绝白名单以外的文件及符号链接。ZIP 内外各有一份相同的 REVIEW.json，列出文件路径、大小与校验值。`source_commit` 仅标识 `source/` 下的源码；若附有站点，`attachments.site` 标明其来源提交未知、与所附源码的对应关系未经核实。请在副本中填写待核资料，保留原清单。SHA256SUMS 用于核对整个 ZIP。

## Before any public deposit · 公开前逐项核对

1. Confirm the scope, resource type, title, description, ordered creators, date of first publication, version and access. Keep software and data separate if their credits or permissions differ. The local checklist includes editorial fields beyond the repository’s required fields. See [Zenodo’s deposit form guide](https://help.zenodo.org/docs/deposit/create-new-upload/) and [publication dates](https://help.zenodo.org/docs/deposit/describe-records/publication-date/).
2. Inspect every file for credentials, private information and correspondence with the intended revision. Verify source attributions and rights for each component, including embedded Lean excerpts, fonts, portraits, diagrams and any third-party media. Preserve applicable licences and notices. Resolve uncertain material before public distribution.
3. Record the build and comparator results actually obtained for the revision. Keep unverified claims, partial imports and missing proofs visible. Add existing related identifiers only after verification. The integrity check makes no scientific assessment.

逐项确认作品范围、资源类型、标题、简介、署名顺序、首次公开日期、版本和访问权限。软件与数据若署名或许可不同，考虑分开存档。清单也包含复核项，实际必填项见上方 Zenodo 指南。

逐文件排查凭证与隐私，核实版本。分别确认 Lean 节选、字体、人物重绘、插图和外部媒体的来源与授权范围，保留相应许可和声明。记录该版本实际完成的构建和比较器检查，保留待核主张、部分收录和缺失证明的标记。仅录入已核实的关联标识符。文件校验值只反映字节是否一致。
