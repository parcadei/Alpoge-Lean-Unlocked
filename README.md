# Alpoge-Lean-Unlocked

The MIT archive of the Alpöge–Anonymous–Claude arithmetic formalization ships `100,481` Lean 4 files (`14,588,931` lines) with `282,309` internal identifiers (`w######` / `v######`) and `35,420` module paths (`P/Q/R.M#####`) scrambled, making the proofs opaque to human inspection. **`Alpoge-Lean-Unlocked`** maps every scrambled identifier and module path 1-to-1 to a readable mathematical name—changing zero proof terms, zero theorem statements, and zero whitespace—so every file inverts back to the upstream MIT tarballs byte-for-byte and every proved target compiles cleanly under unmodified Lean `v4.34.1` (`Mathlib d13f23b7`).

**Upstream credit.** All mathematical proofs, formalizations, and original source archives are the work of **Levent Alpöge, Anonymous, and Claude**, mirrored from Andrew Sutherland's MIT release at [`https://math.mit.edu/~drew/alpoge-anon-claude/index.html`](https://math.mit.edu/~drew/alpoge-anon-claude/index.html).

**Where to start reading.** Start with **[`READING_GUIDE.md`](READING_GUIDE.md)** for the shared `Q/`/`P/`/`R/` engine map and 6 headline proof trails, or browse **[`guides/`](guides/README.md)** for standalone, proof-grounded mathematical walkthroughs of all **`41` conjectures** (every step anchored to compiled `.lean#L..` lines), or read all `41` guides in the **[Interactive KaTeX Reader](https://parcadei.github.io/Alpoge-Lean-Unlocked/)** (also available offline at [`docs/index.html`](docs/index.html)).

---

## What Is Verified — and What Is Not Claimed

Every claim below maps to a machine-checked receipt in [`receipts/`](receipts/) and a flat lookup table in [`maps/`](maps/).

- **Byte-for-byte reversibility (proved on all `100,481` files).** Applying the inverse of [`maps/ident_map.tsv`](maps/ident_map.tsv) (`282,309` 1-to-1 entries) and [`maps/module_map.tsv`](maps/module_map.tsv) (`35,420` 1-to-1 entries) to [`deobfuscated/Arithmetic/`](deobfuscated/Arithmetic/) recovers all `100,481` files from the upstream MIT tarballs with **`0` byte mismatches**, **`0` residual `w######`/`v######` tokens**, and **`0` whitespace edits** ([`receipts/bijection_roundtrip_receipt.json`](receipts/bijection_roundtrip_receipt.json)).
- **Live Lean `v4.34.1` kernel & axiom check (`56 / 56` targets `PASS`).** Each `Statements.*Proved*.lean` target compiles from source under unmodified `leanprover/lean4:v4.34.1` against pinned `Mathlib d13f23b7`, and `#print axioms` confirms every exported theorem depends strictly on Lean's three standard axioms—`propext`, `Classical.choice`, and `Quot.sound`—with zero `sorryAx` and zero custom axioms ([`receipts/lean4_kernel_verification.json`](receipts/lean4_kernel_verification.json)).
- **Exact statement fidelity.** All `41` distinct public conjecture files in `Statements/*.lean` (`53` statement copies across the `15` projects) remain byte-for-byte verbatim, and every `Statements/*Proved*.lean` wrapper binds its proved theorem to the public statement inside Lean's kernel via `rfl` or explicit equivalence bridges.
- **What is *not* claimed (naming caveats).**
  1. *Semantic reconstructions, not private originals:* clean names are inferred from Lean type signatures and proof bodies, then linted and reviewed—they do not claim to recover the authors' private pre-obfuscation variable names.
  2. *Global 1-to-1 scoping:* where the upstream obfuscator reused a single `w######` token across unrelated namespaces, our global map assigns it the name of its primary definition so any third party can invert every file with a single flat TSV and zero Lean setup.
  3. *Layout-preserving 7-character tokens:* Lean 4 aligns multi-line inline `by` / `{` / `first |` continuations to exact column offsets, so tokens sitting on those layout-critical lines use concise 7-character abbreviations (`Δcol == 0`) to preserve zero whitespace edits.
  4. *Exact prefix scope:* renaming covers `w######`/`v######` tokens (plus auto-synthesized `to<Parent>`, `<thm>_assoc`, `instFintype<Type>`, and quoted tactic macros) and `P/Q/R.M#####` module paths (`import` and `open private ... from`). A small number of non-`w`/`v` prefixed local helpers in `project-12` remain untouched to keep the bijection scope exact.

---

## Verified Corpus Metrics

All counts below are generated directly from [`receipts/bijection_roundtrip_receipt.json`](receipts/bijection_roundtrip_receipt.json), [`receipts/lean4_kernel_verification.json`](receipts/lean4_kernel_verification.json), and the cross-project deduplication DAG.

| Metric | Verified Value | Source Receipt |
| :--- | ---: | :--- |
| Lean Toolchain / Mathlib Pin | `v4.34.1` / `d13f23b7` | `lean-toolchain`, `lake-manifest.json` |
| Projects / Distinct Conjectures / Proved Targets | `15` / `41` / `56` | [`lean4_kernel_verification.json`](receipts/lean4_kernel_verification.json) |
| Kernel & `#print axioms` Verified Targets | **`56 / 56` PASS** | [`receipts/axioms/`](receipts/axioms/) |
| Total `.lean` Files (`14,588,931` lines) | `100,481` (`39,600` unique SHA-256) | [`MASTER_BLUEPRINT.md`](MASTER_BLUEPRINT.md) · `alpoge_dag.sqlite.zst` |
| Bijective Identifier Rewrites | `16,196,203` (`282,309` distinct) | [`bijection_roundtrip_receipt.json`](receipts/bijection_roundtrip_receipt.json) · [`maps/ident_map.tsv`](maps/ident_map.tsv) |
| Bijective Module Path Rewrites | `272,067` (`35,420` distinct) | [`bijection_roundtrip_receipt.json`](receipts/bijection_roundtrip_receipt.json) · [`maps/module_map.tsv`](maps/module_map.tsv) |
| Residual Obfuscated Tokens (`w######` / `v######`) | **`0`** | [`bijection_roundtrip_receipt.json`](receipts/bijection_roundtrip_receipt.json) |
| Byte-for-Byte Roundtrip Failures (`R⁻¹(R(F)) != F`) | **`0`** | [`bijection_roundtrip_receipt.json`](receipts/bijection_roundtrip_receipt.json) |

---

## All 56 Proved Targets Across 41 Conjectures

Each row links directly to the untouched conjecture statement, its de-obfuscated proof wrapper, the exported theorem name, and the live Lean `v4.34.1` `#print axioms` transcript.

| # | Conjecture / Statement | Project | Statement | Proof Wrapper | Exported Theorem | Lean `v4.34.1` Kernel & Axioms |
| ---: | :--- | :--- | :--- | :--- | :--- | :--- |
| 1 | [**Bombieri–Lang Conjecture**](guides/BombieriLangConjecture.md) | `project-01` | [`BombieriLangConjecture.lean`](deobfuscated/Arithmetic/project-01/src/Statements/BombieriLangConjecture.lean) | [`BombieriLangConjectureProvedB.lean`](deobfuscated/Arithmetic/project-01/src/Statements/BombieriLangConjectureProvedB.lean) | `BombieriLangConjectureProofB.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-01__BombieriLangConjectureProvedB.txt)) |
| 2 | [**Lang–Silverman Conjecture**](guides/LangSilvermanConjecture.md) | `project-01` | [`LangSilvermanConjecture.lean`](deobfuscated/Arithmetic/project-01/src/Statements/LangSilvermanConjecture.lean) | [`LangSilvermanConjectureProved.lean`](deobfuscated/Arithmetic/project-01/src/Statements/LangSilvermanConjectureProved.lean) | `LangSilvermanConjectureProof.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-01__LangSilvermanConjectureProved.txt)) |
| 3 | [**Shafarevich Varieties**](guides/ShafarevichVarieties.md) | `project-01` | [`ShafarevichVarieties.lean`](deobfuscated/Arithmetic/project-01/src/Statements/ShafarevichVarieties.lean) | [`ShafarevichVarietiesProvedA.lean`](deobfuscated/Arithmetic/project-01/src/Statements/ShafarevichVarietiesProvedA.lean) | `ShafarevichVarietiesProofA.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-01__ShafarevichVarietiesProvedA.txt)) |
| 4 | [**Shafarevich Varieties**](guides/ShafarevichVarieties.md) | `project-01` | [`ShafarevichVarieties.lean`](deobfuscated/Arithmetic/project-01/src/Statements/ShafarevichVarieties.lean) | [`ShafarevichVarietiesProvedB.lean`](deobfuscated/Arithmetic/project-01/src/Statements/ShafarevichVarietiesProvedB.lean) | `ShafarevichVarietiesProofB.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-01__ShafarevichVarietiesProvedB.txt)) |
| 5 | [**Szpiro Conjecture Sharp**](guides/SzpiroConjectureSharp.md) | `project-01` | [`SzpiroConjectureSharp.lean`](deobfuscated/Arithmetic/project-01/src/Statements/SzpiroConjectureSharp.lean) | [`SzpiroConjectureSharpProvedF.lean`](deobfuscated/Arithmetic/project-01/src/Statements/SzpiroConjectureSharpProvedF.lean) | `SzpiroConjectureSharpProofF.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-01__SzpiroConjectureSharpProvedF.txt)) |
| 6 | [**Torsion Conjecture**](guides/TorsionConjecture.md) | `project-01` | [`TorsionConjecture.lean`](deobfuscated/Arithmetic/project-01/src/Statements/TorsionConjecture.lean) | [`TorsionConjectureProved.lean`](deobfuscated/Arithmetic/project-01/src/Statements/TorsionConjectureProved.lean) | `TorsionConjectureProof.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-01__TorsionConjectureProved.txt)) |
| 7 | [**abc Inequality Relative**](guides/AbcInequalityRelative.md) | `project-02` | [`AbcInequalityRelative.lean`](deobfuscated/Arithmetic/project-02/src/Statements/AbcInequalityRelative.lean) | [`AbcInequalityRelativeProvedB.lean`](deobfuscated/Arithmetic/project-02/src/Statements/AbcInequalityRelativeProvedB.lean) | `AbcInequalityRelativeProofB.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-02__AbcInequalityRelativeProvedB.txt)) |
| 8 | [**Bogomolov–Miyaoka–Yau**](guides/BogomolovMiyaokaYau.md) | `project-02` | [`BogomolovMiyaokaYau.lean`](deobfuscated/Arithmetic/project-02/src/Statements/BogomolovMiyaokaYau.lean) | [`BogomolovMiyaokaYauProved.lean`](deobfuscated/Arithmetic/project-02/src/Statements/BogomolovMiyaokaYauProved.lean) | `BogomolovMiyaokaYauProof.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-02__BogomolovMiyaokaYauProved.txt)) |
| 9 | [**Effective Faltings**](guides/EffectiveFaltings.md) | `project-02` | [`EffectiveFaltings.lean`](deobfuscated/Arithmetic/project-02/src/Statements/EffectiveFaltings.lean) | [`EffectiveFaltingsProved.lean`](deobfuscated/Arithmetic/project-02/src/Statements/EffectiveFaltingsProved.lean) | `EffectiveFaltingsProof.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-02__EffectiveFaltingsProved.txt)) |
| 10 | [**Effective Shafarevich**](guides/EffectiveShafarevich.md) | `project-02` | [`EffectiveShafarevich.lean`](deobfuscated/Arithmetic/project-02/src/Statements/EffectiveShafarevich.lean) | [`EffectiveShafarevichProved.lean`](deobfuscated/Arithmetic/project-02/src/Statements/EffectiveShafarevichProved.lean) | `EffectiveShafarevichProof.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-02__EffectiveShafarevichProved.txt)) |
| 11 | [**Sharp Mordell Conjecture**](guides/SharpMordellConjecture.md) | `project-02` | [`SharpMordellConjecture.lean`](deobfuscated/Arithmetic/project-02/src/Statements/SharpMordellConjecture.lean) | [`SharpMordellConjectureProved.lean`](deobfuscated/Arithmetic/project-02/src/Statements/SharpMordellConjectureProved.lean) | `SharpMordellConjectureProof.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-02__SharpMordellConjectureProved.txt)) |
| 12 | [**Effective Mordell**](guides/EffectiveMordell.md) | `project-03` | [`EffectiveMordell.lean`](deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordell.lean) | [`EffectiveMordellProved.lean`](deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordellProved.lean) | `EffectiveMordellProof.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-03__EffectiveMordellProved.txt)) |
| 13 | [**Effective Mordell Sharp**](guides/EffectiveMordellSharp.md) | `project-03` | [`EffectiveMordellSharp.lean`](deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordellSharp.lean) | [`EffectiveMordellSharpProvedA.lean`](deobfuscated/Arithmetic/project-03/src/Statements/EffectiveMordellSharpProvedA.lean) | `EffectiveMordellSharpProofA.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-03__EffectiveMordellSharpProvedA.txt)) |
| 14 | [**Effective Ridout**](guides/EffectiveRidout.md) | `project-03` | [`EffectiveRidout.lean`](deobfuscated/Arithmetic/project-03/src/Statements/EffectiveRidout.lean) | [`EffectiveRidoutProved.lean`](deobfuscated/Arithmetic/project-03/src/Statements/EffectiveRidoutProved.lean) | `EffectiveRidoutProof.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-03__EffectiveRidoutProved.txt)) |
| 15 | [**Erdős–Szemerédi**](guides/ErdosSzemeredi.md) | `project-03` | [`ErdosSzemeredi.lean`](deobfuscated/Arithmetic/project-03/src/Statements/ErdosSzemeredi.lean) | [`ErdosSzemerediProved.lean`](deobfuscated/Arithmetic/project-03/src/Statements/ErdosSzemerediProved.lean) | `ErdosSzemerediProof.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-03__ErdosSzemerediProved.txt)) |
| 16 | [**Fueter–Pólya Explicit**](guides/FueterPolyaExplicit.md) | `project-03` | [`FueterPolyaExplicit.lean`](deobfuscated/Arithmetic/project-03/src/Statements/FueterPolyaExplicit.lean) | [`FueterPolyaExplicitProved.lean`](deobfuscated/Arithmetic/project-03/src/Statements/FueterPolyaExplicitProved.lean) | `FueterPolyaExplicitProof.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-03__FueterPolyaExplicitProved.txt)) |
| 17 | [**Height Conjecture**](guides/HeightConjecture.md) | `project-03` | [`HeightConjecture.lean`](deobfuscated/Arithmetic/project-03/src/Statements/HeightConjecture.lean) | [`HeightConjectureProved.lean`](deobfuscated/Arithmetic/project-03/src/Statements/HeightConjectureProved.lean) | `HeightConjectureProof.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-03__HeightConjectureProved.txt)) |
| 18 | [**Skolem Positivity**](guides/SkolemPositivity.md) | `project-03` | [`SkolemPositivity.lean`](deobfuscated/Arithmetic/project-03/src/Statements/SkolemPositivity.lean) | [`SkolemPositivityProved.lean`](deobfuscated/Arithmetic/project-03/src/Statements/SkolemPositivityProved.lean) | `SkolemPositivityProof.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-03__SkolemPositivityProved.txt)) |
| 19 | [**Skolem Problem**](guides/SkolemProblem.md) | `project-03` | [`SkolemProblem.lean`](deobfuscated/Arithmetic/project-03/src/Statements/SkolemProblem.lean) | [`SkolemProblemProved.lean`](deobfuscated/Arithmetic/project-03/src/Statements/SkolemProblemProved.lean) | `SkolemProblemProof.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-03__SkolemProblemProved.txt)) |
| 20 | [**Uniform Mordell Count Sharp**](guides/UniformMordellCountSharp.md) | `project-03` | [`UniformMordellCountSharp.lean`](deobfuscated/Arithmetic/project-03/src/Statements/UniformMordellCountSharp.lean) | [`UniformMordellCountSharpProvedC.lean`](deobfuscated/Arithmetic/project-03/src/Statements/UniformMordellCountSharpProvedC.lean) | `UniformMordellCountSharpProofC.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-03__UniformMordellCountSharpProvedC.txt)) |
| 21 | [**Bombieri–Lang Heights**](guides/BombieriLangHeights.md) | `project-04` | [`BombieriLangHeights.lean`](deobfuscated/Arithmetic/project-04/src/Statements/BombieriLangHeights.lean) | [`BombieriLangHeightsProvedA.lean`](deobfuscated/Arithmetic/project-04/src/Statements/BombieriLangHeightsProvedA.lean) | `BombieriLangHeightsProofA.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-04__BombieriLangHeightsProvedA.txt)) |
| 22 | [**Bombieri–Lang Hypersurface**](guides/BombieriLangHypersurface.md) | `project-04` | [`BombieriLangHypersurface.lean`](deobfuscated/Arithmetic/project-04/src/Statements/BombieriLangHypersurface.lean) | [`BombieriLangHypersurfaceProved.lean`](deobfuscated/Arithmetic/project-04/src/Statements/BombieriLangHypersurfaceProved.lean) | `BombieriLangHypersurfaceProof.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-04__BombieriLangHypersurfaceProved.txt)) |
| 23 | [**Serre Uniformity Question**](guides/SerreUniformityQuestion.md) | `project-04` | [`SerreUniformityQuestion.lean`](deobfuscated/Arithmetic/project-04/src/Statements/SerreUniformityQuestion.lean) | [`SerreUniformityQuestionProvedWB.lean`](deobfuscated/Arithmetic/project-04/src/Statements/SerreUniformityQuestionProvedWB.lean) | `SerreUniformityQuestionProofWB.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-04__SerreUniformityQuestionProvedWB.txt)) |
| 24 | [**Uniform Bombieri–Lang**](guides/UniformBombieriLang.md) | `project-04` | [`UniformBombieriLang.lean`](deobfuscated/Arithmetic/project-04/src/Statements/UniformBombieriLang.lean) | [`UniformBombieriLangProved.lean`](deobfuscated/Arithmetic/project-04/src/Statements/UniformBombieriLangProved.lean) | `UniformBombieriLangProof.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-04__UniformBombieriLangProved.txt)) |
| 25 | [**Bombieri–Lang Conjecture**](guides/BombieriLangConjecture.md) | `project-05` | [`BombieriLangConjecture.lean`](deobfuscated/Arithmetic/project-05/src/Statements/BombieriLangConjecture.lean) | [`BombieriLangConjectureProvedA.lean`](deobfuscated/Arithmetic/project-05/src/Statements/BombieriLangConjectureProvedA.lean) | `BombieriLangConjectureProofA.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-05__BombieriLangConjectureProvedA.txt)) |
| 26 | [**Bombieri–Lang Heights**](guides/BombieriLangHeights.md) | `project-05` | [`BombieriLangHeights.lean`](deobfuscated/Arithmetic/project-05/src/Statements/BombieriLangHeights.lean) | [`BombieriLangHeightsProvedC.lean`](deobfuscated/Arithmetic/project-05/src/Statements/BombieriLangHeightsProvedC.lean) | `BombieriLangHeightsProofC.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-05__BombieriLangHeightsProvedC.txt)) |
| 27 | [**Effective Faltings Cosets**](guides/EffectiveFaltingsCosets.md) | `project-05` | [`EffectiveFaltingsCosets.lean`](deobfuscated/Arithmetic/project-05/src/Statements/EffectiveFaltingsCosets.lean) | [`EffectiveFaltingsCosetsProved.lean`](deobfuscated/Arithmetic/project-05/src/Statements/EffectiveFaltingsCosetsProved.lean) | `EffectiveFaltingsCosetsProof.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-05__EffectiveFaltingsCosetsProved.txt)) |
| 28 | [**Fueter–Pólya Conjecture**](guides/FueterPolyaConjecture.md) | `project-05` | [`FueterPolyaConjecture.lean`](deobfuscated/Arithmetic/project-05/src/Statements/FueterPolyaConjecture.lean) | [`FueterPolyaConjectureProvedB.lean`](deobfuscated/Arithmetic/project-05/src/Statements/FueterPolyaConjectureProvedB.lean) | `FueterPolyaConjectureProofB.statement_proved_2` *(rational case)* | ✅ PASS ([axioms](receipts/axioms/project-05__FueterPolyaConjectureProvedB.txt)) |
| 29 | [**Szpiro Conjecture**](guides/SzpiroConjecture.md) | `project-05` | [`SzpiroConjecture.lean`](deobfuscated/Arithmetic/project-05/src/Statements/SzpiroConjecture.lean) | [`SzpiroConjectureProvedA.lean`](deobfuscated/Arithmetic/project-05/src/Statements/SzpiroConjectureProvedA.lean) | `SzpiroConjectureProofA.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-05__SzpiroConjectureProvedA.txt)) |
| 30 | [**Effective Mordell Sharp**](guides/EffectiveMordellSharp.md) | `project-06` | [`EffectiveMordellSharp.lean`](deobfuscated/Arithmetic/project-06/src/Statements/EffectiveMordellSharp.lean) | [`EffectiveMordellSharpProvedB.lean`](deobfuscated/Arithmetic/project-06/src/Statements/EffectiveMordellSharpProvedB.lean) | `EffectiveMordellSharpProofB.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-06__EffectiveMordellSharpProvedB.txt)) |
| 31 | [**Serre Uniformity Question**](guides/SerreUniformityQuestion.md) | `project-06` | [`SerreUniformityQuestion.lean`](deobfuscated/Arithmetic/project-06/src/Statements/SerreUniformityQuestion.lean) | [`SerreUniformityQuestionProvedWA.lean`](deobfuscated/Arithmetic/project-06/src/Statements/SerreUniformityQuestionProvedWA.lean) | `SerreUniformityQuestionProofWA.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-06__SerreUniformityQuestionProvedWA.txt)) |
| 32 | [**Vojta Conjecture**](guides/VojtaConjecture.md) | `project-06` | [`VojtaConjecture.lean`](deobfuscated/Arithmetic/project-06/src/Statements/VojtaConjecture.lean) | [`VojtaConjectureProved.lean`](deobfuscated/Arithmetic/project-06/src/Statements/VojtaConjectureProved.lean) | `VojtaConjectureProof.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-06__VojtaConjectureProved.txt)) |
| 33 | [**Fueter–Pólya Conjecture**](guides/FueterPolyaConjecture.md) | `project-07` | [`FueterPolyaConjecture.lean`](deobfuscated/Arithmetic/project-07/src/Statements/FueterPolyaConjecture.lean) | [`FueterPolyaConjectureProvedA.lean`](deobfuscated/Arithmetic/project-07/src/Statements/FueterPolyaConjectureProvedA.lean) | `FueterPolyaConjectureProofA.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-07__FueterPolyaConjectureProvedA.txt)) |
| 34 | [**Polynomial Values**](guides/PolynomialValues.md) | `project-07` | [`PolynomialValues.lean`](deobfuscated/Arithmetic/project-07/src/Statements/PolynomialValues.lean) | [`PolynomialValuesProvedA.lean`](deobfuscated/Arithmetic/project-07/src/Statements/PolynomialValuesProvedA.lean) | `PolynomialValuesProofA.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-07__PolynomialValuesProvedA.txt)) |
| 35 | [**Polynomial Values**](guides/PolynomialValues.md) | `project-07` | [`PolynomialValues.lean`](deobfuscated/Arithmetic/project-07/src/Statements/PolynomialValues.lean) | [`PolynomialValuesProvedB.lean`](deobfuscated/Arithmetic/project-07/src/Statements/PolynomialValuesProvedB.lean) | `PolynomialValuesProofB.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-07__PolynomialValuesProvedB.txt)) |
| 36 | [**Serre Uniformity Question**](guides/SerreUniformityQuestion.md) | `project-07` | [`SerreUniformityQuestion.lean`](deobfuscated/Arithmetic/project-07/src/Statements/SerreUniformityQuestion.lean) | [`SerreUniformityQuestionProvedWD.lean`](deobfuscated/Arithmetic/project-07/src/Statements/SerreUniformityQuestionProvedWD.lean) | `SerreUniformityQuestionProofWD.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-07__SerreUniformityQuestionProvedWD.txt)) |
| 37 | [**Serre Uniformity Question**](guides/SerreUniformityQuestion.md) | `project-08` | [`SerreUniformityQuestion.lean`](deobfuscated/Arithmetic/project-08/src/Statements/SerreUniformityQuestion.lean) | [`SerreUniformityQuestionProvedWC.lean`](deobfuscated/Arithmetic/project-08/src/Statements/SerreUniformityQuestionProvedWC.lean) | `SerreUniformityQuestionProofWC.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-08__SerreUniformityQuestionProvedWC.txt)) |
| 38 | [**Uniform Mordell Count**](guides/UniformMordellCount.md) | `project-08` | [`UniformMordellCount.lean`](deobfuscated/Arithmetic/project-08/src/Statements/UniformMordellCount.lean) | [`UniformMordellCountProved.lean`](deobfuscated/Arithmetic/project-08/src/Statements/UniformMordellCountProved.lean) | `UniformMordellCountProof.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-08__UniformMordellCountProved.txt)) |
| 39 | [**Uniform Mordell Count Sharp**](guides/UniformMordellCountSharp.md) | `project-08` | [`UniformMordellCountSharp.lean`](deobfuscated/Arithmetic/project-08/src/Statements/UniformMordellCountSharp.lean) | [`UniformMordellCountSharpProvedM.lean`](deobfuscated/Arithmetic/project-08/src/Statements/UniformMordellCountSharpProvedM.lean) | `UniformMordellCountSharpProofM.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-08__UniformMordellCountSharpProvedM.txt)) |
| 40 | [**Bombieri–Lang Heights**](guides/BombieriLangHeights.md) | `project-09` | [`BombieriLangHeights.lean`](deobfuscated/Arithmetic/project-09/src/Statements/BombieriLangHeights.lean) | [`BombieriLangHeightsProvedD.lean`](deobfuscated/Arithmetic/project-09/src/Statements/BombieriLangHeightsProvedD.lean) | `BombieriLangHeightsProofD.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-09__BombieriLangHeightsProvedD.txt)) |
| 41 | [**Szpiro Conjecture**](guides/SzpiroConjecture.md) | `project-10` | [`SzpiroConjecture.lean`](deobfuscated/Arithmetic/project-10/src/Statements/SzpiroConjecture.lean) | [`SzpiroConjectureProvedB.lean`](deobfuscated/Arithmetic/project-10/src/Statements/SzpiroConjectureProvedB.lean) | `SzpiroConjectureProofB.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-10__SzpiroConjectureProvedB.txt)) |
| 42 | [**Szpiro Conjecture Sharp**](guides/SzpiroConjectureSharp.md) | `project-10` | [`SzpiroConjectureSharp.lean`](deobfuscated/Arithmetic/project-10/src/Statements/SzpiroConjectureSharp.lean) | [`SzpiroConjectureSharpProvedQ.lean`](deobfuscated/Arithmetic/project-10/src/Statements/SzpiroConjectureSharpProvedQ.lean) | `SzpiroConjectureSharpProofQ.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-10__SzpiroConjectureSharpProvedQ.txt)) |
| 43 | [**abc Inequality Rationals**](guides/AbcInequalityRationals.md) | `project-11` | [`AbcInequalityRationals.lean`](deobfuscated/Arithmetic/project-11/src/Statements/AbcInequalityRationals.lean) | [`AbcInequalityRationalsProved.lean`](deobfuscated/Arithmetic/project-11/src/Statements/AbcInequalityRationalsProved.lean) | `AbcInequalityRationalsProof.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-11__AbcInequalityRationalsProved.txt)) |
| 44 | [**Class Groups And Fields**](guides/ClassGroupsAndFields.md) | `project-11` | [`ClassGroupsAndFields.lean`](deobfuscated/Arithmetic/project-11/src/Statements/ClassGroupsAndFields.lean) | [`ClassGroupsAndFieldsProved.lean`](deobfuscated/Arithmetic/project-11/src/Statements/ClassGroupsAndFieldsProved.lean) | `ClassGroupsAndFieldsProof.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-11__ClassGroupsAndFieldsProved.txt)) |
| 45 | [**Effective Roth**](guides/EffectiveRoth.md) | `project-11` | [`EffectiveRoth.lean`](deobfuscated/Arithmetic/project-11/src/Statements/EffectiveRoth.lean) | [`EffectiveRothProved.lean`](deobfuscated/Arithmetic/project-11/src/Statements/EffectiveRothProved.lean) | `EffectiveRothProof.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-11__EffectiveRothProved.txt)) |
| 46 | [**Effective Subspace**](guides/EffectiveSubspace.md) | `project-11` | [`EffectiveSubspace.lean`](deobfuscated/Arithmetic/project-11/src/Statements/EffectiveSubspace.lean) | [`EffectiveSubspaceProved.lean`](deobfuscated/Arithmetic/project-11/src/Statements/EffectiveSubspaceProved.lean) | `EffectiveSubspaceProof.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-11__EffectiveSubspaceProved.txt)) |
| 47 | [**Mordell Plane Curves**](guides/MordellPlaneCurves.md) | `project-11` | [`MordellPlaneCurves.lean`](deobfuscated/Arithmetic/project-11/src/Statements/MordellPlaneCurves.lean) | [`MordellPlaneCurvesProved.lean`](deobfuscated/Arithmetic/project-11/src/Statements/MordellPlaneCurvesProved.lean) | `MordellPlaneCurvesProof.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-11__MordellPlaneCurvesProved.txt)) |
| 48 | [**Four Term Equation**](guides/FourTermEquation.md) | `project-12` | [`FourTermEquation.lean`](deobfuscated/Arithmetic/project-12/src/Statements/FourTermEquation.lean) | [`FourTermEquationProvedA.lean`](deobfuscated/Arithmetic/project-12/src/Statements/FourTermEquationProvedA.lean) | `FourTermEquationProofA.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-12__FourTermEquationProvedA.txt)) |
| 49 | [**abc Inequality Fields**](guides/AbcInequalityFields.md) | `project-13` | [`AbcInequalityFields.lean`](deobfuscated/Arithmetic/project-13/src/Statements/AbcInequalityFields.lean) | [`AbcInequalityFieldsProved.lean`](deobfuscated/Arithmetic/project-13/src/Statements/AbcInequalityFieldsProved.lean) | `EffectiveFaltingsProof.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-13__AbcInequalityFieldsProved.txt)) |
| 50 | [**abc Inequality Relative**](guides/AbcInequalityRelative.md) | `project-13` | [`AbcInequalityRelative.lean`](deobfuscated/Arithmetic/project-13/src/Statements/AbcInequalityRelative.lean) | [`AbcInequalityRelativeProvedA.lean`](deobfuscated/Arithmetic/project-13/src/Statements/AbcInequalityRelativeProvedA.lean) | `AbcInequalityRelativeProofA.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-13__AbcInequalityRelativeProvedA.txt)) |
| 51 | [**Artin Holomorphy**](guides/ArtinHolomorphy.md) | `project-zeros` | [`ArtinHolomorphy.lean`](deobfuscated/Arithmetic/project-zeros/src/Statements/ArtinHolomorphy.lean) | [`ArtinHolomorphyProved.lean`](deobfuscated/Arithmetic/project-zeros/src/Statements/ArtinHolomorphyProved.lean) | `artin_holomorphy_2` | ✅ PASS ([axioms](receipts/axioms/project-zeros__ArtinHolomorphyProved.txt)) |
| 52 | [**Dedekind Conjecture**](guides/DedekindConjecture.md) | `project-zeros` | [`DedekindConjecture.lean`](deobfuscated/Arithmetic/project-zeros/src/Statements/DedekindConjecture.lean) | [`DedekindConjectureProvedC.lean`](deobfuscated/Arithmetic/project-zeros/src/Statements/DedekindConjectureProvedC.lean) | `DedekindConjectureProofC.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-zeros__DedekindConjectureProvedC.txt)) |
| 53 | [**Dedekind Conjecture**](guides/DedekindConjecture.md) | `project-zeros` | [`DedekindConjecture.lean`](deobfuscated/Arithmetic/project-zeros/src/Statements/DedekindConjecture.lean) | [`DedekindConjectureProvedE.lean`](deobfuscated/Arithmetic/project-zeros/src/Statements/DedekindConjectureProvedE.lean) | `DedekindConjectureProofE.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-zeros__DedekindConjectureProvedE.txt)) |
| 54 | [**Extended Riemann Hypothesis**](guides/ExtendedRiemannHypothesis.md) | `project-zeros` | [`ExtendedRiemannHypothesis.lean`](deobfuscated/Arithmetic/project-zeros/src/Statements/ExtendedRiemannHypothesis.lean) | [`ExtendedRiemannHypothesisProvedB.lean`](deobfuscated/Arithmetic/project-zeros/src/Statements/ExtendedRiemannHypothesisProvedB.lean) | `ExtendedRiemannHypothesisProofB.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-zeros__ExtendedRiemannHypothesisProvedB.txt)) |
| 55 | [**Zilber–Pink Conjecture**](guides/ZilberPinkConjecture.md) | `project-zilber-pink` | [`ZilberPinkConjecture.lean`](deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkConjecture.lean) | [`ZilberPinkConjectureProvedC.lean`](deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkConjectureProvedC.lean) | `ZilberPinkConjectureProofC.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-zilber-pink__ZilberPinkConjectureProvedC.txt)) |
| 56 | [**Zilber–Pink Heights**](guides/ZilberPinkHeights.md) | `project-zilber-pink` | [`ZilberPinkHeights.lean`](deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeights.lean) | [`ZilberPinkHeightsProvedC.lean`](deobfuscated/Arithmetic/project-zilber-pink/src/Statements/ZilberPinkHeightsProvedC.lean) | `ZilberPinkHeightsProofC.statement_proved_2` | ✅ PASS ([axioms](receipts/axioms/project-zilber-pink__ZilberPinkHeightsProvedC.txt)) |

---

## Verify Everything Yourself Locally

You can independently verify the upstream archives, the 1-to-1 bijection maps, and any Lean `v4.34.1` proof on your own machine with standard tools.

### 1. Check Maps, Receipts & Upstream MIT Tarballs (from Release `v1.0.0`)
```bash
# Verify all maps and receipts inside this repository
shasum -a 256 -c receipts/MANIFEST.sha256

# Inside the directory where you downloaded the Release v1.0.0 tarballs
shasum -a 256 -c tarballs.sha256
```

### 2. Compile Any Target & Audit Axioms in Lean `v4.34.1`
Requires [`elan`](https://github.com/leanprover/elan) (reads `lean-toolchain` and fetches `leanprover/lean4:v4.34.1` automatically):
```bash
cd deobfuscated/Arithmetic/project-11
lake exe cache get
lake build Statements.AbcInequalityRationalsProved

lake env lean --stdin <<'EOF'
import Statements.AbcInequalityRationalsProved
#print axioms AbcInequalityRationalsProof.statement_proved_2
EOF
```

### 3. Verify Bijection Uniqueness (`maps/ident_map.tsv` & `maps/module_map.tsv`)
```bash
python3 - <<'PY'
from pathlib import Path
for fn in ("maps/ident_map.tsv", "maps/module_map.tsv"):
    pairs = [ln.split("\t") for ln in Path(fn).read_text(encoding="utf-8").splitlines()]
    ks, vs = [p[0] for p in pairs], [p[1] for p in pairs]
    assert len(ks) == len(set(ks)) == len(set(vs)), f"{fn} not bijective!"
    print(f"{fn}: {len(pairs):,} 1-to-1 entries verified.")
PY
```

---

## Repository Structure & Release `v1.0.0` Assets

Git holds the full de-obfuscated Lean source, flat TSV maps, and JSON/axiom receipts; **GitHub Release `v1.0.0`** attaches the `~225 MB` untouched upstream MIT tarballs, checksum file, and compressed SQLite databases (`~245 MB` total staged release assets) to stay cleanly under GitHub's per-file limit.

```text
Alpoge-Lean-Unlocked/
├── README.md                              # Overview, guarantees, and 56-target verification index
├── READING_GUIDE.md                       # Curated front door: shared engine + 6 clickable five-step proof trails
├── MASTER_BLUEPRINT.md                    # Cross-project deduplication map (R/, Q/, P/ layers)
├── guides/                                # 41 proof-grounded mathematical walkthroughs (1 per conjecture)
├── docs/index.html                        # Interactive KaTeX HTML reader for all 41 guides & overviews
├── deobfuscated/Arithmetic/
│   ├── project-01/ ... project-13/        # De-obfuscated Lean v4.34.1 arithmetic projects
│   ├── project-zeros/                     # ERH, Artin holomorphy, Dedekind conjectures
│   └── project-zilber-pink/               # Zilber–Pink conjecture & height bounds
├── maps/
│   ├── ident_map.tsv                      # 282,309 1-to-1 identifier mappings (obf -> clean)
│   ├── module_map.tsv                     # 35,420 1-to-1 module path mappings (obf -> clean)
│   └── README.md                          # Map specification & verifier snippet
└── receipts/
    ├── mit_tarballs.sha256                # Upstream MIT SHA-256 checksums (14 tarballs)
    ├── bijection_roundtrip_receipt.json   # Byte-exact roundtrip receipt (100,481 files)
    ├── lean4_kernel_verification.json     # Consolidated 56-target Lean v4.34.1 receipt
    ├── axioms/                            # Per-target `#print axioms` transcripts
    └── MANIFEST.sha256                    # SHA-256 manifest of all maps and receipts
```

**Release `v1.0.0` attachments (`17` files, `~245 MB` total):**
- `Arithmetic_part1of14.tar.gz` – `Arithmetic_part14of14.tar.gz` (`~225 MB` untouched upstream MIT source archives) + `tarballs.sha256` (byte-identical to `receipts/mit_tarballs.sha256`).
- `symbol_map.sqlite.zst` (`10.1 MiB` SQLite lookup: `ident_map(obf, clean, doc)` and `module_map(obf_mod, clean_mod)`).
- `alpoge_dag.sqlite.zst` (`~8.7 MiB` SQLite SHA-256 deduplication table across all `100,481` files / `39,600` unique modules and complete `271,985`-edge import DAG).

### Project Breakdown

| Project | `.lean` Modules | Proved Targets |
| :--- | ---: | ---: |
| `project-01` | 13,129 | 6 |
| `project-02` | 11,459 | 5 |
| `project-03` | 8,043 | 9 |
| `project-04` | 7,806 | 4 |
| `project-05` | 7,093 | 5 |
| `project-06` | 6,154 | 3 |
| `project-07` | 4,787 | 4 |
| `project-08` | 4,667 | 3 |
| `project-09` | 4,236 | 1 |
| `project-10` | 4,077 | 2 |
| `project-11` | 3,435 | 5 |
| `project-12` | 3,283 | 1 |
| `project-13` | 3,176 | 2 |
| `project-zeros` | 6,525 | 4 |
| `project-zilber-pink` | 12,611 | 2 |

---

## Provenance & License

- Original Lean 4 formalizations and statement files remain the work and under the terms of the upstream MIT archive ([`https://math.mit.edu/~drew/alpoge-anon-claude/index.html`](https://math.mit.edu/~drew/alpoge-anon-claude/index.html)).
- De-obfuscation maps and verification receipts in [`maps/`](maps/) and [`receipts/`](receipts/) are provided openly for mathematical inspection and independent verification.
