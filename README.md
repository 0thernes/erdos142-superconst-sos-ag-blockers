# Fourier and sum-of-squares estimates with affine geometry examples

[Release evidence and replication](RELEASE_EVIDENCE.md) · [Library reports](SuperconstSoS/VerifyAxioms.lean) · [Comparator solution](lean/Solution.lean)

**Scope of the current review.** Numerical comparisons of constants do not identify a best known bound. For the geometry examples, check separately the field, dimension and complement of each blocking set. The older study below includes historical terminology. The exact theorem statements determine the proof scope. This edition makes no claim of priority or independent peer review.

## Original study


**Author:** Alexander Stephen Donahue (`0_0@0thernes.art`) — Independent Researcher, Spokane, Washington, USA  
**ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **Repository:** [https://github.com/0thernes/erdos142-superconst-sos-ag-blockers](https://github.com/0thernes/erdos142-superconst-sos-ag-blockers)  
**Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.  
**Toolchain:** Standalone, zero-Mathlib **Lean 4.35.0** (`leanprover/lean4:v4.35.0`).  
**Scope:** Anomalies #15, #16, #28, #31, and #36 (High-Strangeness Frontier of Erdős Problem #142).

---

## 5-Second Axiom & Verification Audit

Run:
```bash
lake build && lake env lean -DwarningAsError=true SuperconstSoS/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh SuperconstSoS
```

Verbatim `#print axioms` output (`SuperconstSoS/VerifyAxioms.lean`):
```text
'SuperconstSoS.FourierLasserre.crossing_and_col_counts' depends on axioms: [propext, Quot.sound]
'SuperconstSoS.FourierLasserre.vandermonde_4x4_exact_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuperconstSoS.FourierLasserre.c3_lift_over_64_orders' does not depend on any axioms
'SuperconstSoS.FourierLasserre.superconst_sos_blindness_law' depends on axioms: [propext, Quot.sound]
'SuperconstSoS.AffineBlockers.affine_hyperplane_quadratic_blocker_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'SuperconstSoS.AffineBlockers.ag37_blocker_ge_93' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuperconstSoS.AffineBlockers.ag45_blocker_ge_277' depends on axioms: [propext, Classical.choice, Quot.sound]
'SuperconstSoS.AffineBlockers.blocker_excess_margins' does not depend on any axioms
'SuperconstSoS.FrontierSubpokes.e2_group_axioms_and_exp4' does not depend on any axioms
'SuperconstSoS.FrontierSubpokes.e2_no_distinct_right5AP' does not depend on any axioms
'SuperconstSoS.FrontierSubpokes.arf_witt_order32_certified' does not depend on any axioms
'SuperconstSoS.FrontierSubpokes.coset_lift_44_and_nof_record' depends on axioms: [propext, Classical.choice, Quot.sound]
```

See `VERIFICATION_RECEIPT.txt` for verbatim multi-kernel (`lean`, `leanchecker --fresh`, `nanoda_bin` Rust kernel, and live negative tamper test) logs.

---

## Package Contents

- **Lean 4.35.0 Library:** `SuperconstSoS.lean` and `SuperconstSoS/*.lean` (zero `sorry`, zero `native_decide`, zero custom axioms)
- **Palomar v0.4 Targets:** `lean/Challenge.lean`, `lean/Solution.lean`, `formalization.yaml`, `comparator.json`, `STATEMENT_FIDELITY.md`
- **White Paper:** `paper/main.tex` · Frozen PDF: `dist/Donahue_2026_Superconst_SoS_AG_Blockers.pdf` · arXiv Tarball: `dist/arxiv_submission.tar.gz`
- **Build Standard v1.2.0 Metadata:** `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `LICENSE` (Apache-2.0), `LICENSE-DOCS` (CC-BY-4.0), `VERSION`, `CHANGELOG.md`, `CHECKSUMS.sha256`

## Licensing
- Lean 4 code and scripts: **Apache-2.0** (`LICENSE`), Copyright 2026 Alexander Stephen Donahue.
- Papers and documentation: **CC-BY-4.0** (`LICENSE-DOCS`), Copyright 2026 Alexander Stephen Donahue.
