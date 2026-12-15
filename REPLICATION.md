# Independent Replication Protocol — `SuperconstSoS`

## Prerequisites
- Lean 4 toolchain: `leanprover/lean4:v4.35.0` (zero Mathlib required!)
- Independent Rust kernel (optional, bundled with Lean 4.35.0 multi-kernel tools): `leanexport` + `nanoda_bin`
- Tectonic (for PDF rebuild): `tectonic -X compile paper/main.tex --outdir paper/build`

## 1. Build and Multi-Kernel Verify Lean 4 Proofs
```bash
lake build && lake env lean -DwarningAsError=true SuperconstSoS/VerifyAxioms.lean && lake env lean -DwarningAsError=true lean/Solution.lean && lake env leanchecker --fresh SuperconstSoS
```
Expected result: exit code `0`, zero warnings, zero `sorry`, axioms strictly within:
`Strictly within [propext, Classical.choice, Quot.sound] (5/12 main theorems depend on ZERO axioms []: `c3_lift_over_64_orders`, `blocker_excess_margins`, `e2_group_axioms_and_exp4`, `e2_no_distinct_right5AP`, `arf_witt_order32_certified`)`.

## 2. Run Independent Non-Lean Oracle
```bash
python3 scripts/verify_superconst_sos_ag.py
```

## 3. Verify Cryptographic Checksums
```bash
sha256sum -c CHECKSUMS.sha256
```
