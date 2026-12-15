import SuperconstSoS

namespace Challenge

open SuperconstSoS.FourierLasserre
open SuperconstSoS.AffineBlockers
open SuperconstSoS.FrontierSubpokes

theorem fourier_lasserre_64order_and_superconst_sos :
    (∀ r : Nat, 1 ≤ r → B_sharp r < B_orig r) ∧
    (B_sharp 3 = 54 ∧ K_col 3 = 12 ∧ 4 * rowNormSq9 2 = 9 * 32256) ∧
    (5 * (2304 ^ 2) * 16 * C_orig_3 * C_orig_3 > 2 * (10 ^ 64) * 3 * 32 * C_sharp_3_x2304 * C_sharp_3_x2304) ∧
    (∀ L r B E : Nat, r * B ≤ E → E ≤ L → 2 ^ (L - E) ≤ 2 ^ (L - r * B)) := by
  refine ⟨crossing_and_col_counts.1,
    ⟨crossing_and_col_counts.2.2.1, crossing_and_col_counts.2.2.2.1,
     by rw [vandermonde_4x4_exact_inverse.2.2.2.1]; decide⟩,
    c3_lift_over_64_orders.2.2.2,
    fun L r B E h1 h2 => superconst_sos_blindness_law L r B E h1 h2⟩

theorem ag_blockers_and_frontier_subpokes :
    (∀ (x : Nat → Int) (b : Int),
      (∀ i, i < 399 → 13 ≤ x i ∧ x i ≤ 49) →
      isum x 399 = 57 * b → isum (fun i => x i * (x i - 1)) 399 = 8 * b * (b - 1) →
      93 ≤ b ∧ 343 - b ≤ 250) ∧
    (∀ (x : Nat → Int) (b : Int),
      (∀ i, i < 780 → 55 ≤ x i ∧ x i ≤ 125) →
      isum x 780 = 156 * b → isum (fun i => x i * (x i - 1)) 780 = 31 * b * (b - 1) →
      277 ≤ b ∧ 625 - b ≤ 348) ∧
    ((∀ (arf : Bool) (a b c : E2Elem), mulE2B arf (mulE2B arf a b) c = mulE2B arf a (mulE2B arf b c)) ∧
     rightAP4DistinctCount false = 384 ∧ rightAP4DistinctCount true = 640 ∧
     cosetForbiddenBallSize 27 0 0 2 4 = 44 ∧ cosetForbiddenBallSize 31 0 0 2 4 = 44) := by
  exact ⟨fun x b hb h1 h2 => ag37_blocker_ge_93 x b hb h1 h2,
         fun x b hb h1 h2 => ag45_blocker_ge_277 x b hb h1 h2,
         ⟨fun arf => (e2_group_axioms_and_exp4 arf).1,
          arf_witt_order32_certified.2.2.2.2.2.1,
          arf_witt_order32_certified.2.2.2.2.2.2,
          coset_lift_44_and_nof_record.1,
          coset_lift_44_and_nof_record.2.1⟩⟩

end Challenge
