module
public import P.IsotropicVectorsModOddPrime_M54281

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 Matrix
open scoped MatrixGroups

namespace residue_action_of_prime_congruence

theorem neg_mem_special_linear_fiber {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    {g : SL(2, ZMod p)} (hg : g ∈ special_linear_fiber J) : -g ∈ special_linear_fiber J := by
  simp only [special_linear_fiber, Finset.mem_filter, Finset.mem_univ, true_and,
    Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_inj] at hg ⊢
  rcases hg with h | h
  · exact Or.inl h
  · exact Or.inr (neg_eq_iff_eq_neg.mpr h)

theorem scalar_eq_or_neg_of_equal_norm {p : ℕ} [Fact p.Prime] {β β' : ZMod p} {v v' : Fin 3 → ZMod p}
    (wed_100 : v ⬝ᵥ v ≠ 0) (hlen : v' ⬝ᵥ v' = v ⬝ᵥ v) (h : β • v = β' • v') : β' = β ∨ β' = -β := by
  have hd : (β • v) ⬝ᵥ (β • v) = (β' • v') ⬝ᵥ (β' • v') := by rw [h]
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hlen] at hd
  have hsq : β' ^ 2 = β ^ 2 := by
    apply mul_right_cancel₀ wed_100
    linear_combination -hd
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq

end residue_action_of_prime_congruence

open residue_action_of_prime_congruence in
theorem prime_residue_estimate_holds_1 : residue_action_of_prime_congruence := by
  intro hinj p _ hp J trace_bound_of_entry_bounds dif_105 g hg g' hg' v v' wed_100 hlen hlo_156 h_le_6662 hq h_loc_23247
  rcases scalar_eq_or_neg_of_equal_norm wed_100 hlen h_loc_23247 with hβ | hβ
  · have hc : g' 1 0 = g 1 0 := _root_.inv_inj.mp hβ
    have ha : g' 0 0 = g 0 0 := by
      rw [hc] at hq
      exact ((div_left_inj' hlo_156).mp hq).symm
    refine Or.inl ⟨(hinj p hp J trace_bound_of_entry_bounds dif_105 g hg g' hg' ha.symm hc.symm).symm, ?_⟩
    rw [hβ] at h_loc_23247
    exact (smul_right_injective _ (inv_ne_zero hlo_156) h_loc_23247).symm
  · have hc : g' 1 0 = -g 1 0 := by rw [← _root_.inv_inj, inv_neg, hβ]
    have ha : g' 0 0 = -g 0 0 := by
      rw [hc, div_neg, eq_neg_iff_add_eq_zero, ← add_div, div_eq_zero_iff] at hq
      rcases hq with hq | hq
      · linear_combination hq
      · exact absurd hq hlo_156
    have hng := neg_mem_special_linear_fiber              hg
    refine Or.inr ⟨(hinj p hp J trace_bound_of_entry_bounds dif_105 (-g) hng g' hg' ?_ ?_).symm, ?_⟩
    · simp [Matrix.SpecialLinearGroup.coe_neg, ha]
    · simp [Matrix.SpecialLinearGroup.coe_neg, hc]
    · rw [hβ, neg_smul, ← smul_neg] at h_loc_23247
      have := (smul_right_injective _ (inv_ne_zero hlo_156) h_loc_23247)
      rw [this, neg_neg]

end w_arith.Variants_1.is_surjective_mod_prime
