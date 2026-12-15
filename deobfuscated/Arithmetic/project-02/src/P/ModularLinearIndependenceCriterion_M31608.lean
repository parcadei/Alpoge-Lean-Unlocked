import P.AdmissibleSubobjectAction_M14858
import P.LieWordBoundOfInjectiveSumElim_M54676
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

theorem modular_linear_independence_criterion : modular_injectivity_criterion := by
  intro hC h_mem_1968 h_arg_4449 L K _ _ _ _ X E φ e ζ d s hP
  obtain ⟨-, hp1, hA⟩ := h_arg_4449 L K X
  have hI := hC.algebraic_extension_condition_1
  have hlo_148 : ∀ n : ℕ, pull X φ ^ n = pull X (φ ^ n) := fun n => ((hA φ φ).2.2.1 n).2.symm
  have is_unit_of_matrix_base_change : ∀ v ∈ X.R 2 E, pull X φ v ∈ X.R 2 E := by
    intro v wed_100
    unfold Frame.R at wed_100 ⊢
    rw [hI] at wed_100 ⊢
    intro P
    obtain ⟨P0, rfl⟩ := (hA φ φ).2.2.2.1.2 P
    by_cases height_cons_one_le_sum : v = 0
    · left; rw [height_cons_one_le_sum, map_zero]
    have h1 := ((h_mem_1968 L K K X X φ).2.2 P0 (arithmeticAction_1 φ P0) rfl).1 v height_cons_one_le_sum
    have h2 := wed_100 P0
    rw [P0.filtration_iff_le_valuation height_cons_one_le_sum] at h2
    right
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h2 ⊢
    rw [hP.inv P0]
    change _ ≤ (arithmeticAction_1 φ P0).valuation_pow_degree_le_of_total_degree_le (φ v * X.D (φ X.x) ^ 2)
    linarith
  have exists_weighted_homogeneous_monic_relation : ((2 : ℤ) • X.K + E).finrank_adjoin_le_card_of_galois_labels = 2 * (prime_matrix_condition_of_siegel_geometry L K : ℤ) - 2 + d := by
    rw [CartierDivisor.support_partial_degree_add, CartierDivisor.integral_relation_over_fraction_field, hC.algebraic_extension_condition_2 L K X, hP.card]
    have := congrArg (Nat.cast : ℕ → ℤ) hP.deg
    push_cast at this
    linarith
  have hst := hP.der_100
  have h_le_986 := hC.field_algebra_condition_16 L K ((2 : ℤ) • X.K + E) (by rw [exists_weighted_homogeneous_monic_relation]; omega)
  rw [exists_weighted_homogeneous_monic_relation] at h_le_986
  have hfr : (finrank L (X.R 2 E) : ℤ) = 2 * (prime_matrix_condition_of_siegel_geometry L K : ℤ) - 2 + d + 1 - prime_matrix_condition_of_siegel_geometry L K := h_le_986
  refine ⟨⟨hP.pos, hP.prim, hC.field_algebra_condition_18 L K _, is_unit_of_matrix_base_change, fun v _ => ?_⟩, ?_, ?_, ?_⟩
  · rw [hlo_148, hP.pow, hp1, Module.End.one_apply]
  · have := hP.deg
    omega
  · rw [exists_weighted_homogeneous_monic_relation]
    have := hP.deg
    omega
  · intro j hj
    obtain ⟨v, wed_100, height_cons_one_le_sum⟩ : ∃ v ∈ X.R 2 E ⊓ (pull X φ).eigenspace (ζ ^ j), v ≠ 0 := by
      apply Submodule.exists_mem_ne_zero_of_ne_bot
      intro hb
      apply hj
      unfold encard_ge_of_short_vector
      rw [hb]
      simp
    have exi_115 : pull X φ v = ζ ^ j • v := Module.End.mem_eigenspace_iff.1 (Submodule.mem_inf.1 wed_100).2
    have ten_101 : ∀ n : ℕ, (pull X φ ^ n) v = (ζ ^ j) ^ n • v := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, Module.End.mul_apply, exi_115, map_smul, ih, smul_smul, ← pow_succ']
    have h1 := ten_101 (orderOf φ)
    rw [hlo_148, pow_orderOf_eq_one, hp1, Module.End.one_apply] at h1
    have h3 : (ζ ^ j) ^ orderOf φ = 1 := by
      by_contra eva_108
      apply height_cons_one_le_sum
      have h4 : ((ζ ^ j) ^ orderOf φ - 1) • v = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
      exact (smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 eva_108)
    rw [← pow_mul] at h3
    exact (hP.prim.pow_eq_one_iff_dvd _).1 h3

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
