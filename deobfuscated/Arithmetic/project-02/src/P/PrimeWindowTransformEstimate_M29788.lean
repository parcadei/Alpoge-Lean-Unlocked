import P.AdmissibleSubobjectAction_M14858
import P.LieWordBoundOfInjectiveSumElim_M54676
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedIndependence

open Module Finset
open scoped NNReal Classical

set_option linter.unusedSectionVars false

namespace FinsuppSubmodules

variable {L K : Type} [Field L] [Field K] [Algebra L K] [IsCurveFunctionField L K]

theorem coefficient_le_degree_of_effective (D : CartierDivisor L K) (h : ∀ Q, 0 ≤ D Q) (P : Place_1 L K) : D P ≤ D.finrank_adjoin_le_card_of_galois_labels := by
  classical
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels Finsupp.sum
  by_cases h0 : D P = 0
  · rw [h0]; exact Finset.sum_nonneg fun Q _ => h Q
  · exact Finset.single_le_sum (f := fun Q => D Q) (fun Q _ => h Q) (Finsupp.mem_support_iff.2 h0)

theorem prime_window_transform_estimate (hC : Bou_101) (D : CartierDivisor L K) (P : Place_1 L K) (h : 2 * (prime_matrix_condition_of_siegel_geometry L K : ℤ) ≤ D.finrank_adjoin_le_card_of_galois_labels) :
    ∃ q ∈ galois_double_theta_translate L D, q ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le q = -(D P) := by
  have hI := hC.algebraic_extension_condition_1
  have hnb := hC.finsupp_condition L K D P h
  have hle : D - Finsupp.single P 1 ≤ D := by
    intro Q
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have hlt : galois_double_theta_translate L (D - Finsupp.single P 1) < galois_double_theta_translate L D := by
    refine lt_of_le_of_ne (theta_translate_mono hI hle) fun h => ?_
    rw [h] at hnb
    omega
  obtain ⟨q, hqm, hq'⟩ := SetLike.exists_of_lt hlt
  have hq := (hI L K D q).1 hqm
  rw [hI] at hq'
  obtain ⟨Q, hQ⟩ := not_forall.1 hq'
  have hQP : Q = P := by
    by_contra eva_108
    apply hQ
    have := hq Q
    rwa [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm eva_108), sub_zero]
  rw [hQP] at hQ
  have tan_101 : q ≠ 0 := fun h => hQ (Or.inl h)
  have h_loc_12698 : P.valuation_pow_degree_le_of_total_degree_le q < -((D - Finsupp.single P 1 : CartierDivisor L K) P) := by
    by_contra h
    exact hQ (Or.inr (not_lt.1 h))
  have has_independent_restrictions := (P.filtration_iff_le_valuation tan_101).1 (hq P)
  rw [Finsupp.sub_apply, Finsupp.single_eq_same] at h_loc_12698
  exact ⟨q, hqm, tan_101, by omega⟩

end FinsuppSubmodules

theorem modular_independence_criterion_3 : residue_ring_linear_independence_condition := by
  classical
  intro hC h_loc_13705 projective_scalar_extension L K _ _ _ _ X E φ e ζ d s hP P h_loc_5202
  have hI := hC.algebraic_extension_condition_1
  have hM := hC.intermediate_field_polynomial_condition_holds_6
  have hfr := (projective_scalar_extension L K X E φ e ζ d s hP).2.1
  have con_105 := (projective_scalar_extension L K X E φ e ζ d s hP).2.2.1
  have : Module.Finite L (X.R 2 E) := hC.field_algebra_condition_18 L K _
  obtain ⟨O', h_arg_5103, h_arg_1945⟩ := (h_loc_13705 L K P).2 (X.R 2 E) inferInstance
  have hmem : ∀ q, q ∈ X.R 2 E ↔ ∀ Q : Place_1 L K, Q.finrank_le_sum_local_contributions (-(((2 : ℤ) • X.K + E) Q)) q :=
    fun q => hI L K ((2 : ℤ) • X.K + E) q
  have hpos : ∀ q ∈ X.R 2 E, q ≠ 0 → 1 ≤ P.valuation_pow_degree_le_of_total_degree_le q + 2 * X.K P + 2 := by
    intro q hq tan_101
    have := (P.filtration_iff_le_valuation tan_101).1 ((hmem q).1 hq P)
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, h_loc_5202] at this
    omega
  have h_loc_1523 : ∀ n : ℕ, n ∈ O'.image (fun j => (j + 2 * X.K P + 2).toNat) ↔
      ∃ q ∈ X.R 2 E, q ≠ 0 ∧ P.valuation_pow_degree_le_of_total_degree_le q + 2 * X.K P + 2 = n := by
    intro n
    rw [Finset.mem_image]
    constructor
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨q, hq, tan_101, rfl⟩ := (h_arg_1945 j).1 hj
      exact ⟨q, hq, tan_101, (Int.toNat_of_nonneg (by linarith [hpos q hq tan_101])).symm⟩
    · rintro ⟨q, hq, tan_101, module_condition_of_extension⟩
      exact ⟨P.valuation_pow_degree_le_of_total_degree_le q, (h_arg_1945 _).2 ⟨q, hq, tan_101, rfl⟩, by rw [module_condition_of_extension]; simp⟩
  have hinj : Set.InjOn (fun j => (j + 2 * X.K P + 2).toNat) O' := by
    intro a ha b hb hab
    obtain ⟨q, hq, tan_101, rfl⟩ := (h_arg_1945 a).1 ha
    obtain ⟨q', hq', h_ne_zero_449, rfl⟩ := (h_arg_1945 b).1 hb
    have h1 := hpos q hq tan_101
    have h2 := hpos q' hq' h_ne_zero_449
    have e1 := Int.toNat_of_nonneg (show (0 : ℤ) ≤ P.valuation_pow_degree_le_of_total_degree_le q + 2 * X.K P + 2 by omega)
    have e2 := Int.toNat_of_nonneg (show (0 : ℤ) ≤ P.valuation_pow_degree_le_of_total_degree_le q' + 2 * X.K P + 2 by omega)
    have := congrArg (fun n : ℕ => (n : ℤ)) hab
    simp only at this
    rw [e1, e2] at this
    linarith
  refine ⟨O'.image (fun j => (j + 2 * X.K P + 2).toNat), ?_, ?_, ?_, ?_, fun j hj => (h_loc_1523 j).1 hj⟩
  · rw [Finset.card_image_of_injOn hinj, h_arg_5103, hfr]
  · intro n hn
    obtain ⟨q, hq, tan_101, module_condition_of_extension⟩ := (h_loc_1523 n).1 hn
    have h1 := hpos q hq tan_101
    have height_ratio_le := hC.algebra_condition_12 L K q tan_101
    have hle := FinsuppSubmodules.coefficient_le_degree_of_effective (hol_100 L q + ((2 : ℤ) • X.K + E)) (fun Q => by
        have := (Q.filtration_iff_le_valuation tan_101).1 ((hmem q).1 hq Q)
        rw [Finsupp.add_apply, holomorphic_order_eq_valuation_exponent hC.algebraic_relation tan_101]
        linarith) P
    rw [CartierDivisor.support_partial_degree_add, height_ratio_le, zero_add, Finsupp.add_apply, holomorphic_order_eq_valuation_exponent hC.algebraic_relation tan_101] at hle
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, h_loc_5202] at hle
    constructor <;> omega
  · intro j hj1 h_loc_2026
    rw [h_loc_1523]
    have hs1 : CartierDivisor.finrank_adjoin_le_card_of_galois_labels (Finsupp.single P (1 : ℤ) : CartierDivisor L K) = 1 := by simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels]
    have h_le_3676 := hP.deg
    obtain ⟨q, hq, tan_101, h_loc_22326⟩ := FinsuppSubmodules.prime_window_transform_estimate hC ((2 : ℤ) • X.K + E - ((j : ℤ) - 1) • Finsupp.single P 1) P
      (by rw [CartierDivisor.total_degree_aeval_le_of_affine_1, CartierDivisor.integral_relation_over_fraction_field, hs1]; omega)
    refine ⟨q, ?_, tan_101, ?_⟩
    · refine theta_translate_mono hI ?_ hq
      intro Q
      rw [Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      split_ifs <;> nlinarith
    · rw [h_loc_22326]
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_eq_same, h_loc_5202]
      ring
  · intro hg1
    rw [h_loc_1523]
    have h0 : (galois_double_theta_translate L (0 : CartierDivisor L K)) ≠ ⊥ := by
      intro h
      have := constant_mem_zero_divisor_space (F := K) hI hC.field_algebra_condition (1 : L)
      rw [h, map_one] at this
      exact one_ne_zero ((Submodule.mem_bot L).1 this)
    have hK0 : galois_double_theta_translate L X.K ≠ ⊥ := by
      intro h
      have h_loc_4634 := hC.chart_compatibility L K X 0
      rw [sub_zero, h, hg1] at h_loc_4634
      simp [CartierDivisor.finrank_adjoin_le_card_of_galois_labels] at h_loc_4634
      have := hC.field_algebra_condition_18 L K 0
      exact h0 (Submodule.finrank_eq_zero.1 h_loc_4634)
    obtain ⟨ω, hω, h_loc_968⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK0
    have h_mem_2152 := (hI L K X.K ω).1 hω
    have height_ratio_le := hC.algebra_condition_12 L K ω h_loc_968
    have hle := FinsuppSubmodules.coefficient_le_degree_of_effective (hol_100 L ω + X.K) (fun Q => by
        have := (Q.filtration_iff_le_valuation h_loc_968).1 (h_mem_2152 Q)
        rw [Finsupp.add_apply, holomorphic_order_eq_valuation_exponent hC.algebraic_relation h_loc_968]
        linarith) P
    rw [CartierDivisor.support_partial_degree_add, height_ratio_le, zero_add, hC.algebraic_extension_condition_2 L K X, hg1, Finsupp.add_apply,
      holomorphic_order_eq_valuation_exponent hC.algebraic_relation h_loc_968] at hle
    have h_loc_20479 := (P.filtration_iff_le_valuation h_loc_968).1 (h_mem_2152 P)
    refine ⟨ω ^ 2, ?_, pow_ne_zero _ h_loc_968, ?_⟩
    · rw [hmem]
      intro Q
      rw [Q.filtration_iff_le_valuation (pow_ne_zero _ h_loc_968), Q.valuation_exponent_pow hM h_loc_968]
      have := (Q.filtration_iff_le_valuation h_loc_968).1 (h_mem_2152 Q)
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      rcases hP.red Q with h | h <;> rw [h] <;> push_cast <;> linarith
    · rw [P.valuation_exponent_pow hM h_loc_968]
      push_cast at hle ⊢
      linarith

end w_arith.IntermediateFieldIndependence_2.WeightedIndependence
