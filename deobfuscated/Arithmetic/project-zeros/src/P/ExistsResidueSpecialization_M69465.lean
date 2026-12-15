module

public import P.ExistsBoundedIntegerKernelGenerators_M53543

@[expose] public section

open Finset

namespace Ari_102.FiniteIntegralSum.ResidueDerivationData
open bombieri_lang_height_hypothesis

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  (D : ResidueDerivationData P Z Ω) {X : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

def subgroup_ideal_condition (U : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (X : P → Type) (_ : ∀ p, Fintype (X p)) (B : (∀ p, X p) → ℚ) (Y' : P ⊕ Z → Type)
    (_ : ∀ v, Fintype (Y' v)) (T : (∀ v, Y' v) → ℚ),
    Integral B ∧ B ≠ 0 ∧ tensor_growth_comparison D.O (exists_bounded_integer_kernel_generators (push Sum.inl B) U) T ∧ D.rational_functional_bound T (r * D.φ B)

variable {D} {U U' : (∀ v, Y v) → ℚ} {r r' : ℝ}

omit [∀ v, Fintype (Y v)] in
theorem subgroup_ideal_condition.mono (h : D.subgroup_ideal_condition U r) (hr : r ≤ r') : D.subgroup_ideal_condition U r' := by
  obtain ⟨X, _, B, Y', _, T, hB, h0, hT, hP⟩ := h
  exact ⟨X, inferInstance, B, Y', inferInstance, T, hB, h0, hT, hP.mono (by nlinarith [D.functional_pos B])⟩

omit [∀ v, Fintype (Y v)] in
theorem subgroup_ideal_condition.nonneg_of_invariant_approximation (h : D.subgroup_ideal_condition U r) : 0 ≤ r := by
  obtain ⟨X, _, B, Y', _, T, -, -, -, hP⟩ := h
  exact (mul_nonneg_iff_of_pos_right (D.functional_pos B)).1 hP.nonneg_of_invariant_approximation

variable [Nonempty P]

theorem subgroup_ideal_condition.exists_residue_specialization {W : (∀ v, Y' v) → ℚ} (h : D.subgroup_ideal_condition U r) (hW : BasedComparisonFamily W U) : D.subgroup_ideal_condition W r := by
  obtain ⟨X, _, B, Y', _, T, hB, h0, hT, hP⟩ := h
  exact ⟨X, inferInstance, B, Y', inferInstance, T, hB, h0,
    tensor_growth_comparison.transfer_of_based_comparison hP.finite_monomial_family_bound ((BasedComparisonFamily.exists_root_reflection_matrix _).exists_bounded_integer_kernel_generators hW) hT, hP⟩

theorem exists_equivalent_integral_tensor {V : Type} {A : V → Type} [Fintype V] [DecidableEq V]
    [Nonempty V] [∀ v, Fintype (A v)] (T : (∀ v, A v) → ℚ) :
    ∃ T' : (∀ v, A v) → ℚ, Integral T' ∧ BasedComparisonFamily T T' ∧ BasedComparisonFamily T' T := by
  obtain ⟨q, hq, hT⟩ := exists_bounded_integral_multiplier T
  refine ⟨_, hT, ?_, BasedComparisonFamily.smul _ T⟩
  simpa [hq.ne'] using BasedComparisonFamily.smul (q : ℚ)⁻¹ ((q : ℚ) • T)

theorem subgroup_ideal_condition.self (U : (∀ v, Y v) → ℚ) : D.subgroup_ideal_condition U (D.u U) := by
  obtain ⟨U', hU', h, h'⟩ := exists_equivalent_integral_tensor U
  have hB : Integral (1 : (P → Unit) → ℚ) := fun _ => ⟨1, by simp⟩
  have hI := (hB.push Sum.inl).exists_bounded_integer_kernel_generators hU'
  refine ⟨fun _ => Unit, inferInstance, 1, _, _, _, hB, one_ne_zero,
    tensor_growth_comparison.labelled_relation_of_based_comparison hI ((BasedComparisonFamily.exists_root_reflection_matrix _).exists_bounded_integer_kernel_generators h),
    (rational_functional_bound.self hI).mono (le_of_eq ?_)⟩
  rw [D.weight_product_1, D.push_left_value one_ne_zero, (D.comparison_mono h').antisymm (D.comparison_mono h), mul_comm]

theorem subgroup_ideal_condition.add (h : D.subgroup_ideal_condition U r) (h' : D.subgroup_ideal_condition U' r') : D.subgroup_ideal_condition (U + U') (r + r') := by
  rcases eq_or_ne U 0 with rfl | hU
  · simpa using h'.mono (le_add_of_nonneg_left h.nonneg_of_invariant_approximation)
  rcases eq_or_ne U' 0 with rfl | hU'
  · simpa using h.mono (le_add_of_nonneg_right h'.nonneg_of_invariant_approximation)
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  obtain ⟨X', _, B', Y₂, _, T', hB', h_loc_23187, hT', hP'⟩ := h'
  have adj_101 : T ≠ 0 := fun e => siegel_product_ne_zero (push_ne_zero h0 _) hU (eq_zero_of_tensor_growth (e ▸ hT))
  have h_loc_8855 : T' ≠ 0 := fun e => siegel_product_ne_zero (push_ne_zero h_loc_23187 _) hU' (eq_zero_of_tensor_growth (e ▸ hT'))
  obtain ⟨V, hV, h_loc_4065⟩ := (hP.exists_bounded_integer_kernel_generators (hB'.push Sum.inl)).exists_tensor_comparison_add (hP'.exists_bounded_integer_kernel_generators (hB.push Sum.inl))
    (siegel_product_ne_zero adj_101 (push_ne_zero h_loc_23187 _)) (siegel_product_ne_zero h_loc_8855 (push_ne_zero h0 _))
    (S := exists_bounded_integer_kernel_generators (push Sum.inl (exists_bounded_integer_kernel_generators B B')) U) (S' := exists_bounded_integer_kernel_generators (push Sum.inl (exists_bounded_integer_kernel_generators B B')) U')
    (tensor_growth_comparison.transfer_of_based_comparison (hP.finite_monomial_family_bound.exists_bounded_integer_kernel_generators (hB'.push _)) (BasedComparisonFamily.sub'
      (fun _ z => ((fun p => (z.1 p).1, z.2), fun p => (z.1 p).2)) fun _ => mul_right_comm _ _ _)
      (hT.exists_bounded_integer_kernel_generators _ (hB'.push Sum.inl)))
    (tensor_growth_comparison.transfer_of_based_comparison (hP'.finite_monomial_family_bound.exists_bounded_integer_kernel_generators (hB.push _)) (BasedComparisonFamily.sub'
      (fun _ z => ((fun p => (z.1 p).2, z.2), fun p => (z.1 p).1)) fun _ => mul_rotate _ _ _)
      (hT'.exists_bounded_integer_kernel_generators _ (hB.push Sum.inl)))
  refine ⟨fun p => X p × X' p, inferInstance, exists_bounded_integer_kernel_generators B B', _, inferInstance, V, hB.exists_bounded_integer_kernel_generators hB',
    siegel_product_ne_zero h0 h_loc_23187, ?_, h_loc_4065.mono (le_of_eq ?_)⟩
  · convert hV using 1; ext; simp [exists_bounded_integer_kernel_generators, mul_add]
  · rw [D.push_left_value h0, D.push_left_value h_loc_23187, D.map_kernel_product h0 h_loc_23187]; ring

theorem subgroup_ideal_condition.subgroup_condition_tensor_mul (h : D.subgroup_ideal_condition U r) (W : (∀ v, Y' v) → ℚ) :
    D.subgroup_ideal_condition (exists_bounded_integer_kernel_generators W U) (D.u W * r) := by
  obtain ⟨W', hW', hWW', h_loc_15301⟩ := exists_equivalent_integral_tensor W
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  refine ⟨X, inferInstance, B, _, inferInstance, _, hB, h0,
    tensor_growth_comparison.transfer_of_based_comparison (hP.finite_monomial_family_bound.exists_bounded_integer_kernel_generators hW') ((BasedComparisonFamily.sub'
    (fun _ z => ((z.1, z.2.2), z.2.1)) fun _ => by unfold exists_bounded_integer_kernel_generators; ring).trans
    ((BasedComparisonFamily.exists_root_reflection_matrix _).exists_bounded_integer_kernel_generators hWW')) (hT.exists_bounded_integer_kernel_generators _ hW'), (hP.exists_bounded_integer_kernel_generators hW').mono (le_of_eq ?_)⟩
  rw [(D.comparison_mono h_loc_15301).antisymm (D.comparison_mono hWW')]; ring

theorem subgroup_ideal_condition.subgroup_condition_cancel {T : (∀ p, X p) → ℚ} (h0 : T ≠ 0)
    (h : D.subgroup_ideal_condition (exists_bounded_integer_kernel_generators (push Sum.inl T) U) r) : D.subgroup_ideal_condition U ((D.φ T)⁻¹ * r) := by
  obtain ⟨T', hT', hTT', h_loc_23567⟩ := exists_equivalent_integral_tensor T
  obtain ⟨X₁, _, B, Y₁, _, S, hB, hB0, hS, hP⟩ := h
  have h_loc_23187 : T' ≠ 0 := hTT'.local_factor_congruence h0
  have hφ : D.φ T' = D.φ T := by
    rw [← D.push_left_value h_loc_23187, ← D.push_left_value h0,
      (D.comparison_mono (h_loc_23567.push _)).antisymm (D.comparison_mono (hTT'.push _))]
  refine ⟨fun p => X₁ p × X p, inferInstance, exists_bounded_integer_kernel_generators B T', _, inferInstance, S, hB.exists_bounded_integer_kernel_generators hT',
    siegel_product_ne_zero hB0 h_loc_23187, tensor_growth_comparison.transfer_of_based_comparison hP.finite_monomial_family_bound
    ((BasedComparisonFamily.sub' (fun _ z => (fun p => (z.1 p).1, (fun p => (z.1 p).2, z.2)))
    fun _ => mul_assoc _ _ _).trans ((BasedComparisonFamily.exists_root_reflection_matrix _).exists_bounded_integer_kernel_generators ((h_loc_23567.push _).exists_bounded_integer_kernel_generators (BasedComparisonFamily.exists_root_reflection_matrix _)))) hS,
    hP.mono (le_of_eq ?_)⟩
  rw [D.map_kernel_product hB0 h_loc_23187, hφ]; field_simp [(D.functional_pos T).ne']

theorem subgroup_ideal_condition.subgroup_condition_mono_1 {S : (∀ v, Y' v) → ℚ} {T : (∀ v, Y'' v) → ℚ} (hST : tensor_growth_comparison D.O S T)
    (h : D.subgroup_ideal_condition (exists_bounded_integer_kernel_generators T U) r) : D.subgroup_ideal_condition (exists_bounded_integer_kernel_generators S U) r := by
  obtain ⟨U₁, hU₁, h_arg_6577, h_le_6217⟩ := exists_equivalent_integral_tensor U
  obtain ⟨X, _, B, Y₁, _, R, hB, h0, hR, hP⟩ := h
  have h2 := tensor_growth_comparison.transfer_of_based_comparison hP.finite_monomial_family_bound (((BasedComparisonFamily.exists_root_reflection_matrix T).exists_bounded_integer_kernel_generators ((BasedComparisonFamily.exists_root_reflection_matrix _).exists_bounded_integer_kernel_generators h_le_6217)).trans
    (BasedComparisonFamily.sub' (fun _ z => (z.2.1, (z.1, z.2.2))) fun _ => mul_left_comm _ _ _)) hR
  refine ⟨X, inferInstance, B, _, inferInstance, R, hB, h0, tensor_growth_comparison.transfer_of_based_comparison hP.finite_monomial_family_bound ((BasedComparisonFamily.sub'
    (fun _ z => (z.2.1, (z.1, z.2.2))) fun _ => mul_left_comm _ _ _).trans
    ((BasedComparisonFamily.exists_root_reflection_matrix S).exists_bounded_integer_kernel_generators ((BasedComparisonFamily.exists_root_reflection_matrix _).exists_bounded_integer_kernel_generators h_arg_6577)))
    ((hST.exists_bounded_integer_kernel_generators _ ((hB.push Sum.inl).exists_bounded_integer_kernel_generators hU₁)).trans hP.finite_monomial_family_bound h2), hP⟩

theorem subgroup_ideal_condition.one_le_log_norm_discr_sum (h : D.subgroup_ideal_condition (fun _ : P ⊕ Z → Unit => 1) r) : 1 ≤ r := by
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hT, hP⟩ := h
  refine (le_mul_iff_one_le_left (D.functional_pos B)).1 (hP.le h0 (tensor_growth_comparison.transfer_of_based_comparison hP.finite_monomial_family_bound
    (BasedComparisonFamily.sub' (fun _ x => (x, ())) fun _ => (mul_one _).symm) hT))

variable (D)

noncomputable def ν (U : FiniteModularCombinatorics.HomogeneousDerivationPolynomial ℚ (P ⊕ Z)) : ℝ := sInf {r | D.subgroup_ideal_condition U.f r}

variable {D} {A A' : FiniteModularCombinatorics.HomogeneousDerivationPolynomial ℚ (P ⊕ Z)}

omit [Nonempty P] in
theorem homogeneous_derivation_estimate (h : D.subgroup_ideal_condition A.f r) : D.ν A ≤ r :=
  csInf_le ⟨0, fun _ hr => subgroup_ideal_condition.nonneg_of_invariant_approximation hr⟩ h

theorem le_subgroup_minimum (h : ∀ r', D.subgroup_ideal_condition A.f r' → r ≤ r') : r ≤ D.ν A :=
  le_csInf ⟨_, subgroup_ideal_condition.self A.f⟩ h

theorem measure_le_of_scaled_inclusion {c : ℝ} (hc : 0 < c) (h : ∀ r, D.subgroup_ideal_condition A.f r → D.subgroup_ideal_condition A'.f (c * r)) :
    D.ν A' ≤ c * D.ν A :=
  (div_le_iff₀' hc).1 (le_subgroup_minimum fun r hr => (div_le_iff₀' hc).2 (homogeneous_derivation_estimate (h r hr)))

theorem weighted_filtration_of_integral : FiniteModularCombinatorics.WeightedRingFiltration D.ν where
  mono S T H := le_subgroup_minimum fun r hr => homogeneous_derivation_estimate (hr.exists_residue_specialization H)
  add X _ F G := sub_le_iff_le_add.1 (le_subgroup_minimum fun r hr =>
    sub_le_comm.1 (le_subgroup_minimum fun r' hr' => sub_le_iff_le_add'.2 (homogeneous_derivation_estimate (hr.add hr'))))
  zero X _ := le_antisymm (homogeneous_derivation_estimate ((subgroup_ideal_condition.self 0).mono D.mul_bad_place_weight_le_height.le)) (le_subgroup_minimum fun _ hr => hr.nonneg_of_invariant_approximation)

theorem valuation_one_1 : D.ν 1 = 1 := by
  have hu : D.u (fun _ : P ⊕ Z → Unit => (1 : ℚ)) = 1 := by
    rw [D.log_weight_eq_of_ne_zero (by exact one_ne_zero), projection_action_trivial]; simp
  exact le_antisymm (homogeneous_derivation_estimate (hu ▸ subgroup_ideal_condition.self _)) (le_subgroup_minimum fun _ hr => hr.one_le_log_norm_discr_sum)

end Ari_102.FiniteIntegralSum.ResidueDerivationData
