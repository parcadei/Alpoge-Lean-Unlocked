module

public import P.ExistsBoundedIntegerKernelGenerators_M53543

@[expose] public section

open Finset

namespace Ari_102.FiniteIntegralSum.ResidueDerivationData
open bombieri_lang_height_hypothesis

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] (D : ResidueDerivationData P Z Ω)
  {X : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)] [∀ v, Fintype (Y v)] [∀ v, Fintype (Y' v)]
  [∀ v, Fintype (Y'' v)]

def subgroup_ideal_condition (U : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (X : P → Type) (_ : ∀ p, Fintype (X p)) (B : (∀ p, X p) → ℚ) (Y' : P ⊕ Z → Type) (_ : ∀ v, Fintype (Y' v))
    (T : (∀ v, Y' v) → ℚ), Integral B ∧ B ≠ 0 ∧ tensor_growth_comparison D.O (exists_bounded_integer_kernel_generators (push Sum.inl B) U) T ∧ D.rational_functional_bound T (r * D.φ B)

variable {D} {U U' : (∀ v, Y v) → ℚ} {r r' : ℝ}

omit [∀ v, Fintype (Y v)] in
theorem subgroup_ideal_condition.mono (h : D.subgroup_ideal_condition U r) (hr : r ≤ r') : D.subgroup_ideal_condition U r' :=
  let ⟨X, _, B, Y', _, T, hB, h0, hle, hT⟩ := h
  ⟨X, _, B, Y', _, T, hB, h0, hle, hT.mono (mul_le_mul_of_nonneg_right hr (D.functional_pos B).le)⟩

omit [∀ v, Fintype (Y v)] in
theorem subgroup_ideal_condition.nonneg_of_invariant_approximation (h : D.subgroup_ideal_condition U r) : 0 ≤ r :=
  let ⟨_, _, B, _, _, _, _, _, _, hT⟩ := h
  nonneg_of_mul_nonneg_left hT.nonneg_of_invariant_approximation (D.functional_pos B)

variable [Nonempty P]

theorem subgroup_ideal_condition.exists_residue_specialization {W : (∀ v, Y' v) → ℚ} (h : D.subgroup_ideal_condition U r) (hW : BasedComparisonFamily W U) : D.subgroup_ideal_condition W r :=
  let ⟨X, _, B, Y', _, T, hB, h0, hle, hT⟩ := h
  ⟨X, _, B, Y', _, T, hB, h0, hle.transfer_of_based_comparison hT.finite_monomial_family_bound ((BasedComparisonFamily.exists_root_reflection_matrix _).exists_bounded_integer_kernel_generators hW), hT⟩

theorem exists_equivalent_integral_tensor {V : Type} {A : V → Type} [Fintype V] [DecidableEq V] [Nonempty V]
    [∀ v, Fintype (A v)] (T : (∀ v, A v) → ℚ) : ∃ T' : (∀ v, A v) → ℚ, Integral T' ∧ BasedComparisonFamily T T' ∧ BasedComparisonFamily T' T := by
  obtain ⟨q, hq, hT⟩ := exists_bounded_integral_multiplier T
  have := BasedComparisonFamily.smul (q : ℚ)⁻¹ ((q : ℚ) • T)
  rw [inv_smul_smul₀ (by exact_mod_cast hq.ne')] at this
  exact ⟨_, hT, this, BasedComparisonFamily.smul _ T⟩

theorem subgroup_ideal_condition.self (U : (∀ v, Y v) → ℚ) : D.subgroup_ideal_condition U (D.u U) := by
  obtain ⟨T, hT, h₁, h₂⟩ := exists_equivalent_integral_tensor U
  refine ⟨fun _ => Unit, inferInstance, finite_product_integrality univ, Y, inferInstance, T, integral_finset_construction _, finite_assignment_bound _,
    tensor_growth_comparison.labelled_relation_of_based_comparison hT (BasedComparisonFamily.trans ?_ h₁), (rational_functional_bound.self hT).mono ?_⟩
  · exact BasedComparisonFamily.sub' (fun _ => Prod.snd) fun x => by simp [exists_bounded_integer_kernel_generators, push, finite_product_integrality]
  · rw [φ, D.F.exists_adjoin_coeffs_of_valuation_cover]
    simpa using D.comparison_mono h₂

theorem subgroup_ideal_condition.add (h : D.subgroup_ideal_condition U r) (h' : D.subgroup_ideal_condition U' r') : D.subgroup_ideal_condition (U + U') (r + r') := by
  rcases eq_or_ne U 0 with rfl | hU
  · simpa using h'.mono (le_add_of_nonneg_left h.nonneg_of_invariant_approximation)
  rcases eq_or_ne U' 0 with rfl | hU'
  · simpa using h.mono (le_add_of_nonneg_right h'.nonneg_of_invariant_approximation)
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  obtain ⟨X', _, B', Y₂, _, T', hB', h_loc_23187, hle', hT'⟩ := h'
  have eva_108 : T ≠ 0 := fun e => siegel_product_ne_zero (push_ne_zero h0 _) hU (eq_zero_of_tensor_growth (e ▸ hle))
  have hne' : T' ≠ 0 := fun e => siegel_product_ne_zero (push_ne_zero h_loc_23187 _) hU' (eq_zero_of_tensor_growth (e ▸ hle'))
  have p₁ := hT.exists_bounded_integer_kernel_generators (hB'.push Sum.inl)
  have p₂ := hT'.exists_bounded_integer_kernel_generators (hB.push Sum.inl)
  have l₁ : tensor_growth_comparison D.O (exists_bounded_integer_kernel_generators (push Sum.inl (exists_bounded_integer_kernel_generators B B')) U) (exists_bounded_integer_kernel_generators T (push Sum.inl B')) :=
    (hle.exists_bounded_integer_kernel_generators _ (hB'.push _)).transfer_of_based_comparison p₁.finite_monomial_family_bound <| BasedComparisonFamily.sub'
      (fun _ a => ((fun p => (a.1 p).1, a.2), fun p => (a.1 p).2)) fun x => mul_right_comm ..
  have l₂ : tensor_growth_comparison D.O (exists_bounded_integer_kernel_generators (push Sum.inl (exists_bounded_integer_kernel_generators B B')) U') (exists_bounded_integer_kernel_generators T' (push Sum.inl B)) :=
    (hle'.exists_bounded_integer_kernel_generators _ (hB.push _)).transfer_of_based_comparison p₂.finite_monomial_family_bound <| BasedComparisonFamily.sub'
      (fun _ a => ((fun p => (a.1 p).2, a.2), fun p => (a.1 p).1)) fun x => by simp only [exists_bounded_integer_kernel_generators, push]; ring
  obtain ⟨R, hR, exists_bounded_power_majorant⟩ := p₁.exists_tensor_comparison_add p₂ (siegel_product_ne_zero eva_108 (push_ne_zero h_loc_23187 _)) (siegel_product_ne_zero hne' (push_ne_zero h0 _)) l₁ l₂
  refine ⟨_, inferInstance, exists_bounded_integer_kernel_generators B B', _, inferInstance, R, hB.exists_bounded_integer_kernel_generators hB', siegel_product_ne_zero h0 h_loc_23187, ?_, exists_bounded_power_majorant.mono (le_of_eq ?_)⟩
  · rwa [show exists_bounded_integer_kernel_generators (push Sum.inl (exists_bounded_integer_kernel_generators B B')) (U + U') = _ + _ from funext fun _ => mul_add ..]
  · rw [D.push_left_value h0, D.push_left_value h_loc_23187, D.map_kernel_product h0 h_loc_23187]
    ring

theorem subgroup_ideal_condition.subgroup_condition_tensor_mul (h : D.subgroup_ideal_condition U r) (W : (∀ v, Y' v) → ℚ) : D.subgroup_ideal_condition (exists_bounded_integer_kernel_generators W U) (D.u W * r) := by
  obtain ⟨W', hW, h₁, h₂⟩ := exists_equivalent_integral_tensor W
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  have p := hT.exists_bounded_integer_kernel_generators hW
  refine subgroup_ideal_condition.exists_residue_specialization (U := exists_bounded_integer_kernel_generators W' U)
    ⟨X, inferInstance, B, _, _, _, hB, h0, (hle.exists_bounded_integer_kernel_generators _ hW).transfer_of_based_comparison p.finite_monomial_family_bound ?_, p.mono ?_⟩ (h₁.exists_bounded_integer_kernel_generators (BasedComparisonFamily.exists_root_reflection_matrix U))
  · exact BasedComparisonFamily.sub' (fun _ a => ((a.1, a.2.2), a.2.1)) fun x => by simp only [exists_bounded_integer_kernel_generators]; ring
  · calc r * D.φ B * D.u W' ≤ r * D.φ B * D.u W := mul_le_mul_of_nonneg_left (D.comparison_mono h₂) hT.nonneg_of_invariant_approximation
      _ = _ := by ring

theorem subgroup_ideal_condition.subgroup_condition_cancel {T : (∀ p, X p) → ℚ} (h0 : T ≠ 0) (h : D.subgroup_ideal_condition (exists_bounded_integer_kernel_generators (push Sum.inl T) U) r) :
    D.subgroup_ideal_condition U ((D.φ T)⁻¹ * r) := by
  obtain ⟨T', hT', h₁, h₂⟩ := exists_equivalent_integral_tensor T
  obtain ⟨X', _, B, Y₁, _, R, hB, hB0, hle, hR⟩ := h.exists_residue_specialization ((h₂.push Sum.inl).exists_bounded_integer_kernel_generators (BasedComparisonFamily.exists_root_reflection_matrix U))
  have hφ : D.φ T' = D.φ T := by rw [φ, φ, le_antisymm (D.F.exists_residue_specialization h₂ id) (D.F.exists_residue_specialization h₁ id)]
  refine ⟨_, inferInstance, exists_bounded_integer_kernel_generators B T', Y₁, _, R, hB.exists_bounded_integer_kernel_generators hT', siegel_product_ne_zero hB0 (h₁.local_factor_congruence h0),
    hle.transfer_of_based_comparison hR.finite_monomial_family_bound ?_, hR.mono (le_of_eq ?_)⟩
  · exact BasedComparisonFamily.sub' (fun _ a => (fun p => (a.1 p).1, fun p => (a.1 p).2, a.2)) fun x => mul_assoc ..
  · rw [D.map_kernel_product hB0 (h₁.local_factor_congruence h0), hφ]
    field_simp [(D.functional_pos T).ne']

theorem subgroup_ideal_condition.subgroup_condition_mono_1 {S : (∀ v, Y' v) → ℚ} {T : (∀ v, Y'' v) → ℚ} (hST : tensor_growth_comparison D.O S T) (h : D.subgroup_ideal_condition (exists_bounded_integer_kernel_generators T U) r) :
    D.subgroup_ideal_condition (exists_bounded_integer_kernel_generators S U) r := by
  obtain ⟨U', hU', h₁, h₂⟩ := exists_equivalent_integral_tensor U
  obtain ⟨X, _, B, Y₁, _, R, hB, h0, hle, hR⟩ := h.exists_residue_specialization ((BasedComparisonFamily.exists_root_reflection_matrix T).exists_bounded_integer_kernel_generators h₂)
  refine subgroup_ideal_condition.exists_residue_specialization (U := exists_bounded_integer_kernel_generators S U') ⟨X, inferInstance, B, Y₁, _, R, hB, h0, ?_, hR⟩ ((BasedComparisonFamily.exists_root_reflection_matrix S).exists_bounded_integer_kernel_generators h₁)
  have step := (hST.exists_bounded_integer_kernel_generators _ ((hB.push Sum.inl).exists_bounded_integer_kernel_generators hU')).trans hR.finite_monomial_family_bound (hle.transfer_of_based_comparison hR.finite_monomial_family_bound
    (BasedComparisonFamily.sub' (fun _ a => (a.2.1, a.1, a.2.2)) fun x => mul_left_comm ..))
  exact step.transfer_of_based_comparison hR.finite_monomial_family_bound (BasedComparisonFamily.sub' (fun _ a => (a.2.1, a.1, a.2.2)) fun x => mul_left_comm ..)

theorem subgroup_ideal_condition.one_le_log_norm_discr_sum (h : D.subgroup_ideal_condition (fun _ : P ⊕ Z → Unit => 1) r) : 1 ≤ r := by
  obtain ⟨X, _, B, Y₁, _, T, hB, h0, hle, hT⟩ := h
  have := hT.le h0 (hle.transfer_of_based_comparison hT.finite_monomial_family_bound (BasedComparisonFamily.sub' (fun _ a => (a, ())) fun x => (mul_one _).symm))
  exact (le_mul_iff_one_le_left (D.functional_pos B)).1 this

variable (D)

noncomputable def ν (U : FiniteModularCombinatorics.HomogeneousDerivationPolynomial ℚ (P ⊕ Z)) : ℝ := sInf {r | D.subgroup_ideal_condition U.f r}

variable {D} {A A' : FiniteModularCombinatorics.HomogeneousDerivationPolynomial ℚ (P ⊕ Z)}

omit [Nonempty P] in
theorem homogeneous_derivation_estimate (h : D.subgroup_ideal_condition A.f r) : D.ν A ≤ r := csInf_le ⟨0, fun _ h => subgroup_ideal_condition.nonneg_of_invariant_approximation h⟩ h

theorem le_subgroup_minimum (h : ∀ r', D.subgroup_ideal_condition A.f r' → r ≤ r') : r ≤ D.ν A := le_csInf ⟨_, subgroup_ideal_condition.self A.f⟩ h

theorem measure_le_of_scaled_inclusion {c : ℝ} (hc : 0 < c) (h : ∀ r, D.subgroup_ideal_condition A.f r → D.subgroup_ideal_condition A'.f (c * r)) : D.ν A' ≤ c * D.ν A := by
  rw [← div_le_iff₀' hc]
  exact le_subgroup_minimum fun r hr => (div_le_iff₀' hc).2 (homogeneous_derivation_estimate (h r hr))

theorem weighted_filtration_of_integral : FiniteModularCombinatorics.WeightedRingFiltration D.ν where
  mono S T h := le_subgroup_minimum fun _ hr => homogeneous_derivation_estimate (hr.exists_residue_specialization h)
  add X _ S T := by
    rw [← sub_le_iff_le_add]
    refine le_subgroup_minimum fun r hr => ?_
    rw [sub_le_comm]
    exact le_subgroup_minimum fun r' hr' => sub_le_iff_le_add'.2 (homogeneous_derivation_estimate (hr.add hr'))
  zero X _ := le_antisymm ((homogeneous_derivation_estimate (subgroup_ideal_condition.self _)).trans_eq D.mul_bad_place_weight_le_height) (le_subgroup_minimum fun _ h => h.nonneg_of_invariant_approximation)

theorem valuation_one_1 : D.ν 1 = 1 := by
  refine le_antisymm ((homogeneous_derivation_estimate (subgroup_ideal_condition.self _)).trans_eq ?_) (le_subgroup_minimum fun _ h => h.one_le_log_norm_discr_sum)
  have h1 : (fun _ : P ⊕ Z → Unit => (1 : ℚ)) ≠ 0 := fun e => one_ne_zero (congrFun e fun _ => ())
  exact (D.log_weight_eq_of_ne_zero h1).trans (by rw [projection_action_trivial, zero_div, Real.exp_zero])

end Ari_102.FiniteIntegralSum.ResidueDerivationData
