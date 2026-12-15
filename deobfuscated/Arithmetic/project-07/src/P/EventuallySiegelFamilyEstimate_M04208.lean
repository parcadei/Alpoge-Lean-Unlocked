module

public import P.HomogeneousVanishingBound_M88718

@[expose] public section

noncomputable section

namespace w_arith.Deduction_1.BinaryValues_1

open MvPolynomial

namespace ResidueEvaluation

theorem ev_apply_eq_ev_proj (σ : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1) (f : BinaryPolynomial_1) (z : ℚ × ℚ) : ev (σ f) z = ev f (energy_gap_le_perturbed_norm_sq σ z) := by
  have h : (aeval ![z.1, z.2]).comp (σ : BinaryPolynomial_1 →ₐ[ℚ] BinaryPolynomial_1) =
      aeval ![ev (σ (X 0)) z, ev (σ (X 1)) z] := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [ev]
  have := congrArg (fun φ : BinaryPolynomial_1 →ₐ[ℚ] ℚ => φ f) h
  simpa [ev, energy_gap_le_perturbed_norm_sq] using this

theorem energy_transform_comp (σ τ : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1) (z : ℚ × ℚ) :
    energy_gap_le_perturbed_norm_sq (σ.trans τ) z = energy_gap_le_perturbed_norm_sq σ (energy_gap_le_perturbed_norm_sq τ z) := by
  change (ev (τ (σ (X 0))) z, ev (τ (σ (X 1))) z) =
    (ev (σ (X 0)) (energy_gap_le_perturbed_norm_sq τ z), ev (σ (X 1)) (energy_gap_le_perturbed_norm_sq τ z))
  rw [ev_apply_eq_ev_proj τ (σ (X 0)) z, ev_apply_eq_ev_proj τ (σ (X 1)) z]

theorem inverse_action_apply (σ : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1) (z : ℚ × ℚ) : energy_gap_le_perturbed_norm_sq σ.symm (energy_gap_le_perturbed_norm_sq σ z) = z := by
  change (ev (σ.symm (X 0)) (energy_gap_le_perturbed_norm_sq σ z), ev (σ.symm (X 1)) (energy_gap_le_perturbed_norm_sq σ z)) = z
  rw [← ev_apply_eq_ev_proj, ← ev_apply_eq_ev_proj]
  simp [ev]

theorem coordinate_action_inverse (σ : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1) (z : ℚ × ℚ) : energy_gap_le_perturbed_norm_sq σ (energy_gap_le_perturbed_norm_sq σ.symm z) = z := by
  simpa using inverse_action_apply σ.symm z

theorem witt_constant_map_identity (σ : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1) (c : ℚ) : σ (C c) = C c := by
  rw [← MvPolynomial.algebraMap_eq]
  exact σ.commutes c

theorem constant_coeff_image_variable_zero (σ : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1) (h0 : energy_gap_le_perturbed_norm_sq σ 0 = 0) (i : Fin 2) :
    constantCoeff (σ (X i)) = 0 := by
  have hz : (![(0 : ℚ), 0] : Fin 2 → ℚ) = 0 := by
    funext j
    fin_cases j <;> rfl
  fin_cases i
  · have := congrArg Prod.fst h0
    simpa [energy_gap_le_perturbed_norm_sq, ev, hz, eval_zero] using this
  · have := congrArg Prod.snd h0
    simpa [energy_gap_le_perturbed_norm_sq, ev, hz, eval_zero] using this

theorem exists_modulus_for_divisible_values (p : BinaryPolynomial_1) (hp : constantCoeff p = 0) (M : ℤ) (hM : 0 < M) :
    ∃ M' : ℤ, 0 < M' ∧ ∀ z : ℤ × ℤ, M' ∣ z.1 → M' ∣ z.2 →
      ∃ w : ℤ, M ∣ w ∧ ev p ((z.1 : ℚ), (z.2 : ℚ)) = w := by
  set D : ℤ := ∏ m ∈ p.support, ((p.coeff m).den : ℤ)
  have hD0 : 0 < D := Finset.prod_pos fun m _ => by exact_mod_cast (p.coeff m).pos
  refine ⟨M * D, mul_pos hM hD0, fun z h1 h2 => ?_⟩
  set mixed_monomial_coordinate : Fin 2 → ℤ := ![z.1, z.2]
  have bounded_specialize_integer_variables : ∀ i, M * D ∣ mixed_monomial_coordinate i := by
    intro i
    fin_cases i
    · exact h1
    · exact h2
  set Z : (Fin 2 →₀ ℕ) → ℤ := fun m => ∏ i, mixed_monomial_coordinate i ^ m i
  have hc0 : p.coeff 0 = 0 := by
    rw [← hp, constantCoeff_eq]
  have int_109 : ∀ m ∈ p.support, ((p.coeff m).den : ℤ) * M ∣ Z m := by
    intro m hm
    have hm0 : m ≠ 0 := by
      rintro rfl
      exact (mem_support_iff.mp hm) hc0
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by simpa using Finsupp.ne_iff.mp hm0
    have hden : ((p.coeff m).den : ℤ) * M ∣ M * D := by
      rw [mul_comm]
      exact mul_dvd_mul_left M (Finset.dvd_prod_of_mem _ hm)
    exact hden.trans ((bounded_specialize_integer_variables i).trans ((dvd_pow_self (mixed_monomial_coordinate i) hi).trans
      (Finset.dvd_prod_of_mem (fun j => mixed_monomial_coordinate j ^ m j) (Finset.mem_univ i))))
  refine ⟨∑ m ∈ p.support, (p.coeff m).num * (Z m / (p.coeff m).den),
    Finset.dvd_sum fun m hm => ?_, ?_⟩
  · exact Dvd.dvd.mul_left (Int.dvd_div_of_mul_dvd (int_109 m hm)) _
  · have hcast : ![(z.1 : ℚ), (z.2 : ℚ)] = fun i => (mixed_monomial_coordinate i : ℚ) := by
      funext i
      fin_cases i <;> simp [mixed_monomial_coordinate]
    rw [ev, hcast, eval_eq', Int.cast_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Int.cast_mul, Int.cast_div ((dvd_mul_right _ _).trans (int_109 m hm))
      (by exact_mod_cast (p.coeff m).den_nz)]
    simp only [Z, Int.cast_prod, Int.cast_pow]
    conv_lhs => rw [← Rat.num_div_den (p.coeff m)]
    push_cast
    ring

theorem dis_101 (σ : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1) (h0 : energy_gap_le_perturbed_norm_sq σ 0 = 0) (M : ℤ) (hM : 0 < M) :
    ∃ M' : ℤ, 0 < M' ∧ ∀ z : ℤ × ℤ, M' ∣ z.1 → M' ∣ z.2 → ∃ w : ℤ × ℤ, M ∣ w.1 ∧ M ∣ w.2 ∧
      energy_gap_le_perturbed_norm_sq σ ((z.1 : ℚ), (z.2 : ℚ)) = ((w.1 : ℚ), (w.2 : ℚ)) := by
  obtain ⟨A, hA, hA'⟩ := exists_modulus_for_divisible_values (σ (X 0)) (constant_coeff_image_variable_zero σ h0 0) M hM
  obtain ⟨B, hB, hB'⟩ := exists_modulus_for_divisible_values (σ (X 1)) (constant_coeff_image_variable_zero σ h0 1) M hM
  refine ⟨A * B, mul_pos hA hB, fun z h1 h2 => ?_⟩
  obtain ⟨a, ha, complex_linear_part_basis⟩ := hA' z ((dvd_mul_right A B).trans h1) ((dvd_mul_right A B).trans h2)
  obtain ⟨b, hb, antilinear_part_eq⟩ := hB' z ((dvd_mul_left B A).trans h1) ((dvd_mul_left B A).trans h2)
  exact ⟨(a, b), ha, hb, Prod.ext complex_linear_part_basis antilinear_part_eq⟩

theorem filtered_model_lift_preimage (σ : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1) (h0 : energy_gap_le_perturbed_norm_sq σ 0 = 0) (f : BinaryPolynomial_1) (S : Set (ℚ × ℚ))
    (h : rooted_direction_relation f S) : rooted_direction_relation (σ f) (energy_gap_le_perturbed_norm_sq σ ⁻¹' S) := by
  obtain ⟨M, b, hM, hb⟩ := h
  obtain ⟨M', hM', hL⟩ := dis_101 σ h0 M hM
  refine ⟨M', b, hM', fun z hz h1 h2 => ?_⟩
  obtain ⟨w, hw1, exists_norm_reduction, hw⟩ := hL z h1 h2
  have h_loc_23872 : ((w.1 : ℚ), (w.2 : ℚ)) ∈ S := by
    rw [← hw]
    exact hz
  calc b ≤ val f w := hb w h_loc_23872 hw1 exists_norm_reduction
    _ = val (σ f) z := by rw [val, val, ev_apply_eq_ev_proj, hw]

theorem complex_realization_of_transform (σ : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1) (f : BinaryPolynomial_1) (h : complex_realization_condition (σ f)) : complex_realization_condition f := by
  have hf : f = σ.symm (σ f) := (σ.symm_apply_apply f).symm
  rcases h with ⟨P, Q, hP, h⟩ | ⟨u, v, Δ, c, e, hΔ, h⟩
  · refine Or.inl ⟨P, σ.symm Q, hP, ?_⟩
    conv_lhs => rw [hf]
    rw [h, Polynomial.aeval_algHom_apply]
  · refine Or.inr ⟨σ.symm u, σ.symm v, Δ, c, e, hΔ, ?_⟩
    conv_lhs => rw [hf]
    rw [h]
    simp [witt_constant_map_identity]

theorem polynomial_condition_of_transform (σ : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1) (h0 : energy_gap_le_perturbed_norm_sq σ 0 = 0) (f : BinaryPolynomial_1) (h : binary_polynomial_condition (σ f)) :
    binary_polynomial_condition f := by
  obtain ⟨τ, c, b, g, hτ, h⟩ := h
  refine ⟨σ.trans τ, c, b, g, ?_, ?_⟩
  · rw [energy_transform_comp, hτ, h0]
  · rw [AlgEquiv.trans_apply]
    exact h

theorem binary_value_condition_of_preimage (σ : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1) (h0 : energy_gap_le_perturbed_norm_sq σ 0 = 0) (f : BinaryPolynomial_1) (S : Set (ℚ × ℚ))
    (h : binary_value_condition_2 (σ f) (energy_gap_le_perturbed_norm_sq σ ⁻¹' S)) : binary_value_condition_2 f S := by
  obtain ⟨τ, c₀, hτ, exists_weighted_homogeneous_monic_relation, hS⟩ := h
  refine ⟨σ.trans τ, c₀, ?_, ?_, fun c hc => ?_⟩
  · rw [energy_transform_comp, hτ, h0]
  · rw [AlgEquiv.trans_apply]
    exact exists_weighted_homogeneous_monic_relation
  · obtain ⟨t₀, ht⟩ := hS c hc
    exact ⟨t₀, fun t h_loc_16547 => by
      rw [energy_transform_comp]
      exact ht t h_loc_16547⟩

theorem dyadic_derivation_of_preimage (σ : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1) (h0 : energy_gap_le_perturbed_norm_sq σ 0 = 0) (f : BinaryPolynomial_1) (S : Set (ℚ × ℚ))
    (h : dyadic_derivation_condition (σ f) (energy_gap_le_perturbed_norm_sq σ ⁻¹' S)) : dyadic_derivation_condition f S := by
  rcases h with h | h | ⟨hq, hb⟩
  · exact Or.inl (binary_value_condition_of_preimage σ h0 f S h)
  · exact Or.inr (Or.inl (complex_realization_of_transform σ f h))
  · exact Or.inr (Or.inr ⟨polynomial_condition_of_transform σ h0 f hq, fun hB => hb (filtered_model_lift_preimage σ h0 f S hB)⟩)

theorem binary_value_condition_image (σ : BinaryPolynomial_1 ≃ₐ[ℚ] BinaryPolynomial_1) (f : BinaryPolynomial_1) (S : Set (ℚ × ℚ))
    (hint : ∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, energy_gap_le_perturbed_norm_sq σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ)))
    (h : binary_value_condition_1 (σ f) S) : binary_value_condition_1 f (energy_gap_le_perturbed_norm_sq σ '' S) := by
  obtain ⟨H, δ, C, hH, hδ, hC⟩ := h
  choose g hg using hint
  have hinv : ∀ z : ℤ × ℤ,
      (((g z).1 : ℚ), ((g z).2 : ℚ)) = energy_gap_le_perturbed_norm_sq σ.symm ((z.1 : ℚ), (z.2 : ℚ)) := by
    intro z
    rw [← hg z, inverse_action_apply]
  have hinj : Function.Injective g := by
    intro z z' e
    have := hg z
    rw [e, hg z'] at this
    exact Prod.ext (by simpa using (congrArg Prod.fst this).symm)
      (by simpa using (congrArg Prod.snd this).symm)
  have h_le_7456 : σ.symm H ≠ 0 := fun e => hH (by simpa using congrArg σ e)
  refine ⟨σ.symm H, δ, C, h_le_7456, hδ, fun N hN T hT => ?_⟩
  rw [← Finset.card_image_of_injective T hinj]
  refine hC N hN _ fun w hw => ?_
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨⟨s, hs, hs'⟩, h_mem_2001, h_le_7404⟩ := hT z hz
  refine ⟨?_, ?_, ?_⟩
  · rw [hinv, ← hs', inverse_action_apply]
    exact hs
  · rw [val, hinv, ← ev_apply_eq_ev_proj]
    exact h_mem_2001
  · rw [val, ev_apply_eq_ev_proj, hg z]
    exact h_le_7404

end ResidueEvaluation

theorem eventually_siegel_family_estimate : matrix_family_continuity_condition := by
  intro σ f S h0
  exact ⟨ResidueEvaluation.ev_apply_eq_ev_proj σ f,
    Function.bijective_iff_has_inverse.mpr
      ⟨energy_gap_le_perturbed_norm_sq σ.symm, ResidueEvaluation.inverse_action_apply σ, ResidueEvaluation.coordinate_action_inverse σ⟩,
    ResidueEvaluation.dis_101 σ h0, ResidueEvaluation.complex_realization_of_transform σ f, ResidueEvaluation.polynomial_condition_of_transform σ h0 f,
    ResidueEvaluation.dyadic_derivation_of_preimage σ h0 f S, ResidueEvaluation.binary_value_condition_image σ f S⟩

end w_arith.Deduction_1.BinaryValues_1
