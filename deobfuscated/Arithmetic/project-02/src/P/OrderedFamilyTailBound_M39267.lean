import P.ResidueBasisLifts_M35447

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

namespace IntermediateFieldIdeal

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem valuation_exponent_zero (P : Place_1 k F) : P.valuation_pow_degree_le_of_total_degree_le (0 : F) = 0 := by
  have h_loc_4613 : {n : ℕ | ∃ h : (0 : F) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ := by
    ext n
    exact ⟨fun _ => trivial, fun _ => ⟨P.R.zero_mem, Ideal.zero_mem _⟩⟩
  have hn : P.valuation_index 0 = 0 := by
    unfold Place_1.valuation_index
    rw [h_loc_4613]
    exact Nat.sSup_of_not_bddAbove not_bddAbove_univ
  simp [Place_1.valuation_pow_degree_le_of_total_degree_le, P.R.zero_mem, hn]

theorem uniformizer_ne_constant_2 [IsCurveFunctionField k F] (hL : Bou_101) (P : Place_1 k F) {z : F}
    (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (c : k) : z ≠ algebraMap k F c := by
  rintro rfl
  by_cases hc : c = 0
  · subst hc
    rw [map_zero, valuation_exponent_zero] at hz
    exact absurd hz (by norm_num)
  · rw [hL.field_algebra_condition k F P c hc] at hz
    exact absurd hz (by norm_num)

theorem deriv_uniformizer_ne_zero [IsCurveFunctionField k F] (hL : Bou_101) (X : Frame k F) (P : Place_1 k F)
    {z : F} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) : X.D z ≠ 0 := by
  intro h0
  obtain ⟨D', hD'⟩ := hL.continuous_polynomial_eq k F z (uniformizer_ne_constant_2 hL P hz)
  have hD := hL.field_algebra_condition_10 k F D' X.D z hD'
  rw [h0, zero_smul] at hD
  have := X.hD
  rw [hD] at this
  simp at this

def conjugate_derivation_4 (j : F ≃ₐ[k] F) (D : Derivation k F F) : Derivation k F F :=
  Derivation.mk' (j.toLinearMap ∘ₗ D.toLinearMap ∘ₗ j.symm.toLinearMap) fun a b => by
    simp only [LinearMap.coe_comp, Function.comp_apply, AlgEquiv.toLinearMap_apply,
      Derivation.coeFn_coe, map_mul]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    rfl

theorem conjugate_derivation_apply (j : F ≃ₐ[k] F) (D : Derivation k F F) (f : F) :
    conjugate_derivation_4 j D f = j (D (j.symm f)) := rfl

theorem deriv_automorphism_chain_rule [IsCurveFunctionField k F] (hL : Bou_101) (X : Frame k F) (j : F ≃ₐ[k] F) (f : F) :
    X.D (j f) = X.D (j X.x) * j (X.D f) := by
  have h1 : conjugate_derivation_4 j X.D (j X.x) = 1 := by
    rw [conjugate_derivation_apply, AlgEquiv.symm_apply_apply, X.hD, map_one]
  have hD := hL.field_algebra_condition_10 k F (conjugate_derivation_4 j X.D) X.D (j X.x) h1
  conv_lhs => rw [hD]
  rw [Derivation.smul_apply, conjugate_derivation_apply, AlgEquiv.symm_apply_apply, smul_eq_mul]

theorem deriv_image_generator_ne_zero [IsCurveFunctionField k F] (hL : Bou_101) (X : Frame k F) (j : F ≃ₐ[k] F) :
    X.D (j X.x) ≠ 0 := by
  intro h0
  have h := deriv_automorphism_chain_rule hL X j (j.symm X.x)
  rw [AlgEquiv.apply_symm_apply, X.hD, h0, zero_mul] at h
  exact one_ne_zero h

theorem ordered_family_tail_bound [IsCurveFunctionField k F] (hL : Bou_101) (X : Frame k F) (j : F ≃ₐ[k] F) {q : F}
    (hq : q ∈ X.R 2 0) : j q * X.D (j X.x) ^ 2 ∈ X.R 2 0 := by
  unfold Frame.R at hq ⊢
  rw [hL.algebraic_extension_condition_1] at hq ⊢
  intro Q
  let ψ : SemilinearFieldEquiv k F F := ⟨j.symm.toRingEquiv, RingEquiv.refl k, fun c => by simp⟩
  set P := Q.eventually_siegel_family_estimate ψ
  have h_loc_11950 : ∀ g, Q.valuation_pow_degree_le_of_total_degree_le g = P.valuation_pow_degree_le_of_total_degree_le (j.symm g) := fun g =>
    ((hL.intermediate_algebra_condition k F F ψ Q g).1).symm
  obtain ⟨z, hz⟩ := hL.algebraic_extension_condition_3 k F P
  have hz' : Q.valuation_pow_degree_le_of_total_degree_le (j z) = 1 := by rw [h_loc_11950, AlgEquiv.symm_apply_apply, hz]
  have h_le_4909 := hL.field_extension_condition_11 k F X Q (j z) hz'
  have hKP := hL.field_extension_condition_11 k F X P z hz
  set c := X.D (j X.x)
  have hc0 : c ≠ 0 := deriv_image_generator_ne_zero hL X j
  set u := j.symm c with hu
  have hu0 : u ≠ 0 := by simpa [hu] using hc0
  have hDz := deriv_uniformizer_ne_zero hL X P hz
  have h_loc_17231 := hq P
  by_cases tan_101 : q = 0
  · left
    simp [tan_101]
  right
  have e1 : Q.valuation_pow_degree_le_of_total_degree_le (X.D (j z)) = P.valuation_pow_degree_le_of_total_degree_le u + P.valuation_pow_degree_le_of_total_degree_le (X.D z) := by
    rw [deriv_automorphism_chain_rule hL X j z, h_loc_11950, map_mul, AlgEquiv.symm_apply_apply,
      hL.intermediate_field_polynomial_condition_holds_6 k F P _ _ hu0 hDz]
  have e2 : Q.valuation_pow_degree_le_of_total_degree_le (j q * c ^ 2) = P.valuation_pow_degree_le_of_total_degree_le q + 2 * P.valuation_pow_degree_le_of_total_degree_le u := by
    rw [h_loc_11950, map_mul, map_pow, AlgEquiv.symm_apply_apply, pow_two,
      hL.intermediate_field_polynomial_condition_holds_6 k F P _ _ tan_101 (mul_ne_zero hu0 hu0), hL.intermediate_field_polynomial_condition_holds_6 k F P _ _ hu0 hu0]
    ring
  rcases h_loc_17231 with h | h
  · exact absurd h tan_101
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, add_zero] at h ⊢
  rw [e2]
  rw [hKP] at h
  rw [h_le_4909, e1]
  linarith

theorem quadratic_differential_invariant [IsCurveFunctionField k F] (hL : Bou_101) (hP : binary_polynomial_value_condition) (X : Frame k F) (hV : admissible_valuation_frame X)
    (j : F ≃ₐ[k] F) {q : F} (hq : q ∈ X.R 2 0) : j q * X.D (j X.x) ^ 2 = q := by
  obtain ⟨-, θ, galois_compatibility_of_surjective_hom, -, -, hlast⟩ := hP k F X
  have hq' := ordered_family_tail_bound hL X j hq
  have hθ : ∀ d : Derivation ℤ k k,
      θ d ⟨j q * X.D (j X.x) ^ 2, hq'⟩ = θ d ⟨q, hq⟩ := fun d =>
    hlast j.toRingEquiv (RingEquiv.refl k) (fun c => by simp) d d (fun c => rfl) ⟨q, hq⟩
      ⟨j q * X.D (j X.x) ^ 2, hq'⟩ rfl
  have hsub := Submodule.sub_mem _ hq' hq
  have h0 := hV _ hsub fun d a ha => by
    rw [galois_compatibility_of_surjective_hom d a ha ⟨_, hsub⟩]
    have : (⟨j q * X.D (j X.x) ^ 2 - q, hsub⟩ : X.R 2 0) =
        ⟨j q * X.D (j X.x) ^ 2, hq'⟩ - ⟨q, hq⟩ := rfl
    rw [this, map_sub, hθ, sub_self]
  exact sub_eq_zero.mp h0

end IntermediateFieldIdeal

open IntermediateFieldIdeal in
theorem ideal_polynomial_criterion_1 : intermediate_field_polynomial_bound_12 := by
  intro hL hP k F _ _ _ _ X hg hV j
  have nor_101 : X.D (j X.x) ^ 2 ≠ 0 := pow_ne_zero 2 (deriv_image_generator_ne_zero hL X j)
  have hgen := hL.integer_condition_1 k F X 2 (Or.inl ⟨rfl, hg⟩)
  have key : ∀ f ∈ IntermediateField.adjoin k
      {f : F | ∃ q ∈ X.R 2 0, ∃ q' ∈ X.R 2 0, q' ≠ 0 ∧ f = q / q'}, j f = f := fun f hf => by
    induction hf using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨q, hq, q', hq', -, rfl⟩ := hx
      rw [map_div₀, eq_div_of_mul_eq nor_101 (quadratic_differential_invariant hL hP X hV j hq),
        eq_div_of_mul_eq nor_101 (quadratic_differential_invariant hL hP X hV j hq'), div_div_div_cancel_right₀ nor_101]
    | algebraMap x => exact j.commutes x
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | inv x _ hx => rw [map_inv₀, hx]
    | mul x y _ _ hx hy => rw [map_mul, hx, hy]
  ext f
  rw [AlgEquiv.one_apply]
  exact key f (hgen ▸ IntermediateField.mem_top)

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle
