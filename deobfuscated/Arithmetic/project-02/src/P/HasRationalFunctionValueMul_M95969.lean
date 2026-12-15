import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



section

open CategoryTheory AlgebraicGeometry KaehlerDifferential SchemeFamilyOverRationals

section
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] (p : Spec (.of L) ⟶ X)

theorem mem_local_ring_of_value {f : X.functionField} {a : L} (h : has_rational_function_value p f a) :
    f ∈ localRing_1 (combine_projector_height_bounds p) := by
  obtain ⟨a', h1, -⟩ := h
  exact ⟨a', h1⟩

theorem has_rational_function_value_mul {f g : X.functionField} {a b : L} (hf : has_rational_function_value p f a)
    (hg : has_rational_function_value p g b) :
    has_rational_function_value p (f * g) (a * b) := by
  obtain ⟨a', rfl, rfl⟩ := hf
  obtain ⟨b', rfl, rfl⟩ := hg
  exact ⟨a' * b', map_mul _ _ _, map_mul _ _ _⟩

theorem has_rational_function_value_pow {f : X.functionField} {a : L} (hf : has_rational_function_value p f a) (m : ℕ) :
    has_rational_function_value p (f ^ m) (a ^ m) := by
  obtain ⟨a', rfl, rfl⟩ := hf
  exact ⟨a' ^ m, map_pow _ _ _, map_pow _ _ _⟩

theorem rational_function_value_unique (lie_bracket_space_2 : ded_100) {f : X.functionField} {a b : L}
    (ha : has_rational_function_value p f a) (hb : has_rational_function_value p f b) : a = b := by
  obtain ⟨⟨ψ, hψ, -⟩, -⟩ := lie_bracket_space_2 X L p
  obtain ⟨h, rfl⟩ := (hψ f a).1 ha
  obtain ⟨h', rfl⟩ := (hψ f b).1 hb
  rfl

theorem rational_function_value_inv (lie_bracket_space_2 : ded_100) {f : X.functionField} {a : L} (ha : has_rational_function_value p f a)
    (ha0 : a ≠ 0) :
    has_rational_function_value p f⁻¹ a⁻¹ := by
  obtain ⟨⟨ψ, hψ, h_integrable_36⟩, -⟩ := lie_bracket_space_2 X L p
  obtain ⟨h, rfl⟩ := (hψ f _).1 ha
  have hu := (h_integrable_36 ⟨f, h⟩).1 ha0
  refine (hψ _ _).2 ⟨hu.2.2, ?_⟩
  have : ψ ⟨f⁻¹, hu.2.2⟩ * ψ ⟨f, h⟩ = 1 := by
    rw [← map_mul, ← map_one ψ]
    congr 1
    exact Subtype.ext (inv_mul_cancel₀ hu.1)
  exact eq_inv_of_mul_eq_one_left this

end

theorem differential_power_smul {k K : Type} [Field k] [Field K] [Algebra k K] (m : ℕ) (a : K)
    (ω : Ω[K⁄k]) :
    exists_joint_modular_model k m (a • ω) = a ^ m • exists_joint_modular_model k m ω := by
  unfold exists_joint_modular_model
  rw [MultilinearMap.map_smul_univ (PiTensorProduct.tprod K) (fun _ => a) (fun _ => ω)]
  simp

theorem rational_coordinate_specialization (lie_bracket_space_2 : ded_100) (irreducibility_valuation_extension_condition : absolute_value_valuation_compatibility) (SL : AlmostSuperadditiveObservable)
    {Φ : SchemeFamilyOverRationals} {E : Type} [Field E] (φ : Φ.DifferentialMatrixModel E) (m : ℕ) (η : Φ.K) (η' : φ.C.field)
    (y : φ.C.X)
    (κ : φ.C.field) (h_loc_8506 : κ ≠ 0) (hκ : has_rational_function_value φ.q (Φ.c (φ.i y) / Φ.c (combine_projector_height_bounds φ.q)) κ)
    (hη : has_rational_function_value φ.q (η / Φ.c (combine_projector_height_bounds φ.q) ^ m) η')
    (hreg : η / Φ.c (φ.i y) ^ m ∈ localRing_1 (φ.i y)) :
    η' * (κ⁻¹) ^ m ∈ localRing_1 y ∧ ∀ (L : Type) [Field L] (p : Spec (.of L) ⟶ φ.C.X) a,
      combine_projector_height_bounds p = y → (has_rational_function_value (p ≫ φ.i) (η / Φ.c (φ.i y) ^ m) a ↔ has_rational_function_value p (η' * (κ⁻¹) ^ m) a) := by
  obtain ⟨-, hR⟩ := irreducibility_valuation_extension_condition φ.C.X Φ.X φ.i
  obtain ⟨f', h_arg_13214, h_arg_687, -, hiff⟩ := hR y _ hreg
  have h1 := (SL Φ (φ.i y)).1
  have h2 := (SL Φ (combine_projector_height_bounds φ.q)).1
  have hg : has_rational_function_value φ.q (η / Φ.c (φ.i y) ^ m) (η' * (κ⁻¹) ^ m) := by
    have := has_rational_function_value_mul _ hη
      (has_rational_function_value_pow _ (rational_function_value_inv _ lie_bracket_space_2 hκ h_loc_8506) m)
    convert this using 1
    rw [inv_div, div_pow]
    field_simp
  obtain rfl := rational_function_value_unique _ lie_bracket_space_2 h_arg_13214 hg
  exact ⟨h_arg_687, hiff⟩

end


theorem geometric_criterion : representation_condition_3 := by
  intro G _ lie_bracket_space_2 irreducibility_valuation_extension_condition local_section_family_1 indexed_substitution_condition SL assemble_coefficient_data bounded_affine_hypersurface_realization Φ E _ _ φ x
  obtain ⟨τ, hτ, -⟩ := (G.sharp_mordell_conjecture_holds_1 E φ.C 0).1 x
  obtain ⟨-, h_mem_354, h_loc_22416⟩ := indexed_substitution_condition E φ.C x τ hτ
  obtain ⟨ϑ, theta_pos_1⟩ := assemble_coefficient_data Φ E φ
  obtain ⟨h_arg_4654, h_arg_4604, h_arg_7677, hreg, pair_eq_code_of_equality, eq_zero_of_rat_mul_integral, e0, he0, h_arg_6651⟩ := bounded_affine_hypersurface_realization Φ E φ ϑ theta_pos_1 x.exists_balanced_affine_rescaling
  obtain ⟨e2, h_loc_17987, h_loc_13017⟩ := hreg τ h_mem_354
  obtain ⟨e1, h_loc_14060, h_arg_10046⟩ := h_loc_22416 pair_eq_code_of_equality eq_zero_of_rat_mul_integral
  have he : e0 = e1 * e2 := by
    have h := h_arg_6651.symm.trans h_arg_10046
    rw [h_loc_13017, smul_smul] at h
    have h' := smul_left_injective φ.C.field theta_pos_1.1 h
    exact mul_right_cancel₀ h_arg_4604 (by rw [h']; ring)
  have he1 : e1 ≠ 0 := fun h => he0.1 (by rw [he, h, zero_mul])
  have intertwine_transformed_operator : e2 ≠ 0 := fun h => he0.1 (by rw [he, h, mul_zero])
  have h_mem_1754 : e2⁻¹ ∈ localRing_1 x.exists_balanced_affine_rescaling := by
    have : e2⁻¹ = e1 * e0⁻¹ := by rw [he, mul_inv, ← mul_assoc, mul_inv_cancel₀ he1, one_mul]
    rw [this]
    exact mul_mem h_loc_14060 he0.2.2
  obtain ⟨⟨ψ, h_mem_661, h_loc_11794⟩, -⟩ := lie_bracket_space_2 φ.C.X E x.1
  obtain ⟨l, hl⟩ : ∃ l, ψ ⟨e2⁻¹, h_mem_1754⟩ = l := ⟨_, rfl⟩
  have h_le_8551 : has_rational_function_value x.1 e2⁻¹ l := (h_mem_661 _ _).2 ⟨h_mem_1754, hl⟩
  have hlo_200 : l ≠ 0 :=
    hl ▸ (h_loc_11794 ⟨e2⁻¹, h_mem_1754⟩).2 ⟨inv_ne_zero intertwine_transformed_operator, h_mem_1754, by rw [inv_inv]; exact h_loc_17987⟩
  have hw0 : e2 * h_arg_4654 ≠ 0 := mul_ne_zero intertwine_transformed_operator h_arg_4604
  refine ⟨τ, (e2 * h_arg_4654)⁻¹, l, hτ, hlo_200, ?_, ?_⟩
  · rw [h_loc_13017, smul_smul, inv_mul_cancel₀ hw0, one_smul]
    exact theta_pos_1
  intro T m η η' α hT complex_coordinates hα hα0
  have h_loc_24253 : combine_projector_height_bounds (CategoryTheory.CategoryStruct.comp x.1 φ.i) = φ.i x.exists_balanced_affine_rescaling := rfl
  rw [h_loc_24253] at hα
  refine ⟨?_, ?_, mul_ne_zero hα0 (pow_ne_zero _ hlo_200)⟩
  · simp only [tensor_differentials, Submodule.mem_iInf]
    intro y hy
    obtain ⟨h_arg_13448, h_arg_6592, h_arg_10290, -, exists_map_of_commuting_action, hfy, specialize_coefficients, h_loc_17223, h_loc_18078⟩ := bounded_affine_hypersurface_realization Φ E φ ϑ theta_pos_1 y
    have hR := (rational_coordinate_specialization lie_bracket_space_2 irreducibility_valuation_extension_condition SL φ m η η' y h_arg_13448 h_arg_6592 h_arg_10290 complex_coordinates
      (hT y hy)).1
    have h_loc_11199 : ϑ = (specialize_coefficients * h_arg_13448)⁻¹ • KaehlerDifferential.D E φ.C.field exists_map_of_commuting_action := by
      rw [h_loc_18078, smul_smul, inv_mul_cancel₀ (mul_ne_zero h_loc_17223.1 h_arg_6592), one_smul]
    have hs : (η' * (e2 * h_arg_4654)⁻¹ ^ m) • exists_joint_modular_model E m (KaehlerDifferential.D E φ.C.field τ)
        = (η' * h_arg_13448⁻¹ ^ m * specialize_coefficients⁻¹ ^ m) • exists_joint_modular_model E m (KaehlerDifferential.D E φ.C.field exists_map_of_commuting_action) := by
      rw [mul_smul, ← differential_power_smul, h_loc_13017, smul_smul, inv_mul_cancel₀ hw0,
        one_smul, h_loc_11199, differential_power_smul, smul_smul]
      congr 1
      ring
    rw [hs]
    exact Submodule.subset_span
      ⟨_, mul_mem hR (pow_mem h_loc_17223.2.2 m), fun _ => exists_map_of_commuting_action, fun _ => hfy, rfl⟩
  · have hR := rational_coordinate_specialization lie_bracket_space_2 irreducibility_valuation_extension_condition SL φ m η η' x.exists_balanced_affine_rescaling h_arg_4654 h_arg_4604 h_arg_7677 complex_coordinates
      (by have h := mem_local_ring_of_value _ hα; rwa [h_loc_24253] at h)
    have wed_100 := (hR.2 E x.1 α rfl).1 hα
    have polynomial_span_condition_holds := has_rational_function_value_mul _ wed_100 (has_rational_function_value_pow _ h_le_8551 m)
    refine ((local_section_family_1 E φ.C).2.2 x _ _).1 ?_
    convert polynomial_span_condition_holds using 1
    ring

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
