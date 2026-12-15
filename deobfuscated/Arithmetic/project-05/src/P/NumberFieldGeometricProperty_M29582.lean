module
public import P.AevalPairMem_M32837

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
open w_arith.exists_symplectic_action_with_shift.Core MvPolynomial MvPolynomialEvaluation_1

theorem number_field_geometric_property : level_condition := by
  intro hS X b₀ b n s d F _ _ x₀ σ t 𝔽 S f R 𝓜 hF hn hP hH hδ hx hζ
  have mon : ∀ y : integral_coordinate_family_1 s, (minpoly (integral_parameter_space s) y).Monic := fun y => minpoly.monic (integralClosure.isIntegral y)
  obtain ⟨L, fin, exists_independent_descent, card, root, emb⟩ := hS F ((minpoly (integral_parameter_space s) 𝔽.Θ).map (aeval t).toRingHom)
    ((mon _).map _).ne_zero
  have exists_extension_matrix_data : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := fin }
  obtain ⟨χ₀, hχ₀⟩ : ∃ χ₀ : integral_parameter_space s →+* ℂ, χ₀ = 𝔽.χ.comp restrict_derivation_to_int := ⟨_, rfl⟩
  have complex_auxiliary_function_1 : (algebraMap ℚ ℂ).comp (aeval t).toRingHom = χ₀ :=
    MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast, map_intCast, map_intCast]) fun i => by
      rw [hχ₀, RingHom.comp_apply, RingHom.comp_apply, 𝔽.hχ]
      simp
  have eL : (algebraMap L ℂ).comp (aeval fun i => (t i : L)).toRingHom = χ₀ :=
    MvPolynomial.ringHom_ext (fun a => by rw [eq_intCast, map_intCast, map_intCast]) fun i => by
      rw [hχ₀, RingHom.comp_apply, RingHom.comp_apply, 𝔽.hχ]
      simp
  have inj := (algebraMap L ℂ).injective
  have integral_matrix_of_top_bound : ∀ (q : Polynomial (integral_parameter_space s)) (y : L),
      algebraMap L ℂ (q.eval₂ (aeval fun i => (t i : L)).toRingHom y) = q.eval₂ χ₀ (algebraMap L ℂ y) := fun q y => by
    rw [Polynomial.hom_eval₂, eL]
  have h_loc_21940 : ∀ q : Polynomial (integral_parameter_space s), 𝔽.χ (Polynomial.aeval 𝔽.Θ q) = q.eval₂ χ₀ (𝔽.χ 𝔽.Θ) := fun q => by
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, hχ₀]
  have frame_root_cubic_eq_zero : ∀ z : ℂ, (minpoly (integral_parameter_space s) 𝔽.Θ).eval₂ χ₀ z = 0 → ∃ y : L, algebraMap L ℂ y = z := fun z hz =>
    ⟨⟨z, root z (by rwa [Polynomial.aeval_def, Polynomial.eval₂_map, complex_auxiliary_function_1])⟩, rfl⟩
  have wei_121 : (minpoly (integral_parameter_space s) 𝔽.Θ).eval₂ χ₀ (𝔽.χ 𝔽.Θ) = 0 := by rw [← h_loc_21940, minpoly.aeval, map_zero]
  obtain ⟨ϑ, theta_pos_1⟩ := frame_root_cubic_eq_zero _ wei_121
  have theta_relation_value : aeval t R.dl ≠ 0 := ne_zero_of_dvd_ne_zero hδ (map_dvd _ R.ne.2)
  have ne : ∀ {P : integral_parameter_space s}, aeval t P ≠ 0 → χ₀ P ≠ 0 := fun h => complex_auxiliary_function_1 ▸ (map_ne_zero (algebraMap ℚ ℂ)).2 h
  have h_loc_16535 : algebraMap L ℂ (aeval (fun i => (t i : L)) R.dl) = χ₀ R.dl := DFunLike.congr_fun eL _
  have inst_normalized_inverse_data_linear : aeval (fun i => (t i : L)) R.dl ≠ 0 := fun h => ne theta_relation_value (by rw [← h_loc_16535, h, map_zero])
  have sep := R.sep 𝔽.χ (by have := ne hδ; rwa [hχ₀] at this)
  rw [← hχ₀] at sep
  have h_loc_8077 : (minpoly (integral_parameter_space s) 𝔽.Θ).eval₂ (aeval fun i => (t i : L)).toRingHom ϑ = 0 :=
    inj (by rw [integral_matrix_of_top_bound, theta_pos_1, wei_121, map_zero])
  have val : ∀ φ, aeval (fun i => (t i : L)) R.dl * 𝓜.val Empty.elim t ϑ φ =
      (R.el φ).eval₂ (aeval fun i => (t i : L)).toRingHom ϑ := fun φ => by
    rw [ProjectiveImageCriterion.val, hP.el, hP.dl, residue_weighted_rename_inr, normalized_residue_rename_inr, mul_div_cancel₀ _ inst_normalized_inverse_data_linear]
  have h_loc_20430 : ∀ φ (y : integral_coordinate_family_1 s) (g : ℤ), (g : integral_index_type s) * f φ = y →
      g * algebraMap L ℂ (𝓜.val Empty.elim t ϑ φ) = 𝔽.χ y := fun φ y g h => by
    have h1 : (g : integral_coordinate_family_1 s) * Polynomial.aeval 𝔽.Θ (R.el φ) = restrict_derivation_to_int R.dl * y := Subtype.ext (by
      rw [MulMemClass.coe_mul, MulMemClass.coe_mul, SubringClass.coe_intCast, ← R.rel, ← h, mul_left_comm])
    have h2 := congrArg 𝔽.χ h1
    have h3 : 𝔽.χ (restrict_derivation_to_int R.dl) = χ₀ R.dl := by rw [hχ₀, RingHom.comp_apply]
    rw [map_mul, map_mul, map_intCast, h_loc_21940, ← theta_pos_1, ← integral_matrix_of_top_bound, ← val, map_mul, h_loc_16535, h3, mul_left_comm] at h2
    exact mul_left_cancel₀ (ne theta_relation_value) h2
  have split : ∀ q : Polynomial (integral_parameter_space s), (∀ z, (q.map χ₀).IsRoot z → ∃ y : L, algebraMap L ℂ y = z) →
      ((q.map (rename .inr).toRingHom).map (normalized_residue_map Empty.elim fun i => (t i : L))).Splits := fun q h => by
    rw [Polynomial.map_map, aeval_comp_rename_inr]
    refine Polynomial.Splits.of_splits_map (algebraMap L ℂ) (IsAlgClosed.splits _) fun z hz => h z ?_
    rw [Polynomial.map_map, eL] at hz
    exact Polynomial.isRoot_of_mem_roots hz
  obtain ⟨Γ, hΓ, -, wed_100⟩ := specialize_of_unit_and_root R inst_normalized_inverse_data_linear.isUnit h_loc_8077 val
  let e : (F →ₐ[ℚ] ℂ) ≃ (F →ₐ[ℚ] L) :=
    { toFun := fun τ => τ.codRestrict L.toSubalgebra (emb τ)
      invFun := fun τ => L.val.comp τ
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨L, inferInstance, exists_extension_matrix_data, exists_independent_descent, σ.trans e, ϑ, Γ, ⟨hH, ?_, fun φ => ?_, ?_, ⟨?_, fun φ => ?_⟩, ?_⟩, hΓ, wed_100,
    fun i => inj ?_, IsPrimitiveRoot.of_map_of_injective (f := algebraMap L ℂ) ?_ inj⟩
  · rwa [hP.dl, normalized_residue_rename_inr]
  · rw [hP.mp, Polynomial.map_map, aeval_comp_rename_inr, ← Polynomial.separable_map (algebraMap ℚ ℂ), Polynomial.map_map, complex_auxiliary_function_1]
    exact (sep φ).1
  · refine card.trans ((Nat.factorial_le ?_).trans hn)
    exact Nat.add_le_add (Polynomial.natDegree_map_le.trans 𝔽.hΘ.2) hF.le
  · rw [hP.W]
    exact split _ fun z hz => frame_root_cubic_eq_zero z (by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hz)
  · rw [hP.mp]
    refine split _ fun z hz => ?_
    obtain ⟨u, hu, rfl⟩ := (sep φ).2 z hz
    obtain ⟨y, rfl⟩ := frame_root_cubic_eq_zero u (by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hu)
    exact ⟨_, integral_matrix_of_top_bound _ y⟩
  · rwa [hP.W, residue_weighted_rename_inr]
  · have symmetric_shear_conjugation : (𝔽.g₀ : integral_index_type s) ≠ 0 := Int.cast_ne_zero.2 𝔽.hg.1
    have h1 := h_loc_20430 (coordinate_frame i) (𝔽.y i) 𝔽.g₀ (by
      rw [hx, ArithmeticSpecialization_1.conj]
      push_cast
      exact mul_div_cancel₀ _ symmetric_shear_conjugation)
    rw [(𝔽.hy i).2.2] at h1
    exact mul_left_cancel₀ (Int.cast_ne_zero.2 𝔽.hg.1) h1
  · have h1 := h_loc_20430 canonical_frame_family 𝔽.ζ 1 (by rw [hζ, Int.cast_one, one_mul]; rfl)
    rw [Int.cast_one, one_mul] at h1
    exact h1 ▸ 𝔽.hζ.2.2

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
