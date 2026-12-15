import P.FgAdjoinAndIsTranscendenceBasis_M15005
import P.PrimeTransformCondition_M19091
import P.ContDiffAndPolynomialOfLinearGenerator_M90223

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.AlgebraicFunctions
open Polynomial Filter Finset
variable {d : ℕ}

set_option maxHeartbeats 800000 in
theorem finite_additive_relation_realization (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) (hn : d ≤ valuation_filtration_piece) (T : Set (Fin d × Fin d × Fin d)) (B : ℕ) (r : Fin d → ℂ)
    (inj : Function.Injective r) (hT : ∀ a b c, (a, b, c) ∈ T ↔ r a + r b = r c)
    (hr : ∀ a, IsIntegral ℤ (r a) ∧ ‖r a‖ ≤ B ∧ ∀ σ : ℂ ≃+* ℂ, ∃ b, r b = σ (r a)) :
    ∃ P q m z₀, SeparatingPolynomialData (12 ^ PolynomialMethods.A 6 valuation_filtration_piece) B (Set.range r) P q m z₀ := by
  obtain ⟨m, s, e, hs, he, m0, e1, e2, spe_100⟩ := PolynomialMethods.ArithmeticLinearRelations.PolynomialDifferentiation_4.exists_bounded_additive_exponents PolynomialMethods.K.box_parametrization_principle.number_field_valuation_property_holds definable_vector_combination hn T
  obtain ⟨h1, h2, h3⟩ := PolynomialMethods.ArithmeticLinearRelations.PolynomialDifferentiation_4.exists_affine_lie_morphism definable_vector_combination hn he hs
  generalize 12 ^ PolynomialMethods.A 6 valuation_filtration_piece = c at h1 h2 h3 ⊢
  let ψ : MvPolynomial (Fin d) ℤ →+* ℂ := (MvPolynomial.aeval r : MvPolynomial (Fin d) ℤ →ₐ[ℤ] ℂ).toRingHom
  have x1 : mapRingHom ψ ∘ C ∘ MvPolynomial.X = C ∘ r := funext fun i => by simp [ψ]
  have u1 := (exists_map_of_cone_preserving (C ∘ C ∘ MvPolynomial.X) (C X) X e s (mapRingHom (mapRingHom ψ))).1
  obtain ⟨-, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := exists_map_of_cone_preserving (C ∘ MvPolynomial.X) X X e s (mapRingHom ψ)
  rw [show mapRingHom (mapRingHom ψ) ∘ C ∘ C ∘ MvPolynomial.X = C ∘ C ∘ r from funext fun i => by simp [ψ]] at u1
  rw [x1] at mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero
  simp only [coe_mapRingHom, map_X, map_C] at u1 mem_subfield_of_algebraic_sequence triple_sub_one_mul_eq_zero
  have exists_uniform_adjoint_residual_bound : ∀ σ : ℂ ≃+* ℂ, (assemble_coefficient_data (C ∘ C ∘ r) (C X) X e).map (mapRingHom σ) = assemble_coefficient_data (C ∘ C ∘ r) (C X) X e ∧
      (bounded_ideal_neighborhood (C ∘ r) X s).map σ = bounded_ideal_neighborhood (C ∘ r) X s := fun σ => by
    choose π hπ using fun a => (hr a).2.2 σ
    have k := e2 (.ofBijective π (Finite.injective_iff_bijective.1 fun a b t => inj (σ.injective (by rw [← hπ, t, hπ]))))
      fun a b c => by simp only [hT, Equiv.ofBijective_apply, hπ, ← map_add, σ.injective.eq_iff]
    refine ⟨(exists_map_of_cone_preserving _ _ _ e s (mapRingHom (mapRingHom (σ : ℂ →+* ℂ)))).1.trans (.trans ?_ (pm _ _ _ e s _ k).1),
      (exists_map_of_cone_preserving _ _ X e s (mapRingHom (σ : ℂ →+* ℂ))).2.1.trans (.trans ?_ (pm _ _ X e s _ k).2)⟩ <;>
    · simp only [coe_mapRingHom, map_X, map_C]
      congr 1
      exact funext fun i => by simp [hπ]
  have derivative_transformed_section : ∀ V : (MvPolynomial (Fin d) ℤ)[X], (∀ σ : ℂ ≃+* ℂ, (V.map ψ).map σ = V.map ψ) →
      ∃ q : ℤ[X], q.map (Int.castRingHom ℂ) = V.map ψ := fun V h => (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => by
    obtain ⟨t, ht⟩ := analytic_matrix_data.ProjectiveCoordinates.fixed_of_rational_approximation a2 fun σ => (coeff_map (σ : ℂ →+* ℂ) i).symm.trans (congrArg (·.coeff i) (h σ))
    have : IsIntegral ℤ (algebraMap ℚ ℂ t) := by
      rw [show algebraMap ℚ ℂ t = _ from ht.trans (coeff_map ψ i)]
      exact Algebra.adjoin_le (S := integralClosure ℤ ℂ) (Set.range_subset_iff.2 fun a => (hr a).1) (by
        rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨V.coeff i, rfl⟩)
    obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_algebraMap_iff.1 this)
    exact ⟨y, (Rat.cast_intCast y).symm.trans ht⟩)
  have sz : ∀ (V : (MvPolynomial (Fin d) ℤ)[X]) (q : ℤ[X]), q.map (Int.castRingHom ℂ) = V.map ψ → (V.natDegree ≤ c ∧ ∀ i (B : ℕ)
      (r : Fin d → ℂ), (∀ i, ‖r i‖ ≤ B) → ‖MvPolynomial.aeval r (V.coeff i)‖ ≤ (B + 2) ^ c) → PolynomialExpressionBound c B q := fun V q t h =>
    ⟨(natDegree_map_eq_of_injective Int.cast_injective q).symm.trans_le (t ▸ natDegree_map_le.trans h.1), fun i => by
      have := h.2 i B r fun a => (hr a).2.1
      rw [show MvPolynomial.aeval r (V.coeff i) = (q.coeff i : ℂ) from (coeff_map ψ i).symm.trans (t ▸ coeff_map _ i),
        Complex.norm_intCast] at this
      exact_mod_cast this⟩
  obtain ⟨q, hq⟩ := derivative_transformed_section _ fun σ => mem_subfield_of_algebraic_sequence.symm ▸ (exists_uniform_adjoint_residual_bound σ).2
  obtain ⟨P, hP⟩ := (mem_lifts (f := mapRingHom (Int.castRingHom ℂ)) _).1 ((lifts_iff_coeff_lifts _).2 fun k => by
    have := fun σ => congrArg (·.coeff k) (exists_uniform_adjoint_residual_bound σ).1
    simp only [← u1, coeff_map, coe_mapRingHom] at this
    exact (derivative_transformed_section _ this).imp fun _ t => t.trans (coeff_map (mapRingHom ψ) k).symm)
  obtain ⟨Δ, d0, hΔ⟩ : ∃ Δ : ℂ, Δ ≠ 0 ∧ ∏ b, bilinear_mem_span_of_mem_span (C ∘ r) (C (r b)) b = C Δ := ⟨∏ b, bilinear_mem_span_of_mem_span r (r b) b, prod_ne_zero_iff.2 fun b _ =>
    prod_ne_zero_iff.2 fun a _ => by split_ifs with t; exacts [one_ne_zero, sub_ne_zero.2 (inj.ne (Ne.symm t))], by
      simp [bilinear_mem_span_of_mem_span, apply_ite C]⟩
  have p1 : ∀ a, ev P (r a) = pp (C ∘ r) X (e a) * C Δ := fun a => by
    have := (exists_map_of_cone_preserving (C ∘ C ∘ r) (C X) X e s (evalRingHom (C (r a)))).1
    rw [show evalRingHom (C (r a)) ∘ C ∘ C ∘ r = C ∘ r from funext fun i => by simp] at this
    simp only [coe_evalRingHom, eval_C, eval_X] at this
    rw [ev, hP, u1, this, ← hΔ]
    exact assemble_coefficients_at_node (C ∘ r) X e a
  have p2 : bounded_ideal_neighborhood (C ∘ r) X s = pp (C ∘ r) X (fun _ => s) * C Δ := congrArg _ hΔ
  have bracket_quadratic_form_le := fun i => (coeff_map _ i).symm.trans (congrArg (·.coeff i) (hq.trans (mem_subfield_of_algebraic_sequence.trans p2)))
  simp only [eq_intCast, coeff_mul_C] at bracket_quadratic_form_le
  have q0 : (q.coeff 0 : ℂ) = Δ := by rw [bracket_quadratic_form_le, (exists_glued_residue_data r _).1, one_mul]
  have finite_prime_condition_of_max_valuation_diff := spe_100 r fun a b c => (hT a b c).1
  obtain ⟨z, hz⟩ : ∃ z : Fin (c + 1), (integral_parameter (C ∘ r) X e s).eval ((z : ℕ) : ℂ) ≠ 0 := not_forall.1 fun h => mul_ne_zero (fun t => d0 (by
      rw [← q0, ← eq_intCast (Int.castRingHom ℂ), ← coeff_map, hq, mem_subfield_of_algebraic_sequence, t, coeff_zero])) (prod_ne_zero_iff.2 fun a _ =>
      prod_ne_zero_iff.2 fun b _ => by
        split_ifs with t
        · exact one_ne_zero
        have := fun k : pp (C ∘ r) X (e a) = _ => (exists_glued_residue_data r (e a)).2.symm.trans ((congrArg (·.coeff 1) k).trans (exists_glued_residue_data r (e b)).2)
        rw [finite_prime_condition_of_max_valuation_diff, finite_prime_condition_of_max_valuation_diff] at this
        exact sub_ne_zero.2 fun k => t (inj (mul_left_cancel₀ (Nat.cast_ne_zero.2 m0.ne') (add_left_cancel (this k)))))
    (eq_zero_of_natDegree_lt_card_of_eval_eq_zero (integral_parameter (C ∘ r) X e s) (Nat.cast_injective.comp Fin.val_injective) h (by
      rw [Fintype.card_fin, ← triple_sub_one_mul_eq_zero]; exact Nat.lt_succ_of_le (natDegree_map_le.trans h3)))
  simp only [integral_parameter, eval_mul, eval_prod, mul_ne_zero_iff, prod_ne_zero_iff] at hz
  refine ⟨P, q, m, z, ⟨(natDegree_map_eq_of_injective (map_injective _ Int.cast_injective) P).symm.trans_le
    (hP ▸ natDegree_map_le.trans h1.1), fun k => sz _ _ ((coeff_map (mapRingHom _) k).symm.trans (hP ▸ coeff_map _ k)) (h1.2 k),
    sz _ _ hq h2, m0, z.is_le, fun t => d0 (by rw [← q0, coeff_zero_eq_eval_zero, t, Int.cast_zero]), fun t => hz.1 (by
      rw [← mem_subfield_of_algebraic_sequence, ← hq, eval_natCast_map, t, map_zero])⟩, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ t
    simp only [p1, eval_mul, eval_C] at t
    refine congrArg r (by_contra fun n => hz.2 a (mem_univ a) b (mem_univ b) ?_)
    rw [if_neg n, eval_sub, mul_right_cancel₀ d0 t, sub_self]
  · rintro _ ⟨a, rfl⟩
    simp only [p1, coeff_mul_C, bracket_quadratic_form_le, exists_glued_residue_data, finite_prime_condition_of_max_valuation_diff, true_and]
    ring
  · rintro ⟨a, t⟩
    rw [← t, p1, hq, mem_subfield_of_algebraic_sequence, p2, show e a = fun _ => s from funext fun j =>
      (add_left_cancel (e1 a a a ((hT a a a).2 (by rw [t, add_zero])) j)).symm]
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ ⟨l, t⟩
    rw [← t, p1, p1, p1, hq, mem_subfield_of_algebraic_sequence, p2, mul_mul_mul_comm, mul_mul_mul_comm (pp _ _ (e a))]
    simp only [pp, ← prod_mul_distrib, ← pow_add, e1 a b l ((hT a b l).2 t.symm)]

end finite_scale_index.indexed_polynomial_row.AlgebraicFunctions

theorem PolynomialMethods.ArithmeticLinearRelations.PolynomialDifferentiation_4.exists_separating_polynomial_data (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws) : PolynomialMethods.ArithmeticLinearRelations.matrix_prime_hypothesis := fun n R b hn => by
  refine ⟨12 ^ PolynomialMethods.A 6 R, PolynomialMethods.NumberFieldPolynomials_5.up (PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic b (PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations b (by norm_num)) le_rfl), fun S B f l k => ?_⟩
  obtain ⟨d, r, i, rfl⟩ := f.fin_param
  rw [Set.ncard_range_of_injective i, Nat.card_fin] at l
  exact finite_scale_index.indexed_polynomial_row.AlgebraicFunctions.finite_additive_relation_realization a2 b (l.trans hn) {t | r t.1 + r t.2.1 = r t.2.2} B r i (fun _ _ _ => Iff.rfl) fun a => k _ ⟨a, rfl⟩
