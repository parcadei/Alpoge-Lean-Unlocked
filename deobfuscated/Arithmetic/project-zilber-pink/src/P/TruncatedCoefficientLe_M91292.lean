import P.ExistsMonicDivisionDegreeBound_M58881
import P.ExistsInvariantOfBoundedDegree_M64273

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.C.PolynomialLocalization
open Matrix MvPolynomial finite_scale_index finite_scale_index.valuation_matrix_subring finite_scale_index.valuation_matrix_subring.P PolynomialMethods.K PolynomialMethods.AckermannBounds_1 PolynomialMethods.K.P
open valuation_polynomial_data_1 (CompatibleLevelOperators ProjectiveRealization Alg_100)
open integral_matrix_polynomial_bound (ValuativeRankOneBounds intermediate_field_of_polynomial_hypotheses)
open M (smul_mixed_monomial_inl integer_exponent_data parametrization_local_valuation_hypothesis GermExpressionBound GeneralPosition_1 subst_hom_valuation_extension local_field_valuation_condition_2)
variable {F : ℕ → ℕ} (g : GradedFractionGenerators F) (r1 : parametrization_local_valuation_hypothesis F) {T : CompatibleLevelOperators} {m : T.PadicComplexRealization} {R n : ℕ} {ξ : T.X} {ε : T.F →+* ℂ}
include g in
theorem truncated_coefficient_le (k : ℕ) (l : k ≤ 9 := by omega) (x : ℕ) : A k x ≤ F x := generated_subring_le g (n := 1) l x
theorem generated_algebra_of_general_position (h : GeneralPosition_1 ξ) {a : ConvexCoordinateChart m n} (e : ∃ x, a.GeneratedFunctionAlgebra x) : a.GeneratedFunctionAlgebra ξ := fun z => e.elim fun x u => u (by
  rw [h (z.trans (map_zero _).symm), map_zero])
variable (ms : M.entrywise_finite_place_sum m R) (p : BoundedCentralizerWitness ξ ε) {a : ConvexCoordinateChart m n}
include r1 p
theorem generated_function_denominator_bound (i : a.GeneratedFunctionAlgebra ξ) {f : T.F} {Φ : T.R} {e k : ℕ} (l : e ≤ F R) (q : T.φ f * T.ι (m.z (a.I 0) * m.J a.I) ^ e = T.ι Φ)
    (l' : 20 ≤ k := by omega) : (ArithmeticProjectorData ℂ ((product_coordinate_model_of_automorphic_norm g ms.1.1).arithmetic_function_family_of_intertwining k) (smul_mixed_monomial_inl m ξ) (T.ev ξ Φ) → ArithmeticProjectorData ℂ ((product_coordinate_model_of_automorphic_norm g ms.1.1).arithmetic_function_family_of_intertwining (k + 1)) (smul_mixed_monomial_inl m ξ) (ε f)) ∧
      (ArithmeticProjectorData ℂ ((product_coordinate_model_of_automorphic_norm g ms.1.1).arithmetic_function_family_of_intertwining k) (smul_mixed_monomial_inl m ξ) (ε f) → ArithmeticProjectorData ℂ ((product_coordinate_model_of_automorphic_norm g ms.1.1).arithmetic_function_family_of_intertwining (k + 1)) (smul_mixed_monomial_inl m ξ) (T.ev ξ Φ)) := by
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g ms.1.1) (Fintype.card m.κ) 0 := ⟨ms.1.2.1⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g ms.1.1) e 1 := ⟨l⟩
  have u : ∀ {x}, GermExpressionBound m R x → ArithmeticProjectorData ℂ ((product_coordinate_model_of_automorphic_norm g ms.1.1).arithmetic_function_family_of_intertwining k) (smul_mixed_monomial_inl m ξ) (T.ev ξ x) := fun h =>
    arithmetic_projector_mono (i := 1) (arithmetic_projector_data_mono (evaluation_arithmetic_projector ms.1 h ξ) (truncated_coefficient_le g 1 (by omega) R))
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g ms.1.1) (smooth_transition_chain_rule ℂ (m.κ → ℂ)) 1 := ⟨o097893 _ _ _⟩
  have o := exists_invariant_of_bounded_degree p q
  have i' : T.ev ξ (m.z (a.I 0) * m.J a.I) ≠ 0 := i
  rw [map_mul] at o i'
  exact exists_monic_division_degree_bound (s := product_coordinate_model_of_automorphic_norm g ms.1.1) r1 o i' (u (place_specialization_and_neg_trace_square ms.1 (a.I 0))) (u (ms.2 a.I)) l'
theorem short_word_evaluation_bound (kl : trace_determinant_and_coordinate_identities) (pow_100 : bounded_degree_rational_representation F) {D : IsHypersurfacePresentation} {K : analytic_matrix_data.ScaledLaurentMonomialData D} {μ : HolomorphicCoordinatePair K} {ψ : T.F →+* μ.M} {c : valuation_matrix_subring.WeightedAutomorphyFactor μ n} (i : a.GeneratedFunctionAlgebra ξ) {N : ℕ} (l : N ≤ R)
    (γ : ∀ w b w' b', w.length ≤ 3 → w'.length ≤ 3 → ∃ f, ψ f = sum_100 c w b w' b' ∧ ArithmeticProjectorData ℂ ((product_coordinate_model_of_automorphic_norm g ms.1.1).arithmetic_function_family_of_intertwining 30) (smul_mixed_monomial_inl m ξ) (ε f))
    {L : Subring T.F} {P : BoundedMatrixComparison L N n} {w : Fin N → List (Fin n)} {b : Fin N → Fin n} (ok : P.AffineRelationSystem) (hs : a.BaseChangeCompatibility P)
    (re : Real c P (ψ.comp L.subtype) (of fun i => c.row (w i) (b i))) (bs : ∀ i, (w i).length ≤ 2 ∧ P.exists_glued_residue_data (w i) (b i) = Pi.single i 1) :
    (∀ u e i, u.length ≤ 3 → ArithmeticProjectorData ℂ ((product_coordinate_model_of_automorphic_norm g ms.1.1).arithmetic_function_family_of_intertwining 32) (smul_mixed_monomial_inl m ξ) (ε (P.exists_glued_residue_data u e i))) ∧
      (∀ i j k, ArithmeticProjectorData ℂ ((product_coordinate_model_of_automorphic_norm g ms.1.1).arithmetic_function_family_of_intertwining 32) (smul_mixed_monomial_inl m ξ) (ε (P.Γ i j k))) ∧ ∀ j i k, ArithmeticProjectorData ℂ ((product_coordinate_model_of_automorphic_norm g ms.1.1).arithmetic_function_family_of_intertwining 37) (smul_mixed_monomial_inl m ξ) (ε (P.c j i k)) := by
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g ms.1.1) (Fintype.card m.κ) 0 := ⟨ms.1.2.1⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g ms.1.1) (smooth_transition_chain_rule ℂ (m.κ → ℂ)) 1 := ⟨o097893 _ _ _⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g ms.1.1) N 0 := ⟨l⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g ms.1.1) n 0 := ⟨a.hn.trans_le ms.1.2.2.2.1⟩
  have := box_parametrization_principle.number_field_valuation_condition_holds_6.product_coordinate_model_of_automorphic_norm g ms.1.1
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := kl D K μ n c N L P _ _ re
  have exi_119 := fun i => (bs i).1.trans (Nat.le_succ 2)
  choose γ h1 h2 using fun u e (h : List.length u ≤ 3) j => γ u e (w j) (b j) h (exi_119 j)
  have y : (of fun i j => γ (w i) (b i) (exi_119 i) j) * (of fun i j => ((P.c i * P.c j).trace : T.F)) = 1 :=
    Matrix.map_injective ψ.injective (by
      show Matrix.map _ ψ = Matrix.map _ ψ
      rw [Matrix.map_mul, Matrix.map_one _ (map_zero ψ) (map_one ψ), ← shifted_commutator_sandwich_eq_zero]
      exact congrArg (· * _) (Matrix.ext fun i j => (h1 _ _ _ _).trans (exists_nonzero_eval_factor c w w b b i j).symm))
  have y' := congrArg (Matrix.map · ε) y
  simp only [Matrix.map_mul, Matrix.map_one _ (map_zero ε) (map_one ε)] at y'
  have hj : ∀ u e i, u.length ≤ 3 → ArithmeticProjectorData ℂ ((product_coordinate_model_of_automorphic_norm g ms.1.1).arithmetic_function_family_of_intertwining 32) (smul_mixed_monomial_inl m ξ) (ε (P.exists_glued_residue_data u e i)) := fun u e i h =>
    exists_local_modular_solution (s := product_coordinate_model_of_automorphic_norm g ms.1.1) r1 (truncated_coefficient_le g 2) (r := fun i => ε (P.exists_glued_residue_data u e i)) (v := fun j => ε (γ u e h j)) (funext fun j => by
      have : ∑ i, (P.exists_glued_residue_data u e i : T.F) * γ (w i) (b i) (exi_119 i) j = γ u e h j := ψ.injective (by
        rw [h1, sum_100, ← residue_vector_mul_eq_row re, ← dotProduct_mulVec]
        simp only [map_sum, map_mul, h1]
        rfl)
      rw [← this]
      simp only [map_sum, map_mul]
      rfl) y' (fun i j => h2 _ _ _ _) (fun j => h2 _ _ _ _) i
  refine ⟨hj, exists_uniform_witnesses (s := product_coordinate_model_of_automorphic_norm g ms.1.1) r1 ok (ε.comp L.subtype) bs (fun k j x h => ?_) hj fun b j k =>
    (ψ.injective.comp Subtype.val_injective) (mul_106 b j k)⟩
  rw [Sc.resolution_step_of_smooth, RingHom.comp_apply, Subring.subtype_apply, (hs j).2]
  exact pow_100 T m _ (integer_exponent_data_mono ms.1 ((product_coordinate_model_of_automorphic_norm g ms.1.1).up (i := 0))) ξ ε p n a j x i h
omit p
include g
theorem exists_alg_closed_constants_and_chain_rule (fr : weighted_irreducibility_automorphism_condition) (gb : exists_full_rank_short_word_system) (kl : trace_determinant_and_coordinate_identities) (no : subst_hom_valuation_extension F) (en : local_field_valuation_condition_2 F) (pow_100 : bounded_degree_rational_representation F) (exists_integral_regular_representation : modular_matrix_property_1 F) (derivation_coordinate_eq_sum : germ_expression_extension_with_witnesses F) : weierstrass_series_ideal_condition_1 (mem_succ_of_bounded_iteration F) :=
    fun T D o C m is R s E₀ K μ ψ a c cont_diff_at_smul_fderiv_apply finite_closure_of_mul_sub_mul transcendence_basis_specialization_step ex hc hr l H ν 𝒬 sh w b hw Q hQ e => by
  have ms := cont_diff_at_smul_fderiv_apply.2.1
  obtain ⟨f, ⟨e', he, Φ, fx, -, dg, q⟩, hf⟩ := exists_integral_regular_representation.2 T D o C m is R s E₀ K μ ψ a c cont_diff_at_smul_fderiv_apply finite_closure_of_mul_sub_mul transcendence_basis_specialization_step ex hc hr l H ν 𝒬 sh w b hw Q hQ e
  refine ⟨f, ⟨e', he.trans ((product_coordinate_model_of_automorphic_norm g ms.1.1).up (i := 1) (j := 99)), Φ, fx, ?_, dg, q⟩, hf⟩
  obtain ⟨ξ, adjoin_image_eq_top_of_base_change⟩ := (no T m R ms.1).2.1
  obtain ⟨ε, p⟩ := exists_generic_point_of_prime adjoin_image_eq_top_of_base_change
  have i := generated_algebra_of_general_position adjoin_image_eq_top_of_base_change ex
  have r := hr ξ i
  have up := fun k => integer_exponent_data_mono ms.1 ((product_coordinate_model_of_automorphic_norm g ms.1.1).up (i := 0) (j := k))
  have γ : ∀ w b w' b', w.length ≤ 3 → w'.length ≤ 3 → ∃ f, ψ f = sum_100 c w b w' b' ∧ ArithmeticProjectorData ℂ ((product_coordinate_model_of_automorphic_norm g ms.1.1).arithmetic_function_family_of_intertwining 30) (smul_mixed_monomial_inl m ξ) (ε f) :=
    fun w b w' b' h h' => by
      obtain ⟨f, h, e, he, Φ, -, sp, -, q⟩ := derivation_coordinate_eq_sum T D o C m is R s E₀ K μ ψ a c cont_diff_at_smul_fderiv_apply finite_closure_of_mul_sub_mul transcendence_basis_specialization_step ex hc hr w b w' b' h h'
      exact ⟨f, h, (generated_function_denominator_bound g r1 ms p i he q).1 (arithmetic_projector_mono (i := 2) (arithmetic_projector_data_mono (evaluation_arithmetic_projector (up 1) sp ξ) (truncated_coefficient_le g 1 (by omega) _)))⟩
  obtain ⟨P, w₀, b₀, ok, hs, re, -, bs⟩ := gb T D o m K μ ψ _ a c ξ (orbit_subring T m.Γ ξ) transcendence_basis_specialization_step hc hr i (fun _ => Iff.rfl) s E₀ finite_closure_of_mul_sub_mul
  have cs := (short_word_evaluation_bound g r1 ms p kl pow_100 i sh.sz.1.1 γ ok hs re fun i => ⟨(bs i).1, (bs i).2.1⟩).2.2
  have eigenvalue_valuation_eq_of_integral_left_mul := fun f => (transcendence_basis_specialization_step.val ξ f _).1 (p.2 f)
  obtain ⟨-, ⟨g₀, k, mk, gi, bounded_analytic_chart_of_prime⟩, -⟩ := fr D s l H ν 𝒬 E₀ sh.toHomogeneousMonomialCircuit finite_closure_of_mul_sub_mul K μ c _ P _ _ _ (ε.comp (Subring.subtype _)) ok re r fun f => eigenvalue_valuation_eq_of_integral_left_mul f
  obtain ⟨⟨c₀, exists_uniform_adjoint_residual_bound⟩, ⟨𝒟, ite_101⟩, -⟩ := sh.inv
  replace exists_uniform_adjoint_residual_bound := fun g => (exists_uniform_adjoint_residual_bound ℂ ⟨_, trivial, inv_mul_cancel₀ (Nat.cast_ne_zero.2 c₀.factorial_ne_zero)⟩ g).1
  have ev : ∀ (w : Fin s.N → List (Fin s.m)) (b : Fin s.N → Fin s.m), is_complex_matrix_lift μ (o.pr ξ) (of fun i => c.row (w i) (b i))
    ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr ξ))) := fun w b i j => ⟨matrix_action_apply_mem r _ _ _, rfl⟩
  have prime_bound_of_valuation_reduction : is_complex_matrix_lift μ (o.pr ξ) (scaled_mul_mem_filtration D.L μ.M)⁻¹ (scaled_mul_mem_filtration D.L ℂ)⁻¹ := by
    rw [show scaled_mul_mem_filtration D.L μ.M = (scaled_mul_mem_filtration D.L ℂ).map (algebraMap ℂ μ.M) from Matrix.ext fun _ _ => (map_intCast (algebraMap ℂ μ.M) _).symm, map_weighted_eval_sum_iff]
    exact .const r.1 _
  have exists_unique_adic_variable_lift : is_complex_matrix_lift μ (o.pr ξ) (of fun i => c.row (w i) (b i))ᵀ ((of fun i => c.row (w i) (b i)).map (μ.val (o.pr ξ)))ᵀ := fun i j => ev w b j i
  have e1 := subst_coeff_congr r.1 (((is_complex_matrix_lift.const r.1 E₀).mul r.1 prime_bound_of_valuation_reduction).mul r.1 exists_unique_adic_variable_lift) Q e
  have e2 := ((ev w₀ b₀).mul r.1 prime_bound_of_valuation_reduction).mul r.1 exists_unique_adic_variable_lift
  rw [← hf, (eigenvalue_valuation_eq_of_integral_left_mul f).2, ← subst_map, ← ((exists_uniform_adjoint_residual_bound k).1 mk).2 Q hQ, ← subst_mul_3, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← bounded_analytic_chart_of_prime, Matrix.mul_assoc g₀,
    Matrix.mul_assoc g₀] at e1
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g ms.1.1) (Fintype.card m.κ) 0 := ⟨ms.1.2.1⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g ms.1.1) (smooth_transition_chain_rule ℂ (m.κ → ℂ)) 1 := ⟨o097893 _ _ _⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g ms.1.1) s.N 0 := ⟨sh.sz.1.1⟩
  have : EvenHeightInequalities (product_coordinate_model_of_automorphic_norm g ms.1.1) s.L 0 := ⟨sh.sz.1⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g ms.1.1) e' 1 := ⟨he⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g ms.1.1) T.k 0 := ⟨ms.1.2.2.2.2.1⟩
  have : ScaleDominates (product_coordinate_model_of_automorphic_norm g ms.1.1) T.n 0 := ⟨ms.1.2.2.2.1⟩
  have := box_parametrization_principle.number_field_valuation_condition_holds_6.product_coordinate_model_of_automorphic_norm g ms.1.1
  have z := val (s := product_coordinate_model_of_automorphic_norm g ms.1.1) (a := smul_mixed_monomial_inl m ξ) r1 (truncated_coefficient_le g 2) (sh.sz.2.2.2.2 Q hQ) (exists_rescaled_parameter_bounds ms.1.1) 𝒟 (fun h u => by
    obtain ⟨δ, d, k, mk, t⟩ := ite_101 h (sh.exists_uniformization_lattice.1 ▸ u)
    exact ⟨δ, d, k, ((exists_uniform_adjoint_residual_bound k).1 mk).2 Q hQ, t⟩) gi.1 gi.2.1 (fun j i k => arithmetic_projector_mono (cs j i k)) (fun i j => by
      obtain ⟨f, h, t⟩ := γ (w₀ i) (b₀ i) (w j) (b j) ((bs i).1.trans (Nat.le_succ 2)) ((hw j).trans (Nat.le_succ 2))
      exact (((eigenvalue_valuation_eq_of_integral_left_mul f).2.symm.trans (congrArg _ (h.trans (exists_nonzero_eval_factor c w₀ w b₀ b i j).symm))).trans (e2 i j).2) ▸ arithmetic_projector_mono t) e
  rw [← e1] at z
  have map_zeta_ratio_inv_action := (en T m _ (up 63) Φ).1 ξ adjoin_image_eq_top_of_base_change ((generated_function_denominator_bound g r1 ms p i he q).2 z)
  have determinant_product_equations_of_fintype := ((en T m _ (up 64) Φ).2 (by rw [Sc.resolution_step_of_smooth]; exact map_zeta_ratio_inv_action)).2.2.1 _ (o097893 _ _ _) dg fx
  exact germ_expression_bound_mono determinant_product_equations_of_fintype (((product_coordinate_model_of_automorphic_norm g ms.1.1).resolution_step_of_smooth 64).ge.trans ((product_coordinate_model_of_automorphic_norm g ms.1.1).up (j := 99)))
end PolynomialMethods.C.PolynomialLocalization
