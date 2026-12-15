import P.ExistsMultipleOfEigenvalueMem_M99354
import P.CompatibilityOfIteration_M55080
import P.MapMemFiltrationOfWeightLe_M61738
import P.ExistsBoundedAnnihilatorOfAeval_M85386
set_option autoImplicit false

noncomputable section
open Filter Topology MeasureTheory UniformSpace
open Matrix hiding vec
open scoped InnerProductSpace ComplexOrder
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace IntegralSpecialization_1
variable {n r r' : ℕ}

theorem inner_ev_eq_dot_product (x y : Fin r → ℂ) : ⟪ev x, ev y⟫_ℂ = star x ⬝ᵥ y := by simp [PiLp.inner_apply, dotProduct, mul_comm]
theorem evaluation_energy_eq_norm_sq (x : Fin r → ℂ) : exists_bounded_radical_certificate x = ‖ev x‖ ^ 2 := by simp [exists_bounded_radical_certificate, EuclideanSpace.norm_sq_eq]

theorem fin {S : Matrix (Fin r) (Fin r) ℂ} {S' : Matrix (Fin r') (Fin r') ℂ} {U : Matrix (Fin r') (Fin r) ℂ} {x : Fin r → ℂ}
    {ε : ℂ} (hε : ‖ε‖ = 1) (h1 : Uᴴ * S' * U = S) (h2 : S'ᴴ * S' = 1) (h3 : S *ᵥ x = ε • x) : exists_bounded_radical_certificate x ≤ exists_bounded_radical_certificate (U *ᵥ x) := by
  have a : star x ⬝ᵥ S *ᵥ x = star (U *ᵥ x) ⬝ᵥ S' *ᵥ (U *ᵥ x) := by
    rw [← h1, star_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  generalize U *ᵥ x = x' at a
  have b : ‖ev (S' *ᵥ x')‖ = ‖ev x'‖ :=
    matrix_index_list_1.norm_eq_of_inner_self_eq (by rw [inner_ev_eq_dot_product, inner_ev_eq_dot_product, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h2, one_mulVec])
  have c := norm_inner_le_norm (𝕜 := ℂ) (ev x') (ev (S' *ᵥ x'))
  rw [inner_ev_eq_dot_product, ← a, h3, dotProduct_smul, ← inner_ev_eq_dot_product, b, norm_smul, hε, one_mul, inner_self_eq_norm_sq_to_K, norm_pow,
    RCLike.norm_ofReal, abs_norm, ← sq] at c
  rw [evaluation_energy_eq_norm_sq, evaluation_energy_eq_norm_sq]
  exact c

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {G : ExteriorOperatorData n V} {Z : CompactChartedSpace n}

theorem aeval_zero_of_universal_vanishing (K : ProjectiveImageCriterion G Z) (b : Fin r → Completion K.S) (Ω : Z.M → ℂ) : K.exists_multiple_of_eigenvalue_mem b [] Ω = co b (K.top Ω) := one_mulVec _
theorem bound_of_adjoint_spectral_condition (K : ProjectiveImageCriterion G Z) (b : Fin r → Completion K.S) (μ : Z.M → E n →L[ℝ] E n) (l : List (Z.M → E n →L[ℝ] E n))
    (Ω : Z.M → ℂ) : K.exists_multiple_of_eigenvalue_mem b (μ :: l) Ω = completion_tuple b (K.translated_coordinate_estimate μ) *ᵥ K.exists_multiple_of_eigenvalue_mem b l Ω := by
  rw [ProjectiveImageCriterion.exists_multiple_of_eigenvalue_mem, ProjectiveImageCriterion.exists_multiple_of_eigenvalue_mem, List.map_cons, List.prod_cons, mulVec_mulVec]

theorem root_weight_of_positive_form [FiniteDimensional ℂ V] (H : ExtendedDifferentialHypotheses) (K : ProjectiveImageCriterion G Z) {b : Fin r → Completion K.S} (f : K.P.IntegralDifferentialBasis b) {Ω : Z.M → ℂ}
    (t : NonvanishingThetaIndex (n := n) Ω) (l : List (Z.M → E n →L[ℝ] E n)) (w : ∀ μ ∈ l, DifferentialHeightData (completion_tuple b K.P.T) (completion_tuple b (K.translated_coordinate_estimate μ)) (-2)) :
    completion_tuple b K.P.σ *ᵥ K.exists_multiple_of_eigenvalue_mem b l Ω = (-1 : ℂ) ^ l.length • K.exists_multiple_of_eigenvalue_mem b l Ω := by
  obtain ⟨-, -, ad_cube_apply_eq_ad_apply, -, core_condition_22, linear_independence_eq, -⟩ := H.number_field_dedekind_domain_condition_1 K.S K.P ((H.finite_witnesses_for_derivation_defect_drop n V G Z).2 K).1 r b f
  rw [linear_independence_eq]
  induction l with
  | nil =>
    have h1 := (ad_cube_apply_eq_ad_apply _ (SmoothCoordinates.map_mem_filtration_of_weight_le K.P)).2 ((K.top Ω : K.S) : Completion K.S)
    have h2 : K.P.T.completion ((K.top Ω : K.S) : Completion K.S) = (((n : ℂ) • K.top Ω : K.S) : Completion K.S) := by
      rw [← (H.DifferentiableMaps_2 n V G Z K Ω t).2.2.2.1]
      simp
    rw [h2, SmoothCoordinates.completion_coordinate_smul] at h1
    rw [aeval_zero_of_universal_vanishing]
    exact ((H.A1 _ n (completion_tuple b K.P.T)).2.2.2 (Fin r → ℂ) (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin r)).toAlgHom 0 _ n.zero_le
      (h1.symm.trans (by simp [prime_ideal_extension_step]))).2
  | cons μ l ih =>
    have a := (((H.A1 _ K.P.n (completion_tuple b K.P.T)).2.2.1 core_condition_22).2.2.2.2.2.2.1 _ (w μ (List.mem_cons_self ..))).2.2
    rw [bound_of_adjoint_spectral_condition, mulVec_mulVec, a, neg_mulVec, ← mulVec_mulVec, ih fun ν h => w ν (List.mem_cons_of_mem _ h), mulVec_smul,
      List.length_cons, pow_succ, mul_neg_one, neg_smul]

end IntegralSpecialization_1

open IntegralSpecialization_1 in
theorem polynomial_of_normal_level : ExtendedDifferentialHypotheses → continuous_real_det_ratio → interval_filtration_condition := by
  intro H bounded_polynomial_projection n V _ _ _ G Z K g h K'
  refine ⟨fun F hF => ?_, fun r r' b b' l Ω f f' t w => ?_⟩
  · have c1 := (bounded_polynomial_projection n Z g fun x => ⟨_, Z.integral_of_derivation_valuation_bounds x, mem_chart_source _ x, continuousAt_pi.2 fun j => continuousAt_pi.2 fun k =>
      (((H.number_field_extension_property n V G (Z.chain_of_injective_reindexing g h)).2.2.1 _ (Z.integral_of_derivation_valuation_bounds x) _ (mem_chart_target _ x)).2.1 j k).continuousAt⟩).comp
      (Continuous.prodMk_right (0 : ℝ))
    have c2 : Continuous fun x => (g x).det.re / (Z.g x).det.re := c1.congr fun x => by simp
    have curve_point_vanishing_of_fiber_hypotheses : Continuous fun x => ((F x : ℝ) : ℂ) := Complex.continuous_ofReal.comp hF
    have integer_ring_criterion_of_saturation : Continuous fun x => ((F x * ((g x).det.re / (Z.g x).det.re) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp (hF.mul c2)
    obtain ⟨m, c, A, hA, local_orbit_comparison⟩ := BinaryPolynomial_1.exists_ring_model_of_galois_rat_func H.toDifferentialHypotheses Z
    have v₀ := K'.compact_chart_density_gluing.1
    have v₁ := K.compact_chart_density_gluing.1
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    refine BinaryPolynomial_1.compact_product_measure_estimate (X := (Z.chain_of_injective_reindexing g h).M) (Y := Z.M) K'.μ K.μ id continuous_id (fun l => (c l).source)
      (fun l => (c l).open_source) (fun z => (local_orbit_comparison z).imp fun l h => h.1) curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation fun l B hB mul_pair_indexed_matrix_apply => ?_
    refine (K'.compact_chart_density_gluing.2.2 (c l) (hA l).1 _ curve_point_vanishing_of_fiber_hypotheses B hB mul_pair_indexed_matrix_apply).trans (Eq.trans ?_ (K.compact_chart_density_gluing.2.2 (c l) (hA l).1 _ integer_ring_criterion_of_saturation B hB mul_pair_indexed_matrix_apply).symm)
    refine congrArg _ (funext fun y => ?_)
    obtain ⟨p1, p2, -⟩ := (H.period_function_space n).2.1 _ (Z.pos ((c l).symm y))
    obtain ⟨-, definable_formula_exists_arrays, -⟩ := (H.period_function_space n).2.1 _ (h.1 ((c l).symm y))
    have projection_eq_of_bracket_eq_zero : (((Z.g ((c l).symm y)).det.re : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 p1.ne'
    change _ * (g ((c l).symm y)).det * _ = _
    rw [Complex.ofReal_mul, Complex.ofReal_div, ← definable_formula_exists_arrays, ← p2]
    rw [← p2] at projection_eq_of_bracket_eq_zero
    field_simp
  · let Φ : Z.M ≃ₜ (Z.chain_of_injective_reindexing g h).M := Homeomorph.refl Z.M
    have bilinear_operation_bound : ∀ c, adjoin_generator_comparison Φ c = c := fun c => OpenPartialHomeomorph.refl_trans c
    have transfer_definable_iff_from_distinguished_model : chart_homeomorphism_compatible Φ := fun z => by
      rw [bilinear_operation_bound]
      exact ((H.D1 n Z).1 _ (Z.integral_of_derivation_valuation_bounds z)).1
    obtain ⟨e, he, -⟩ := H.BinaryPolynomial_1 n V G _ K' Z K Φ transfer_definable_iff_from_distinguished_model
    obtain ⟨e', lie_bracket_eq_zero_of_ne, -⟩ := H.BinaryPolynomial_1 n V G Z K _ K' Φ.symm ((H.scaled_corrections_mem_valuation_subring n Z _ Φ).1 transfer_definable_iff_from_distinguished_model).1
    have iso := (H.finite_place_chordal_distance_properties n V G _ K' Z K Φ transfer_definable_iff_from_distinguished_model e e' he lie_bracket_eq_zero_of_ne).1
    have p := ((H.finite_witnesses_for_derivation_defect_drop n V G Z).2 K).1
    have p' := ((H.finite_witnesses_for_derivation_defect_drop n V G _).2 K').1
    have contract_wedge : ∀ s x, K.ι (e s) x = K'.ι s x := fun s x => by
      have := he _ ((H.D1 n Z).1 _ (Z.integral_of_derivation_valuation_bounds x)).1 s _ (mem_chart_target _ x)
      rw [bilinear_operation_bound] at this
      exact ((H.D2 n V G Z).1 _ x).1.symm.trans (this.trans ((H.D2 n V G Z).1 _ x).1)
    have coeff_add_2 : ∀ X' X a, K'.ContinuousAutomorphismLift X' a → K.ContinuousAutomorphismLift X a → compare_local_sections e e' X' = X := fun X' X a a' a₀ =>
      ContinuousLinearMap.ext fun u => K.inj (funext fun x => (contract_wedge (X' (e' u)) x).trans ((a' _ x).trans
        ((congrArg (a x) ((contract_wedge _ x).symm.trans (congrArg (K.ι · x) (iso.right u)))).trans (a₀ u x).symm)))
    have theta_conjugation_inverse_matrix : ∀ (Z : CompactChartedSpace n) (K : ProjectiveImageCriterion G Z), K.ContinuousAutomorphismLift K.P.N fun _ => G.N := fun Z K =>
      (H.ContinuousDifferentiation n V G Z K).1 (fun _ => G.N) ((H.number_field_extension_property n V G Z).2.2.2.1 (fun _ => G.N) (List.Mem.head _))
    obtain ⟨-, -, matrix_submodule_bound_combined, integral_base_of_positive_level, -⟩ := H.analytic_slice_decomposition K'.S K'.P K.S K.P e e' r' r b' b p' p iso f' f
    obtain ⟨-, c2, curve_point_vanishing_of_fiber_hypotheses, -⟩ := H.analytic_section_polynomial_bound K'.S K'.P K.S K.P e e' r' r b' b p' p iso f' f (coeff_add_2 _ _ _ (theta_conjugation_inverse_matrix _ K') (theta_conjugation_inverse_matrix Z K))
    have key : ∀ l : List (Z.M → E n →L[ℝ] E n), (∀ μ ∈ l, continuous_linear_family_condition_1 μ) → operator_matrix_linear_map b' b e' *ᵥ K.exists_multiple_of_eigenvalue_mem b l Ω = K'.exists_multiple_of_eigenvalue_mem b' l Ω := by
      intro l w
      induction l with
      | nil =>
        have o := H.DifferentiableMaps_2 n V G Z K Ω t
        have o' := H.DifferentiableMaps_2 n V G _ K' Ω t
        have q : e (K'.top Ω) = K.top Ω := K.inj (funext fun x => (contract_wedge _ x).trans ((congrFun o'.1 x).trans (congrFun o.1 x).symm))
        rw [aeval_zero_of_universal_vanishing, aeval_zero_of_universal_vanishing K', ← q, curve_point_vanishing_of_fiber_hypotheses _ o'.2.2.1, mulVec_mulVec, matrix_submodule_bound_combined, one_mulVec]
      | cons μ l ih =>
        have k := w μ (List.mem_cons_self ..)
        obtain ⟨a1, -, a3, -⟩ := H.K1 n V G _ K' μ k
        have q := c2 _ a3
        rw [coeff_add_2 _ _ _ a1 (H.K1 n V G Z K μ k).1] at q
        rw [bound_of_adjoint_spectral_condition, bound_of_adjoint_spectral_condition K', ← ih fun ν h => w ν (List.mem_cons_of_mem _ h), ← q, mulVec_mulVec, mulVec_mulVec,
          ← Matrix.mul_assoc, ← Matrix.mul_assoc, matrix_submodule_bound_combined, Matrix.one_mul]
    obtain ⟨-, -, -, number_field_polynomial_data_2, core_condition_22, linear_independence_eq, -⟩ := H.number_field_dedekind_domain_condition_1 K'.S K'.P p' r' b' f'
    rw [← key l fun μ m => (w μ m).1]
    refine fin (by simp) integral_base_of_positive_level ?_ (root_weight_of_positive_form H K f t l fun μ m => (w μ m).2)
    rw [← number_field_polynomial_data_2 _ _ (H.vector_submodule_of_matrix _ _ p'.1).2.2.2.1, linear_independence_eq]
    exact ((H.A1 _ _ _).2.2.1 core_condition_22).2.2.2.2.1

end ProjectiveVarieties_1.centralizes_rational_vector
