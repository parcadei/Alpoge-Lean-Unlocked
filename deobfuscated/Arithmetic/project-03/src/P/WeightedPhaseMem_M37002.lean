module
public import P.BoundedResidueCoordinatesUnique_M47451
public import P.RingMapCompCompatible_M98814
public import P.SectionEvaluationFamily_M31654
public import P.ExistsUniformLocalFrameExponent_M53442
public import P.IndicatorOfGenerateFrom_M34917

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {Ω : Type} {F K : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] [∀ o, Field (K o)]
  [∀ o, Algebra (F o) (K o)] {J : Ω → ℝ} {x y : ∀ o, K o} {κ : Type} {n m : ℕ} {L : FiberLineRelation κ (compatible_sections_subring F J)}
  {η : ∀ o, Frame (F o) (K o)}

open compatible_sections_subring


private theorem trace_congr_intermediate_field_3 {k K : Type} [Field k] [Field K] [Algebra k K]
    {M M' : IntermediateField k K} (e : M = M') (v : K) :
    algebraMap M K (Algebra.trace M K v) = algebraMap M' K (Algebra.trace M' K v) := by
  subst e
  rfl

private theorem aeval_eq_affine_parameter {k K : Type} [Field k] [Field K] [Algebra k K] {L' : FiberLineRelation κ k}
    (hL : L'.PolynomialUnitConditions n m) (x₀ : K) : aeval x₀ L'.π = aeval (L'.exists_geometric_bound_of_generators x₀) (C L'.ρ * X + C L'.b) := by
  have h : L'.exists_geometric_bound_of_generators x₀ = algebraMap k K L'.element_1 * (aeval x₀ L'.π - algebraMap k K L'.b) := by
    rw [FiberLineRelation.exists_geometric_bound_of_generators, FiberLineRelation.one_or_variable_of_coordinate, map_mul, map_sub, aeval_C, aeval_C]
  rw [map_add, map_mul, aeval_C, aeval_C, aeval_X, h, ← mul_assoc, ← map_mul, hL.unit, map_one, one_mul,
    sub_add_cancel]

private theorem trace_at_geometric_parameter {k K : Type} [Field k] [Field K] [Algebra k K] {L' : FiberLineRelation κ k}
    {x₀ y₀ : K} (hL : L'.PolynomialUnitConditions n m) (hn : 0 < n) (hm : 0 < m) (h : PlaneFunctionFieldPresentation x₀ y₀ L'.G) (P : k[X][Y])
    {T : K} (hT : T = L'.exists_geometric_bound_of_generators x₀) :
    Algebra.trace k⟮T⟯ K (aevalAeval x₀ y₀ P) =
      aeval (AdjoinSimple.gen k T) ((bivariate_auxiliary_univariate_polynomial n m L'.G L'.π P).comp (C L'.ρ * X + C L'.b)) := by
  apply (algebraMap k⟮T⟯ K).injective
  rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen, aeval_comp]
  subst hT
  rw [← aeval_eq_affine_parameter hL x₀, ← h.trace_aeval_eq_aeval_trace hL.generator_polynomial_condition hn hm hL.projection_polynomial_condition]
  exact trace_congr_intermediate_field_3 (hL.coordinate_field_eq_of_enumeration x₀) _

private theorem adjoin_polynomial_of_generator {k K : Type} [Field k] [Field K] [Algebra k K] {L' : FiberLineRelation κ k}
    {x₀ y₀ : K} (hL : L'.PolynomialUnitConditions n m) (hn : 0 < n) (hm : 0 < m) (h : PlaneFunctionFieldPresentation x₀ y₀ L'.G) (P : k[X][Y])
    {ζ : Frame k K} (hζ : ζ.T = L'.exists_geometric_bound_of_generators x₀) :
    ζ.polynomial_of_adjoin_element (aevalAeval x₀ y₀ P) = (bivariate_auxiliary_univariate_polynomial n m L'.G L'.π P).comp (C L'.ρ * X + C L'.b) :=
  Frame.polynomial_of_trace_eq_aeval (trace_at_geometric_parameter hL hn hm h P hζ)

private theorem trace_eq_aeval_adjoin_polynomial {k K : Type} [Field k] [Field K] [Algebra k K] {ζ : Frame k K} {T : K}
    (hζ : ζ.T = T) {w : K} (hw : ζ.plane_parametrization_condition w) :
    Algebra.trace k⟮T⟯ K w = aeval (AdjoinSimple.gen k T) (ζ.polynomial_of_adjoin_element w) := by
  subst hζ
  exact hw.trace_power_specialization

private theorem polynomial_specialization_at_place (o : Ω) (p : (compatible_sections_subring F J)[X]) :
    aevalAeval (x o) (y o) ((C (p.comp L.one_or_variable_of_coordinate)).map (mapRingHom (value_1 o))) =
      aeval ((L.map_abelian_variety_points (value_1 o)).exists_geometric_bound_of_generators (x o)) (p.map (value_1 o)) := by
  rw [map_C, coe_mapRingHom, aevalAeval_C, Polynomial.map_comp, aeval_comp, ← FiberLineRelation.indexed_relation_polynomial_map]
  rfl

private theorem regular_pair_subring_representation (hn : 0 < n) (hm : 0 < m) (hL : L.PolynomialUnitConditions n m)
    (hxy : ∀ o, PlaneFunctionFieldPresentation (x o) (y o) (L.map_abelian_variety_points (value_1 o)).G)
    (hη : ∀ o, (η o).T = (L.map_abelian_variety_points (value_1 o)).exists_geometric_bound_of_generators (x o)) {u : ∀ o, K o} (hu : u ∈ pair_generated_subring F J x y)
    (hreg : ∀ o, (η o).plane_parametrization_condition (u o)) :
    ∃ q : (compatible_sections_subring F J)[X], ∀ o, q.map (value_1 o) = (η o).polynomial_of_adjoin_element (u o) := by
  obtain ⟨P, Q, hPQ⟩ := hu
  obtain ⟨U, D, hD, W, hW⟩ := compatible_plane_presentation hn hm (G := L.G) hL.generator_polynomial_condition hxy hL.projection_polynomial_condition (b := L.b) hL.unit Q
    fun o => (hPQ o).1
  refine exists_local_quotient_1 D ((bivariate_auxiliary_univariate_polynomial n m L.G L.π (P * U)).comp (C L.ρ * X + C L.b)) hD _ fun o => ?_
  have hG : aevalAeval (x o) (y o) (L.G.map (mapRingHom (value_1 o))) = 0 := (hxy o).aeval_eq_zero
  have h_loc_24503 := congrArg (fun p => aevalAeval (x o) (y o) (p.map (mapRingHom (value_1 o)))) hW
  simp only [Polynomial.map_sub, Polynomial.map_mul, map_sub, map_mul, hG, zero_mul] at h_loc_24503
  rw [show C L.element_1 * (L.π - C L.b) = L.one_or_variable_of_coordinate from rfl, polynomial_specialization_at_place, sub_eq_zero] at h_loc_24503
  have hmul : aeval ((η o).T) (D.map (value_1 o)) * u o =
      aevalAeval (x o) (y o) ((P * U).map (mapRingHom (value_1 o))) := by
    have h2 := (hPQ o).2
    rw [eval_section_eq_aeval_aeval, eval_section_eq_aeval_aeval] at h2
    rw [hη o, ← h_loc_24503, Polynomial.map_mul, map_mul, ← h2]
    ring
  have trace_bound_of_entry_bounds := Frame.polynomial_of_aeval_mul (hreg o) (D.map (value_1 o))
  rw [hmul, adjoin_polynomial_of_generator (hL.map (value_1 o)) hn hm (hxy o) _ (hη o)] at trace_bound_of_entry_bounds
  rw [mul_comm, ← trace_bound_of_entry_bounds, Polynomial.map_comp, ← map_adjoin_polynomial (value_1 o) hm hL.generator_polynomial_condition.monic_of_monic_specializations hL.projection_polynomial_condition]
  simp [FiberLineRelation.map_abelian_variety_points]

theorem pair_generated_subring_estimate (hn : 0 < n) (hm : 0 < m) (hL : L.PolynomialUnitConditions n m)
    (hxy : ∀ o, PlaneFunctionFieldPresentation (x o) (y o) (L.map_abelian_variety_points (value_1 o)).G)
    (hη : ∀ o, (η o).T = (L.map_abelian_variety_points (value_1 o)).exists_geometric_bound_of_generators (x o)) {u : ∀ o, K o} (hu : u ∈ pair_generated_subring F J x y)
    (hreg : ∀ o, (η o).plane_parametrization_condition (u o)) (i : ℕ) :
    (fun o => ((η o).polynomial_of_adjoin_element (u o)).coeff i) ∈ compatible_sections_subring F J := by
  obtain ⟨q, hq⟩ := regular_pair_subring_representation hn hm hL hxy hη hu hreg
  simp_rw [← hq, coeff_map, point_value_eq_map_aeval]
  exact (q.coeff i).2

private theorem curve_cover_derivation_estimate (hn : 0 < n) (hm : 0 < m) (hL : L.PolynomialUnitConditions n m)
    (hxy : ∀ o, PlaneFunctionFieldPresentation (x o) (y o) (L.map_abelian_variety_points (value_1 o)).G)
    (hη : ∀ o, (η o).T = (L.map_abelian_variety_points (value_1 o)).exists_geometric_bound_of_generators (x o)) (o : Ω) : (η o).residue_degree_eq_finrank_of_surjective = n * m := by
  rw [Frame.residue_degree_eq_finrank_of_surjective, hη o]
  exact (hL.map (value_1 o)).finrank_eq_product_of_presentation hn hm (hxy o)

theorem bounded_pair_subring_representation (hn : 0 < n) (hm : 0 < m) (hL : L.PolynomialUnitConditions n m)
    (hxy : ∀ o, PlaneFunctionFieldPresentation (x o) (y o) (L.map_abelian_variety_points (value_1 o)).G)
    (hη : ∀ o, (η o).T = (L.map_abelian_variety_points (value_1 o)).exists_geometric_bound_of_generators (x o)) {u : ∀ o, K o} (hu : u ∈ pair_generated_subring F J x y)
    {D : ℕ} (hreg : ∀ o, (η o).local_value_condition D (u o)) :
    ∃ χ : (compatible_sections_subring F J)[X][Y], ∀ o, χ.map (mapRingHom (value_1 o)) = (η o).adjoin_relation_polynomial (u o) := by
  have exists_weighted_homogeneous_monic_relation := curve_cover_derivation_estimate hn hm hL hxy hη
  have hc := Frame.uniform_residue_degree_criterion η exists_weighted_homogeneous_monic_relation (fun o => (hreg o).1) fun j _ i =>
    pair_generated_subring_estimate hn hm hL hxy hη (pow_mem hu (j + 1)) (fun o => (hreg o).1.pow _) i
  obtain ⟨χ, -, -, hχ⟩ := exists_polynomial_of_compatible_coefficients (fun o => (η o).adjoin_relation_polynomial (u o)) (n * m * (D + 1))
    (fun o => by
      rw [Frame.adjoin_relation_nat_degree, exists_weighted_homogeneous_monic_relation o]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos D))
    (fun o j => ((hreg o).nat_degree_relation_coeff_le j).trans (by
      rw [exists_weighted_homogeneous_monic_relation o]
      exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.le_succ D)))
    fun i j => hc i j
  exact ⟨χ, hχ⟩

private theorem weighted_phase_mem (c : κ) :
    (fun o => (L.map_abelian_variety_points (value_1 o)).value_1 (x o) (y o) c) ∈ pair_generated_subring F J x y := by
  have h : (fun o => (L.map_abelian_variety_points (value_1 o)).value_1 (x o) (y o) c) = fun o =>
      eval_section_pair x y o (L.num c) / eval_section_pair x y o (C (L.D.comp L.one_or_variable_of_coordinate)) ^ L.wt c := by
    funext o
    rw [eval_section_eq_aeval_aeval, eval_section_eq_aeval_aeval, polynomial_specialization_at_place]
    rfl
  rw [h]
  exact pair_generated_subring.local_integrality_bound (pair_generated_subring.eval_mem_of_sup_inf_closed _) (pow_mem (pair_generated_subring.eval_mem_of_sup_inf_closed _) _)

theorem parameter_eq_specialized_coordinate [Fintype κ] (N : ℕ) (hn : 0 < n) (hm : 0 < m) (hL : L.PolynomialUnitConditions n m)
    (hxy : ∀ o, PlaneFunctionFieldPresentation (x o) (y o) (L.map_abelian_variety_points (value_1 o)).G) (hD : ∀ o, (L.map_abelian_variety_points (value_1 o)).D ≠ 0)
    (hη : ∀ o, (η o).T = (L.map_abelian_variety_points (value_1 o)).exists_geometric_bound_of_generators (x o)) {D : ℕ}
    (hreg : ∀ o c, (η o).local_value_condition D ((L.map_abelian_variety_points (value_1 o)).value_1 (x o) (y o) c)) :
    ∃ t : AdjoinedPolynomialFamily κ N (compatible_sections_subring F J), ∀ o, (t.map_abelian_variety_points (value_1 o)).MonicRelationCertificate (L.map_abelian_variety_points (value_1 o)) n m ∧
      (∀ c, (t.map_abelian_variety_points (value_1 o)).χ c = (η o).adjoin_relation_polynomial ((L.map_abelian_variety_points (value_1 o)).value_1 (x o) (y o) c)) ∧
      ∀ γ, (t.map_abelian_variety_points (value_1 o)).τ γ =
        (η o).polynomial_of_adjoin_element (∏ c, (L.map_abelian_variety_points (value_1 o)).value_1 (x o) (y o) c ^ (γ c : ℕ)) := by
  choose χ hχ using fun c => bounded_pair_subring_representation hn hm hL hxy hη (weighted_phase_mem c) fun o => hreg o c
  have hmem : ∀ γ : κ → Fin N, (fun o => ∏ c, (L.map_abelian_variety_points (value_1 o)).value_1 (x o) (y o) c ^ (γ c : ℕ)) ∈
      pair_generated_subring F J x y := fun γ => by
    have h : (∏ c, (fun o => (L.map_abelian_variety_points (value_1 o)).value_1 (x o) (y o) c) ^ (γ c : ℕ)) ∈
        pair_generated_subring F J x y := prod_mem fun c _ => pow_mem (weighted_phase_mem c) _
    convert h using 1
    funext o
    simp [Finset.prod_apply]
  have height_bound_prod : ∀ (γ : κ → Fin N) o,
      (η o).plane_parametrization_condition (∏ c, (L.map_abelian_variety_points (value_1 o)).value_1 (x o) (y o) c ^ (γ c : ℕ)) := fun γ o =>
    IsIntegral.prod _ fun c _ => ((hreg o c).1).pow _
  choose τ hτ using fun γ : κ → Fin N => regular_pair_subring_representation hn hm hL hxy hη (hmem γ) (height_bound_prod γ)
  have exists_weighted_homogeneous_monic_relation := curve_cover_derivation_estimate hn hm hL hxy hη
  refine ⟨⟨χ, τ⟩, fun o => ⟨?_, fun c => hχ c o, fun γ => hτ γ o⟩⟩
  have h_monic_17 : ∀ c, coeff_eq_one_and_nat_degree_le (n * m) ((η o).adjoin_relation_polynomial ((L.map_abelian_variety_points (value_1 o)).value_1 (x o) (y o) c)) := fun c =>
    degree_condition_of_monic (Frame.adjoin_relation_monic _) (by rw [Frame.adjoin_relation_nat_degree, exists_weighted_homogeneous_monic_relation o])
  refine (AdjoinedPolynomialFamily.polynomial_trace_realization (hL.map (value_1 o)) hn hm (hxy o) (hD o)).2
    ⟨fun c => ?_, fun c => ?_, fun γ => ?_⟩
  · show coeff_eq_one_and_nat_degree_le _ ((χ c).map (mapRingHom (value_1 o)))
    rw [hχ c o]
    exact h_monic_17 c
  · show aevalAeval _ _ ((χ c).map (mapRingHom (value_1 o))) = 0
    rw [hχ c o, ← hη o]
    exact (hreg o c).1.aeval_adjoin_relation_eq_zero
  · show _ = aeval _ ((τ γ).map (value_1 o))
    rw [hτ γ o]
    exact trace_eq_aeval_adjoin_polynomial (hη o) (height_bound_prod γ o)

end w_arith.scalar_extension_condition_1
