import P.PrimeQuotientSubstitutionRelations_M15267
import P.LeExpandedBoundOfLevelLe_M87340
import P.LocalCongruenceOfIntertwining_M77392

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
namespace PolynomialMethods.AdjointGeneratingTriple.ArithmeticCoordinates_1
open finite_scale_index PolynomialMethods.K Matrix MvPolynomial
open polynomial_differentiation_condition_1.J (filtered_section_inf field_tower_polynomial_criterion)
variable {D : IsHypersurfacePresentation} {κ : Type} [Fintype κ] {F : ℕ → ℕ} {M w r j k R B Z : ℕ} (lv : finite_scale_index.F.CanonicalHeights_1) (bounded_aeval_int : absolute_value_hypothesis) (it : RationalBoxApproximation.intermediate_field_valuation_bound_6) (ho : RationalBoxApproximation.analytic_differential_condition_7)

theorem uniform_lie_comparison (g : GradedFractionGenerators F) (h : k ≤ A 1 B) : k ≤ F B := h.trans ((stage_bound_mono_1 (by omega) B).trans (g.le B))
theorem reindex_sigma_of_admissible (g : GradedFractionGenerators F) (s : HeightGrowthBounds D B) (m : Ari_100 M B) : M ^ D.n ^ 2 ≤ F B :=
  have : ScaleDominates (det_102 s.1) M 0 := ⟨m.2.2⟩
  have : ScaleDominates (det_102 s.1) D.n 0 := ⟨s.2.1.1⟩
  uniform_lie_comparison g (bound_of_contains_special_linear s.1 _)
include lv
theorem torsion_vanishing_of_degree_bound (g : GradedFractionGenerators F) (q : FilteredSectionBounds F D R) (b : R ≤ B) (m : Ari_100 M B) (l : k ≤ F B) {u} (h : D.OrthogonalTripotentDecomposition M k u) :
    (∀ y, FilteredCoefficientConditions D (F (F B)) y → u y = 0) → ∀ y ∈ D.X, u y = 0 :=
  q.torsion_vanishing_of_degree_bound (F B) (b.trans (indicator_transform_le_smul g B)) _ k l u (signed_level_realization_mono (field_tower_polynomial_criterion lv m.1) (reindex_sigma_of_admissible g (height_growth_bounds_mono q.sd b) m)) (filtered_section_inf h)
include bounded_aeval_int it ho
theorem differential_height_decomposition {η : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {f : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒞 : complex_coordinate_condition D.n ℝ → Prop} (p : 0 < M) (z : ContainsSpecialLinear_1 Z)
    (l : r ≤ Z ∧ j ≤ Z ∧ Fintype.card κ ≤ Z) (W : RationalBoxApproximation.DifferentialHeightData D M η w) (m : ∀ i, D.OrthogonalTripotentDecomposition M (w * j) (f · i)) (d : auxiliary_matrix_minor D (w * j) f)
    (s : ∀ k ≤ w * j + w * j, ∀ u, D.OrthogonalTripotentDecomposition M k u → (∀ y, 𝒞 y → u y = 0) → ∀ y ∈ D.X, u y = 0)
    (v : ∀ y, 𝒞 y → y ∈ D.X ∧ EventuallyRingHom Z (η y) ∧ EventuallyRingHom Z (f y)) : complex_coordinate_families_condition D (is_dependent_over_set (A 4 Z)) j η f := by
  classical
  obtain ⟨y₀, c₀⟩ : ∃ y, 𝒞 y := by_contra fun n => one_ne_zero (s 0 (Nat.zero_le _) (fun _ => 1) ⟨RationalBoxApproximation.constant_mem_dyadic_bound 1, fun _ _ _ _ => by simp⟩
    (fun y c => absurd ⟨y, c⟩ n) _ (mem_connectedComponentIn D.mem))
  obtain ⟨i₀, n₀⟩ := Function.ne_iff.1 (v y₀ c₀).2.2.1
  choose σ h_loc_2974 σ1 using fun y : {y // 𝒞 y} => (v y y.2).2.1.2
  choose τ h_lt_532 h_le_5033 using fun y : {y // 𝒞 y} => (v y y.2).2.2.2
  choose P scaled_corrections_mem_valuation_subring BinaryPolynomial_1 using fun i => (W.2 j _).1 (m i)
  obtain ⟨x, hx⟩ : ∃ x : {y // 𝒞 y} → Fin r → ℂ, ∀ y, x y = fun i => σ y * η y i := ⟨_, fun _ => rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : {y // 𝒞 y} → κ → ℂ, ∀ y i, u y i = τ y * f y i := ⟨_, fun _ _ => rfl⟩
  have : ScaleDominates (det_102 z) r 0 := ⟨l.1⟩
  have : ScaleDominates (det_102 z) j 0 := ⟨l.2.1⟩
  have : ScaleDominates (det_102 z) (Fintype.card κ) 0 := ⟨l.2.2⟩
  have : ∀ y, BoundedProjectionData ℂ (det_102 z) (x y) 0 := fun y => ⟨fun i => by rw [hx]; exact σ1 y i.1⟩
  have : ∀ y i, BoundedProjectionData ℂ (det_102 z) (u y i) 0 := fun y i => ⟨fun _ => by rw [hu]; exact h_le_5033 y i⟩
  have bounded_polynomial_projection : bounded_automorphy_condition (A 1 Z) fun c : Unit × (κ → MonomialPhaseOperator (Fin r) j → ℂ) =>
      (∀ i (μ : {μ : MonomialPhaseOperator (Fin r) j // Finsupp.weight 1 (local_congruence_of_intertwining μ) ≠ j}), c.2 i μ.1 = 0) ∧
      (∀ y i i', eval (x y) (valuation_bound_polynomial_eval (c.2 i)) * u y i' = eval (x y) (valuation_bound_polynomial_eval (c.2 i')) * u y i) ∧ eval (x ⟨y₀, c₀⟩) (valuation_bound_polynomial_eval (c.2 i₀)) ≠ 0 := bounded_relation_estimate z
  have cc : smooth_transition_chain_rule ℂ (κ → MonomialPhaseOperator (Fin r) j → ℂ) ≤ A 1 Z := bound_of_contains_special_linear z _
  have e0 : ∀ y i, eval (x y) (valuation_bound_polynomial_eval fun μ : MonomialPhaseOperator (Fin r) j => (P i).coeff (local_congruence_of_intertwining μ)) = σ y ^ j * f y i := fun y i => by
    rw [reconstruct_from_coefficients (scaled_corrections_mem_valuation_subring i).totalDegree_le, hx, hom (scaled_corrections_mem_valuation_subring i), ← BinaryPolynomial_1 i y (v y y.2).1]
  obtain ⟨c, ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩, integer_ring_criterion_of_saturation⟩ := (box_parametrization_principle.polynomial_methods_valuation_extension_principle Unit _ (A 1 Z) ((coordinate_row_pairing z).definable_vector_combination 1) (Nat.zero_le _) cc _ bounded_polynomial_projection () () (fun i μ => (P i).coeff (local_congruence_of_intertwining μ))
    ⟨fun i μ => by_contra fun n => μ.2 (scaled_corrections_mem_valuation_subring i n), fun y i i' => by simp only [e0, hu]; ring,
      (e0 _ _).trans_ne (mul_ne_zero (pow_ne_zero _ (h_loc_2974 _)) n₀)⟩).1
  rw [scale_add] at integer_ring_criterion_of_saturation
  have al : dependent_automorphy_entries ℂ (A 1 (A 3 Z)) c := box_parametrization_principle.weighted_vanishing_transfer.1 Unit _ _ ((coordinate_row_pairing z).definable_vector_combination 3) (Nat.zero_le _) (cc.trans (stage_bound_mono_1 (by omega) Z)) _ _ (·.elim) integer_ring_criterion_of_saturation
  rw [scale_add] at al
  have hm : ∀ i, (valuation_bound_polynomial_eval (c i)).IsHomogeneous j := fun i μ n => by
    obtain ⟨μ, rfl⟩ : μ ∈ Set.range local_congruence_of_intertwining := by_contra fun q => n (coeff_zero_of_not_mem_range _ q)
    exact by_contra fun q => n ((coeff_bounded_polynomial_eval _ _).trans (c1 i ⟨μ, q⟩))
  have fa := fun i => (W.2 j fun y => eval (η y) (valuation_bound_polynomial_eval (c i))).2 ⟨_, hm i, fun _ _ => rfl⟩
  obtain ⟨t, ht⟩ := auxiliary_minor_relation lv bounded_aeval_int it ho (a := fun y i => eval (η y) (valuation_bound_polynomial_eval (c i))) (field_tower_polynomial_criterion lv p) (fun i => ⟨filtered_section_inf (fa i), filtered_section_inf (m i)⟩) d
    fun y q i i' => sub_eq_zero.1 (s _ le_rfl (fun y => eval (η y) (valuation_bound_polynomial_eval (c i)) * f y i' - eval (η y) (valuation_bound_polynomial_eval (c i')) * f y i)
      ⟨(RationalBoxApproximation.dyadic_quadratic_valuation_bound D).sub_mem ((RationalBoxApproximation.dyadic_quadratic_valuation_bound D).mul_mem (fa i).1 (m i').1) ((RationalBoxApproximation.dyadic_quadratic_valuation_bound D).mul_mem (fa i').1 (m i).1), fun γ g y q =>
        (congrArg₂ (· - ·) (congrArg₂ (· * ·) ((fa i).2 γ g y q) ((m i').2 γ g y q))
          (congrArg₂ (· * ·) ((fa i').2 γ g y q) ((m i).2 γ g y q))).trans (by ring)⟩ (fun y e => by
        have := c2 ⟨y, e⟩ i i'
        simp only [hx, hom (hm _), hu] at this
        exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero j (h_loc_2974 ⟨y, e⟩)) (h_lt_532 ⟨y, e⟩)) (by linear_combination this)) y q)
  have t0 : t ≠ 0 := fun e => curve_point_vanishing_of_fiber_hypotheses (by
    simp only [hx, hom (hm _)]
    exact mul_eq_zero_of_right _ ((congrFun (ht y₀ (v y₀ c₀).1) i₀).trans (mul_eq_zero_of_left e _)))
  exact ⟨t⁻¹, fun i => valuation_bound_polynomial_eval (c i), inv_ne_zero t0, fun i => ⟨hm i, (zero_free_polydisc_of_coeff_bounds (fun μ => al (i, μ, ())) ((bound_of_contains_special_linear z _).trans (stage_bound_mono_1 (by omega) Z))).2,
    fun y q => (eq_inv_mul_iff_mul_eq₀ t0).2 (congrFun (ht y q) i).symm⟩⟩
theorem fiberwise_minor_estimate (g : GradedFractionGenerators F) : polynomial_spectrum_condition F := fun D R q B b M w r η j κ _ f m l u v exists_valuation_comparison_family d v' => by
  have z : ContainsSpecialLinear_1 B := le_trans q.sd.1 b
  have a : B ≤ F (F B) := (indicator_transform_le_smul g _).trans (indicator_transform_le_smul g _)
  have a' := a.trans (indicator_transform_le_smul g _)
  have : ScaleDominates (det_102 z) w 0 := ⟨le_trans (by omega) l⟩
  have : ScaleDominates (det_102 z) j 0 := ⟨le_trans (by omega) l⟩
  exact (differential_height_decomposition lv bounded_aeval_int it ho m.1 (le_trans z a') (by omega) u.2 exists_valuation_comparison_family d (fun k e _ => torsion_vanishing_of_degree_bound lv g q b m (e.trans (uniform_lie_comparison g (bound_of_contains_special_linear z _))))
    fun y c => ⟨c.1.1, v _ a y c, v' _ a y c⟩).mono fun _ h =>
      is_dependent_over_set_mono h (((stage_bound_mono_1 (by omega) _).trans (g.le _)).trans (map_mul_eq_trace_mul g (j := 4) (k := 9) (by omega) B))

end PolynomialMethods.AdjointGeneratingTriple.ArithmeticCoordinates_1
