import P.AevalPreservesCongruence_M22433
import P.ExistsCombinedThetaData_M85176
import P.ExistsAlgEquivOfFixedValues_M48749

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.LocalPolynomialBounds
open finite_scale_index PolynomialMethods.K Matrix MvPolynomial Filter Topology
open SiegelGeometry (HomogeneousEliminationData)
open analytic_matrix_data (RationalAndLocalMatrixData ScaledLaurentMonomialData AnalyticParametrization analytic_coordinate_value)
open analytic_matrix_data.PolynomialExpansion_8 (relation_congr_on semilinear_relation_smul exists_level_multiple_for_transform)
open analytic_matrix_data.K (height_estimate_transform weight_action_mul variable_sub_one_mem finite_family_of_ordered_iso lift_satisfies_family_condition)
variable {D : IsHypersurfacePresentation} {K : ScaledLaurentMonomialData D} {c : RationalAndLocalMatrixData D} {F : ℕ → ℕ} {k a r s w d M R B Z : ℕ} {u u' θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ} {β β' : transform_compatible D.n ℚ}

theorem definable_coordinate_bounds (p : 0 < a) (t : ℂ) : ∀ᶠ z in 𝓝 t, z ^ a = t ^ a → z = t := by
  have f : ({z | z ^ a = t ^ a} \ {t}).Finite :=
    (Polynomial.nthRoots a (t ^ a)).finite_toSet.subset fun z h => (Polynomial.mem_nthRoots p).2 h.1
  filter_upwards [f.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl] with z h e
  exact by_contra fun n => h ⟨e, n⟩
theorem integral_field_realization_norm_of_coords (p : 0 < a) (x : Fin r → ℂ) : ‖x‖ ^ a ≤ ‖fun I : Fin a → Fin r => ∏ l, x (I l)‖ := by
  cases isEmpty_or_nonempty (Fin r)
  · rw [Subsingleton.elim x 0, norm_zero, zero_pow p.ne']; exact norm_nonneg _
  obtain ⟨i, e⟩ := Finite.exists_max fun i => ‖x i‖
  refine (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 e) a).trans
    (le_of_eq_of_le ?_ (norm_le_pi_norm _ fun _ => i))
  simp
theorem dependent_of_special_linear (z : 2 ≤ Z) : is_dependent_over_set Z Complex.I :=
  ⟨.X ^ 2 + .C 1, (Polynomial.monic_X_pow_add_C _ two_ne_zero).ne_zero, Polynomial.natDegree_X_pow_add_C.trans_le z, fun i => by
    rw [Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C, abs_le]; split_ifs <;> omega, by simp⟩
theorem eventually_ring_hom_prod (z : ContainsSpecialLinear_1 Z) (l : a ≤ Z) {x : Fin r → ℂ} (h : EventuallyRingHom Z x) : EventuallyRingHom (A 1 Z) fun I : Fin a → Fin r => ∏ l, x (I l) := by
  obtain ⟨n, t, t0, h⟩ := h
  obtain ⟨i, n⟩ := Function.ne_iff.1 n
  refine ⟨fun e => Finset.prod_ne_zero_iff.2 (fun _ _ => n) (congrFun e fun _ => i), t ^ a, pow_ne_zero _ t0, fun I => ?_⟩
  have := AckermannBounds_1.dependent_finset_prod_1 (s := Finset.univ) (f := fun l => t * x (I l)) (by simpa using l) fun l _ => h _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
  exact is_dependent_over_set_mono this (AckermannBounds_1.special_linear_small_rank z)
theorem homogeneous_elimination_of_map {x : Fin r → ℂ} {σ : ℂ ≃+* ℂ} (f : ThetaLevelHypotheses Z σ) (h : EventuallyRingHom Z x) : HomogeneousEliminationData (σ ∘ x) x :=
  let ⟨t, t0, h⟩ := h.2
  ⟨σ t / t, div_ne_zero ((map_ne_zero σ).2 t0) t0, funext fun i => show x i = σ t / t * σ (x i) by
    rw [div_mul_eq_mul_div, ← map_mul, f _ (h i), mul_div_cancel_left₀ _ t0]⟩
theorem exists_subst_hom_preserving_constant {σ : ℂ ≃+* ℂ} (z : ContainsSpecialLinear_1 Z) (l : r ≤ Z) (f : ThetaLevelHypotheses Z σ) (h : bounded_automorphy_condition Z fun p => ∃ y ∈ D.X, HomogeneousEliminationData (u y) p) : conjugate_coordinate_condition_1 σ u := fun y m =>
  have e := fun τ f => (box_parametrization_principle.uniform_points_of_dehomogenization_2 _ Z _ z ((Fintype.card_fin r).trans_le l) h).2.2 τ f _ ⟨y, m, 1, one_ne_zero, (one_smul _ _).symm⟩
  ⟨(e σ f).imp fun x ⟨a, t, t0, b⟩ => ⟨a, t⁻¹, inv_ne_zero t0, by rw [b, inv_smul_smul₀ t0]⟩,
    (e σ.symm fun v a => σ.symm_apply_eq.2 (f v a).symm).imp fun x ⟨a, t, t0, b⟩ => ⟨a, σ t, (map_ne_zero σ).2 t0,
      funext fun i => (σ.symm_apply_eq.1 (congrFun b i)).trans (map_mul σ _ _)⟩⟩
theorem den (h : IteratedIdealBounds Z β) (i j) : (β i j).den ∣ Z.factorial :=
  Nat.dvd_factorial (β i j).den_pos ((box_parametrization_principle.arithmetic_valuation_condition_holds Z _ (ValuedSubfields_1.dependent_map (Rat.castHom ℂ) (h i j))).2.2.2.2.2.2 _ rfl).1
theorem filtered_coefficients_mul_vec (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) (lie_compatible_arithmetic_action : finite_scale_index.F.continuous_polynomial_condition_36) (polynomial_continuity_condition_holds_1 : finite_scale_index.F.polynomial_continuity_condition_4) {y} (z : ContainsSpecialLinear_1 Z) (n : D.n ≤ Z) (h : D.OrderedFamilyIso D β) (q : IteratedIdealBounds Z β) (c : FilteredCoefficientConditions D Z y) :
    FilteredCoefficientConditions D (A 1 Z) (exists_positive_trace_ratio β *ᵥ y) := by
  obtain ⟨-, -, a, b, -⟩ := lie_compatible_arithmetic_action D D _ _ y h (L.lie_compatible_of_small_range (count_le_succ_height_mul_pi D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.mem_derivation_residue_set_top⟩).2.2.2.2.1)
  exact ⟨((polynomial_continuity_condition_holds_1 D).2.1 _ (h.2.2.2 y c.1.1)).2 ((congrArg (D.dyadic_quadratic_valuation_bound · _) b).trans (a.trans (((polynomial_continuity_condition_holds_1 D).2.1 y c.1.1).1 c.1))),
    ArithmeticCoordinates_1.aeval_preserves_congruence z n (fun x => ValuedSubfields_1.dependent_map (Rat.castHom ℝ) (q x.1 x.2.1)) c.2⟩
theorem auxiliary_minor_of_parametrization (m : 3 ∣ M) (b : AnalyticParametrization M k θ) : auxiliary_matrix_minor D k θ := ⟨b.2.1, fun j f h =>
  let ⟨_, p, e⟩ := b.2.2.2.2 j f (polynomial_differential_condition_15.K.orthogonal_decomposition_of_dvd h m)
  (ArithmeticCoordinates_1.hb p).imp fun _ h y hy => (congrArg _ (e y hy)).trans_le (h _)⟩
theorem auxiliary_minor_veronese (p : 0 < a) (h : auxiliary_matrix_minor D k u) : auxiliary_matrix_minor D (k * a * 1) (exists_veronese_factorization D a u) := ⟨mul_pos (mul_pos h.1 p) one_pos, fun j f m => by
  rw [mul_one, mul_assoc] at m
  obtain ⟨C, e⟩ := h.2 _ f m
  refine ⟨|C|, fun y hy => (e y hy).trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) (integral_field_realization_norm_of_coords p _) j⟩
theorem theta_transform_apply (y) : analytic_coordinate_value D β k θ y = fun i => (D.automorphy_factor_pow_ne_zero_and_continuous ((exists_positive_trace_ratio β).map Complex.ofReal) y ^ k)⁻¹ * θ (exists_positive_trace_ratio β *ᵥ y) i :=
  funext fun _ => div_eq_inv_mul _ _
theorem valuation_bound_weighted_family (g : GradedFractionGenerators F) (t : polynomial_spectrum_condition F^[3]) (q : FilteredSectionBounds F D R) (b : R ≤ B) (l : Ari_100 M B) {η : complex_coordinate_condition D.n ℝ → Fin s → ℂ} (e : w = k * a)
    (z : w + s + 1 + r ^ a ≤ B) (bs : AnalyticParametrization M w η) (v : Val F D B η) (exists_valuation_comparison_family : ∀ i, D.OrthogonalTripotentDecomposition M k (u · i)) (mollify_support_and_fderiv : auxiliary_matrix_minor D k u) (v' : Val F^[2] D B u) :
    complex_coordinate_families_condition D (is_dependent_over_set (F^[27] B)) 1 η (exists_veronese_factorization D a u) := by
  subst e
  have f : F ≤ F^[3] := map_mul_eq_trace_mul g (j := 1) (by omega)
  refine (t D R (q.mono f le_rfl) B b M _ _ η 1 _ _ l (by simpa using z) (base_point_free_section_bound bs) (v.mono f le_rfl) (fun I => ?_)
    (auxiliary_minor_veronese (Nat.pos_of_mul_pos_left bs.2.1) mollify_support_and_fderiv) fun B' b' y c => ?_).mono fun x h =>
      is_dependent_over_set_mono h (congrFun (Function.iterate_mul F 3 9) B).ge
  · have := polynomial_differential_condition_15.K.orthogonal_decomposition_mul Finset.univ (F := fun l y => u y (I l)) (a := fun _ => k) fun l _ => exists_valuation_comparison_family _
    rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm, ← mul_one (k * a)] at this
  have o : B ≤ F^[2] B' := le_trans b' (map_mul_eq_trace_mul g (j := 0) (by omega) B')
  exact (eventually_ring_hom_prod (le_trans q.sd.1 (b.trans o)) (le_trans ((Nat.le_mul_of_pos_left a mollify_support_and_fderiv.1).trans (by omega)) o) (v' B' b' y c)).mono
    ((ArithmeticCoordinates_1.uniform_lie_comparison g le_rfl).trans_eq (Function.iterate_succ_apply' F 2 B').symm)

section
variable (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property) (K) (h : D.OrderedFamilyIso D β) (h' : D.OrderedFamilyIso D β') (i : β * β' = 1) (a₁ : ∀ i j, (β i j).den ∣ d)
  (a₂ : ∀ i j, (β' i j).den ∣ d)
include cn hc ce K h h' i a₁ a₂
open finite_scale_index.L finite_scale_index.fib_100.int_102 in
theorem quartic_height_transform_bound {f} (m : D.OrthogonalTripotentDecomposition M k f) : D.OrthogonalTripotentDecomposition (M * (d * d)) k (analytic_matrix_data.height_estimate_of_quartic_duplication D (exists_positive_trace_ratio β) k f) := by
  refine ⟨analytic_matrix_data.K.automorphic_transform_mem cn hc ce K.toHomogeneousConePresentation (finite_family_of_ordered_iso h) m.1, fun γ g y hy => ?_⟩
  obtain ⟨δ, g', e⟩ := PolynomialMatrixSpaces.exists_alg_equiv_of_fixed_values h.2.2.1 ((Set.image_subset_iff.2 h.2.2.2).antisymm fun y m => ⟨_, h'.2.2.2 y m,
    show exists_positive_trace_ratio β *ᵥ exists_positive_trace_ratio β' *ᵥ y = y by rw [mulVec_mulVec, ← matrix_transform_mul_1, i, trace_ratio_one, one_mulVec]⟩) i (mul_eq_one_comm.1 i) a₁ a₂ g
  have : analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k (analytic_matrix_data.height_estimate_of_quartic_duplication D (exists_positive_trace_ratio β) k f) y = analytic_matrix_data.height_estimate_of_quartic_duplication D (exists_positive_trace_ratio β) k f y := by
    rw [height_estimate_transform, weight_action_mul cn _ (lift_satisfies_family_condition cn g) hy, ← e, ← weight_action_mul cn _ (finite_family_of_ordered_iso h) hy, ← height_estimate_transform]
    exact congrArg (· / _) (exists_level_multiple_for_transform cn m g' (h.2.2.2 y hy))
  exact ((div_eq_iff (pow_ne_zero k (analytic_on_complex_ball.P.valuation_subring_coordinate_criterion cn (holds_after_finite_extension.NaturalScalarFamilyCondition.admissible_of_mem_level g) hy).1)).1 this).trans (mul_comm _ _)
open finite_scale_index.L finite_scale_index.fib_100.int_102 in
theorem auxiliary_minor_transform (lv : finite_scale_index.F.CanonicalHeights_1) (dg : section_norm_le_const_mul_minor_pow) (p : 0 < d) (m : auxiliary_matrix_minor D k θ) : auxiliary_matrix_minor D k (analytic_coordinate_value D β k θ) := ⟨m.1, fun j f exists_valuation_comparison_family => by
  have i' := mul_eq_one_comm.1 i
  refine ((dg D k _ θ m).2 _ _ j _ (polynomial_differentiation_condition_1.J.field_tower_polynomial_criterion lv (by positivity)) (polynomial_differentiation_condition_1.J.filtered_section_inf (quartic_height_transform_bound K cn hc ce h' h i' a₂ a₁ exists_valuation_comparison_family))).imp fun C e y hy => ?_
  have e₁ : f y = analytic_matrix_data.height_estimate_of_quartic_duplication D (exists_positive_trace_ratio β) (k * j) (analytic_matrix_data.height_estimate_of_quartic_duplication D (exists_positive_trace_ratio β') (k * j) f) y := by
    rw [weight_action_mul cn _ (finite_family_of_ordered_iso h) hy, ← matrix_transform_mul_1, i', trace_ratio_one, variable_sub_one_mem cn hy]
  refine le_of_eq_of_le (congrArg _ (e₁.trans (div_eq_inv_mul _ _))) ?_
  rw [show analytic_coordinate_value D β k θ y = (D.automorphy_factor_pow_ne_zero_and_continuous ((exists_positive_trace_ratio β).map Complex.ofReal) y ^ k)⁻¹ • θ (exists_positive_trace_ratio β *ᵥ y) from theta_transform_apply y, norm_smul, mul_pow, norm_mul, pow_mul, ← inv_pow, norm_pow, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (e _ (h.2.2.2 y hy)) (by positivity)⟩
end

variable (jacobian_matrix_identity : analytic_matrix_data.analytic_continuity_condition_9)
include jacobian_matrix_identity
theorem invariant_eval_translate {t : ℂ} (h : K.theta_pair_condition c k u (t • u)) {P : MvPolynomial (Fin r) ℂ} (p : P.IsHomogeneous 1) (f : P.map (c.σ : ℂ →+* ℂ) = P) :
    K.J c k (fun y => eval (u y) P) (t • fun y => eval (u y) P) := by
  have := (jacobian_matrix_identity D K c).2.2.2.2.1 _ _ _ _ _ P h p
  rw [mul_one, f] at this
  exact relation_congr_on jacobian_matrix_identity this (fun _ _ => rfl) fun x _ => (ArithmeticCoordinates_1.hom p t (u x)).trans (by rw [pow_one]; rfl)
theorem coordinate_derivative_of_simple_root (it : analytic_matrix_data.analytic_differentiability_condition_5) {τ : ℂ} (p : 0 < a) (t0 : τ ≠ 0) (h : K.theta_pair_condition c k u u') (n : u c.y' ≠ 0) (ho : ∀ i, D.DifferentiablePointGerm (u · i))
    (v : K.theta_pair_condition c (k * a) (exists_veronese_factorization D a u) (τ • exists_veronese_factorization D a u)) : ∃ t : ℂ, t ≠ 0 ∧ K.theta_pair_condition c k u (t • u) := by
  obtain ⟨o, n⟩ := Function.ne_iff.1 n
  have m := c.ok.2.1
  have J := (jacobian_matrix_identity D K c).2.2.2.1
  have e : ∀ I, ∀ᶠ x in 𝓝[D.X] c.y', exists_veronese_factorization D a u' x I = τ * exists_veronese_factorization D a u x I := fun I => by
    have := (jacobian_matrix_identity D K c).2.2.2.2.1 _ k a u u' (∏ l, X (I l)) h (by
      simpa using IsHomogeneous.prod Finset.univ (fun l => X (I l)) (fun _ => 1) fun l _ => isHomogeneous_X ℂ _)
    simp only [map_prod, map_X, eval_X] at this
    exact ((J _ _ _ this).2.2.2.1 _).1 (v I)
  have eventually_one_le_weighted_norm_sq := ((it D _).2.1 _ m ((it D _).1.1 (ho o) _ m)).1
  have nz := Tendsto.eventually_ne eventually_one_le_weighted_norm_sq n
  have e0 : ∀ᶠ x in 𝓝[D.X] c.y', (u' x o / u x o) ^ a = τ := (e fun _ => o).mp (nz.mono fun x z w => by
    simp only [exists_veronese_factorization, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at w
    rw [div_pow, w, mul_div_cancel_right₀ _ (pow_ne_zero _ z)])
  have e1 := e0.self_of_nhdsWithin m
  have q : ∀ᶠ x in 𝓝[D.X] c.y', (u' x o / u x o) ^ a = (u' c.y' o / u c.y' o) ^ a → u' x o / u x o = u' c.y' o / u c.y' o :=
    Tendsto.eventually (((it D _).2.1 _ m (J _ _ _ (h o)).2.1).1.div eventually_one_le_weighted_norm_sq n) (definable_coordinate_bounds p _)
  generalize u' c.y' o / u c.y' o = t at e1 q
  have t1 : t ≠ 0 := fun z => t0 (by rw [← e1, z, zero_pow p.ne'])
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_one.2 p
  refine ⟨t, t1, fun i => ((J _ _ _ (h i)).2.2.2.1 _).2 ?_⟩
  filter_upwards [e (Fin.cons i fun _ => o), e0, nz, q] with x w wei_121 z q
  simp only [exists_veronese_factorization, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    (div_eq_iff z).1 (q (wei_121.trans e1.symm))] at w
  exact mul_right_cancel₀ (pow_ne_zero b (mul_ne_zero t1 z)) (w.trans (by rw [← e1]; show _ = t * u x i * _; ring))

theorem lie_extension_of_trace_nondegenerate (lv : finite_scale_index.F.CanonicalHeights_1) (count_le_succ_height_mul_pi : finite_scale_index.F.lie_trace_nondegeneracy) (lie_compatible_arithmetic_action : finite_scale_index.F.continuous_polynomial_condition_36) (polynomial_continuity_condition_holds_1 : finite_scale_index.F.polynomial_continuity_condition_4) (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (uniform_bound_self_adjoint_integral_matrix : analytic_on_complex_ball.analytic_matrix_hypothesis) (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property)
    (reindex_sigma_of_admissible : RationalBoxApproximation.paired_indices_of_signed_level_realization) (f670928 : analytic_matrix_data.idempotent_component_hom) (el : analytic_matrix_data.orthogonal_splitting_polynomial_estimate) (it : analytic_matrix_data.analytic_differentiability_condition_5) (transfer_definable_iff_from_distinguished_model : analytic_matrix_data.admissible_growth) (pf : analytic_matrix_data.indexed_substitution_condition) (one : differential_polynomial_reduction) (dg : section_norm_le_const_mul_minor_pow) (intermediate_valuation_at_scale : iterated_ideal_inverse_bounds_condition (A 20))
    (g : GradedFractionGenerators F) (inu_100 : polynomial_spectrum_condition F^[3]) (ac : complex_tuple_arithmetic_condition F) (co : smooth_continuity_condition_2 F) : conjugate_point_of_theta_level F := fun D R Q H K Y cont_diff_at_smul_fderiv_apply B hB N L σ f => by
  obtain ⟨s, e, exists_injective_matrix_extension⟩ : ∃ s : Sc, (∀ j, s.arithmetic_function_family_of_intertwining j = F^[j] B) ∧ ∀ i j, F^[i] (s.arithmetic_function_family_of_intertwining j) = s.arithmetic_function_family_of_intertwining (i + j) :=
    ⟨product_coordinate_model_of_automorphic_norm g (le_trans Q.sd.1 hB), fun _ => rfl, fun i j => (Function.iterate_add_apply F i j B).symm⟩
  replace f : ∀ j ≤ 99 * 99, ThetaLevelHypotheses (s.arithmetic_function_family_of_intertwining j) σ := fun j l z h =>
    f z (is_dependent_over_set_mono h ((s.up l).trans_eq ((e _).trans (congrFun (Function.iterate_mul F 99 99) B))))
  have b : ∀ j, B ≤ s.arithmetic_function_family_of_intertwining j := fun j => (e 0).ge.trans s.up
  have b' : ∀ j, R ≤ s.arithmetic_function_family_of_intertwining j := fun j => le_trans hB (b j)
  have f2 : F ≤ F^[2] := map_mul_eq_trace_mul g (j := 1) (by omega)
  obtain ⟨c, cm⟩ : ∃ c, FilteredCoefficientConditions D (s.arithmetic_function_family_of_intertwining 1) c := by_contra fun n => one_ne_zero (Q.torsion_vanishing_of_degree_bound B hB (D.norm_kronecker_eq_mul 3) 0 (Nat.zero_le _) (fun _ => 1)
    ⟨le_rfl, by simp, (Subgroup.relIndex_self _).trans_le (L.1.trans_le L.2.2)⟩ (polynomial_differentiation_condition_1.J.filtered_section_one_iff.2 ⟨(analytic_on_complex_ball.P.intertwining_condition D).one_mem, fun _ _ _ _ =>
      ((mul_one _).trans (pow_zero _)).symm⟩) (fun y h => (n ⟨y, h.mono (e 1).ge⟩).elim) _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients)
  obtain ⟨α, a1, a2, galois_valuation_estimate⟩ := intermediate_valuation_at_scale D _ c (height_growth_bounds_mono Q.sd (b' 1)) cm
  replace a1 := iterated_ideal_bounds_mono a1 ((generated_subring_le g (n := 3) (by omega) _).trans_eq (exists_injective_matrix_extension 3 1))
  replace a2 := iterated_ideal_bounds_mono a2 ((generated_subring_le g (n := 3) (by omega) _).trans_eq (exists_injective_matrix_extension 3 1))
  have h := galois_valuation_estimate.1.1
  have h' := ((el D).2.1 α galois_valuation_estimate.1).1.1
  have i : α * α⁻¹ = 1 := mul_nonsing_inv α (Ne.isUnit fun z => (finite_family_of_ordered_iso h).1.1.ne_zero
    (((Rat.castHom ℝ).map_det α).symm.trans ((congrArg _ z).trans (map_zero _))))
  have : ScaleDominates s N 0 := ⟨L.2.2.trans (b 0)⟩
  have L' : Ari_100 (N * ((s.arithmetic_function_family_of_intertwining (3 + 1)).factorial * (s.arithmetic_function_family_of_intertwining (3 + 1)).factorial)) (s.arithmetic_function_family_of_intertwining 7) :=
    ⟨mul_pos L.1 (by positivity), L.2.1.mul_right _, o097893 s _ _⟩
  obtain ⟨w, r, η, wd, sz, ⟨bs, -⟩, v⟩ := H _ (b' 7) _ _ L' (s.arithmetic_function_family_of_intertwining 1).factorial_pos (o097893 s _ _)
  replace sz := sz.trans_eq (exists_injective_matrix_extension 1 7)
  have filtered_coefficient_height_estimate : ∀ {k a t} {u : _ → Fin t → ℂ}, w = k * a → t ≤ F B → (∀ i, D.OrthogonalTripotentDecomposition _ k (u · i)) → auxiliary_matrix_minor D k u → Val F^[2] D (s.arithmetic_function_family_of_intertwining 11) u →
      complex_coordinate_families_condition D (fun z => σ z = z) 1 η (exists_veronese_factorization D a u) := fun {k a t u} complex_linear_part_basis l exists_valuation_comparison_family mollify_support_and_fderiv v' =>
    have : ScaleDominates s (w + r) 8 := ⟨sz⟩
    have : ScaleDominates s t 1 := ⟨l.trans (e 1).ge⟩
    have : ScaleDominates s a 8 := ⟨((Nat.le_mul_of_pos_left a mollify_support_and_fderiv.1).trans complex_linear_part_basis.ge).trans (le_of_add_le_left sz)⟩
    (valuation_bound_weighted_family g inu_100 Q (b' 11) (arithmetic_family_mono_3 L' s.up) complex_linear_part_basis (o097893 s _ _) bs (v.mono le_rfl s.up) exists_valuation_comparison_family mollify_support_and_fderiv v').mono fun z h =>
      f _ (by omega) z (is_dependent_over_set_mono h (exists_injective_matrix_extension 27 11).le)
  have lm : ∀ M, 3 ∣ M → M ∣ N → Ari_100 M B := fun M m n => ⟨Nat.pos_of_dvd_of_pos n L.1, m, (Nat.le_of_dvd L.1 n).trans L.2.2⟩
  have pm : ∀ M, 3 ∣ M → M ∣ N → ∃ a, w = Y.w M * a ∧ complex_coordinate_families_condition D (fun z => σ z = z) 1 η (exists_veronese_factorization D a (Y.η M)) := fun M m n =>
    have y := cont_diff_at_smul_fderiv_apply B hB M (lm M m n)
    have z := (Y.bs M (lm M m n).1 m).2
    ((Nat.dvd_factorial z.2.1 ((le_of_add_le_left y.1).trans (e 1).ge)).trans wd).imp fun a complex_linear_part_basis => ⟨complex_linear_part_basis, filtered_coefficient_height_estimate complex_linear_part_basis (le_of_add_le_right y.1)
      (fun i => polynomial_differential_condition_15.K.orthogonal_decomposition_of_dvd (z.2.2.1 i) (n.mul_right _)) (auxiliary_minor_of_parametrization m z) (y.2.mono f2 (b 11))⟩
  have def_100 := (Y.bs 3 three_pos dvd_rfl).2
  have h_le_4472 := cont_diff_at_smul_fderiv_apply B hB 3 (lm 3 dvd_rfl L.2.1)
  obtain ⟨ε, contract_wedge, -⟩ := f670928 D
  obtain ⟨a, rfl, projection_eq_of_bracket_eq_zero⟩ := pm 3 dvd_rfl L.2.1
  have T := one D K _ _ _ def_100 σ ε α _ a r η c cm.1.1 galois_valuation_estimate contract_wedge L'.1 L'.2.1 bs (f 0 (by omega) _ (dependent_of_special_linear (le_trans (by decide) (s.definable_vector_combination 0))))
    (fun i => f 1 (by omega) _ (ValuedSubfields_1.dependent_map Complex.ofRealHom (cm.2 (i, ()))))
    (homogeneous_elimination_of_map (f _ (by omega)) ((v _ le_rfl c (cm.mono s.up)).mono (exists_injective_matrix_extension 1 7).le))
    (exists_subst_hom_preserving_constant (s.definable_vector_combination _) ((le_of_add_le_right sz).trans s.up) (f _ (by omega))
      (bounded_automorphy_mono_3 (co D R Q _ (b' _) _ _ _ η (arithmetic_family_mono_3 L' s.up) sz bs (v.mono le_rfl s.up)) (exists_injective_matrix_extension 9 _).le)) projection_eq_of_bracket_eq_zero
    (filtered_coefficient_height_estimate rfl (le_of_add_le_right h_le_4472.1) (fun j => quartic_height_transform_bound K cn hc ce h h' i (den a1) (den a2) (polynomial_differential_condition_15.K.orthogonal_decomposition_of_dvd (def_100.2.2.1 j) L.2.1))
      (auxiliary_minor_transform K cn hc ce h h' i (den a1) (den a2) lv dg (Nat.factorial_pos _) (auxiliary_minor_of_parametrization dvd_rfl def_100)) fun B' o y c => by
        rw [theta_transform_apply]
        exact ArithmeticCoordinates_1.tensor_action_mul_1 (h_le_4472.2 _ (((b 11).trans o).trans (indicator_transform_le_smul g _)) _ ((filtered_coefficients_mul_vec count_le_succ_height_mul_pi lie_compatible_arithmetic_action polynomial_continuity_condition_holds_1 (le_trans (s.definable_vector_combination 11) o)
          (Q.sd.2.1.1.trans ((b' 11).trans o)) h (iterated_ideal_bounds_mono a1 (le_trans s.up o)) c).mono (ArithmeticCoordinates_1.uniform_lie_comparison g le_rfl)))
          (inv_ne_zero (pow_ne_zero _ (analytic_matrix_data.K.automorphy_factor_action cn (finite_family_of_ordered_iso h) c.1.1).1)))
  suffices g_of_lefschetz_and_symmetric_operators : ∀ d : RationalAndLocalMatrixData D, d.σ = σ → _ → PairedRepresentationBounds K Y N d from fun y m => (T y m).imp (.imp fun d u => ⟨u.1, u.2.1, g_of_lefschetz_and_symmetric_operators d u.1 u.2.2⟩)
    (.imp fun d u => ⟨u.1, u.2.1, g_of_lefschetz_and_symmetric_operators d u.1 u.2.2⟩)
  rintro d rfl ⟨tensor_valuation_bound, t, t0, j⟩
  refine ⟨tensor_valuation_bound, fun M m n => ?_⟩
  obtain ⟨a', complex_linear_part_basis, t₀, P, n0, hP⟩ := pm M m n
  obtain ⟨⟨j', period_pairing_sequence⟩, z⟩ := Y.bs M (lm M m n).1 m
  have y := cont_diff_at_smul_fderiv_apply B hB M (lm M m n)
  have rk : ∀ i, analytic_matrix_data.FinitelyGeneratedRelAlgClosedBase D (Y.w 3 * j') (Y.η M · i) := fun i => period_pairing_sequence ▸ (analytic_matrix_data.PolynomialExpansion_8.exi_111 cn uniform_bound_self_adjoint_integral_matrix reindex_sigma_of_admissible (lm M m n).1 (z.2.2.1 i) (one_mem _)).2
  choose u' hu using fun i => (transfer_definable_iff_from_distinguished_model D K _ _ _ d.ok.1 ((pf D K _ _ _ def_100 _ d.ok.1 j').1 _ (rk i))).1 d rfl
  rw [← period_pairing_sequence] at hu
  rw [complex_linear_part_basis] at j
  refine (coordinate_derivative_of_simple_root jacobian_matrix_identity it (a := a') (τ := d.σ t₀ * t / t₀) (u' := fun y i => u' i y) (Nat.pos_of_mul_pos_left (bs.2.1.trans_eq complex_linear_part_basis))
    (div_ne_zero (mul_ne_zero ((map_ne_zero _).2 n0) t0) n0) hu ((dg D _ _ _ (auxiliary_minor_of_parametrization m z)).1 _ d.ok.2.1) (fun i => (z.2.2.1 i).1.1)
    fun I => relation_congr_on jacobian_matrix_identity (semilinear_relation_smul jacobian_matrix_identity (invariant_eval_translate jacobian_matrix_identity j (hP I).1 (MvPolynomial.ext _ _ fun μ => (coeff_map _ _ _).trans ((hP I).2.1 μ))) t₀)
      (fun x m => ((hP I).2.2 x m).symm) fun x m => ?_).imp fun t' derivation_coordinate_eq_sum => ⟨derivation_coordinate_eq_sum.1, fun γ hγ i => ?_⟩
  · show d.σ t₀ * (t * eval (η x) (P I)) = d.σ t₀ * t / t₀ * exists_veronese_factorization D a' (Y.η M) x I
    rw [(hP I).2.2 x m]; field_simp
  obtain ⟨G, g1, g2⟩ := ac D R Q _ (b' 1) M _ _ _ (arithmetic_family_mono_3 (lm M m n) (b 1)) (y.1.trans (e 1).ge) (base_point_free_section_bound z) (y.2.mono le_rfl (b 1)) γ hγ
  have ev : ∀ x ∈ D.X, eval (Y.η M x) (∑ l, C (G i l) * X l) = analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (Y.w M) (Y.η M · i) x := fun x m => by
    rw [g2 x m]; simp [mulVec, dotProduct]
  refine relation_congr_on jacobian_matrix_identity (invariant_eval_translate jacobian_matrix_identity derivation_coordinate_eq_sum.2 (IsHomogeneous.sum _ _ _ fun l _ => (isHomogeneous_X ℂ l).C_mul _) ?_) ev fun x m => congrArg (t' * ·) (ev x m)
  simp only [map_sum, map_mul, map_C, map_X]
  exact Finset.sum_congr rfl fun l _ => congrArg (C · * _) (f _ (by omega) _ (is_dependent_over_set_mono (g1 i l) (exists_injective_matrix_extension 9 1).le))

end PolynomialMethods.AdjointGeneratingTriple.LocalPolynomialBounds
