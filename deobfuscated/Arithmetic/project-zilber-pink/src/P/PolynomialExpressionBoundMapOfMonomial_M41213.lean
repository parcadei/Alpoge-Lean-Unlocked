import P.ExistsGeneratorsWithCoordinateRatios_M60748
import P.GeneratedLeOfSubset_M15673
import P.ExistsBoundedAnnihilatorOfAeval_M13361
import P.PolynomialExpressionBoundMapOfMonomial_M36673
import P.MatrixBoundsOfEntrywiseApprox_M26085

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.M
open MvPolynomial finite_scale_index ArithmeticMatrix.T ArithmeticMatrix.L PeriodDomainRepresentation
open Finsupp (degree mapDomain)
open SiegelGeometry (HomogeneousEliminationData WittCoordinateLift)
open SiegelGeometry.F (Closed_1 complex_point_set exists_valuation_comparison_family)
open is_admissible_matrix (Over spec_stalk_over_iff variable_over_subfield constant_over_subfield eval_bind_2 exists_bounded_conjugate_fields co)
open is_admissible_matrix.C (over_rename_of_injective over_mono local_congruence_of_intertwining eval_monomial_eq_coeff_mul exists_bounded_degree_map coeff_ne_zero_of_det_transform)
variable {g r M : ℕ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r}

theorem exists_doubled_coordinate_lift (a : EmbeddingWeightHypotheses) (auxiliary_polynomial_substitution_1 : ∀ S ∈ 𝔲, S.IsSymm) {x z : B.P r} (h : x ∈ B.X r) :
    z ∈ analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲, ⊥) x ↔ z.1 ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲) x.1 ∧ z.2 = x.2 := and_congr_right fun w => by
  obtain ⟨S, -, e⟩ := (is_admissible_matrix.C.mem_product_bottom_iff a.l auxiliary_polynomial_substitution_1 h.1).le w
  have spe_100 : is_admissible_matrix.local_component_lifting z.1 = is_admissible_matrix.local_component_lifting x.1 := by rw [e]; ext i j; simp [is_admissible_matrix.local_component_lifting, is_admissible_matrix.idempotent_glue_mul]
  refine ⟨fun u => funext fun i => ?_, fun e => ?_⟩
  · exact (frame_right_apply i).symm.trans ((congrFun (sub_eq_zero.1 (eq_zero_of_mem_bot_residue.le u.2)) _).trans (frame_right_apply i))
  · rw [show B.image_kernel_factorizations z = B.image_kernel_factorizations x from congrArg₂ (fib_100.thi_100 B.e) (congrArg B.π spe_100) e]; exact ⟨image_mem_iff_of_transform h, by simp⟩
theorem arithmetic_degree_of_hypotheses (a : EmbeddingWeightHypotheses) : arithmetic_degree_compatibility := fun _ => ⟨1, one_pos, fun _ _ _ _ _ D _ _ _ _ _ _ b =>
  ⟨(exists_generators_with_coordinate_ratios _ _ _ _ _ _ _ _ _ _ D.model b.model).1, fun x u z v => ⟨fun p =>
    let ⟨p1, p2⟩ := elimination_of_nonzero_pairing p (coordinate_product_ne_zero (D.model.ne _ v.1) (b.model.ne _ v.2))
    let ⟨γ, c, T, t, e⟩ := (D.sep _ u.1 _ v.1).1 p1
    let ⟨δ, d, e'⟩ := (b.sep _ u.2 _ v.2).1 p2
    ⟨γ, c, δ, d, (T, x.2), (exists_doubled_coordinate_lift a D.symm u).2 ⟨t, rfl⟩, Prod.ext e e'⟩, fun ⟨γ, c, δ, d, y, t, e⟩ =>
    homogeneous_elimination_sum ((D.sep _ u.1 _ v.1).2 ⟨γ, c, y.1, t.1, congrArg Prod.fst e⟩) ((b.sep _ u.2 _ v.2).2
      ⟨δ, d, (congrArg Prod.snd e).trans (congrArg (arithmeticAction_1 δ) ((exists_doubled_coordinate_lift a D.symm u).1 t).2)⟩)⟩⟩⟩

theorem bounded_generated_family_transfer {A ι : Type} {X W : Set A} {K : Subfield ℂ} (a : EmbeddingWeightHypotheses) (D : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) (t : A → WittCoordinateLift (g + r)) {ψ : A → ι → ℂ}
    (ht : ∀ p ∈ X, t p ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r ∧ ψ p ≠ 0) (st : ∀ p ∈ W, ∀ T ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲) (t p), ∃ q ∈ W, t q = T ∧ ψ q = ψ p)
    (c : Closed_1 X (complex_point_set (fun p => sum_vanishes_iff_on_uniqueness_sets (co M (t p)) (ψ p)) K) W) :
    Closed_1 X (complex_point_set (fun p => sum_vanishes_iff_on_uniqueness_sets (D.θ (t p)) (ψ p)) K) W := by
  classical
  obtain ⟨s, c⟩ := integral_mvpoly_mem_range.1 c
  refine bilinear_span_mem (fun p m => ⟨D.model.ne _ (ht p m).1, (ht p m).2⟩) s fun p m u v u0 v0 h => c p m ?_
  rintro _ ⟨n, P, hP, o, rfl⟩ z
  refine (eval_eq_sum_coeff_mul_monomial_1 _ _).trans ((Finset.sum_fiberwise_of_maps_to (fun d => Finset.mem_image_of_mem fun d =>
    exists_bounded_degree_map 𝔲 (mapDomain Prod.fst d)) _).symm.trans (Finset.sum_eq_zero fun f matrix_coordinate_polynomial_of_nondegenerate => ?_))
  obtain ⟨δ, e, n0, hj⟩ := D.gen _ (ht p m).1 ((P.support.filter fun d => exists_bounded_degree_map 𝔲 (mapDomain Prod.fst d) = f).image (mapDomain Prod.fst)) (by
    simp only [Finset.forall_mem_image, Finset.mem_filter]
    exact fun d u d' u' => is_admissible_matrix.C.monomial_compatibility_of_equal_maps (by rw [total_degree_map_le_2, total_degree_map_le_2, sum_exponents_le_of_mem_support hP u.1, sum_exponents_le_of_mem_support hP u'.1]) (u.2.trans u'.2.symm))
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 (D.model.ne _ (ht p m).1)).nonempty
  choose! j hj using hj
  have e1 : ∀ q (u v : ℂ), eval (Sum.elim (u • D.θ (t q)) (v • ψ q)) (∑ d ∈ P.support with exists_bounded_degree_map 𝔲 (mapDomain Prod.fst d) = f,
      C (P.coeff d) * (∏ i, .X (.inl (j (mapDomain Prod.fst d) i))) * rename Sum.inr (monomial (mapDomain Prod.snd d) 1)) =
      u ^ e * v ^ n * local_congruence_of_intertwining (co M (t q)) δ * ∑ d ∈ P.support with exists_bounded_degree_map 𝔲 (mapDomain Prod.fst d) = f,
        P.coeff d * local_congruence_of_intertwining (sum_vanishes_iff_on_uniqueness_sets (co M (t q)) (ψ q)) d := fun q u v => by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d w => ?_
    have : ∏ i, D.θ (t q) (j (mapDomain Prod.fst d) i) = local_congruence_of_intertwining (co M (t q)) (mapDomain Prod.fst d) * local_congruence_of_intertwining (co M (t q)) δ := by
      rw [← is_admissible_matrix.C.monomial_eval_add, hj _ (Finset.mem_image_of_mem _ w), is_admissible_matrix.C.local_character_sum]; rfl
    rw [map_mul, map_mul, eval_C, map_prod, eval_rename, eval_monomial_eq_coeff_mul, Sum.elim_comp_inr, is_admissible_matrix.C.monomial_smul, total_degree_map_le_2,
      sum_exponents_le_of_mem_support hP (Finset.mem_filter.1 w).1, product_monomial_factor]
    simp only [eval_X, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const, this]
    ring
  refine (mul_eq_zero.1 ((e1 p u v).symm.trans (h _ (over_sum fun d _ => ((constant_over_subfield (o d)).mul (over_finset_prod fun _ _ => variable_over_subfield _ _)).mul
    (over_rename_of_injective (over_mono K _) _)) fun q w u v _ _ => (e1 q u v).trans (mul_eq_zero_of_right _ (is_admissible_matrix.C.exists_weighted_homogeneous_polynomial _ _ _ (fun S => ?_) f matrix_coordinate_polynomial_of_nondegenerate))))).resolve_left
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ u0) (pow_ne_zero _ v0)) (is_admissible_matrix.C.monomial_ne_zero_iff.2 n0))
  have m := (ht q (s w)).1
  obtain ⟨q', w', e1, e2⟩ := st q w _ ((is_admissible_matrix.C.mem_product_bottom_iff a.l D.symm m).ge ⟨_, S.toAdd.2, rfl⟩)
  refine .trans ?_ ((eval_eq_sum_coeff_mul_monomial_1 _ _).symm.trans (z q' w'))
  beta_reduce
  rw [e1, e2]
  exact Finset.sum_congr rfl fun d _ => by
    rw [product_monomial_factor, product_monomial_factor, is_admissible_matrix.C.local_congruence_twist_eq_phase_mul a.l a.b.hB1 m (is_admissible_matrix.C.symmetric_of_mem_extended_subspace D.symm S.toAdd.2), mul_assoc, mul_assoc (SiegelGeometry.ex _), mul_comm (_ * _)]; rfl

theorem polynomial_expression_bound_map_of_monomials (x : LieHeightHypotheses) {D : IsHypersurfacePresentation} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯} (b : D.Base M θ 𝒯) {δ : matrix_transformation_group D.n} (d : δ ∈ D.norm_kronecker_eq_mul 1) :
    ∃ G : κ → MvPolynomial κ ℂ, (∀ j, (G j).IsHomogeneous 1) ∧ ∀ y ∈ D.X, HomogeneousEliminationData (θ y) fun j => eval (θ (arithmeticAction_1 δ y)) (G j) := by
  obtain ⟨k, -, transform_polynomial_pair⟩ := b.full
  choose G g1 g2 using fun j => (transform_polynomial_pair 1 _).1 (((analytic_on_complex_ball.P.analytic_matrix_of_canonical_heights x.cone x.analytic_condition_of_graded_generators x.lv D).2.2 _ _ _ (RationalBoxApproximation.algebraic_adjoin_of_dimension_gap x.lv (inv_mem d))).2.1 M
    ((transform_polynomial_pair 1 fun y => θ y j).2 ⟨.X j, isHomogeneous_X ℂ j, fun _ _ => (eval_X j).symm⟩))
  exact ⟨G, g1, fun y u => ⟨_, inv_ne_zero (pow_ne_zero (k * 1) (((RationalBoxApproximation.exists_exponential_counting_parameters x.lv x.cone x.canonical_height_criterion D).2 _ le_rfl).derivation_criterion_of_generators ⟨_, inv_mem d⟩
    (RationalBoxApproximation.matrix_action_mem_of_maps_le x.lv d u))), funext fun j => by rw [← g2 j _ (RationalBoxApproximation.matrix_action_mem_of_maps_le x.lv d u), analytic_on_complex_ball.height_estimate_of_quartic_duplication, RationalBoxApproximation.inverse_action_action]; exact div_eq_inv_mul _ _⟩⟩
theorem mono (a : EmbeddingWeightHypotheses) {𝒯} (b : is_admissible_matrix.ThetaMonodromyCriterion g r M 𝒯) (D : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) {γ : SiegelGeometry.GermExpressionBound (g + r)} (h : is_admissible_matrix.laurent_series_compatible γ) :
    ∃ (c : Fin D.n → ℂ) (ι : Fin D.n → Fin D.n), ∀ T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r, HomogeneousEliminationData (D.θ T) fun i => c i * D.θ (SiegelGeometry.arithmeticAction_1 γ.1 T) (ι i) := by
  obtain ⟨N, hN⟩ := is_admissible_matrix.C.exists_common_degree D
  obtain ⟨e, e0, m⟩ := b.mono
  obtain ⟨π, ζ, h1, h2, h3⟩ := m γ h
  choose ι hι using D.perm (π none)
  refine ⟨fun i => (local_congruence_of_intertwining ζ (D.α i))⁻¹, ι, fun T hT => ?_⟩
  obtain ⟨s, -, hs⟩ := h3 T hT
  refine ⟨s ^ N, pow_ne_zero _ fun z => coeff_ne_zero_of_det_transform b (is_admissible_matrix.matrix_action_mem_of_maps_le a.G a.l h hT) (funext fun i => by
    simpa [z] using hs (i.1, (π i.1).symm i.2)), funext fun i => ?_⟩
  rw [inv_mul_eq_iff_eq_mul₀ (is_admissible_matrix.C.monomial_ne_zero_iff.2 fun k _ z => by simpa [z, e0.ne'] using h1 k)]
  change local_congruence_of_intertwining _ _ = _ * (_ * local_congruence_of_intertwining _ _)
  rw [hι, is_admissible_matrix.C.monomial_map_domain, ← hN i, ← is_admissible_matrix.C.monomial_smul, ← is_admissible_matrix.C.monomial_mul_1]
  congr 1
  funext k
  rw [← h2 k.1]
  exact (hs k).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)

theorem arithmetic_height_condition_of_compatibility (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) : arithmetic_height_compatibility := fun g => is_admissible_matrix.ThresholdIndexedPath.mono (a.b.analytic_number_field_condition g) fun M _ ⟨c, 𝒮, hg⟩ r 𝔲 D _ B κ _ θ 𝒯 b => by
  have combine_algebra_blocks := a.b.adm_100 g r M c 𝒮 hg
  obtain ⟨_, m⟩ := (a.b.finite_index_condition_24 g r M c 𝒮 hg).1
  obtain ⟨N, hN⟩ := is_admissible_matrix.C.exists_common_degree D
  have mm : ∀ {γ δ}, is_admissible_matrix.laurent_series_compatible γ → δ ∈ B.D.norm_kronecker_eq_mul 3 → ∀ p ∈ B.X r, aeval_preserves_congruence γ δ p ∈ B.X r := fun u v p h =>
    ⟨is_admissible_matrix.matrix_action_mem_of_maps_le a.G a.l u h.1, RationalBoxApproximation.matrix_action_mem_of_maps_le x.lv v h.2⟩
  have fwd : ∀ {γ δ}, is_admissible_matrix.laurent_series_compatible γ → δ ∈ B.D.norm_kronecker_eq_mul 3 → ∀ f ∈ exists_valuation_comparison_family (PeriodDomainRepresentation.exists_generators_with_coordinate_ratios D.θ θ), ∃ f' ∈ exists_valuation_comparison_family (PeriodDomainRepresentation.exists_generators_with_coordinate_ratios D.θ θ), ∀ p ∈ B.X r,
      f p = 0 ↔ f' (aeval_preserves_congruence γ δ p) = 0 := by
    rintro γ δ u v _ ⟨n, P, hP, -, rfl⟩
    obtain ⟨c, ι, h⟩ := mono a combine_algebra_blocks D u
    obtain ⟨G, g1, g2⟩ := polynomial_expression_bound_map_of_monomials x b (RationalBoxApproximation.mem_unit_bound_of_transformation x.lv (RationalBoxApproximation.algebraic_adjoin_of_dimension_gap x.lv v))
    refine ⟨_, ⟨_, bind₁ (fun i => C (c i.1) * rename (ι i.1, ·) (G i.2)) P,
      hP.aeval _ fun i => (g1 i.2).rename_isHomogeneous.C_mul _, fun _ => trivial, rfl⟩, fun p w => ?_⟩
    refine (elimination_on_chart_overlap hP (homogeneous_elimination_sum (h _ w.1) (g2 _ w.2))).symm.trans (Eq.congr_left ((eval_bind_2 _ _ _).trans
      (congrArg (eval · P) (funext fun i => ?_))).symm)
    rw [map_mul, eval_C, sum_vanishes_iff_on_uniqueness_sets, mul_assoc]
    exact congrArg _ ((eval_renamed_homogeneous_polynomial (g1 i.2) _ _ _).trans (by rw [pow_one]; rfl))
  refine ⟨(exists_generators_with_coordinate_ratios _ _ _ _ _ _ _ _ _ _ m b.model).1, fun K => ⟨fun W => ⟨fun h => ⟨homogeneous_relations_change_basis (φ := fun p : B.P r => co M p.1) (ψ := fun p => θ p.2)
    (φ' := fun p => D.θ p.1) (ψ' := fun p => θ p.2) (fun i => monomial (D.α i) 1) .X (fun _ => over_mono K _) (variable_over_subfield K)
      (fun p w => ⟨⟨coeff_ne_zero_of_det_transform combine_algebra_blocks w.1, b.model.ne _ w.2⟩, fun t t0 => ⟨?_, homogeneous_elimination_of_nonzero_smul _ t0⟩⟩) h, fun p w z u => ?_⟩, fun ⟨h, st⟩ =>
      bounded_generated_family_transfer a D Prod.fst (ψ := fun p => θ p.2) (fun p w => ⟨w.1, b.model.ne _ w.2⟩) (fun p w T u =>
        ⟨(T, p.2), st p w ((exists_doubled_coordinate_lift a D.symm ((integral_mvpoly_mem_range.1 h).1 w)).2 ⟨u, rfl⟩), rfl, rfl⟩) h⟩, fun p w => ?_⟩, fun γ u δ v =>
    ⟨fun p z h => ⟨h.1, h.2 ▸ mm u v p h.1⟩, fun p h => ⟨_, h, rfl⟩, fun p h => ⟨_, mm (is_admissible_matrix.admissible_inv a.l u) (inv_mem v) p h, by
      simpa only [inv_inv] using (exists_monomial_phase_transform a (is_admissible_matrix.admissible_inv a.l u) δ⁻¹ h).symm⟩, fun f h => (fwd u v f h).imp fun f' y =>
        ⟨y.1, fun p z h => h.2 ▸ y.2 p h.1⟩, fun f h => (fwd (is_admissible_matrix.admissible_inv a.l u) (inv_mem v) f h).imp fun f' y =>
        ⟨y.1, fun p z h => by rw [h.2, y.2 _ (mm u v p h.1), exists_monomial_phase_transform a u δ h.1]⟩⟩⟩
  · simp only [eval_monomial_eq_coeff_mul, one_mul]
    exact is_admissible_matrix.C.compatible_images_preserve_relation hN ⟨t, t0, rfl⟩
  · obtain ⟨s, h⟩ := integral_mvpoly_mem_range.1 h
    obtain ⟨u1, mem_subfield_of_algebraic_sequence⟩ := (exists_doubled_coordinate_lift a D.symm (s w)).1 u
    exact h z ⟨u1.1, mem_subfield_of_algebraic_sequence ▸ (s w).2⟩ fun f y e => (is_admissible_matrix.vanishes_iff_of_homogeneous_elimination y (homogeneous_elimination_sum ((D.sep _ (s w).1 _ u1.1).2 (is_admissible_matrix.mem_orbit_closure_of_mem _ u1))
      ⟨1, one_ne_zero, by rw [mem_subfield_of_algebraic_sequence, one_smul]⟩)).2 (e p w)
  · have e1 : is_admissible_matrix.exi_111 K (PeriodDomainRepresentation.exists_generators_with_coordinate_ratios D.θ θ p) = _ := projective_dimension_add_bound a.k.hRK (D.model.ne _ w.1) (b.model.ne _ w.2)
    have e2 : is_admissible_matrix.exi_111 K (PeriodDomainRepresentation.exists_generators_with_coordinate_ratios (co M) θ p) = _ := projective_dimension_add_bound a.k.hRK (coeff_ne_zero_of_det_transform combine_algebra_blocks w.1) (b.model.ne _ w.2)
    obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, -, definable_exists_finite_coefficient_data⟩ := ((a.b.group_admissibility g r M c 𝒮 hg 𝔲 D).2.1 (exists_bounded_conjugate_fields K (θ p.2))).2.2 _ w.1
    rw [e1, e2, add_assoc]
    refine ⟨Nat.add_le_add_left bracket_quadratic_form_le _, Nat.add_le_add_left definable_formula_exists_arrays _, fun s => congrArg _ (definable_exists_finite_coefficient_data fun T u => ⟨u.1, ?_⟩)⟩
    rintro _ ⟨n, P, hP, o, rfl⟩
    exact homogeneous_evaluation_descent (φ := fun p : B.P r => co M p.1) (ψ := fun p => θ p.2) (q := (T, p.2)) (s ((exists_doubled_coordinate_lift a D.symm w).2 ⟨u, rfl⟩)) rfl
      (coordinate_product_ne_zero (coeff_ne_zero_of_det_transform combine_algebra_blocks u.1) (b.model.ne _ w.2)) hP o
end ArithmeticMatrix.M
