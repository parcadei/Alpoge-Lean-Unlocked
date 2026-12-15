import P.OrthogonalMatrixSplitting_M54230
import P.ExistsRingMapsWithNilpotentImages_M59891
import P.AutomorphyFactorAction_M72960

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace finite_scale_index.analytic_matrix_data.PolynomialExpansion_8
open Matrix Complex Filter Topology finite_scale_index.analytic_on_complex_ball.P finite_scale_index.analytic_matrix_data.Ab
open analytic_on_complex_ball (local_parameter)
open SiegelGeometry (HomogeneousEliminationData)
open holds_after_finite_extension.NaturalScalarFamilyCondition (admissible_of_mem_level)
open MvPolynomial (eval)
variable {D : IsHypersurfacePresentation} {K : ScaledLaurentMonomialData D} (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (complex_of_rooted_direction_system : theta_relations_field_condition) (jacobian_matrix_identity : analytic_continuity_condition_9) (it : analytic_differentiability_condition_5) (uniform_bound_self_adjoint_integral_matrix : analytic_on_complex_ball.analytic_matrix_hypothesis) {k M N : ℕ} {f g f' g' : differential_generation_condition D}
  {y : complex_coordinate_condition D.n ℝ} {β γ δ : matrix_transformation_group D.n} {c : RationalAndLocalMatrixData D}

theorem generated_le_of_subset (d : M ∣ N) : D.norm_kronecker_eq_mul N ≤ D.norm_kronecker_eq_mul M := by
  exact Subgroup.closure_mono fun _ h => ⟨h.1, fun i j => (Int.natCast_dvd_natCast.2 d).trans (h.2 i j)⟩
theorem number_field_generation_bounds_self : NumberFieldGenerationBounds D D.X := by
  exact fun _ h => ⟨h, self_mem_nhdsWithin⟩
theorem height_estimate_transfer : height_estimate_of_quartic_duplication D (exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ)) k f = analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k f := by
  rw [K.height_estimate_transform, show exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ) = L.exists_congruent_lift_of_small_coordinates ℝ γ from Matrix.ext fun _ _ => Rat.cast_intCast _]
theorem exists_finite_level_representatives (reindex_sigma_of_admissible : RationalBoxApproximation.paired_indices_of_signed_level_realization) (D : IsHypersurfacePresentation) (h : 0 < N) : ∃ Δ : Set (matrix_transformation_group D.n), Δ.Finite ∧ Δ ⊆ D.norm_kronecker_eq_mul 3 ∧
    ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∃ δ ∈ Δ, γ * δ⁻¹ ∈ D.norm_kronecker_eq_mul N := by
  exact K.exists_theta_addition_numerator fun z => ((reindex_sigma_of_admissible D).1 N h).2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right (generated_le_of_subset (one_dvd 3)) z)
theorem finite_divisors_multiple_three (h : 0 < N) : Finite {M // 3 ∣ M ∧ M ∣ N} := by
  exact ((Set.finite_Iic N).subset (t := {M | 3 ∣ M ∧ M ∣ N}) fun _ m => Nat.le_of_dvd h m.2).to_subtype

section
include cn
theorem exists_level_multiple_for_transform (m : D.OrthogonalTripotentDecomposition M k f) (h : γ ∈ D.norm_kronecker_eq_mul M) (hy : y ∈ D.X) : analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k f y = f y := by
  exact (congrArg (· / _) (m.2 γ h y hy)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k (valuation_subring_coordinate_criterion cn (admissible_of_mem_level h) hy).1))
theorem automorphic_transform_congr (m : D.OrthogonalTripotentDecomposition M k f) (h : δ ∈ D.norm_kronecker_eq_mul 3) (e : γ * δ⁻¹ ∈ D.norm_kronecker_eq_mul M) (hy : y ∈ D.X) :
    analytic_on_complex_ball.height_estimate_of_quartic_duplication D δ k f y = analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k f y := by
  rw [← inv_mul_cancel_right γ δ, ← translate_arithmetic_action cn h hy]
  exact congrArg (· / _) (exists_level_multiple_for_transform cn m e (matrix_action_mem_of_maps_le (admissible_of_mem_level h) hy)).symm
include uniform_bound_self_adjoint_integral_matrix in
theorem exi_111 (reindex_sigma_of_admissible : RationalBoxApproximation.paired_indices_of_signed_level_realization) (h0 : 0 < M) (m : D.OrthogonalTripotentDecomposition M k f) (h : β ∈ D.norm_kronecker_eq_mul 3) : FinitelyGeneratedRelAlgClosedBase D k (analytic_on_complex_ball.height_estimate_of_quartic_duplication D β k f) ∧ FinitelyGeneratedRelAlgClosedBase D k f := by
  obtain ⟨Δ, a, b, e⟩ := exists_finite_level_representatives reindex_sigma_of_admissible D h0
  have : (fun γ (y : D.X) => analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k f y) '' D.norm_kronecker_eq_mul 3 ⊆ (fun γ (y : D.X) => analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k f y) '' Δ := by
    rintro _ ⟨γ, p, rfl⟩
    exact (e γ p).imp fun δ q => ⟨q.1, funext fun y => automorphic_transform_congr cn m (b q.1) q.2 y.2⟩
  refine ⟨⟨((uniform_bound_self_adjoint_integral_matrix D).2.2 β k f (admissible_of_mem_level h)).1 m.1, ((a.image _).subset this).subset ?_⟩, m.1, (a.image _).subset this⟩
  rintro _ ⟨γ, p, rfl⟩
  exact ⟨β * γ, mul_mem h p, funext fun y => (translate_arithmetic_action cn p y.2).symm⟩
theorem tripotent_decomposition_of_generator_invariance (d : 3 ∣ M) {S : Set (matrix_transformation_group D.n)} (s : D.norm_kronecker_eq_mul M ≤ Subgroup.closure (S ∩ D.norm_kronecker_eq_mul M)) (m : f ∈ D.affine_pullback_mem)
    (h : ∀ γ ∈ S, γ ∈ D.norm_kronecker_eq_mul M → ∀ y ∈ D.X, analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k f y = f y) : D.OrthogonalTripotentDecomposition M k f := by
  have : ∀ γ ∈ Subgroup.closure (S ∩ D.norm_kronecker_eq_mul M), γ ∈ D.norm_kronecker_eq_mul 3 ∧ ∀ y ∈ D.X, analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k f y = f y := fun γ p => by
    induction p using Subgroup.closure_induction with
    | mem γ p => exact ⟨generated_le_of_subset d p.2, h γ p.1 p.2⟩
    | one => exact ⟨one_mem _, fun y hy => by
        rw [analytic_on_complex_ball.height_estimate_of_quartic_duplication, one_matrix_action, show local_parameter D 1 = 1 from L.matrix_lift_one, automorphy_factor_one cn hy, one_pow, div_one]⟩
    | mul γ δ _ _ a b => exact ⟨mul_mem a.1 b.1, fun y hy => (translate_arithmetic_action cn b.1 hy).symm.trans
        ((congrArg (· / _) (a.2 _ (matrix_action_mem_of_maps_le (admissible_of_mem_level b.1) hy))).trans (b.2 y hy))⟩
    | inv γ _ a => exact ⟨inv_mem a.1, fun y hy => (congrArg (· / _) (a.2 _ (matrix_action_mem_of_maps_le (admissible_of_mem_level (inv_mem a.1)) hy)).symm).trans
        (duplication_height_independent cn a.1 hy)⟩
  exact ⟨m, fun γ p y hy => ((div_eq_iff (pow_ne_zero k (valuation_subring_coordinate_criterion cn (admissible_of_mem_level p) hy).1)).1 ((this γ (s p)).2 y hy)).trans
    (mul_comm _ _)⟩
end

include jacobian_matrix_identity
theorem relation_congr_on (h : K.J c k f f') (a : ∀ x ∈ D.X, f x = g x) (b : ∀ x ∈ D.X, f' x = g' x) : K.J c k g g' := by
  exact (germ_relation_iff_eventually_equal K jacobian_matrix_identity ((((jacobian_matrix_identity D K c).2.2.2.1 _ _ _ h).2.2.2.1 g').2 (eventually_mem_nhdsWithin.mono b))).2
    (eventually_mem_nhdsWithin.mono a)
theorem semilinear_relation_smul (h : K.J c k f f') (a : ℂ) : K.J c k (a • f) (c.σ a • f') := by
  have := (((jacobian_matrix_identity D K c).2.2.2.1 _ _ _ h).2.2.2.2 _ _ _ (a - 1) h).2 rfl
  rwa [map_sub, map_one, sub_smul, sub_smul, one_smul, one_smul, sub_add_cancel, sub_add_cancel] at this
theorem elimination_of_theta_pair {κ : Type} {θ θ' : complex_coordinate_condition D.n ℝ → κ → ℂ} (h : K.theta_pair_condition c k θ θ') : HomogeneousEliminationData (θ' c.y') (c.σ ∘ θ c.y) := by
  exact ⟨_, pow_ne_zero k c.ok.2.2.2.1, funext fun i => ((jacobian_matrix_identity D K c).2.2.2.1 _ _ _ (h i)).2.2.1⟩
include it in
theorem eval_eq_zero_of_mapped_theta_vanishing {r j : ℕ} {θ θ' : complex_coordinate_condition D.n ℝ → Fin r → ℂ} (B : AnalyticParametrization M k θ) (h : K.theta_pair_condition c k θ θ') {P : MvPolynomial (Fin r) ℂ}
    (p : P.IsHomogeneous j) (z : ∀ x ∈ D.X, eval (θ' x) (P.map (c.σ : ℂ →+* ℂ)) = 0) : ∀ x ∈ D.X, eval (θ x) P = 0 := by
  obtain ⟨⟨_, B, -⟩, -⟩ := B
  obtain ⟨_, -, u⟩ := B.full
  have a := (jacobian_matrix_identity D K c).2.2.2.2.1 _ _ _ _ _ P h p
  exact (it D _).2.2 0 _ number_field_generation_bounds_self isPreconnected_connectedComponentIn (fun x m => ⟨(it D _).1.1 ((u j _).2
    ⟨P, p, fun _ _ => rfl⟩).1.1 x m, 0, analyticAt_const, .of_forall fun _ => rfl⟩) _ c.ok.1 ((germ_relation_iff_eventually_equal K jacobian_matrix_identity a).1
      (relation_congr_on jacobian_matrix_identity (semilinear_relation_smul jacobian_matrix_identity a 0) (fun _ _ => zero_mul _) fun x m => by simp [z x m]))
include cn it in
theorem scalar_of_preserves_annihilator {r : ℕ} {η : complex_coordinate_condition D.n ℝ → Fin r → ℂ} (d : 3 ∣ M) (B : AnalyticParametrization M k η) (R : analytic_coordinate_family_1 η) {S : Set (matrix_transformation_group D.n)}
    (s : D.norm_kronecker_eq_mul M ≤ Subgroup.closure (S ∩ D.norm_kronecker_eq_mul M)) : ∃ Q : Set (complex_coordinate_condition D.n ℝ), Q.Finite ∧ (∀ q ∈ Q, D.complex_matrix_function_condition q) ∧
    ∀ (σ : ℂ ≃+* ℂ) (η' : complex_coordinate_condition D.n ℝ → Fin r → ℂ), (∀ i, (η' · i) ∈ D.affine_pullback_mem) → (∀ x ∈ D.X,
      (∃ c : RationalAndLocalMatrixData D, c.σ = σ ∧ c.y' = x ∧ (x ∈ Q → c.y = x) ∧ K.theta_pair_condition c k η η') ∧ ∃ c : RationalAndLocalMatrixData D, c.y' = x ∧ K.theta_pair_condition c k η η' ∧
        ∀ γ ∈ S, ∀ i, K.J c k (analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k (η · i)) (analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ k (η' · i))) → ∃ t : ℂ, t ≠ 0 ∧ ∀ x ∈ D.X, η' x = t • η x := by
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, R⟩ := R
  refine ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays, fun σ η' m h => ?_⟩
  choose A hA using fun i => show ∃ a : Fin r → ℂ, ∀ x ∈ D.X, η' x i = a ⬝ᵥ η x by
    obtain ⟨P, p, e⟩ := B.2.2.2.2 1 (η' · i) ((mul_one k).symm ▸ tripotent_decomposition_of_generator_invariance cn d s (m i) fun γ a b x hx => by
      obtain ⟨c, rfl, u, v⟩ := (h x hx).2
      exact (((((jacobian_matrix_identity D K c).2.2.2.1 _ _ _ (u i)).2.2.2.1 _).1 (relation_congr_on jacobian_matrix_identity (v γ a i) (fun _ => exists_level_multiple_for_transform cn (B.2.2.1 i) b)
        fun _ _ => rfl)).eq_of_nhdsWithin hx).symm)
    rw [← MvPolynomial.mem_homogeneousSubmodule, MvPolynomial.homogeneousSubmodule_one_eq_span_X,
      Submodule.mem_span_range_iff_exists_fun] at p
    obtain ⟨a, rfl⟩ := p
    exact ⟨a, fun x hx => (e x hx).trans (by simp [dotProduct])⟩
  have e : ∀ x ∈ D.X, of A *ᵥ η x = η' x := fun x hx => funext fun i => (hA i x hx).symm
  obtain ⟨t, t0, ht⟩ := R σ (of A) (fun x hx => by
    obtain ⟨c, rfl, rfl, u, v⟩ := (h x hx).1
    exact ⟨c.y, c.ok.1, (e _ hx).symm ▸ elimination_of_theta_pair jacobian_matrix_identity v, u⟩) fun j P p => ⟨fun z x hx => by
      obtain ⟨c, rfl, rfl, -, v⟩ := (h x hx).1
      have := ((jacobian_matrix_identity D K c).2.2.2.1 _ _ _ ((jacobian_matrix_identity D K c).2.2.2.2.1 _ _ _ _ _ P v p)).2.2.1
      simp only [z _ c.ok.1, map_zero] at this
      rw [e _ hx]
      exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ c.ok.2.2.2.1), fun z => by
      obtain ⟨c, rfl, -, -, v⟩ := (h _ exists_bounded_polynomial_coefficients).1
      exact eval_eq_zero_of_mapped_theta_vanishing jacobian_matrix_identity it B v p fun x hx => e x hx ▸ z x hx⟩
  exact ⟨t, t0, fun x hx => by rw [← e x hx, ht, smul_mulVec, one_mulVec]⟩

include cn it uniform_bound_self_adjoint_integral_matrix in
theorem analytic_condition_of_polynomial_estimate (reindex_sigma_of_admissible : RationalBoxApproximation.paired_indices_of_signed_level_realization) (fg : complex_intermediate_field_bound) (el : orthogonal_splitting_polynomial_estimate) (ex : analytic_polynomial_growth_condition_1) : eventually_exists_paired_representation_at_point := by
  intro D K Y N h0
  have h3 : 0 < 3 * N := by positivity
  obtain ⟨Δ, d1, d2, d3⟩ := exists_finite_level_representatives reindex_sigma_of_admissible D h3
  obtain ⟨S, s1, s2⟩ := (Subgroup.fg_iff _).1 (fg D _ h3)
  have mul_vec_eq_zero_of_det_ne_zero : S ⊆ D.norm_kronecker_eq_mul (3 * N) := s1 ▸ Subgroup.subset_closure
  have := finite_divisors_multiple_three h3
  let ι := {M // 3 ∣ M ∧ M ∣ 3 * N}
  have := Fintype.ofFinite ι
  have b := fun M : ι => Y.bs M (Nat.pos_of_dvd_of_pos M.2.2 h3) M.2.1
  choose j hj using fun M => (b M).1
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays eva_104 using fun M : ι => scalar_of_preserves_annihilator (K := K) cn jacobian_matrix_identity it M.2.1 (b M).2.1 (b M).2.2 (S := S ∪ Δ) fun γ p => by
    obtain ⟨δ, u, v⟩ := d3 γ (generated_le_of_subset M.2.1 p)
    rw [← inv_mul_cancel_right γ δ]
    exact mul_mem (Subgroup.closure_mono (Set.subset_inter Set.subset_union_left fun a q => generated_le_of_subset M.2.2 (mul_vec_eq_zero_of_det_ne_zero q)) (s1.ge v))
      (Subgroup.subset_closure ⟨.inr u, inv_mem_iff.1 ((mul_mem_cancel_left p).1 (generated_le_of_subset M.2.2 v))⟩)
  let o : ι := ⟨3, dvd_rfl, dvd_mul_right _ _⟩
  refine (ex D K _ _ _ (b o).2.1 (Σ M : ι, Fin (Y.r M)) (fun a => j a.1) (fun a x => Y.η a.1 x a.2) (inv_height_bound_iff_mul_mem '' (S ∪ Δ)) _
    (fun a => hj a.1 ▸ (exi_111 cn uniform_bound_self_adjoint_integral_matrix reindex_sigma_of_admissible (Nat.pos_of_dvd_of_pos a.1.2.2 h3) ((b a.1).2.1.2.2.1 a.2) (one_mem _)).2)
    ((s2.union d1).image _) (Set.forall_mem_image.2 fun γ p => (el D).2.2.1 γ (p.elim (fun p => generated_le_of_subset o.2.2 (mul_vec_eq_zero_of_det_ne_zero p)) (d2 ·)))
    (Set.finite_iUnion bracket_quadratic_form_le) fun q p => (Set.mem_iUnion.1 p).elim fun M => definable_formula_exists_arrays M q).mono fun σ ⟨θ', f', _, m, h⟩ x hx => ?_
  have e : ∀ (d : RationalAndLocalMatrixData D) γ, Eqv K (Y.w 3) (Y.η 3) d θ' (fun a : Σ M : ι, Fin (Y.r M) => j a.1) (fun a x => Y.η a.1 x a.2) f'
      (inv_height_bound_iff_mul_mem γ) → ∀ (M : ι) i, K.J d (Y.w M) (analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (Y.w M) (Y.η M · i)) (analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (Y.w M) (f' ⟨M, i⟩)) :=
    fun d γ a M i => by rw [← height_estimate_transfer, ← height_estimate_transfer, hj M]; exact a.2 ⟨M, i⟩
  choose t t0 ht using fun M : ι => eva_104 M σ (fun x i => f' ⟨M, i⟩ x) (fun i => m _) fun x hx => by
    obtain ⟨⟨c, u, v, w⟩, d, u', v', w'⟩ := h x hx
    exact ⟨⟨c, u.1, u.2.1, fun q => v (Set.mem_iUnion.2 ⟨M, q⟩), fun i => hj M ▸ w ⟨M, i⟩⟩, d, u'.2.1,
      fun i => hj M ▸ v' ⟨M, i⟩, fun γ p => e d γ (w' _ ⟨γ, p, rfl⟩) M⟩
  obtain ⟨d, u, -, w⟩ := (h x hx).2
  obtain ⟨τ, hτ⟩ := IsAlgClosed.exists_pow_nat_eq (t o) (b o).2.1.2.1
  have h_lt_532 : τ ≠ 0 := fun z => t0 o (by rw [← hτ, z, zero_pow (b o).2.1.2.1.ne'])
  obtain ⟨c, c1, -, c2, -, -, curve_point_vanishing_of_fiber_hypotheses⟩ := (jacobian_matrix_identity D K d).2.2.2.2.2.1 τ h_lt_532
  have a : ∀ M : ι, ∀ γ ∈ D.norm_kronecker_eq_mul 3, ∀ i, K.J c (Y.w M) (analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (Y.w M) (Y.η M · i))
      ((t M / τ ^ Y.w M) • analytic_on_complex_ball.height_estimate_of_quartic_duplication D γ (Y.w M) (Y.η M · i)) := fun M γ p i => by
    obtain ⟨δ, q, q'⟩ := d3 γ p
    have r := fun x => automorphic_transform_congr cn ((b M).2.1.2.2.1 i) (d2 q) (generated_le_of_subset M.2.2 q') (y := x)
    rw [curve_point_vanishing_of_fiber_hypotheses, smul_smul, mul_div_cancel₀ _ (pow_ne_zero _ h_lt_532)]
    refine relation_congr_on jacobian_matrix_identity (e d δ (w _ ⟨δ, .inr q, rfl⟩) M i) r fun x m => ?_
    rw [Pi.smul_apply, ← r x m]
    exact (congrArg (· / _) (congrFun (ht M _ (matrix_action_mem_of_maps_le (admissible_of_mem_level (d2 q)) m)) i)).trans (mul_div_assoc _ _ _)
  refine ⟨c, c1.trans u.1, c2.trans u.2.1, fun i => ?_, fun M p q => ⟨_, div_ne_zero (t0 ⟨M, p, q.mul_left 3⟩)
    (pow_ne_zero _ h_lt_532), a ⟨M, p, q.mul_left 3⟩⟩⟩
  have r := fun x => exists_level_multiple_for_transform cn ((b o).2.1.2.2.1 i) (one_mem _) (y := x)
  exact relation_congr_on jacobian_matrix_identity (a o 1 (one_mem _) i) r fun x m => by rw [hτ, div_self (t0 o), one_smul]; exact r x m

include complex_of_rooted_direction_system in
theorem eventually_analytic_orbit_relation (c : RationalAndLocalMatrixData D) (h : β ∈ D.norm_kronecker_eq_mul 3) (hy : y ∈ D.X) : ∃ m : RationalAndLocalMatrixData D, m.σ = .refl ℂ ∧ m.y = y ∧ m.y' = arithmeticAction_1 β y ∧
    ∀ k f, analytic_at_point D f (arithmeticAction_1 β y) → K.J m k (analytic_on_complex_ball.height_estimate_of_quartic_duplication D β k f) f := by
  have a := local_parameter_action_1 (admissible_of_mem_level h)
  obtain ⟨t, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1⟩ := (jacobian_matrix_identity D K c).2.2.2.2.2.2.2.2.2 _ a.1 _ hy _ (a.2.2 _ hy)
  refine ⟨t, t1, t2, matrix_submodule_bound_combined, fun k f o => (((jacobian_matrix_identity D K t).2.2.2.2.2.2.2.2.1 t1).2 _ _ _).2 ⟨matrix_submodule_bound_combined ▸ o,
    eventually_mem_nhdsWithin.mono fun x hx => ?_⟩⟩
  rw [valuation_of_lie_reduction_1, one_pow, one_smul, integral_base_of_positive_level, exists_homogeneous_block_restriction, local_parameter_action K complex_of_rooted_direction_system h hx]
  rfl
include cn complex_of_rooted_direction_system it uniform_bound_self_adjoint_integral_matrix in
theorem norm_sum_le_homogeneous_card {Y : OrthogonalMatrixSplitting D} {σ : ℂ ≃+* ℂ} (h0 : 0 < N) (h : ∀ x ∈ D.X, ∃ c : RationalAndLocalMatrixData D, c.σ = σ ∧ c.y' = x ∧ PairedRepresentationBounds K Y N c) :
    conjugate_point_condition σ (PairedRepresentationBounds K Y N) := by
  refine fun y hy => ⟨?_, h y hy⟩
  have B := (Y.bs 3 three_pos dvd_rfl).2.1
  obtain ⟨𝒯, b, -⟩ := B.1
  obtain ⟨x, hx, s, s0, e⟩ := b.model.image (σ ∘ Y.η 3 y) (fun z => b.model.ne y hy (funext fun i =>
    (map_eq_zero σ).1 (congrFun z i))) ((b.model.exists_bounded_eliminant_of_invariant_family y hy).imp fun T p => ⟨p.1, fun z => p.2 ((map_eq_zero σ).1
      ((map_prod σ _ _).trans z))⟩) fun j P p z => by
    obtain ⟨c, rfl, -, u, -⟩ := h y hy
    obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective (c.σ : ℂ →+* ℂ) c.σ.surjective P
    have := congrArg (c.σ : ℂ →+* ℂ) (eval_eq_zero_of_mapped_theta_vanishing jacobian_matrix_identity it B u (p.of_map c.σ.injective) z y hy)
    rwa [MvPolynomial.map_eval, map_zero] at this
  obtain ⟨c, rfl, rfl, u, v⟩ := h x hx
  obtain ⟨s', s1, e'⟩ := elimination_of_theta_pair jacobian_matrix_identity u
  obtain ⟨β, p, rfl⟩ := (b.sep _ c.ok.1 _ hy).1 ⟨c.σ.symm (s / s'), (map_ne_zero _).2 (div_ne_zero s0 s1), funext fun i =>
    c.σ.injective ((congrFun e i).trans (by
      rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, c.σ.apply_symm_apply,
        show c.σ _ = s' * _ from congrFun e' i, ← mul_assoc, div_mul_cancel₀ _ s1]))⟩
  obtain ⟨m, m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := eventually_analytic_orbit_relation (K := K) complex_of_rooted_direction_system jacobian_matrix_identity c p c.ok.1
  obtain ⟨n, n1, power_growth_estimate_of_le_pow, -, eight_mul_sq_le_add_three_cube⟩ := eventually_analytic_orbit_relation (K := K) complex_of_rooted_direction_system jacobian_matrix_identity c p hx
  obtain ⟨l, l1, exists_square_decomposition_of_quartic, exi_119, -, -, exists_affine_fourth_power_repr⟩ := (jacobian_matrix_identity D K m).2.2.2.2.2.2.1
  obtain ⟨d, d1, d2, d3, -, -, -, analytic_complexity_bound⟩ := (jacobian_matrix_identity D K l).2.2.2.2.2.2.2.1 c (exi_119.trans dot_product_singleton_words).symm
  obtain ⟨a, a1, a2, -, -, -, -, le_one_sub_inv_mul⟩ := (jacobian_matrix_identity D K d).2.2.2.2.2.2.2.1 n (power_growth_estimate_of_le_pow.trans d3.symm)
  have w : ∀ k (t : ℂ), ∀ f ∈ D.affine_pullback_mem, K.J c k (analytic_on_complex_ball.height_estimate_of_quartic_duplication D β k f) (t • analytic_on_complex_ball.height_estimate_of_quartic_duplication D β k f) → K.J a k f (t • f) := fun k t f o j => by
    have := semilinear_relation_smul jacobian_matrix_identity (eight_mul_sq_le_add_three_cube k f ((it D f).1.1 o.1 _ (matrix_action_mem_of_maps_le (admissible_of_mem_level p) hx))) t
    rw [n1] at this
    exact le_one_sub_inv_mul _ _ _ _ (analytic_complexity_bound _ _ _ _ ((exists_affine_fourth_power_repr _ _ _).1 (number_field_polynomial_data_2 k f ((it D f).1.1 o.1 _ hy))) j) this
  refine ⟨a, by rw [a1, d1, l1, m1, n1]; rfl, a2.trans (d2.trans (exists_square_decomposition_of_quartic.trans ad_cube_apply_eq_ad_apply)), fun i => ?_, fun M q q' => (v M q q').imp
    fun t z => ⟨z.1, fun γ o i => w _ _ _ (((uniform_bound_self_adjoint_integral_matrix D).2.2 γ _ _ (admissible_of_mem_level o)).1 ((Y.bs M (Nat.pos_of_dvd_of_pos q' h0) q).2.1.2.2.1
      i).1) (relation_congr_on jacobian_matrix_identity (z.2 _ (mul_mem o p) i) (fun x m => (translate_arithmetic_action cn p m).symm) fun x m => congrArg (t * ·) (translate_arithmetic_action cn p m).symm)⟩⟩
  have r := fun x m => (exists_level_multiple_for_transform cn (B.2.2.1 i) p (y := x) m).symm
  simpa only [one_smul] using w _ 1 _ (B.2.2.1 i).1 (relation_congr_on jacobian_matrix_identity (u i) r fun x m => (r x m).trans (one_mul _).symm)
include cn it uniform_bound_self_adjoint_integral_matrix in
theorem exists_finite_fixed_set (reindex_sigma_of_admissible : RationalBoxApproximation.paired_indices_of_signed_level_realization) (auxiliary_polynomial_substitution_1 : valuative_matrix_condition_2) (pf : indexed_substitution_condition) (transfer_definable_iff_from_distinguished_model : admissible_growth) (sp : local_coordinate_bound_of_large_subset) (affine_lie_morphism_of_torsion_fixed : compatible_etale_solutions_in_towers) (block_diagonal_adjoint : adjoint_dilate_cover) (Y : OrthogonalMatrixSplitting D) (h0 : 0 < N) :
    ∃ b : Finset ℂ, ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ b, σ z = z) → ∀ x ∈ D.X, ∃ c : RationalAndLocalMatrixData D, c.σ = σ ∧ c.y' = x ∧ PairedRepresentationBounds K Y N c := by
  classical
  have B := (Y.bs 3 three_pos dvd_rfl).2.1
  obtain ⟨Δ, d1, d2, d3⟩ := exists_finite_level_representatives reindex_sigma_of_admissible D h0
  obtain ⟨⟨𝒢, g1, g2, lift_compatibility_of_intertwining⟩, -⟩ := auxiliary_polynomial_substitution_1 D K _ _ _ B
  have := finite_divisors_multiple_three h0
  have := d1.to_subtype
  have := g1.fintype
  let ι := Σ M : {M // 3 ∣ M ∧ M ∣ N}, Fin (Y.r M) × Δ
  have := Fintype.ofFinite ι
  have b := fun M : {M // 3 ∣ M ∧ M ∣ N} => Y.bs M (Nat.pos_of_dvd_of_pos M.2.2 h0) M.2.1
  choose j hj using fun M => (b M).1
  have r : ∀ a : ι, FinitelyGeneratedRelAlgClosedBase D (Y.w 3 * j a.1) (analytic_on_complex_ball.height_estimate_of_quartic_duplication D a.2.2 (Y.w a.1) (Y.η a.1 · a.2.1)) := fun a =>
    hj a.1 ▸ (exi_111 cn uniform_bound_self_adjoint_integral_matrix reindex_sigma_of_admissible (Nat.pos_of_dvd_of_pos a.1.2.2 h0) ((b a.1).2.1.2.2.1 _) (d2 a.2.2.2)).1
  have P := pf D K _ _ _ B _ exists_bounded_polynomial_coefficients
  choose evr_100 h1 using fun i => (transfer_definable_iff_from_distinguished_model D K _ _ _ exists_bounded_polynomial_coefficients ((P 1).1 (Y.η 3 · i) (by
    rw [mul_one]; exact (exi_111 cn uniform_bound_self_adjoint_integral_matrix reindex_sigma_of_admissible three_pos (B.2.2.1 i) (one_mem _)).2))).2.1
  choose blm_100 h2 using fun a : 𝒢 × Fin D.n × Fin D.n => (transfer_definable_iff_from_distinguished_model D K _ _ _ exists_bounded_polynomial_coefficients ((P _).2 _ (g2 _ a.1.2) a.2.1 a.2.2)).2.1
  choose def_100 h3 using fun a => (transfer_definable_iff_from_distinguished_model D K _ _ _ exists_bounded_polynomial_coefficients ((P _).1 _ (r a))).2.1
  refine ⟨Finset.univ.biUnion evr_100 ∪ Finset.univ.biUnion blm_100 ∪ Finset.univ.biUnion def_100 ∪
    Finset.univ.image fun a : Fin D.n × Fin D.n => D.exi_101 D.y₀ a.1 a.2, fun σ h x hx => ?_⟩
  simp only [Finset.forall_mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.forall_mem_image,
    forall_exists_index, forall_true_left] at h
  obtain ⟨⟨⟨shifted_commutator_sandwich_eq_zero, mul_106⟩, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩, scaled_product_le_scaled_sq⟩ := h
  let c : RationalAndLocalMatrixData D := ⟨σ, _, _, 1, 1, exists_bounded_polynomial_coefficients, exists_bounded_polynomial_coefficients, ⟨by simp, by simp⟩, one_ne_zero, by
    rw [show (D.exi_101 D.y₀).map σ = D.exi_101 D.y₀ from Matrix.ext fun i j => @scaled_product_le_scaled_sq (i, j), mul_one, one_mul, holds_after_finite_extension.NaturalScalarFamilyCondition.annihilator_idempotent D.mem]⟩
  have u : K.theta_pair_condition c (Y.w 3) (Y.η 3) (Y.η 3) := fun i => by
    simpa only [mul_one] using h1 i c rfl rfl rfl rfl fun z => shifted_commutator_sandwich_eq_zero z i
  obtain ⟨f', v, w⟩ := affine_lie_morphism_of_torsion_fixed D K _ _ _ B c _ _ ι _ _ number_field_generation_bounds_self (block_diagonal_adjoint D _ exists_bounded_polynomial_coefficients).2.1 (fun x hx => by
    obtain ⟨G, p, q⟩ := lift_compatibility_of_intertwining x hx
    obtain ⟨𝒯, t, -⟩ := B.1
    obtain ⟨s1, s2⟩ := sp D K _ _ _ B c _ _ _ G.2 _ (g2 G p) u (fun i l => h2 (⟨G, p⟩, i, l) c rfl rfl rfl rfl fun z => mul_106 z _)
      number_field_generation_bounds_self isPreconnected_connectedComponentIn exists_bounded_polynomial_coefficients (fun y hy => ⟨fun i => (it D _).1.1 (t.integral_of_derivation_valuation_bounds i).1 y hy,
        fun i l => (it D _).1.1 ((g2 G p).1 i l).1 y hy⟩) x hx
    obtain ⟨y, hy, e⟩ := s1 𝒯 t (t.model.exists_bounded_eliminant_of_invariant_family x hx) (t.model.ne x hx)
    exact (s2 y hy q e).imp fun d z => ⟨z.1, z.2.2.1, z.2.2.2.1⟩) exists_bounded_polynomial_coefficients u r
  obtain ⟨d, a, a'⟩ := w x hx
  refine ⟨d, a.1, a.2.1, a.2.2, fun M p q => ⟨1, one_ne_zero, fun γ o i => ?_⟩⟩
  obtain ⟨δ, s, s'⟩ := d3 γ o
  have z := fun x => automorphic_transform_congr cn ((b ⟨M, p, q⟩).2.1.2.2.1 i) (d2 s) (generated_le_of_subset q s') (y := x)
  have e := (it D _).2.2 _ _ number_field_generation_bounds_self isPreconnected_connectedComponentIn (fun y hy => ⟨(w y hy).elim fun d z => z.1.2.1 ▸
    ((jacobian_matrix_identity D K d).2.2.2.1 _ _ _ (z.2 _)).2.1, (it D _).1.1 (r _).1.1 y hy⟩) _ exists_bounded_polynomial_coefficients ((((jacobian_matrix_identity D K c).2.2.2.1 _ _ _
      (v ⟨⟨M, p, q⟩, i, δ, s⟩)).2.2.2.1 _).1 (h3 _ c rfl rfl rfl rfl fun z => ad_mul_vec_eq_inclusion_mul_ad_mul_projection z _))
  have := relation_congr_on jacobian_matrix_identity (a' ⟨⟨M, p, q⟩, i, δ, s⟩) z fun x m => (e m).trans (z x m)
  rw [one_smul]
  exact hj ⟨M, p, q⟩ ▸ this
include cn complex_of_rooted_direction_system it uniform_bound_self_adjoint_integral_matrix in
theorem algebraicity_of_galois_estimate (reindex_sigma_of_admissible : RationalBoxApproximation.paired_indices_of_signed_level_realization) (auxiliary_polynomial_substitution_1 : valuative_matrix_condition_2) (pf : indexed_substitution_condition) (transfer_definable_iff_from_distinguished_model : admissible_growth) (sp : local_coordinate_bound_of_large_subset) (affine_lie_morphism_of_torsion_fixed : compatible_etale_solutions_in_towers) (block_diagonal_adjoint : adjoint_dilate_cover) (transfer_invariant_valuation_predicate : even_theta_relations_condition_5) (galois_valuation_estimate : eventually_exists_paired_representation_at_point) : analytic_polynomial_extension_condition_3 := by
  intro D K Y N h0
  obtain ⟨b, hb⟩ := exists_finite_fixed_set (K := K) cn jacobian_matrix_identity it uniform_bound_self_adjoint_integral_matrix reindex_sigma_of_admissible auxiliary_polynomial_substitution_1 pf transfer_definable_iff_from_distinguished_model sp affine_lie_morphism_of_torsion_fixed block_diagonal_adjoint Y h0
  have T := fun σ => norm_sum_le_homogeneous_card (K := K) (Y := Y) (σ := σ) cn complex_of_rooted_direction_system jacobian_matrix_identity it uniform_bound_self_adjoint_integral_matrix h0
  exact transfer_invariant_valuation_predicate
    { carrier := {σ | conjugate_point_condition σ (PairedRepresentationBounds K Y N)}
      one_mem' := T _ (hb _ fun _ _ => rfl)
      mul_mem' := fun p q => T _ fun x hx => by
        obtain ⟨d, rfl, rfl, u, v⟩ := (p x hx).2
        obtain ⟨c, rfl, e, u', v'⟩ := (q _ d.ok.1).2
        obtain ⟨a, a1, -, a2, -, -, -, a3⟩ := (jacobian_matrix_identity D K c).2.2.2.2.2.2.2.1 d e.symm
        refine ⟨a, a1, a2, fun i => a3 _ _ _ _ (u' i) (u i), fun M m m' => ?_⟩
        obtain ⟨t, t0, w⟩ := v M m m'
        obtain ⟨s, s0, w'⟩ := v' M m m'
        exact ⟨_, mul_ne_zero ((map_ne_zero d.σ).2 s0) t0, fun γ o i => by
          rw [← smul_smul]; exact a3 _ _ _ _ (w' γ o i) (semilinear_relation_smul jacobian_matrix_identity (w γ o i) s)⟩
      inv_mem' := fun p => T _ fun x hx => by
        obtain ⟨c, rfl, rfl, u, v⟩ := (p x hx).1
        obtain ⟨a, a1, -, a2, -, -, a3⟩ := (jacobian_matrix_identity D K c).2.2.2.2.2.2.1
        refine ⟨a, a1, a2, fun i => (a3 _ _ _).1 (u i), fun M m m' => (v M m m').elim fun t w =>
          ⟨_, (map_ne_zero a.σ).2 (inv_ne_zero w.1), fun γ o i => ?_⟩⟩
        simpa only [inv_smul_smul₀ w.1] using semilinear_relation_smul jacobian_matrix_identity ((a3 _ _ _).1 (w.2 γ o i)) t⁻¹ }
    b (fun σ h => T σ (hb σ h)) ((galois_valuation_estimate D K Y N h0).mono T)

omit jacobian_matrix_identity
theorem all : True ∧ True := (fun _ _ => ⟨trivial, trivial⟩) @analytic_condition_of_polynomial_estimate @algebraicity_of_galois_estimate
end finite_scale_index.analytic_matrix_data.PolynomialExpansion_8
