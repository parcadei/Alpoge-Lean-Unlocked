import P.MapPowAndAevalOfMapMulRight_M29272
import P.ExistsGeometricBoundOfGenerators_M57893
import P.FilterTopologyCondition_M86483

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.analytic_on_complex_ball.Y
open Matrix Complex Filter Topology Metric
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition zilber_pink_height_bound_13)
open finite_scale_index.N.AnalyticDerivatives (matrix_condition_mul_1)
open finite_scale_index.analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients local_parameter_action_1)
open finite_scale_index.L (exists_congruent_lift_of_small_coordinates lift_mul_inv_and_inv_mul lift_mul_eq_lift_add congruent_lift_transformation)
variable {D : IsHypersurfacePresentation} {γ : matrix_transformation_group D.n}

theorem matrix_action_comp_1 (γ δ : matrix_transformation_group D.n) (x : complex_coordinate_condition D.n ℝ) : arithmeticAction_1 γ (arithmeticAction_1 δ x) = arithmeticAction_1 (γ * δ) x :=
  (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ x) (lift_mul_eq_lift_add γ δ).symm)
theorem arithmetic_action_one_apply (x : complex_coordinate_condition D.n ℝ) : arithmeticAction_1 1 x = x := (congrArg (· *ᵥ x) L.matrix_lift_one).trans (one_mulVec x)
theorem arithmetic_action_mem_of_mem (h : real_matrix_condition D.L D.y₀ γ) {x : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X) : arithmeticAction_1 γ x ∈ D.X := h.2.subset ⟨x, hx, rfl⟩
theorem local_parameter_intertwines (h : real_matrix_condition D.L D.y₀ γ) (Z : complex_coordinate_condition D.n ℂ) : D.e2 (local_parameter D γ *ᵥ Z) * local_parameter D γ = local_parameter D γ * D.e2 Z := by
  have e : ad D.L ℂ (local_parameter D γ *ᵥ Z) * local_parameter D γ = local_parameter D γ * ad D.L ℂ Z := ((local_parameter_action_1 h).1.2 Z).symm
  rw [IsHypersurfacePresentation.e2, IsHypersurfacePresentation.e2, add_mul, add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, sq, sq, mul_assoc, e, ← mul_assoc,
    e, one_mul, mul_one, mul_assoc]
theorem cast_matrix_mul_vec_sum (R : Type) [CommRing R] (γ : matrix_transformation_group D.n) {m : ℕ} (N : Fin m → complex_coordinate_condition D.n ℤ) (z : Fin m → R) :
    (∑ j, z j • fun i => ((γ.1 *ᵥ N j) i : R)) = exists_congruent_lift_of_small_coordinates R γ *ᵥ ∑ j, z j • fun i => (N j i : R) := by
  rw [mulVec_sum]
  exact Finset.sum_congr rfl fun j _ => by
    rw [mulVec_smul]; congr 1; exact funext fun i => RingHom.map_mulVec (Int.castRingHom R) γ.1 (N j) i
theorem period_uniformization_of_local_parameter (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (h : real_matrix_condition D.L D.y₀ γ) (a : D.CompactDomainData) (z : Fin a.m → ℂ) {x y : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X)
    (t : D.PeriodUniformization (a.complex_linear_combination_1 z) x y) : ProductFieldAutomorphism D (D.e2 (local_parameter D γ *ᵥ a.complex_linear_combination_1 z)) ∧ D.PeriodUniformization (local_parameter D γ *ᵥ a.complex_linear_combination_1 z) (arithmeticAction_1 γ x) (arithmeticAction_1 γ y) := by
  have a1 : ProductFieldAutomorphism D (D.e2 (local_parameter D γ *ᵥ a.complex_linear_combination_1 z)) := by
    rw [← mul_nonsing_inv_cancel_right (local_parameter D γ) (D.e2 _) (local_parameter_action_1 h).1.1, local_parameter_intertwines h]
    exact matrix_condition_mul_1 (matrix_condition_mul_1 (local_parameter_action_1 h).1 (product_automorphism_of_coordinates weighted_projectors_mul_inverse a z)) (N.AnalyticDerivatives.product_automorphism_inv (local_parameter_action_1 h).1 (mul_nonsing_inv _ (local_parameter_action_1 h).1.1))
  exact ⟨a1, (action_iff_mul_action weighted_projectors_mul_inverse hx (local_parameter_action_1 h).1 ((local_parameter_action_1 h).2.2 x hx) a1).2
    (local_parameter_intertwines h _ ▸ (action_iff_mul_action weighted_projectors_mul_inverse hx (product_automorphism_of_coordinates weighted_projectors_mul_inverse a z) t (local_parameter_action_1 h).1).1 ((local_parameter_action_1 h).2.2 y t.1))⟩
theorem exists_period_uniformization_lift (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (h : real_matrix_condition D.L D.y₀ γ) (a : D.CompactDomainData) {z : Fin a.m → ℂ} (hz : ∀ j, 0 ≤ (z j).im)
    {x y : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X) (t : D.PeriodUniformization (local_parameter D γ *ᵥ a.complex_linear_combination_1 z) (arithmeticAction_1 γ x) y) : ∃ y', D.PeriodUniformization (a.complex_linear_combination_1 z) x y' ∧ y = arithmeticAction_1 γ y' :=
  (a.pos z hz x hx).imp fun _ t' => ⟨t', (symplectic_transform_formula weighted_projectors_mul_inverse (arithmetic_action_mem_of_mem h hx) (period_uniformization_of_local_parameter weighted_projectors_mul_inverse h a z hx t').1 t).symm.trans
    (symplectic_transform_formula weighted_projectors_mul_inverse (arithmetic_action_mem_of_mem h hx) (period_uniformization_of_local_parameter weighted_projectors_mul_inverse h a z hx t').1 (period_uniformization_of_local_parameter weighted_projectors_mul_inverse h a z hx t').2)⟩
def transform_compact_domain (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (h : real_matrix_condition D.L D.y₀ γ) (a : D.CompactDomainData) : D.CompactDomainData where
  m := a.m
  N j := γ.1 *ᵥ a.N j
  K := arithmeticAction_1 γ '' a.K
  exists_finite_valuation_cover_2 := ⟨a.exists_finite_valuation_cover_2.1.image (continuous_const.matrix_mulVec continuous_id), Set.image_subset_iff.2 fun _ m => arithmetic_action_mem_of_mem h (a.exists_finite_valuation_cover_2.2 m)⟩
  ind := a.ind.map' γ.1.mulVecLin (LinearMap.ker_eq_bot.2 (mulVec_injective_of_isUnit γ.isUnit))
  adjoint_commutator_estimate i j k := ⟨by rw [mulVec_mulVec, ← h.1, ← mulVec_mulVec, (a.adjoint_commutator_estimate i j k).1, mulVec_zero], γ.isUnit.mul_right_cancel (by
    rw [mul_assoc, ← h.1, ← mul_assoc, mul_assoc _ _ γ.1, ← h.1, ← mul_assoc, ← h.1, mul_assoc γ.1, mul_assoc γ.1,
      (a.adjoint_commutator_estimate i j k).2, mul_zero, zero_mul])⟩
  pos z hz x hx := by
    obtain ⟨x', m, rfl⟩ := h.2.superset hx
    obtain ⟨y, t⟩ := a.pos z hz x' m
    exact ⟨_, by rw [cast_matrix_mul_vec_sum]; exact (period_uniformization_of_local_parameter weighted_projectors_mul_inverse h a z m t).2⟩
  norm_sq_mul_pow_le_sum_of_squares := by
    obtain ⟨B, hB⟩ := a.norm_sq_mul_pow_le_sum_of_squares
    refine ⟨‖LinearMap.toContinuousLinearMap (exists_congruent_lift_of_small_coordinates ℝ γ).mulVecLin‖ * B, ?_⟩
    rintro t ht _ ⟨x, hx, rfl⟩ y tr
    rw [cast_matrix_mul_vec_sum] at tr ⊢
    obtain ⟨y, t', rfl⟩ := exists_period_uniformization_lift weighted_projectors_mul_inverse h a (z := fun j => I * t j) (fun j => by simpa using ht j) (a.exists_finite_valuation_cover_2.2 hx) tr
    exact (congrArg _ (mulVec_add _ _ _).symm).trans_le (((LinearMap.toContinuousLinearMap (exists_congruent_lift_of_small_coordinates ℝ γ).mulVecLin).le_opNorm
      _).trans (mul_le_mul_of_nonneg_left (hB t ht x hx y t') (norm_nonneg _)))
theorem linear_combination_equivariant (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (h : real_matrix_condition D.L D.y₀ γ) (a : D.CompactDomainData) (z : Fin a.m → ℂ) :
    (transform_compact_domain weighted_projectors_mul_inverse h a).complex_linear_combination_1 z = local_parameter D γ *ᵥ a.complex_linear_combination_1 z := cast_matrix_mul_vec_sum ℂ γ a.N z
theorem weighted_projector_inverse_estimate (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (cn : smooth_continuity_condition_2) (h_loc_2298 : analytic_matrix_hypothesis) (h : real_matrix_condition D.L D.y₀ γ) (h' : real_matrix_condition D.L D.y₀ γ⁻¹) {a : D.CompactDomainData} {k f}
    (l : wit_100 a k f) : wit_100 (transform_compact_domain weighted_projectors_mul_inverse h a) k (height_estimate_of_quartic_duplication D γ⁻¹ k f) := by
  obtain ⟨ε, ε0, l⟩ := l
  obtain ⟨-, C, c, hC⟩ := (h_loc_2298 D).2.1 (local_parameter D γ⁻¹)
  obtain ⟨R, hR⟩ := (transform_compact_domain weighted_projectors_mul_inverse h a).exists_finite_valuation_cover_2.1.isBounded.exists_norm_le
  refine ⟨ε / ((|C| + 1) * (1 + |R|) ^ c) ^ k, by positivity, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ z y hz t
  have b : ‖D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ⁻¹) (arithmeticAction_1 γ x)‖ ≤ (|C| + 1) * (1 + |R|) ^ c := (hC _ (arithmetic_action_mem_of_mem h (a.exists_finite_valuation_cover_2.2 hx))).trans (by
    gcongr
    exacts [(le_abs_self C).trans (le_add_of_nonneg_right zero_le_one), (hR _ ⟨x, hx, rfl⟩).trans (le_abs_self R)])
  have c1 := ((cn D).1 _ (product_automorphism_of_coordinates weighted_projectors_mul_inverse _ z) _ (arithmetic_action_mem_of_mem h (a.exists_finite_valuation_cover_2.2 hx)) y t).2.1 (local_parameter D γ⁻¹)
  have c2 := ((cn D).1 _ (local_parameter_action_1 h').1 _ (arithmetic_action_mem_of_mem h (a.exists_finite_valuation_cover_2.2 hx)) _ ((local_parameter_action_1 h').2.2 _ (arithmetic_action_mem_of_mem h (a.exists_finite_valuation_cover_2.2 hx)))).2.1
    (D.e2 (a.complex_linear_combination_1 z))
  have n0 := norm_pos_iff.2 ((cn D).1 _ (local_parameter_action_1 h').1 _ t.1 _ ((local_parameter_action_1 h').2.2 _ t.1)).1
  rw [linear_combination_equivariant weighted_projectors_mul_inverse h a z] at t c1 ⊢
  obtain ⟨y, t', rfl⟩ := exists_period_uniformization_lift weighted_projectors_mul_inverse h a hz (a.exists_finite_valuation_cover_2.2 hx) t
  rw [← local_parameter_intertwines h', mulVec_mulVec, show local_parameter D γ⁻¹ * local_parameter D γ = 1 from (lift_mul_inv_and_inv_mul γ).2, one_mulVec, c2, matrix_action_comp_1, inv_mul_cancel,
    arithmetic_action_one_apply] at c1
  rw [height_estimate_of_quartic_duplication, matrix_action_comp_1, inv_mul_cancel, arithmetic_action_one_apply, norm_div, norm_pow, le_div_iff₀ (pow_pos n0 k), mul_assoc, ← mul_pow,
    ← norm_mul, mul_comm (D.automorphy_factor_pow_ne_zero_and_continuous _ _), ← c1, norm_mul, mul_pow ‖_‖, div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← mul_assoc]
  exact mul_le_mul (l x hx z y hz t') (pow_le_pow_left₀ (norm_nonneg _) b k) (pow_nonneg (norm_nonneg _) k)
    (norm_nonneg _)

def continuous_residue_condition : Prop := ∀ (D : IsHypersurfacePresentation) (M : ℕ) U y, 0 < M → D.lie_subspace_compatible U y → ∃ 𝒞 : Set D.CompactDomainData, 𝒞.Finite ∧
  (∀ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, ∃ γ ∈ D.norm_kronecker_eq_mul M, ∃ a ∈ 𝒞, arithmeticAction_1 γ x ∈ a.set) ∧
  ∀ a ∈ 𝒞, a.K ⊆ D.analytic_sequence_of_auxiliary_hypotheses U y ∧ (∀ j, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j) ∈ U) ∧ ∃ k f, 0 < k ∧ D.OrthogonalTripotentDecomposition M k f ∧ wit_100 a k f
theorem continuous_residue_condition_of_analytic (red : valuation_reduction_principle) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (lv : F.CanonicalHeights_1) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (witt_linear_map : F.multivariate_polynomial_data_condition) (cn : smooth_continuity_condition_2) (h_loc_2298 : analytic_matrix_hypothesis) (bp : linear_relations_analytic_matrix_condition) : continuous_residue_condition := by
  intro D M U y M0 h
  obtain ⟨c, PP, c0, red⟩ := red D
  have ia := fun γ : D.norm_kronecker_eq_mul 3 => (((lv D 3).1 γ.1).1 γ.2).1
  have ib := fun γ (g : γ ∈ D.norm_kronecker_eq_mul 3) => (((lv D 3).1 γ⁻¹).1 (inv_mem g)).1
  have q : ∀ γ : matrix_transformation_group D.n, (exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ)).mulVec = arithmeticAction_1 γ := fun γ => by
    rw [show exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ) = exists_congruent_lift_of_small_coordinates ℝ γ by ext; simp [exists_positive_trace_ratio, inv_height_bound_iff_mul_mem]]; rfl
  have exists_ring_maps_with_nilpotent_images := fun γ : D.norm_kronecker_eq_mul 3 => lie_compatible_arithmetic_action D D _ U y ((lv D 3).2 _ (ia γ)) h
  choose 𝒞 f1 f2 map_ring_bifiltration_exp_mul_exp using fun p : matrix_transformation_group D.n × D.norm_kronecker_eq_mul 3 => bp D M p.1 c _ _ M0 c0 (exists_ring_maps_with_nilpotent_images p.2).1
  have : NeZero M := ⟨M0.ne'⟩
  obtain ⟨T, T1, adjoint_translation_formula, AdjointGeneratingTriple⟩ := Set.Finite.exists_subset_finite_image_eq
    (s := {p : matrix_transformation_group D.n × D.norm_kronecker_eq_mul 3 | p.1 ∈ PP ∧ (arithmeticAction_1 p.2.1 '' D.analytic_sequence_of_auxiliary_hypotheses U y ∩ {x | D.CompatibleValuationFamily p.1 c x}).Nonempty})
    (f := fun p => (p.1, arithmeticAction_1 p.2.1 '' D.analytic_sequence_of_auxiliary_hypotheses U y, exists_congruent_lift_of_small_coordinates (ZMod M) p.2.1)) ((PP.finite_toSet.prod ((PP.finite_toSet.biUnion
      fun P _ => witt_linear_map D P c U y c0 h).prod Set.finite_univ)).subset (Set.image_subset_iff.2 fun p m =>
        ⟨m.1, Set.mem_biUnion m.1 ⟨⟨_, ia p.2, rfl⟩, m.2⟩, trivial⟩)) subset_rfl
  refine ⟨⋃ p ∈ T, transform_compact_domain weighted_projectors_mul_inverse (ib _ p.2.2) '' 𝒞 p, adjoint_translation_formula.biUnion fun p _ => (f1 p).image _, fun x hx => ?_, fun a m => ?_⟩
  · obtain ⟨γ, g, P, hP, r⟩ := red x hx.1
    obtain ⟨p, hp, e⟩ := AdjointGeneratingTriple.ge ⟨(P, ⟨γ, g⟩), ⟨hP, _, ⟨x, hx, rfl⟩, r⟩, rfl⟩
    obtain ⟨rfl, e1, e2⟩ : p.1 = P ∧ arithmeticAction_1 p.2.1 '' D.analytic_sequence_of_auxiliary_hypotheses U y = arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y ∧ exists_congruent_lift_of_small_coordinates (ZMod M) p.2.1 = exists_congruent_lift_of_small_coordinates (ZMod M) γ := by
      simpa only [Prod.mk.injEq] using e
    obtain ⟨a, ha, t, t0, x', m, tr⟩ := f2 p (arithmeticAction_1 γ x) (by rw [← (exists_ring_maps_with_nilpotent_images p.2).2.1, q, e1]; exact ⟨x, hx, rfl⟩) r
    refine ⟨p.2.1⁻¹ * γ, ((lv D M).1 _).2 ⟨ia ⟨_, mul_mem (inv_mem p.2.2) g⟩, fun i j =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_⟩, _,
      Set.mem_biUnion hp ⟨a, ha, rfl⟩, t, t0, _, ⟨x', m, rfl⟩, ?_⟩
    · have := lift_mul_eq_lift_add (R := ZMod M) p.2.1⁻¹ γ
      rw [← e2, (lift_mul_inv_and_inv_mul _).2, ← L.matrix_lift_one] at this
      rw [Matrix.sub_apply, Int.cast_sub]; exact sub_eq_zero.2 (congrFun (congrFun this i) j)
    · rw [← matrix_action_comp_1]
      exact (congrArg (D.PeriodUniformization · _ _) (linear_combination_equivariant weighted_projectors_mul_inverse (ib _ p.2.2) a _)).mpr (period_uniformization_of_local_parameter weighted_projectors_mul_inverse (ib _ p.2.2) a _ (a.exists_finite_valuation_cover_2.2 m) tr).2
  · obtain ⟨p, -, a, ha, rfl⟩ := Set.mem_iUnion₂.1 m
    obtain ⟨evr_100, blm_100, k, f, com_109, hf, l⟩ := map_ring_bifiltration_exp_mul_exp p a ha
    refine ⟨?_, fun j => ?_, k, _, com_109, ((h_loc_2298 D).2.2 _ k f (ib _ (inv_mem p.2.2))).2.1 M hf,
      weighted_projector_inverse_estimate weighted_projectors_mul_inverse cn h_loc_2298 _ (ib _ (inv_mem p.2.2)) l⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨x', hx', rfl⟩ := (exists_ring_maps_with_nilpotent_images p.2).2.1.ge (evr_100 hx)
      rwa [q, matrix_action_comp_1, inv_mul_cancel, arithmetic_action_one_apply]
    · obtain ⟨x, hx, e⟩ := blm_100 j
      have : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero ((transform_compact_domain weighted_projectors_mul_inverse (ib _ p.2.2) a).N j) = exists_congruent_lift_of_small_coordinates ℚ p.2.1⁻¹ *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a.N j) :=
        funext fun i => RingHom.map_mulVec (Int.castRingHom ℚ) _ (a.N j) i
      rwa [this, ← e, show (inv_height_bound_iff_mul_mem p.2.1).mulVecLin x = exists_congruent_lift_of_small_coordinates ℚ p.2.1 *ᵥ x from rfl, mulVec_mulVec, (lift_mul_inv_and_inv_mul _).2, one_mulVec]
theorem field_extension_of_differential_bounds (h : continuous_residue_condition) : complex_intermediate_field_bound.filter_topology_condition := fun D M M0 _ => by
  obtain ⟨𝒞, a, b, c⟩ := h D M ⊤ D.y₀ M0 ⟨exists_bounded_polynomial_coefficients, fun _ _ _ _ => trivial, fun _ _ => L.mem_derivation_residue_set_top⟩
  exact ⟨𝒞, a, fun y hy => b y ⟨hy, L.mem_derivation_residue_set_top⟩, fun x hx => (c x hx).2.2⟩

end finite_scale_index.analytic_on_complex_ball.Y
