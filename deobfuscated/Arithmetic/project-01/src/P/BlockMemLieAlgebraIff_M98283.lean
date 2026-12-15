import P.IsIntegralOfPrimeLocalTests_M62199
noncomputable section
open Filter Topology UniformSpace
open scoped InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace adjoint_translation_formula
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
def forget_continuity_hom : (S →L[ℂ] S) →ₐ[ℂ] Module.End ℂ S where
  toFun := zpow_mul_mem_padic_int_iff
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
theorem block_mem_lie_algebra_iff (x : S →L[ℂ] S) (s : S) : x.completion (s : Completion S) = (x s : S) := by simp
theorem coeff_mul_sub_extremes_mem (x y : S →L[ℂ] S) (u : Completion S) : (x * y).completion u = x.completion (y.completion u) := by
  induction u using Completion.induction_on with
  | hp => exact isClosed_eq (x * y).completion.continuous (x.completion.continuous.comp y.completion.continuous)
  | ih a => rw [block_mem_lie_algebra_iff, block_mem_lie_algebra_iff, block_mem_lie_algebra_iff]; rfl
theorem exists_quartic_duplication_matrix (pl : height_data_analytic_differential_condition) (coordinate_evaluation_condition : continuous_matrix_condition_1) (sum_mul_map_sub_sum : matrix_continuity_condition_4) (scaled_det_eq_of_mem_span : matrix_continuity_condition_1) (P : ComplexOperatorData S) (exists_integral_regular_representation : P.commuting_lefschetz_and_bounded_operators) {r : ℕ} {b : Fin r → Completion S}
    (fb : P.IntegralDifferentialBasis b) {n k : ℕ} (eventually_eq_chart_transition : analytic_order_condition n (P.N - P.h)) (chart_repr_eventually_eq_comp : analytic_order_condition n (P.N + P.h)) {a : S} (ha : (a : Completion S) ∈ P.completion_submoduleᗮ)
    (h0 : P.disjoint_average_norm_dist_bounds a = 0) (h1 : thi_100 n 1 (P.N - P.h) a = a) (h2 : thi_100 n k (P.N + P.h) a = a)
    (reg : ∀ u, ComplexOperatorData.TwoPointTestFunction P.disjoint_average_norm_dist_bounds u a → (thi_100 n 0 (P.N - P.h)).completion u = u → ∃ s : S, (s : Completion S) = u ∧ P.disjoint_average_norm_dist_bounds s = a) :
    ∃ s : S, (s : Completion S) ∈ P.completion_submoduleᗮ ∧ P.disjoint_average_norm_dist_bounds s = a ∧ thi_100 n 0 (P.N - P.h) s = s ∧ thi_100 n k (P.N + P.h) s = s := by
  obtain ⟨integrable_fderiv_smul, -, -, -, -, -, hm, -, h_loc_12717, -, exists_compatible_valuation_family, -⟩ := coordinate_evaluation_condition S P exists_integral_regular_representation.1
  obtain ⟨-, -, m1, -, -, -, -, dot_product_singleton_words, -⟩ := scaled_det_eq_of_mem_span S P exists_integral_regular_representation r b fb
  unfold DifferentialHeightData at h_loc_12717 exists_compatible_valuation_family
  have nm : P.N ∈ P.hypersurface_bound_of_jacobian := Algebra.subset_adjoin (Set.mem_insert _ _)
  have valuation_specialization_of_integral_generator : ∀ j, ∀ y ∈ P.hypersurface_bound_of_jacobian, ∀ u ∈ P.completion_submoduleᗮ, (thi_100 n j y).completion u ∈ P.completion_submoduleᗮ := fun j y hy u hu => (dot_product_singleton_words _).2.2.1 (by
    rw [(m1 (thi_100 n j y) (Algebra.adjoin_le (Set.singleton_subset_iff.2 hy) (Polynomial.aeval_mem_adjoin_singleton ℂ y))).2 u, (dot_product_singleton_words u).2.2.2 hu,
      Matrix.mulVec_zero])
  have f670928 : ∀ j (y : S →L[ℂ] S), thi_100 n j (zpow_mul_mem_padic_int_iff y) = zpow_mul_mem_padic_int_iff (thi_100 n j y) := fun j y => Polynomial.aeval_algHom_apply forget_continuity_hom y _
  have h_loc_9225 : DifferentialHeightData (zpow_mul_mem_padic_int_iff (P.N - P.h)) P.disjoint_average_norm_dist_bounds (-2) := by
    show (zpow_mul_mem_padic_int_iff P.N - zpow_mul_mem_padic_int_iff P.h) * P.disjoint_average_norm_dist_bounds - P.disjoint_average_norm_dist_bounds * (zpow_mul_mem_padic_int_iff P.N - zpow_mul_mem_padic_int_iff P.h) = _
    rw [sub_mul, mul_sub, sub_sub_sub_comm, h_loc_12717, exists_compatible_valuation_family, ← sub_smul]
    norm_num
  have h_loc_20493 : zpow_mul_mem_padic_int_iff (P.N + P.h) * P.disjoint_average_norm_dist_bounds = P.disjoint_average_norm_dist_bounds * zpow_mul_mem_padic_int_iff (P.N + P.h) := sub_eq_zero.1 (by
    show (zpow_mul_mem_padic_int_iff P.N + zpow_mul_mem_padic_int_iff P.h) * P.disjoint_average_norm_dist_bounds - P.disjoint_average_norm_dist_bounds * (zpow_mul_mem_padic_int_iff P.N + zpow_mul_mem_padic_int_iff P.h) = _
    rw [add_mul, mul_add, add_sub_add_comm, h_loc_12717, exists_compatible_valuation_family, ← add_smul, neg_add_cancel, zero_smul])
  have h_loc_7146 : analytic_order_condition n (zpow_mul_mem_padic_int_iff (P.N - P.h)) := (Polynomial.aeval_algHom_apply forget_continuity_hom (P.N - P.h) _).trans ((congrArg forget_continuity_hom eventually_eq_chart_transition).trans (map_zero _))
  have extend_rational_matrix_algebra : ∀ s, thi_100 n 1 (P.N - P.h) (P.disjoint_average_norm_dist_bounds s) = P.disjoint_average_norm_dist_bounds (thi_100 n 0 (P.N - P.h) s) := fun s => by
    have := (((pl _ n _).2.2.1 h_loc_7146).2.2.2.2.2.2.1 _ h_loc_9225).2.1 0
    rw [f670928, f670928] at this
    exact LinearMap.congr_fun this s
  have add_le_of_power_bounds : ∀ s, thi_100 n k (P.N + P.h) (P.disjoint_average_norm_dist_bounds s) = P.disjoint_average_norm_dist_bounds (thi_100 n k (P.N + P.h) s) := fun s => by
    have := ((pl _ n _).1 _ _ h_loc_20493).1 k
    rw [f670928] at this
    exact LinearMap.congr_fun this s
  have arithmetic_lie_lift : Commute P.N P.h := exists_integral_regular_representation.1.sl.lefschetz_commutator ▸ (exists_integral_regular_representation.1.operators_commute.mul_right exists_integral_regular_representation.1.commute_generators).sub_right (exists_integral_regular_representation.1.commute_generators.mul_right exists_integral_regular_representation.1.operators_commute)
  have norm_bound_operator_action : Commute (P.N + P.h) (P.N - P.h) := ((Commute.refl _).sub_right arithmetic_lie_lift).add_left (arithmetic_lie_lift.symm.sub_right (Commute.refl _))
  have cm := ((pl _ n _).1 _ _ (((pl _ n _).1 _ _ norm_bound_operator_action.eq).1 k).symm).1 0
  have iA := (((pl _ n _).2.2.1 eventually_eq_chart_transition).1 0 0).trans (if_pos rfl)
  have mem_period_index_set := (((pl _ n _).2.2.1 chart_repr_eventually_eq_comp).1 k k).trans (if_pos rfl)
  obtain ⟨u, hu, s, s1, s2⟩ := sum_mul_map_sub_sum S P exists_integral_regular_representation a ha (P.disjoint_average_norm_dist_bounds, P.complex_endomorphism) (.tail _ (.tail _ (.head _))) fun s => by
    rw [Completion.inner_coe]
    exact (integrable_fderiv_smul.adj.symm s a).trans (by rw [h0, inner_zero_right])
  obtain ⟨t, t1, t2⟩ := reg ((thi_100 n 0 (P.N - P.h)).completion u) ⟨fun j => thi_100 n 0 (P.N - P.h) (s j),
    (((thi_100 n 0 (P.N - P.h)).completion.continuous.tendsto u).comp s1).congr fun j => block_mem_lie_algebra_iff _ _, by
      have := ((thi_100 n 1 (P.N - P.h)).completion.continuous.tendsto _).comp s2
      rw [block_mem_lie_algebra_iff, h1] at this
      exact this.congr fun j => (block_mem_lie_algebra_iff _ _).trans (congrArg _ (extend_rational_matrix_algebra _))⟩ (by rw [← coeff_mul_sub_extremes_mem, iA])
  have matrix_submodule_bound_combined : thi_100 n 0 (P.N - P.h) t = t := Completion.coe_injective S (by rw [← block_mem_lie_algebra_iff, t1, ← coeff_mul_sub_extremes_mem, iA])
  refine ⟨thi_100 n k (P.N + P.h) t, ?_, by rw [← add_le_of_power_bounds, t2, h2], ?_, ContinuousLinearMap.ext_iff.1 mem_period_index_set t⟩
  · rw [← block_mem_lie_algebra_iff, t1]
    exact valuation_specialization_of_integral_generator _ _ (add_mem nm hm) _ (valuation_specialization_of_integral_generator _ _ (sub_mem nm hm) _ hu)
  · exact (ContinuousLinearMap.ext_iff.1 cm t).trans (congrArg (fun v => thi_100 n k (P.N + P.h) v) matrix_submodule_bound_combined)
end adjoint_translation_formula

theorem frames_of_group_norm_conditions : ExtendedDifferentialHypotheses → Regular_1 → differentiable_continuity_condition_3 := by
  intro H reg n V _ _ _ G Z K k a ha ty loc
  obtain ⟨def_101, -, -, -, -, -, ist_100, -, matrix_criterion_of_valuation_reduction⟩ := H.ContinuousDifferentiation n V G Z K
  obtain ⟨g1, g2, lift_compatibility_of_intertwining, -⟩ := H.coordinate_algebra_intermediate_integrality n V G
  obtain ⟨exists_integral_regular_representation, b, fb⟩ := (H.finite_witnesses_for_derivation_defect_drop n V G Z).2 K
  have theta_conjugation_inverse_matrix : K.ContinuousAutomorphismLift K.P.N fun _ => G.N := def_101 _ ((H.number_field_extension_property n V G Z).2.2.2.1 _ (.head _))
  have padic_series_coeff : K.ContinuousAutomorphismLift K.P.h fun _ => G.h := def_101 _ ((H.number_field_extension_property n V G Z).2.2.2.1 _ (.tail _ (.head _)))
  have bound_mono_left : K.ContinuousAutomorphismLift (K.P.N - K.P.h) fun _ => G.N - G.h := fun s x => by
    rw [ContinuousLinearMap.sub_apply, map_sub, Pi.sub_apply, theta_conjugation_inverse_matrix, padic_series_coeff, ContinuousLinearMap.sub_apply]
  have integral_mem_local_ring : K.ContinuousAutomorphismLift (K.P.N + K.P.h) fun _ => G.N + G.h := fun s x => by
    rw [ContinuousLinearMap.add_apply, map_add, Pi.add_apply, theta_conjugation_inverse_matrix, padic_series_coeff, ContinuousLinearMap.add_apply]
  have transfer_invariant_valuation_predicate : ∀ X (T : V →L[ℂ] V), K.ContinuousAutomorphismLift X (fun _ => T) → analytic_order_condition n T → analytic_order_condition n X := fun X T h g =>
    ContinuousLinearMap.ext fun s => K.inj (funext fun x => (ist_100 _ _ _ h s x).trans
      ((ContinuousLinearMap.ext_iff.1 g _).trans (congrFun (map_zero K.ι) x).symm))
  have h1 : thi_100 n 1 (K.P.N - K.P.h) a = a := K.inj (funext fun x => (ist_100 _ _ _ bound_mono_left a x).trans (ty x).1)
  have h0 : K.P.disjoint_average_norm_dist_bounds a = 0 := K.inj (funext fun x => by
    obtain ⟨c, f, hc, hx, ev⟩ := loc x
    have e : fderiv ℝ (G.extend_finsupp_equiv f) (c x) = fderiv ℝ (G.rep (K.ι a) c) (c x) := EventuallyEq.fderiv_eq (ev.mono fun y h => h.2.2)
    have z := (H.decode_assignment n V G f _ ev.self_of_nhds.1).2.2.2.1
    have e' : G.extend_finsupp_equiv (G.rep (K.ι a) c) (c x) = G.extend_finsupp_equiv (G.extend_finsupp_equiv f) (c x) := Finset.sum_congr rfl fun j _ => by rw [exists_simple_lie_algebra_realization, exists_simple_lie_algebra_realization, e]
    rw [(((H.D2 n V G Z).1 (K.ι (K.P.disjoint_average_norm_dist_bounds a)) x).2 c ((H.D1 n Z).1 c hc).1 hx).1, (matrix_criterion_of_valuation_reduction c a hc _ (c.map_source hx)).1, e', z, map_zero, map_zero]
    rfl)
  obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := adjoint_translation_formula.exists_quartic_duplication_matrix H.A1 H.vector_submodule_of_matrix H.differential_field_condition_1 H.number_field_dedekind_domain_condition_1 K.P exists_integral_regular_representation fb (transfer_invariant_valuation_predicate _ _ bound_mono_left g1) (transfer_invariant_valuation_predicate _ _ integral_mem_local_ring g2) ha h0 h1
    (K.inj (funext fun x => (ist_100 _ _ _ integral_mem_local_ring a x).trans (ty x).2)) fun u l p => reg n V G Z K u a l p h1 loc
  exact ⟨s, s1, s2, fun x => ⟨(lift_compatibility_of_intertwining _).1 ((ist_100 _ _ _ bound_mono_left s x).symm.trans (congrFun (congrArg K.ι mul_vec_eq_zero_of_det_ne_zero) x)),
    (ist_100 _ _ _ integral_mem_local_ring s x).symm.trans (congrFun (congrArg K.ι determinant_product_equations_of_pos) x)⟩⟩
end ProjectiveVarieties_1.centralizes_rational_vector
