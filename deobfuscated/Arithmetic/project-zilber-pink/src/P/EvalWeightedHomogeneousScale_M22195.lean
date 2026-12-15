module

public import P.LogQuadraticBound_M82282
import P.RepresentsUltralimitScalarAction_M69696
import P.EventuallyOneLeScale_M11041
import P.ExistsWeightedLocalFamily_M07773
import P.FinitePlaceSumBound_M08401

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.number_field_zeta_condition
open MetricCone Con_101

namespace ResidueDerivationData
variable {R : UltrafilterScale} {S : ResidueDerivationData R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.IteratedIdealBounds}

theorem leading_sum_add {y y' : S.A.M.F} {ρ ρ' : ℕ} (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) (h' : weighted_atlas_transform.is_bounded_integral_filtration y' ρ')
    (hc : filtration_pair_condition_1 y y') (φ : S.A.M.Sub Unit → ℝ) :
    weighted_atlas_transform.is_bounded_integral_filtration (y ⊞₂ y') (ρ + ρ') ∧ ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂
        y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i)
          := by
  exact ⟨h.box h', PrimeDistributions_1.sum_steps_direct_sum h h' hc φ⟩

theorem SubmoduleLimitModel.height_add_of_compatible (h : S.SubmoduleLimitModel y x.1) (h' : S.SubmoduleLimitModel y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), filtration_pair_condition_1 (y i) (y' i)) : S.ht (fun i => y i ⊞₂ y' i) = S.ht y +
        S.ht y' := by
  obtain ⟨ρ, hρ, -⟩ := h.1.range
  obtain ⟨ρ', h_loc_17569, -⟩ := h'.1.range
  refine filter_value_eq_of_corner_bounds (((SmallRangeSequence.tendsto_height_and_nonneg h.1).1.add (SmallRangeSequence.tendsto_height_and_nonneg h'.1).1).congr' ?_)
  filter_upwards [hc] with i hi
  rw [PrimeDistributions_1.filtration_functional_add S.d (h.1.fin i) (h'.1.fin i) (hρ i) (h_loc_17569 i) hi, add_div]

private theorem SubmoduleLimitModel.exists_supported_approximation (h : S.SubmoduleLimitModel y x.1) (a : ℕ) : ∃ w, S.SubmoduleLimitModel w (S.prime_weight_bound_of_uniform_estimate a x).1 ∧
    (∀ i, weighted_atlas_transform.is_bounded_integral_filtration (w i) (2 * a * S.lam i)) ∧ ∀ i, PrimeDistributions_1.satisfies_submodule_family (w i) (y i) := by
  obtain ⟨ρ, hρ, -⟩ := h.1.range
  choose w witt_linear_map hD hd hI hs using fun i =>
    PrimeDistributions_1.exists_supported_approximation S.d (h.1.fin i) (hρ i) ((a : ℝ≥0) * S.lam i)
  have hI' : ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (w i) (2 * a * S.lam i) := fun i => by
    simpa [mul_assoc, ← Nat.cast_mul] using hI i
  obtain ⟨y', hy', -, hdist, -⟩ := SubmoduleLimitModel.prime_weight_bound_of_uniform_estimate (S := S) h (a : ℝ≥0)
  have h5 : ∀ i, dist (y' i) (w i) ≤ 5 := fun i => by
    linarith [(dist_triangle_right _ _ _).trans (add_le_add (hdist i) (hd i))]
  have hm : Ari_102.paired_integrals_eq_diagonal (S.A.M.Sub Unit) = 1 := by rw [Fin_101.paired_diagonal_sub_eq, S.A.mass]; simp
  have h_loc_21451 : ∀ i, |(w i).mul_volume_ball_le_lintegral_of_circle_average - (y' i).mul_volume_ball_le_lintegral_of_circle_average| ≤ 5 := fun i => abs_le_of_sq_le_sq (by
    nlinarith [Mri_100.dist_sq_eq_base_add_coord_sq hm (w i) (y' i), dist_comm (w i) (y' i), h5 i,
      dist_nonneg (x := w i) (y := y' i)]) (by norm_num)
  have adm : S.SmallRangeSequence w :=
    { fin := witt_linear_map
      range := ⟨fun i => 2 * a * S.lam i, hI',
        ((RealScaleEstimates.lambda_is_big_o_tenth S).const_mul_left (2 * a : ℝ)).congr_left
          fun i => by push_cast; ring⟩
      mean := RealScaleEstimates.little_o_of_div_tendsto_zero S (by simpa [sub_div] using
        (RealScaleEstimates.tendsto_div_scale_of_bounded S (.of_forall h_loc_21451)).add hy'.1.mean.tendsto_div_nhds_zero)
      height := (Asymptotics.isBigO_of_le _ fun i => by
        simpa [abs_of_nonneg, S.d.degree_nonneg_of_rank_zero, witt_linear_map i, h.1.fin i] using hD i).trans h.1.height }
  exact ⟨w, SubmoduleLimitModel.limit_model_of_dist_div_tendsto_zero hy' adm (RealScaleEstimates.tendsto_div_scale_of_bounded S
    (.of_forall fun i => by rw [abs_of_nonneg dist_nonneg]; exact h5 i)), hI', hs⟩

private theorem bounded_filtration_of_term_bounds {w : ℕ → S.A.M.F} (h : S.SubmoduleLimitModel y x.1) (hw : S.SubmoduleLimitModel w z.1) {ρ r : ℕ →
    ℕ} {c : ℕ}
    (int : ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y i) (ρ i)) (is_integral_of_jet_coordinates : ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (w i) (r i)) (hρ : ∀ i, ρ i ≤ c *
        S.lam i)
    (hr : ∀ i, r i ≤ c * S.lam i) :
    Tendsto (fun i => S.d.leading_derivative_estimate (y i) (w i) (ρ i) (r i) (u₀ R i) / ((S.lam i : ℝ) ^ 2 * Real.log
        (u₀ R i)))
      (R.U : Filter ℕ) (𝓝 (S.point_pair_value x z)) := by
  have key := (S.filtered_limit_of_affine_relation inf_affine_relations_depth_one.1).leading_derivative_estimate x z y w ρ r c (fun i => (u₀ R i : ℚ)) 1 h hw
    (.of_forall fun i => ⟨int i, is_integral_of_jet_coordinates i, by exact_mod_cast hρ i, by exact_mod_cast hr i, by
      rw [Nat.abs_cast]
      exact_mod_cast (Nat.one_le_ceil_iff.mpr (Real.exp_pos _) : 1 ≤ u₀ R i)⟩)
          (tendsto_const_nhds.congr' ?_)
  · simpa [point_pair_value] using key
  filter_upwards [RealScaleEstimates.eventually_one_le_scale R] with i blo_104
  simp [div_self (Real.log_pos (show (1 : ℝ) < u₀ R i from
    (Real.one_lt_exp_iff.mpr (by linarith)).trans_le (Nat.le_ceil _))).ne']

private theorem point_pairing_invariant (h : S.SubmoduleLimitModel y x.1) (h' : S.SubmoduleLimitModel y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), filtration_pair_condition_1 (y i) (y' i)) (z : S.X) (a : ℕ) :
    S.point_pair_value (S.prime_weight_bound_of_uniform_estimate a x ⊞ S.prime_weight_bound_of_uniform_estimate a x') (S.prime_weight_bound_of_uniform_estimate a z) =
      S.point_pair_value (S.prime_weight_bound_of_uniform_estimate a x) (S.prime_weight_bound_of_uniform_estimate a z) + S.point_pair_value (S.prime_weight_bound_of_uniform_estimate a x') (S.prime_weight_bound_of_uniform_estimate a z) := by
  obtain ⟨w, hw, differential_subsystem_condition, ope_100⟩ := SubmoduleLimitModel.exists_supported_approximation h a
  obtain ⟨w', hw', h_arg_12526, h_le_2242⟩ := SubmoduleLimitModel.exists_supported_approximation h' a
  obtain ⟨v, wed_100, exists_uniform_adjoint_residual_bound, -⟩ := SubmoduleLimitModel.exists_supported_approximation (S.rep_limit_model z) a
  have t := fun i => le_refl (2 * a * S.lam i)
  refine tendsto_nhds_unique (bounded_filtration_of_term_bounds (hw.box hw').1 wed_100 (fun i => (differential_subsystem_condition i).box (h_arg_12526 i)) exists_uniform_adjoint_residual_bound
    (c := 4 * a) (by intro; ring_nf; rfl) (by intro; nlinarith))
    (((bounded_filtration_of_term_bounds hw wed_100 differential_subsystem_condition exists_uniform_adjoint_residual_bound t t).add (bounded_filtration_of_term_bounds hw' wed_100 h_arg_12526 exists_uniform_adjoint_residual_bound t t)).congr' ?_)
  filter_upwards [hc] with i hi
  rw [PrimeDistributions_1.leading_add S.d (differential_subsystem_condition i) (h_arg_12526 i) ((ope_100 i).filtration_pair_of_submodule_family (h_le_2242 i) hi), add_div]

theorem SubmoduleLimitModel.point_pair_value_add_left (h : S.SubmoduleLimitModel y x.1) (h' : S.SubmoduleLimitModel y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), filtration_pair_condition_1 (y i) (y' i)) (z : S.X) : S.point_pair_value (x ⊞ x') z = S.point_pair_value x z +
        S.point_pair_value x' z := by
  have hl := S.exists_bihomogeneous_coordinates (inf_affine_relations_depth_one (R := R)).1
  have scaled_matrix_product_expansion : ∀ u : S.X, Tendsto (fun a : ℕ => S.prime_weight_bound_of_uniform_estimate a u) atTop (𝓝 u) :=
    fun u => (S.tendsto_approx_self u).comp tendsto_natCast_atTop_atTop
  have tendsto_padic_of_pow_dvd_sub := (hl.continuous_nu.tendsto z).comp (scaled_matrix_product_expansion z)
  have L := hl.tendsto_normalized_local_pairing ((MetricConeWithPairing.continuous_pair_add.tendsto _).comp ((scaled_matrix_product_expansion x).prodMk_nhds (scaled_matrix_product_expansion x'))) tendsto_padic_of_pow_dvd_sub
  exact tendsto_nhds_unique L (((hl.tendsto_normalized_local_pairing (scaled_matrix_product_expansion x) tendsto_padic_of_pow_dvd_sub).add (hl.tendsto_normalized_local_pairing (scaled_matrix_product_expansion x') tendsto_padic_of_pow_dvd_sub)).congr
    fun a => (point_pairing_invariant h h' hc z a).symm)

private theorem prime_discrepancy_sum_nonneg (U U' : S.A.M.Sub Unit) :
    0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.prime_local_discrepancy ℓ U U' :=
  tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
    ENNReal.toReal_nonneg

private theorem eventually_one_le_scale_mul : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ S.lam i * R.J i := by
  filter_upwards [R.hU (S.tendsto_lambda_at_top_1.eventually_ge_atTop 1), R.hU (R.blo_104.eventually_ge_atTop 1)]
    with i h₁ h₂
  have : (1 : ℝ) ≤ S.lam i := by exact_mod_cast h₁
  nlinarith

theorem IsTerm.tendsto_prime_pair_sum (h : S.IsTerm T) (h' : S.IsTerm T') : Tendsto (fun i =>
    (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.prime_local_discrepancy ℓ (T i) (T' i)) / (S.lam i * R.J i)) (R.U : Filter
        ℕ)
    (𝓝 (S.exists_padic_embedding T T')) := by
  have e := ((h.ana_100 h').tendsto_normalized_degree.add (h.log_quadratic_bound h').tendsto_normalized_degree).sub (h.tendsto_normalized_degree.add h'.tendsto_normalized_degree)
  refine tendsto_ultrafilter_of_bounded_1 _ (C := S.coefficient_bound_of_algebraic_independence (T ⊔ T') + S.coefficient_bound_of_algebraic_independence (T ⊓ T') - (S.coefficient_bound_of_algebraic_independence T + S.coefficient_bound_of_algebraic_independence T') + 5) ?_
  filter_upwards [e.eventually (gt_mem_nhds (lt_add_one _)), S.eventually_one_le_scale_mul] with i hi h1
  have hp : (0 : ℝ) < S.lam i * R.J i := by linarith
  have hs := S.d.generated_sup_and_bound (h.word i) (h'.word i)
  simp only [Pi.sup_apply, Pi.inf_apply, Fintype.card_unit, ← add_div, ← sub_div,
    div_lt_iff₀ hp] at hi hs
  rw [abs_of_nonneg (div_nonneg (prime_discrepancy_sum_nonneg _ _) hp.le), div_le_iff₀ hp]
  push_cast at hs
  linarith

theorem IsTerm.term_pairing_nonneg (h : S.IsTerm T) (h' : S.IsTerm T') : 0 ≤ S.exists_padic_embedding T T' :=
  ge_of_tendsto (h.tendsto_prime_pair_sum h') (S.eventually_one_le_scale_mul.mono fun _ hi =>
    div_nonneg (prime_discrepancy_sum_nonneg _ _) (by linarith))

private theorem IsTerm.tendsto_coefficient_defect (h : S.IsTerm T) (h' : S.IsTerm T') :
    Tendsto (fun i => S.d.profile_distance (S.ideal_bound_term T i) (S.ideal_bound_term T' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U :
        Filter ℕ)
      (𝓝 (S.coefficient_bound_of_algebraic_independence (T ⊔ T') + S.coefficient_bound_of_algebraic_independence (T ⊓ T') - S.coefficient_bound_of_algebraic_independence T - S.coefficient_bound_of_algebraic_independence T' - S.exists_padic_embedding T T')) := by
  refine Tendsto.congr' ?_ (((((h.ana_100 h').tendsto_normalized_degree.add (h.log_quadratic_bound h').tendsto_normalized_degree).sub
    h.tendsto_normalized_degree).sub h'.tendsto_normalized_degree).sub (h.tendsto_prime_pair_sum h'))
  filter_upwards [eventually_one_le_scale_mul (S := S)] with i hi
  rw [ideal_bound_term, ideal_bound_term, PrimeDistributions_1.degree_defect_smul S.d (h.word i) (h'.word i)]
  simp only [Pi.sup_apply, Pi.inf_apply, NNReal.coe_natCast]
  field_simp

private theorem ideal_filtration_mono (le : T' ≤ T) (i : ℕ) : filtration_pair_condition_1 (S.ideal_bound_term T i) (S.ideal_bound_term T' i) :=
  ((PrimeDistributions_1.smul_satisfies_submodule_family _ _).represents_ultralimit_scalar_action _).filtration_pair_of_submodule_family ((PrimeDistributions_1.smul_satisfies_submodule_family _ _).represents_ultralimit_scalar_action _)
    (PrimeDistributions_1.residual_subspace_relation (le i))

theorem IsTerm.subspace_weight_supermodular (h : S.IsTerm T) (h' : S.IsTerm T') (z : S.X) :
    S.subspace_weight z T + S.subspace_weight z T' + S.exists_padic_embedding T T' ≤ S.subspace_weight z (T ⊔ T') + S.subspace_weight z (T ⊓ T') := by
  have key := bounded_filtration_comparison_1 (S := S) (c := 1) (inf_affine_relations_depth_one (R := R)).1 rfl (S.valuation_estimate_of_local_coordinates.ν (P₀ R) z)
    h.submodule_limit_of_lift h'.submodule_limit_of_lift (by simpa using ideal_term_bounded T) (by simpa using ideal_term_bounded T')
    (.of_forall fun _ => le_rfl) (h.tendsto_coefficient_defect h')
  have := (h.ana_100 h').submodule_limit_of_lift.point_pair_value_add_left (h.log_quadratic_bound h').submodule_limit_of_lift (.of_forall (ideal_filtration_mono inf_le_sup)) z
  rw [(inf_affine_relations_depth_one (R := R)).2, one_mul] at key
  rw [← h.lattice_sum_eq_join_meet h'] at this
  change S.point_pair_value _ z + S.point_pair_value _ z - S.point_pair_value _ z ≤ _ at key
  simp only [subspace_weight]
  linarith

theorem eval_weighted_homogeneous_scale (S : ResidueDerivationData R) : S.valuation_estimate_of_local_coordinates.RationalUltrascale := by
  intro u u' ξ coordinate_values x z hu hu' e
  set t : ℝ := ξ * (PadicComplexValuation.inf u).depth R
  have t0 : 0 ≤ t := mul_nonneg ξ.2 (hu.2.2 u rfl).le
  set c : ℕ → ℕ := fun i => ⌈Real.exp (t * R.J i)⌉₊
  have hac : ∀ i, 0 < 1 ∧ 1 ≤ c i := fun i => ⟨one_pos, Nat.one_le_ceil_iff.2 (Real.exp_pos _)⟩
  have b : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i ∧ t * R.J i ≤ Real.log (c i) ∧
      Real.log (c i) ≤ t * R.J i + Real.log 2 := (RealScaleEstimates.eventually_one_le_scale R).mono fun i h => by
    have := Real.one_le_exp (mul_nonneg t0 (by linarith) : 0 ≤ t * R.J i)
    have : (c i : ℝ) < Real.exp (t * R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    have h3 : Real.exp (t * R.J i) ≤ c i := Nat.le_ceil _
    refine ⟨h, (Real.le_log_iff_exp_le (by linarith)).2 h3, ?_⟩
    rw [← Real.log_exp (t * R.J i), ← Real.log_mul (Real.exp_pos _).ne' two_ne_zero]
    exact Real.log_le_log (by linarith) (by linarith)
  have hc : R.finite_family_count_condition (algebraic_relation_of_cofinite_specializations c) := ⟨t + 1, b.mono fun i hi => by
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), ← Real.exp_log (Nat.cast_pos.2 (hac
        i).2)]
    exact Real.exp_le_exp.2 (by nlinarith [Real.log_two_lt_d9, hi.1, hi.2.2])⟩
  have hs : R.hom_100 (fun i => Real.log (c i / ((1 : ℕ) : ℝ))) = t := R.padic_limit_eq_of_congruent <| by
    simp only [Nat.cast_one, div_one]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ((tendsto_const_nhds (x := Real.log 2)).div_atTop
          UltrafilterScale.index_tendsto_at_top).const_add t)
      (b.mono fun i hi => by rw [le_div_iff₀ (by linarith)]; exact hi.2.1)
      (b.mono fun i hi => ?_)
    rw [div_le_iff₀ (by linarith [hi.1]), add_mul, div_mul_cancel₀ _ (by linarith [hi.1])]
    linarith [hi.2.2]
  exact (S.log_distance_eq_depth_mul hac hc u ξ x z hu hs).symm.trans (S.log_distance_eq_depth_mul hac hc u' coordinate_values x z hu' (hs.trans e))

end ResidueDerivationData
end Ari_102.number_field_zeta_condition
