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
    weighted_atlas_transform.is_bounded_integral_filtration (y ⊞₂ y') (ρ + ρ') ∧ ∑ i ∈ Finset.Ioc (-((ρ + ρ' : ℕ) : ℤ)) (ρ + ρ' : ℕ), φ ((y ⊞₂ y').step i) =
      ∑ i ∈ Finset.Ioc (-(ρ : ℤ)) ρ, φ (y.step i) + ∑ i ∈ Finset.Ioc (-(ρ' : ℤ)) ρ', φ (y'.step i) :=
  ⟨h.box h', PrimeDistributions_1.sum_steps_direct_sum h h' hc φ⟩

theorem SubmoduleLimitModel.height_add_of_compatible (h : S.SubmoduleLimitModel y x.1) (h' : S.SubmoduleLimitModel y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), filtration_pair_condition_1 (y i) (y' i)) : S.ht (fun i => y i ⊞₂ y' i) = S.ht y + S.ht y' := by
  obtain ⟨ρ, scaled_pair_sum, -⟩ := h.1.range
  obtain ⟨ρ', extend_pair_index, -⟩ := h'.1.range
  refine filter_value_eq_of_corner_bounds (((SmallRangeSequence.tendsto_height_and_nonneg h.1).1.add (SmallRangeSequence.tendsto_height_and_nonneg h'.1).1).congr' ?_)
  filter_upwards [hc] with i hi
  rw [PrimeDistributions_1.filtration_functional_add S.d (h.1.fin i) (h'.1.fin i) (scaled_pair_sum i) (extend_pair_index i) hi, add_div]

private theorem SubmoduleLimitModel.exists_supported_approximation (h : S.SubmoduleLimitModel y x.1) (a : ℕ) : ∃ w, S.SubmoduleLimitModel w (S.prime_weight_bound_of_uniform_estimate a x).1 ∧
    (∀ i, weighted_atlas_transform.is_bounded_integral_filtration (w i) (2 * a * S.lam i)) ∧ ∀ i, PrimeDistributions_1.satisfies_submodule_family (w i) (y i) := by
  obtain ⟨ρ, scaled_pair_sum, -⟩ := h.1.range
  obtain ⟨v, wed_100, le, close, -⟩ := SubmoduleLimitModel.prime_weight_bound_of_uniform_estimate h a
  choose w fin hD mab_100 int steps using fun i => PrimeDistributions_1.exists_supported_approximation S.d (h.1.fin i) (scaled_pair_sum i) (a * S.lam i)
  have is_integral_of_jet_coordinates : ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (w i) (2 * a * S.lam i) := fun i => by
    simpa only [NNReal.coe_mul, NNReal.coe_natCast, ← Nat.cast_mul, Nat.ceil_natCast, mul_assoc] using int i
  refine ⟨w, (HeightConvergence.submodule_limit_of_approximation wed_100 fin is_integral_of_jet_coordinates ?_ (RealScaleEstimates.tendsto_div_scale_of_bounded S (c := 5) (.of_forall fun i => ?_))
    (c := S.ht y) fun ε hε => ?_).1, is_integral_of_jet_coordinates, steps⟩
  · simpa only [Nat.cast_mul] using (RealScaleEstimates.lambda_is_big_o_tenth S).const_mul_left ((2 : ℕ) * a : ℝ)
  · rw [abs_of_nonneg dist_nonneg]
    linarith [dist_triangle_right (v i) (w i) ((y i).prime_weight_bound_of_uniform_estimate (a * S.lam i)).exists_maximal_ideal_of_valuation, close i, mab_100 i]
  · filter_upwards [(SmallRangeSequence.tendsto_height_and_nonneg h.1).1.eventually_le_const (lt_add_of_pos_right _ hε), RealScaleEstimates.weight_pos_and_ratio_ge S]
      with i hi pos
    exact (div_le_div_of_nonneg_right (hD i) pos.le).trans hi

private theorem bounded_filtration_of_term_bounds {w : ℕ → S.A.M.F} (h : S.SubmoduleLimitModel y x.1) (hw : S.SubmoduleLimitModel w z.1) {ρ r : ℕ → ℕ} {c : ℕ}
    (int : ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (y i) (ρ i)) (is_integral_of_jet_coordinates : ∀ i, weighted_atlas_transform.is_bounded_integral_filtration (w i) (r i)) (hρ : ∀ i, ρ i ≤ c * S.lam i)
    (hr : ∀ i, r i ≤ c * S.lam i) :
    Tendsto (fun i => S.d.leading_derivative_estimate (y i) (w i) (ρ i) (r i) (u₀ R i) / ((S.lam i : ℝ) ^ 2 * Real.log (u₀ R i)))
      (R.U : Filter ℕ) (𝓝 (S.point_pair_value x z)) := by
  have ok : (P₀ R).AffineRelationSystem R := inf_affine_relations_depth_one.1
  have lim := (S.filtered_limit_of_affine_relation ok).leading_derivative_estimate x z y w ρ r c (fun i => u₀ R i) 1 h hw ?_ (tendsto_const_nhds.congr' ?_)
  · rwa [one_smul] at lim
  · filter_upwards [ok.1] with i hi
    refine ⟨int i, is_integral_of_jet_coordinates i, by exact_mod_cast hρ i, by exact_mod_cast hr i, ?_⟩
    rw [Nat.abs_cast]
    exact_mod_cast one_le_two.trans hi
  · filter_upwards [ok.eventually_log_pos] with i hi
    rw [Rat.cast_natCast, Nat.abs_cast, NNReal.coe_one]
    exact (div_self hi.ne').symm

private theorem point_pairing_invariant (h : S.SubmoduleLimitModel y x.1) (h' : S.SubmoduleLimitModel y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), filtration_pair_condition_1 (y i) (y' i)) (z : S.X) (a : ℕ) :
    S.point_pair_value (S.prime_weight_bound_of_uniform_estimate a x ⊞ S.prime_weight_bound_of_uniform_estimate a x') (S.prime_weight_bound_of_uniform_estimate a z) =
      S.point_pair_value (S.prime_weight_bound_of_uniform_estimate a x) (S.prime_weight_bound_of_uniform_estimate a z) + S.point_pair_value (S.prime_weight_bound_of_uniform_estimate a x') (S.prime_weight_bound_of_uniform_estimate a z) := by
  obtain ⟨v, wed_100, int, steps⟩ := h.exists_supported_approximation a
  obtain ⟨v', hv', is_integral_of_jet_coordinates, steps'⟩ := h'.exists_supported_approximation a
  obtain ⟨w, hw, h_arg_14772, -⟩ := (S.rep_limit_model z).exists_supported_approximation a
  have mat_110 : ∀ i, 2 * a * S.lam i ≤ 4 * a * S.lam i := fun i => by gcongr; norm_num
  have exists_int_of_linear_tests := bounded_filtration_of_term_bounds (x := S.prime_weight_bound_of_uniform_estimate a x ⊞ S.prime_weight_bound_of_uniform_estimate a x') (wed_100.box hv').1 hw (c := 4 * a)
    (fun i => (int i).box (is_integral_of_jet_coordinates i)) h_arg_14772 (fun i => le_of_eq (by ring)) mat_110
  refine tendsto_nhds_unique exists_int_of_linear_tests (((bounded_filtration_of_term_bounds wed_100 hw int h_arg_14772 mat_110 mat_110).add
    (bounded_filtration_of_term_bounds hv' hw is_integral_of_jet_coordinates h_arg_14772 mat_110 mat_110)).congr' ?_)
  filter_upwards [hc] with i hi
  rw [PrimeDistributions_1.leading_add S.d (int i) (is_integral_of_jet_coordinates i) ((steps i).filtration_pair_of_submodule_family (steps' i) hi), add_div]

theorem SubmoduleLimitModel.point_pair_value_add_left (h : S.SubmoduleLimitModel y x.1) (h' : S.SubmoduleLimitModel y' x'.1)
    (hc : ∀ᶠ i in (R.U : Filter ℕ), filtration_pair_condition_1 (y i) (y' i)) (z : S.X) : S.point_pair_value (x ⊞ x') z = S.point_pair_value x z + S.point_pair_value x' z := by
  have exists_bihomogeneous_coordinates := S.exists_bihomogeneous_coordinates (inf_affine_relations_depth_one (R := R)).1
  have clip : ∀ x : S.X, Tendsto (fun a : ℕ => S.prime_weight_bound_of_uniform_estimate a x) atTop (𝓝 x) := fun x =>
    (S.tendsto_approx_self x).comp tendsto_natCast_atTop_atTop
  have point := (exists_bihomogeneous_coordinates.continuous_radial_map.tendsto z).comp (clip z)
  have box : Tendsto (fun a : ℕ => S.prime_weight_bound_of_uniform_estimate a x ⊞ S.prime_weight_bound_of_uniform_estimate a x') atTop (𝓝 (x ⊞ x')) :=
    (MetricConeWithPairing.continuous_pair_add.tendsto (x, x')).comp (f := fun a : ℕ => (S.prime_weight_bound_of_uniform_estimate a x, S.prime_weight_bound_of_uniform_estimate a x'))
      ((clip x).prodMk_nhds (clip x'))
  exact tendsto_nhds_unique (exists_bihomogeneous_coordinates.tendsto_normalized_local_pairing box point)
    (((exists_bihomogeneous_coordinates.tendsto_normalized_local_pairing (clip x) point).add (exists_bihomogeneous_coordinates.tendsto_normalized_local_pairing (clip x') point)).congr fun a =>
      (point_pairing_invariant h h' hc z a).symm)

private theorem prime_discrepancy_sum_nonneg (U U' : S.A.M.Sub Unit) :
    0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * S.A.prime_local_discrepancy ℓ U U' :=
  tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg

private theorem eventually_one_le_scale_mul : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ S.lam i * R.J i :=
  S.eventually_one_le_scales.mono fun _ hi => one_le_mul_of_one_le_of_one_le hi.1 hi.2

theorem IsTerm.tendsto_prime_pair_sum (h : S.IsTerm T) (h' : S.IsTerm T') : Tendsto (fun i =>
    (∑' ℓ : Nat.Primes, Real.log ℓ * S.A.prime_local_discrepancy ℓ (T i) (T' i)) / (S.lam i * R.J i)) (R.U : Filter ℕ)
    (𝓝 (S.exists_padic_embedding T T')) := by
  obtain ⟨C, hC⟩ := h.deg
  obtain ⟨C', hC'⟩ := h'.deg
  refine tendsto_ultrafilter_of_bounded_1 R.U (C := C + C' + 4) ?_
  filter_upwards [hC, hC', eventually_one_le_scale_mul (S := S)] with i hi hi' one
  have sup := S.d.generated_sup_and_bound (h.word i) (h'.word i)
  rw [Fintype.card_unit, Nat.cast_one] at sup
  rw [abs_of_nonneg (div_nonneg (prime_discrepancy_sum_nonneg _ _) (by linarith)), div_le_iff₀ (by linarith)]
  linarith [S.d.nonpos _ ((h.word i).sup (h'.word i)), S.d.nonpos _ ((h.word i).inf (h'.word i))]

theorem IsTerm.term_pairing_nonneg (h : S.IsTerm T) (h' : S.IsTerm T') : 0 ≤ S.exists_padic_embedding T T' :=
  ge_of_tendsto (h.tendsto_prime_pair_sum h') ((eventually_one_le_scale_mul (S := S)).mono fun _ one =>
    div_nonneg (prime_discrepancy_sum_nonneg _ _) (by linarith))

private theorem IsTerm.tendsto_coefficient_defect (h : S.IsTerm T) (h' : S.IsTerm T') :
    Tendsto (fun i => S.d.profile_distance (S.ideal_bound_term T i) (S.ideal_bound_term T' i) / ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 (S.coefficient_bound_of_algebraic_independence (T ⊔ T') + S.coefficient_bound_of_algebraic_independence (T ⊓ T') - S.coefficient_bound_of_algebraic_independence T - S.coefficient_bound_of_algebraic_independence T' - S.exists_padic_embedding T T')) := by
  refine ((((((h.ana_100 h').tendsto_normalized_degree.add (h.log_quadratic_bound h').tendsto_normalized_degree).sub h.tendsto_normalized_degree).sub h'.tendsto_normalized_degree).sub
    (h.tendsto_prime_pair_sum h'))).congr' ?_
  filter_upwards [S.eventually_one_le_scale_1] with i one
  rw [ideal_bound_term, ideal_bound_term, PrimeDistributions_1.degree_defect_smul S.d (h.word i) (h'.word i), NNReal.coe_natCast, sq, mul_assoc,
    mul_div_mul_left _ _ (by linarith)]
  simp only [← add_div, ← sub_div, Pi.sup_apply, Pi.inf_apply]

private theorem ideal_filtration_mono (le : T' ≤ T) (i : ℕ) : filtration_pair_condition_1 (S.ideal_bound_term T i) (S.ideal_bound_term T' i) :=
  ((PrimeDistributions_1.smul_satisfies_submodule_family _ _).represents_ultralimit_scalar_action _).filtration_pair_of_submodule_family ((PrimeDistributions_1.smul_satisfies_submodule_family _ _).represents_ultralimit_scalar_action _) (PrimeDistributions_1.residual_subspace_relation (le i))

theorem IsTerm.subspace_weight_supermodular (h : S.IsTerm T) (h' : S.IsTerm T') (z : S.X) :
    S.subspace_weight z T + S.subspace_weight z T' + S.exists_padic_embedding T T' ≤ S.subspace_weight z (T ⊔ T') + S.subspace_weight z (T ⊓ T') := by
  have col := bounded_filtration_comparison_1 (c := 1) inf_affine_relations_depth_one.1 rfl (S.valuation_estimate_of_local_coordinates.ν (P₀ R) z) h.submodule_limit_of_lift h'.submodule_limit_of_lift
    (fun i => (one_mul (S.lam i)).symm ▸ ideal_term_bounded T i) (fun i => (one_mul (S.lam i)).symm ▸ ideal_term_bounded T' i)
    (.of_forall fun _ => le_rfl) (h.tendsto_coefficient_defect h')
  rw [inf_affine_relations_depth_one.2, one_mul, h.lattice_sum_eq_join_meet h'] at col
  have chain := (h.ana_100 h').submodule_limit_of_lift.point_pair_value_add_left (h.log_quadratic_bound h').submodule_limit_of_lift (.of_forall (ideal_filtration_mono inf_le_sup)) z
  change S.point_pair_value _ z + S.point_pair_value _ z - S.point_pair_value _ z ≤ _ at col
  simp only [subspace_weight]
  linarith

theorem eval_weighted_homogeneous_scale (S : ResidueDerivationData R) : S.valuation_estimate_of_local_coordinates.RationalUltrascale := by
  intro u u' ξ coordinate_values x z hu hu' e
  have size : R.hom_100 (fun i => Real.log (u₀ R i / (1 : ℕ))) = 1 := by
    simp only [Nat.cast_one, div_one]
    exact inf_affine_relations_depth_one.2
  have local_exponent_sum_sub_correction : ∀ {u : ℕ → ℕ} (ξ 𝔡 : ℝ≥0), (PadicComplexValuation.inf u).AffineRelationSystem R → (𝔡 : ℝ) = (PadicComplexValuation.inf u).depth R →
      (PadicComplexValuation.inf u).depth R * (S.exists_alg_closed_valuation_extension _).modular_matrix_entry x ((S.exists_alg_closed_valuation_extension (.inf u)).ν (ξ • z)) =
        S.sequence_pair_value (fun _ => 1) (u₀ R) x ((ξ * 𝔡) • z) := fun {u} ξ 𝔡 hu h_ne_zero_237 => by
    have ne : 𝔡 ≠ 0 := (NNReal.coe_pos.1 (h_ne_zero_237 ▸ hu.2.2 u rfl)).ne'
    rw [S.log_distance_eq_depth_mul (c := u₀ R) (fun i => ⟨one_pos, Nat.ceil_pos.2 (Real.exp_pos _)⟩) inf_affine_relations_depth_one.1.2.1 u 𝔡⁻¹ x _ hu
      (by rw [size, ← h_ne_zero_237, ← NNReal.coe_mul, inv_mul_cancel₀ ne, NNReal.coe_one]), ← mul_smul, mul_comm ξ,
      inv_mul_cancel_left₀ ne]
  lift (PadicComplexValuation.inf u).depth R to ℝ≥0 using (hu.2.2 u rfl).le with 𝔡 h_ne_zero_237
  lift (PadicComplexValuation.inf u').depth R to ℝ≥0 using (hu'.2.2 u' rfl).le with h_arg_13980 h_arg_7970
  rw [h_ne_zero_237, h_arg_7970]
  refine (local_exponent_sum_sub_correction ξ 𝔡 hu h_ne_zero_237).trans (Eq.trans ?_ (local_exponent_sum_sub_correction coordinate_values h_arg_13980 hu' h_arg_7970).symm)
  rw [show ξ * 𝔡 = coordinate_values * h_arg_13980 by exact_mod_cast e]

end ResidueDerivationData
end Ari_102.number_field_zeta_condition
