module

public import P.ExistsResidueSpecialization_M69231
public import P.AbsEntryListProdLe_M03333
public import P.InvariantSiegelFamily_M87922
import P.ResidualValueEqInf_M40697

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
export _root_.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels (depends_on_pair_union)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.FiniteMeasureModels
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Loc
export _root_.Ari_102.PrimeLocalAnalysis.Loc (smooth_curve_pair_function)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Loc
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ModularMeasure_3
export _root_.Ari_102.PrimeLocalAnalysis.ModularMeasure_3 (abs_residue_representative_le_modulus observable_relation_prime_power_zero_one indep_of_observable_relation)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.ModularMeasure_3
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (scale_radius_condition eventually_scaled_shift_le nonempty_rank_preserving_evaluation exists_disjoint_independent_frame paired_integral_term rank_one_measure_hom_comparison)
export _root_.Ari_102.PrimeLocalAnalysis (exists_nonnegative_mean_error scale_radius_pullback)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
export _root_.Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting (finite_coordinate_projection_depends_on uniformization_weighted_bound)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis _root_.Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
open MetricCone

section prime_power_residue_family_condition
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]

omit [NeZero q] [NeZero q'] in
theorem exists_invariant_residue_approximation {s : Sc} (B : Box q q') {E₀ : characteristic_locus → ZMod m} (h₀ : prime_power_residue_family_condition s E₀ (exists_uniform_adjoint_residual_bound B.Y)) :
    ∃ E : characteristic_locus → ZMod m, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.Y) ∧ Indep B.X (exi_114 B.Y E) ∧ ∀ v, prime_power_lift_condition_reindex (B.g v) E = E := by
  obtain ⟨E, U, hd, hu, -, hp, hf⟩ := exists_disjoint_independent_frame (Z := fun _ => ()) (V := derivation_residue_set m (exists_uniform_adjoint_residual_bound B.Y))
    (Loc.smooth_curve_pair_function (Z := B.Y) ⟨_, depends_on_single_prime_index _ _⟩ fun ω ω' h => by simp [derivation_residue_set, exists_uniform_adjoint_residual_bound, h]) h₀.1
    ⟨h₀.1.1, ⟨∅, fun _ _ _ => rfl⟩, fun _ _ => by simp [thi_100]⟩ B.I
  have hF : observable_relation E (exi_114 B.Y (fin_110 U)) := fun ω ω' h => hf ω ω' (by simp_all [derivation_residue_set, exists_uniform_adjoint_residual_bound, Prod.ext_iff])
  have h_mem_1673 : Disjoint {sum_sq_norm_inner_matrix_mul_vec_eq q B.prime_level} ({sum_sq_norm_inner_matrix_mul_vec_eq q' B.prime_exponent} ∪ U) := Finset.disjoint_union_right.2
    ⟨Finset.disjoint_singleton.2 B.ne, Finset.disjoint_of_subset_left (by simp) hd⟩
  refine ⟨E, ⟨hu, hp.trans h₀.2⟩, ModularMeasure_3.indep_of_observable_relation (indep_of_disjoint_supports (depends_on_single_prime_index _ _)
    (FiniteMeasureModels.depends_on_pair_union (depends_on_single_prime_index _ _) (finite_coordinate_projection_depends_on U)) h_mem_1673)
    (observable_relation_pair_1 (ModularMeasure_3.observable_relation_prime_power_zero_one _ _) hF), fun v => ModularMeasures.reindex_eq_of_observable ?_ hF⟩
  show exi_114 (prime_power_lift_condition_reindex (B.g v) B.Y) (prime_power_lift_condition_reindex (B.g v) (fin_110 U)) = _
  rw [B.directional_valuation, Renaming.reindex_eq_self_of_depends_on (B.exists_polynomial_lift_with_support v) hd (finite_coordinate_projection_depends_on U)]

theorem measure_le_add_of_cover {A B C : characteristic_locus → Prop} (h : ∀ ω, A ω → B ω ∨ C ω) : thi_100 A ≤ thi_100 B + thi_100 C :=
  (measureReal_mono fun ω hω => h ω hω).trans (measureReal_union_le _ _)

omit [NeZero m] in
theorem residue_difference_bound {X : characteristic_locus → ZMod q} {Y : characteristic_locus → ZMod q'} {E : characteristic_locus → ZMod m} (hX : siegel_uniformization_1 X)
    (hi : Indep X Y) (v : ℕ) :
    thi_100 (fun ω => ((X ω).val : ZMod m) + ((v : ℤ) : ZMod m) * E ω ≠
      ((valuation_of_directional_difference X (fun ω => v * exists_uniform_adjoint_residual_bound Y ω) ω).val : ZMod m)) ≤
      thi_100 (fun ω => E ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound Y) ω) + v * q' / q := by
  refine (measure_le_add_of_cover fun ω h => ?_).trans (add_le_add le_rfl
    (measure_lift_add_error_le (V := fun ω => (v : ℤ) * exists_uniform_adjoint_residual_bound Y ω) hX (ModularMeasure_3.indep_of_observable_relation hi fun ω ω' h => by
      simp [exists_uniform_adjoint_residual_bound, h]) fun ω => ?_))
  · by_contra! hc
    have h2 := congrArg (fun z : ℤ => (z : ZMod m)) hc.2
    simp only [exists_uniform_adjoint_residual_bound, derivation_residue_set] at h2 hc ⊢
    push_cast at h2
    exact h (by rw [hc.1]; exact_mod_cast h2.symm)
  · rw [Int.cast_mul, abs_mul, Int.cast_natCast, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (ModularMeasure_3.abs_residue_representative_le_modulus Y ω) (Nat.cast_nonneg v)

end prime_power_residue_family_condition

theorem eventually_prime_power_residue_condition (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J) (k : ℕ),
    k ≠ 0 → ∀ B : Box (s.hom_100 n C₀ (k + 1)) (s.hom_100 n C₀ k), ∃ E : characteristic_locus → ZMod ((p.1 : ℕ) ^ n),
      prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.Y) ∧ Indep B.X (exi_114 B.Y E) ∧ (∀ v, prime_power_lift_condition_reindex (B.g v) E = E) ∧ ∀ v ≤ s.scale_cutoff_1 C₀ + 1,
      thi_100 (fun ω => exists_residue_specialization p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠
        exists_residue_specialization p.1 n (valuation_of_directional_difference B.X (fun ω => v * exists_uniform_adjoint_residual_bound B.Y ω) ω)) ≤ s.J⁻¹ ^ 3 := by
  filter_upwards [eventually_encoding_size_bounds_1 n (C₀ := C₀) (by omega), EncodingSizeBounds.hat, successive_vanishing_ratio_le n h₀, eventually_le_scale 2]
    with s h_loc_15316 h_loc_11213 hw blo_104 p k hk B
  have : ∀ k, NeZero (s.hom_100 n C₀ k) := fun k => ⟨by have := s.two_le_homogeneous_vanishing_bound n C₀ k; omega⟩
  obtain ⟨hX, hY, hXY⟩ := uniform_pair_iff.1 (B.eventually_norm_sub_fderiv_le_second_variable (s.two_le_homogeneous_vanishing_bound ..) (s.two_le_homogeneous_vanishing_bound ..))
  obtain ⟨E₀, h_loc_16118⟩ := h_loc_11213 (h_loc_15316 _ B.Y (Nat.le_add_right_of_le (Nat.le_self_pow hk _)) hY) p
  obtain ⟨E, hE, hi, hg⟩ := exists_invariant_residue_approximation B h_loc_16118
  refine ⟨E, hE, hi, hg, fun v wed_100 => (residue_difference_bound hX hXY v).trans ?_⟩
  have hx : s.J⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact blo_104)
  have := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (Nat.cast_le.2 wed_100)
    (Nat.cast_nonneg (s.hom_100 n C₀ k))) (Nat.cast_nonneg _)).trans (hw k)
  nlinarith [hE.2, mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ s.J⁻¹ ^ 3)]

theorem tower_bound_of_dense (n C₀ : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J) (W : prime_measure_space_2 p.1) [W.IsDense]
    (T : Tow_100 W n s.lam s.weight_pairing_of_twisted_conjugacy), ∀ j < n, ∀ L L', siegel_uniformization_1 L → siegel_uniformization_1 L' →
    thi_100 (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 → dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [eventually_bin_entropy_bound 1, log_tuple_power_le n C₀, eventually_coefficient_and_scale_bounds, eventually_le_scale 2, eventually_le_scale_parameter 8]
    with s hf exh_100 hw blo_104 hl p W _ T j hj L L' hL hL' hτ
  have hJ' : s.J⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact blo_104)
  have hd := siegel_uniformization_comparison_2 (T.transfer_eq j hj).eqv (ϱ := nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam)
    (fun E E' hE => by rw [T.conjugate_diagonal_quadratic_le j hj E E' hE, dist_self]) hL hL' hτ
    ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans hJ')
  have h1 := hf _ _ (by positivity) le_rfl (exh_100 p)
  have hR := mul_le_mul_of_nonneg_right hw.2 (Real.sqrt_nonneg
    (Real.binEntropy (s.J⁻¹ ^ 3) + s.J⁻¹ ^ 3 * Real.log (((p.1 : ℕ) ^ n : ℕ))))
  have hi : s.lam⁻¹ ≤ 1 / 8 := inv_le_of_inv_le₀ (by norm_num) (by rw [one_div, inv_inv]; exact hl)
  push_cast [ZMod.card, Sc.inu_100, pow_one] at hd hR h1 ⊢
  nlinarith

theorem exists_uniform_scale_interval (n C₀ : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J) (W : prime_measure_space_2 p.1) [W.IsDense]
    (T : Tow_100 W n s.lam s.weight_pairing_of_twisted_conjugacy), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 →
    ∀ E₁ E₂ c, siegel_uniformization_1 (exi_114 E₁ E₂) →
    dist (projective_residue_value T j E₁ E₂ c) ((projective_residue_value T j E₁ E₂ c).prime_weight_bound_of_uniform_estimate a) ≤ s.inu_100 17 := by
  filter_upwards [eventually_dist_bound_of_integrable 17, eventually_coefficient_and_scale_bounds, eval_threshold_atom (1600 * ((n : ℝ) + 1)), eventually_le_scale_parameter 0, eval_threshold_atom 0]
    with s hc hw height_comparison_of_auxiliary_hypotheses hl ht p W _ T j hj a ha ha' E₁ E₂ c h
  have hE := uniform_pair_iff.1 (uniformization_shear_3 h c)
  have h_le_7775 : isi_100 (T.G j E₂) ≤ √(n + 1) := (Real.le_sqrt (matrix_norm_nonneg _) (by positivity)).2 (by
    rw [(T.norm_sq_and_integrability j hj.le E₂ hE.2.1).1]
    nlinarith [mul_le_mul_of_nonneg_left hw.1 (Nat.cast_nonneg j : (0 : ℝ) ≤ j),
      (Nat.cast_le.2 hj.le : (j : ℝ) ≤ n)])
  have hn : isi_100 (projective_residue_value T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := (uniformization_weighted_bound _ _).trans (by
    rw [gauss_valuation_smul]
    nlinarith [T.prime_measure_identity j hj _ hE.1, mul_le_mul hw.2 h_le_7775 (matrix_norm_nonneg _) (by linarith)])
  have hs : 40 * √(n + 1 : ℝ) ≤ √s.t :=
    (Real.le_sqrt (by positivity) ht).2 (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  have h3 : s.lam * (√s.t * √s.t) = s.lam * s.t := by rw [Real.mul_self_sqrt (by linarith)]
  exact hc _ a (T.integrable_weighted_sum j hj _ _ (uniformization_shear_3 h c)) ha' (by
    nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 10 * √s.t),
      mul_le_mul_of_nonneg_left hs (mul_nonneg (by linarith : 0 ≤ s.lam) (Real.sqrt_nonneg s.t))])

theorem prime_weight_bound_le : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ {L : Type} [CompleteValuedLattice L] (x : Mri_100 L) (a : ℝ≥0), filtration_integrability_condition x →
    (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * isi_100 x ^ 2 ≤ a ^ 2 → nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam * dist x (x.prime_weight_bound_of_uniform_estimate a) ≤ s.inu_100 17 := by
  filter_upwards [eventually_dist_bound_of_integrable 19, eventually_coefficient_and_scale_bounds, eventually_scaled_shift_le 2 1 17, eval_threshold_atom 0, eventually_le_scale_parameter 1]
    with s hc hw hti ht hl L _ x a hx ha h
  have := matrix_norm_nonneg x
  have hd := hc x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (pow_le_pow_iff_left₀ (by positivity) a.2 two_ne_zero).1 (by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; norm_num; exact h)
  calc (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam : ℝ) * dist x (x.prime_weight_bound_of_uniform_estimate a) ≤ 2 * s.lam * s.inu_100 19 :=
        mul_le_mul hw.2 hd dist_nonneg (by linarith)
    _ ≤ s.inu_100 17 := by simpa using hti

theorem value_direct_sum_ge_log_card {p : ℕ} [Fact p.Prime] [NeZero p] {OrbitChartFamily : prime_measure_space_2 p} {n : ℕ} {lam η : ℝ}
    (S : EquivariantResidueModel OrbitChartFamily n lam η) (L : RankPreservingEvaluation S.W.M S.W.mass) {ι : Type} [Fintype ι] [Nonempty ι]
    {ν : ι → AlgebraicClosure (ZMod p)} {ϑ : ℝ≥0} {r : ℕ} {π R : ℝ} (theta_pos_1 : 0 < ϑ) (hν : IntegralZeroSetBounds ν π)
    (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ) (g : ι → residue_coordinate_space)
    {w : S.W.M.F} (hw : filtration_level_condition w R) {analytic_action_of_algebraic_data : OrbitChartFamily.M.F} (hz : scale_radius_condition analytic_action_of_algebraic_data ϑ (r * ϑ)) {ξ : Mri_100 L.S}
    (hξ : L.weighted_filtration_condition ν ϑ (fun i => g i • w) ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (ϑ : ℝ) ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) →
        dist (paired_integral_term OrbitChartFamily.mass ν ϑ r (fun i => g i • analytic_action_of_algebraic_data) σ 0) (S.exi_102 (L.eval_bind_1 0 ξ)) ≤
        √(err σ) + dist analytic_action_of_algebraic_data (S.exi_102 w) + 9 * √r * ϑ := by
  obtain ⟨L'⟩ := nonempty_rank_preserving_evaluation OrbitChartFamily.M OrbitChartFamily.mass
  have h_loc_5316 : (0 : ℝ) < ϑ := theta_pos_1
  have hlo_128 : (r : ℝ) ≤ r ^ 3 := by exact_mod_cast Nat.le_self_pow (by norm_num) r
  have h_le_8843 : 2 * r * π ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hlo_128 hπ₀]
  have h2 : 2 * (r * (ϑ : ℝ)) * π ≤ ϑ := by nlinarith [mul_le_mul_of_nonneg_left h_le_8843 h_loc_5316.le]
  have h2' : 2 * R * π ≤ ϑ := by nlinarith [mul_le_mul_of_nonneg_right hr hπ₀]
  have h_le_1494 : ∀ i, scale_radius_condition (g i • analytic_action_of_algebraic_data) ϑ (r * ϑ) := fun i => (filtration_conditions_smul (g i)).2 hz
  have hwr : ∀ i, filtration_level_condition (g i • w) R := fun i => (filtration_conditions_smul (g i) (δ := 0)).1 hw
  obtain ⟨h_loc_11921, ha, -⟩ := L'.exists_integral_derivation_witness hν h_loc_5316 (by positivity) h2 _ fun i => (h_le_1494 i).2
  obtain ⟨h_loc_12104, hb, -⟩ := L'.exists_integral_derivation_witness hν h_loc_5316 hR h2' (fun i => Fin_101.map_mem_cone_of_maps_generators S.φ S.eta_100 (g i • w))
    fun i => (scale_radius_pullback _ S.eta_100 (S.φ.app Unit).map_top' (δ := 0)).1 (hwr i)
  obtain ⟨err, e0, odd_box_size_mul_square, lie_derivation_defects⟩ := exists_nonnegative_mean_error OrbitChartFamily.mass L' theta_pos_1 hν hπ h_le_1494 ha
  refine ⟨err, e0, odd_box_size_mul_square, fun σ hσ => (dist_triangle4 _ (L'.eval_bind_1 0 h_loc_11921) (L'.eval_bind_1 0 h_loc_12104) _).trans ?_⟩
  have d2 : dist (L'.eval_bind_1 0 h_loc_11921) (L'.eval_bind_1 0 h_loc_12104) ≤ dist analytic_action_of_algebraic_data (S.exi_102 w) :=
    (L'.eval_bind_dist_le 0 h_loc_11921 h_loc_12104).trans <| (ha.exists_eval_growth_lipschitz hb).trans_eq <| by
      simp only [S.map_smul_residue, _root_.dist_smul]; exact Finset.expect_const Finset.univ_nonempty _
  have d3 : dist (L'.eval_bind_1 0 h_loc_12104) (S.exi_102 (L.eval_bind_1 0 ξ)) ≤ 9 * √r * ϑ := (dist_comm _ _).trans_le
    (rank_one_measure_hom_comparison S.W.mass OrbitChartFamily.mass S.φ S.eta_100 L L' theta_pos_1 hν hπ hR hr hwr hξ hb 0)
  linarith [(le_abs_self _).trans (Real.abs_le_sqrt (lie_derivation_defects σ hσ 0))]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
