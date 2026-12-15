module

public import P.ExistsResidueSpecialization_M78143
public import P.AbsEntryListProdLe_M07549
public import P.InvariantSiegelFamily_M88393
import P.ResidualValueEqInf_M40697

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
open MetricCone

section prime_power_residue_family_condition
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]

omit [NeZero q] [NeZero q'] in
theorem exists_invariant_residue_approximation {s : Sc} (B : Box q q') {E₀ : characteristic_locus → ZMod m} (h₀ : prime_power_residue_family_condition s E₀ (exists_uniform_adjoint_residual_bound B.Y)) :
    ∃ E : characteristic_locus → ZMod m, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.Y) ∧ Indep B.X (exi_114 B.Y E) ∧ ∀ v, prime_power_lift_condition_reindex (B.g v) E = E := by
  classical
  have local_data : Loc B.Y := ⟨_, depends_on_single_prime_index _ _⟩
  have unit : Indep E₀ fun _ => () := ⟨h₀.1.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [thi_100]⟩
  obtain ⟨E, U, hd, hE, -, mab_100, even_coordinate_form⟩ := exists_disjoint_independent_frame (V := derivation_residue_set m (exists_uniform_adjoint_residual_bound B.Y))
    (local_data.smooth_curve_pair_function fun _ _ e => by simp only [derivation_residue_set, exists_uniform_adjoint_residual_bound, e]) h₀.1 unit B.I
  have h_loc_19428 : observable_relation E (exi_114 B.Y (fin_110 U)) := fun _ _ e => even_coordinate_form _ _ <| by
    simp only [exi_114, derivation_residue_set, exists_uniform_adjoint_residual_bound, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  refine ⟨E, ⟨hE, mab_100.trans h₀.2⟩, ?_, fun v => reindex_fixed_of_fixed h_loc_19428 (funext fun ω => Prod.ext
    (congrFun (B.directional_valuation v) ω) (congrFun (Renaming.reindex_eq_self_of_depends_on (B.exists_polynomial_lift_with_support v) hd (finite_coordinate_projection_depends_on U)) ω))⟩
  refine (indep_of_disjoint_supports (Z' := exi_114 B.Y (fin_110 U)) (I' := insert (sum_sq_norm_inner_matrix_mul_vec_eq q' B.prime_exponent) U) (depends_on_single_prime_index _ _)
    (fun ω ω' h => Prod.ext (depends_on_single_prime_index _ _ fun n hn => h n ?_) (finite_coordinate_projection_depends_on U fun n hn => h n ?_)) ?_).mono
    random_variable_relation_refl (observable_relation_pair_1 observable_relation_prime_power_zero_one h_loc_19428)
  · simp [show n = _ by simpa using hn]
  · simp [Finset.mem_coe.1 hn]
  · rw [Finset.disjoint_singleton_left, Finset.mem_insert, not_or]
    exact ⟨B.ne, Finset.disjoint_left.1 hd (by simp)⟩

theorem measure_le_add_of_cover {A B C : characteristic_locus → Prop} (h : ∀ ω, A ω → B ω ∨ C ω) : thi_100 A ≤ thi_100 B + thi_100 C :=
  (measureReal_mono (s₂ := {ω | B ω} ∪ {ω | C ω}) h).trans (measureReal_union_le _ _)

omit [NeZero m] in
theorem residue_difference_bound {X : characteristic_locus → ZMod q} {Y : characteristic_locus → ZMod q'} {E : characteristic_locus → ZMod m} (hX : siegel_uniformization_1 X) (hi : Indep X Y) (v : ℕ) :
    thi_100 (fun ω => ((X ω).val : ZMod m) + ((v : ℤ) : ZMod m) * E ω ≠ ((valuation_of_directional_difference X (fun ω => v * exists_uniform_adjoint_residual_bound Y ω) ω).val : ZMod m)) ≤
      thi_100 (fun ω => E ω ≠ derivation_residue_set m (exists_uniform_adjoint_residual_bound Y) ω) + v * q' / q := by
  have wrap := measure_lift_add_error_le (V := fun ω => v * exists_uniform_adjoint_residual_bound Y ω) (m := v * q') hX
    (hi.mono random_variable_relation_refl fun _ _ e => by simp only [exists_uniform_adjoint_residual_bound, e]) fun ω => by
      have : ((Y ω).val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt _).le
      simp only [exists_uniform_adjoint_residual_bound, Int.cast_mul, Int.cast_natCast]
      rw [abs_of_nonneg (by positivity)]
      gcongr
  refine (measure_le_add_of_cover fun ω h => ?_).trans (add_le_add le_rfl wrap)
  by_contra! e
  have cast := congrArg (Int.cast : ℤ → ZMod m) e.2
  simp only [exists_uniform_adjoint_residual_bound, Int.cast_add, Int.cast_mul, Int.cast_natCast] at cast
  exact h (by simp only [e.1, derivation_residue_set, exists_uniform_adjoint_residual_bound, Int.cast_natCast, cast])
end prime_power_residue_family_condition

theorem eventually_prime_power_residue_condition (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J) (k : ℕ), k ≠ 0 →
    ∀ B : Box (s.hom_100 n C₀ (k + 1)) (s.hom_100 n C₀ k), ∃ E : characteristic_locus → ZMod ((p.1 : ℕ) ^ n), prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.Y) ∧
      Indep B.X (exi_114 B.Y E) ∧ (∀ v, prime_power_lift_condition_reindex (B.g v) E = E) ∧ ∀ v ≤ s.scale_cutoff_1 C₀ + 1,
      thi_100 (fun ω => exists_residue_specialization p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠ exists_residue_specialization p.1 n (valuation_of_directional_difference B.X (fun ω => v * exists_uniform_adjoint_residual_bound B.Y ω) ω)) ≤
        s.J⁻¹ ^ 3 := by
  filter_upwards [eventually_encoding_size_bounds_1 n (C₀ := C₀) (by omega), EncodingSizeBounds.hat, successive_vanishing_ratio_le n h₀, eventually_le_scale 2] with s lie_representation_subquotient hat wrap blo_104 p k hk B
  obtain ⟨hX, hY, hi⟩ := uniform_pair_iff.1 (B.eventually_norm_sub_fderiv_le_second_variable (s.two_le_homogeneous_vanishing_bound _ _ _) (s.two_le_homogeneous_vanishing_bound _ _ _))
  obtain ⟨E₀, h_loc_16118⟩ := hat (lie_representation_subquotient _ B.Y ((Nat.le_self_pow hk _).trans (Nat.le_add_right _ _)) hY) p
  obtain ⟨E, hE, h_loc_17204, pow_mul_pow_mem⟩ := exists_invariant_residue_approximation B h_loc_16118
  refine ⟨E, hE, h_loc_17204, pow_mul_pow_mem, fun v wed_100 => (residue_difference_bound hX hi v).trans ?_⟩
  calc _ ≤ s.J⁻¹ ^ 4 + ((s.scale_cutoff_1 C₀ + 1 : ℕ) * (s.hom_100 n C₀ k : ℝ)) / s.hom_100 n C₀ (k + 1) := by gcongr; exact hE.2
    _ ≤ s.J⁻¹ ^ 3 * (2 * s.J⁻¹) := by linarith [wrap k]
    _ ≤ s.J⁻¹ ^ 3 := mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one]        <;> linarith)

theorem tower_bound_of_dense (n C₀ : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J) (W : prime_measure_space_2 p.1) [W.IsDense]
    (T : Tow_100 W n s.lam s.weight_pairing_of_twisted_conjugacy), ∀ j < n, ∀ L L', siegel_uniformization_1 L → siegel_uniformization_1 L' → thi_100 (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 →
    dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [eventually_bin_entropy_bound 2, log_tuple_power_le n C₀, eventually_coefficient_and_scale_bounds, eventually_le_scale_parameter 8, eventually_le_scale 2] with s exists_uniform_approximation_exponent log ⟨_, hi⟩ hl blo_104 p W _
    T j hj L L' hL hL' h
  have mat_110 : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
    calc s.J⁻¹ ^ 3 ≤ 2⁻¹ ^ 3 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have mab_100 := siegel_uniformization_comparison_2 (T.transfer_eq j hj).eqv (valuation_le_iff_inv_mul_mem_comap.1 (T.conjugate_diagonal_quadratic_le j hj)) hL hL' h mat_110
  have submodule_dimension_bound_of_span := exists_uniform_approximation_exponent _ _ (by positivity) le_rfl (log p)
  have small : s.inu_100 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rw [ZMod.card, mul_zero, zero_add] at mab_100
  refine mab_100.trans (le_trans ?_ (submodule_dimension_bound_of_span.trans small))
  gcongr
  nlinarith

theorem exists_uniform_scale_interval (n C₀ : ℕ) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J) (W : prime_measure_space_2 p.1) [W.IsDense]
    (T : Tow_100 W n s.lam s.weight_pairing_of_twisted_conjugacy), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 → ∀ E₁ E₂ c, siegel_uniformization_1 (exi_114 E₁ E₂) →
    dist (projective_residue_value T j E₁ E₂ c) ((projective_residue_value T j E₁ E₂ c).prime_weight_bound_of_uniform_estimate a) ≤ s.inu_100 17 := by
  filter_upwards [eventually_dist_bound_of_integrable 17, eventually_coefficient_and_scale_bounds, eventually_scale_bounds, eval_threshold_atom (1600 * (n + 1))] with s clip ⟨hw, hi⟩ ⟨h2, hl, _⟩ ht p W _
    T j hj a ha ha' E₁ E₂ c hE
  have hL := uniformization_shear_3 hE c
  obtain ⟨h₁, h₂, -⟩ := uniform_pair_iff.1 hL
  have hG : isi_100 (T.G j E₂) ≤ √(n + 1) := Real.le_sqrt_of_sq_le <| by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(T.norm_sq_and_integrability j hj.le E₂ h₂).1]
    nlinarith [j.cast_nonneg (α := ℝ)]
  have hΦ : isi_100 (projective_residue_value T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := by
    have := mul_le_mul hi hG (matrix_norm_nonneg _) (by linarith)
    linarith [uniformization_weighted_bound (T.q j (homogeneous_gluing_base_change E₁ E₂ c)) (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • T.G j E₂), gauss_valuation_smul (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam) (T.G j E₂),
      T.prime_measure_identity j hj _ h₁]
  have root : 40 * √(n + 1) ≤ √s.t := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  refine clip _ a (T.integrable_weighted_sum j hj _ _ hL) ha' (le_trans ?_ ha)
  calc _ ≤ 10 * √s.t * (4 * s.lam * √(n + 1)) := by gcongr
    _ = s.lam * (√s.t * (40 * √(n + 1))) := by ring
    _ ≤ s.lam * (√s.t * √s.t) := by gcongr; linarith
    _ = s.lam * s.t := by rw [Real.mul_self_sqrt (by linarith)]

theorem prime_weight_bound_le : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ {L : Type} [CompleteValuedLattice L] (x : Mri_100 L) (a : ℝ≥0), filtration_integrability_condition x → (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * isi_100 x ^ 2 ≤ a ^ 2 → nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam * dist x (x.prime_weight_bound_of_uniform_estimate a) ≤ s.inu_100 17 := by
  filter_upwards [eventually_dist_bound_of_integrable 19, eventually_scaled_shift_le 2 1 17, eventually_coefficient_and_scale_bounds, eventually_scale_bounds] with s clip inu_100 ⟨_, hi⟩ ⟨h2, hl, _⟩ L _ x a hx ha h
  have mab_100 := clip x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith) a.coe_nonneg).2
  exact (mul_le_mul hi mab_100 dist_nonneg (by linarith)).trans (by simpa using inu_100)

theorem value_direct_sum_ge_log_card {p : ℕ} [Fact p.Prime] [NeZero p] {OrbitChartFamily : prime_measure_space_2 p} {n : ℕ} {lam η : ℝ} (S : EquivariantResidueModel OrbitChartFamily n lam η)
    (L : RankPreservingEvaluation S.W.M S.W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → AlgebraicClosure (ZMod p)} {ϑ : ℝ≥0}
    {r : ℕ} {π R : ℝ} (theta_pos_1 : 0 < ϑ) (hν : IntegralZeroSetBounds ν π) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) (hR : 0 ≤ R)
    (hr : R + ϑ ≤ r * ϑ) (g : ι → residue_coordinate_space) {w : S.W.M.F} (hw : filtration_level_condition w R) {analytic_action_of_algebraic_data : OrbitChartFamily.M.F} (hz : scale_radius_condition analytic_action_of_algebraic_data ϑ (r * ϑ))
    {ξ : Mri_100 L.S} (hξ : L.weighted_filtration_condition ν ϑ (fun i => g i • w) ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (ϑ : ℝ) ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → dist (paired_integral_term OrbitChartFamily.mass ν ϑ r (fun i => g i • analytic_action_of_algebraic_data) σ 0) (S.exi_102 (L.eval_bind_1 0 ξ)) ≤
        √(err σ) + dist analytic_action_of_algebraic_data (S.exi_102 w) + 9 * √r * ϑ := by
  obtain ⟨L'⟩ := nonempty_rank_preserving_evaluation OrbitChartFamily.M OrbitChartFamily.mass
  have pos : (0 : ℝ) < ϑ := theta_pos_1
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have width : 2 * (r * ϑ) * π ≤ ϑ := by
    have : r * π ≤ r ^ 3 * π := by gcongr; exact le_self_pow₀ hr₁ (by norm_num)
    nlinarith
  have relation_term_weight : ∀ i, scale_radius_condition (g i • analytic_action_of_algebraic_data) ϑ (r * ϑ) := fun i => (filtration_conditions_smul (g i)).2 hz
  have range : ∀ i, filtration_level_condition (g i • w) R := fun i => (filtration_conditions_smul (δ := 0) (g i)).1 hw
  have range' : ∀ i, filtration_level_condition (S.exi_102 (g i • w)) (r * ϑ) := fun i => filtration_level_condition.mono (R := R)
    ⟨(congrArg (S.φ.app Unit) (range i).1).trans (map_top _), fun a ha =>
      (congrArg (S.φ.app Unit) ((range i).2 a ha)).trans (map_bot _)⟩ (by linarith)
  obtain ⟨ξ₁, h₁, -⟩ := L'.exists_integral_derivation_witness hν pos (by positivity) width _ fun i => (relation_term_weight i).2
  obtain ⟨ξ₂, h₂, -⟩ := L'.exists_integral_derivation_witness hν pos (by positivity) width _ range'
  obtain ⟨err, e₀, e₁, e₂⟩ := exists_nonnegative_mean_error OrbitChartFamily.mass L' theta_pos_1 hν hπ relation_term_weight h₁
  refine ⟨err, e₀, e₁, fun σ hσ => ?_⟩
  have exists_eval_growth_lipschitz : dist ξ₁ ξ₂ ≤ dist analytic_action_of_algebraic_data (S.exi_102 w) := (h₁.exists_eval_growth_lipschitz h₂).trans <|
    Finset.expect_le Finset.univ_nonempty fun i _ => by rw [S.relation_map_smul, _root_.dist_smul]
  have compare : dist (S.exi_102 (L.eval_bind_1 0 ξ)) (L'.eval_bind_1 0 ξ₂) ≤ 9 * √r * ϑ :=
    rank_one_measure_hom_comparison S.W.mass OrbitChartFamily.mass S.φ S.eta_100 L L' theta_pos_1 hν hπ hR hr range hξ h₂ 0
  linarith [dist_triangle4_right (paired_integral_term OrbitChartFamily.mass ν ϑ r (fun i => g i • analytic_action_of_algebraic_data) σ 0) (S.exi_102 (L.eval_bind_1 0 ξ)) (L'.eval_bind_1 0 ξ₁)
    (L'.eval_bind_1 0 ξ₂), Real.le_sqrt_of_sq_le (e₂ σ hσ 0), L'.eval_bind_dist_le 0 ξ₁ ξ₂]

end Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
