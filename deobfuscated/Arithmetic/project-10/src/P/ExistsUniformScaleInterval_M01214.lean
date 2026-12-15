module
public import P.ExistsResidueSpecialization_M78143
public import P.AbsEntryListProdLe_M07549
public import P.InvariantSiegelFamily_M88393
import P.ResidualValueEqInf_M40697
public import P.AffineRelationSystem_M06503
public import P.EventuallyDistBoundOfIntegrable_M00955
public import P.EventuallyCoefficientAndScaleBounds_M23917
public import P.TwoLeTwiceFloorExpAddOne_M36779
public import P.ValueDirectSumGeLogCard_M14570

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
variable [w_arith.ResidueBasisLifts.Ari_100]
open MetricCone
section prime_power_residue_family_condition
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]
end prime_power_residue_family_condition
theorem _root_.w_arith.ResidueBasisLifts.exists_characteristic_locus_map (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (n : ℝ)] : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J) (k : ℕ), k ≠ 0 →
    ∀ B : Box (s.hom_100 n C₀ (k + 1)) (s.hom_100 n C₀ k), ∃ E : characteristic_locus → ZMod ((p.1 : ℕ) ^ n), prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound B.Y) ∧
      Indep B.X (exi_114 B.Y E) ∧ (∀ v, prime_power_lift_condition_reindex (B.g v) E = E) ∧ ∀ v ≤ s.scale_cutoff_1 C₀ + 1,
      thi_100 (fun ω => exists_residue_specialization p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠ exists_residue_specialization p.1 n (valuation_of_directional_difference B.X (fun ω => v * exists_uniform_adjoint_residual_bound B.Y ω) ω)) ≤
        s.J⁻¹ ^ 3 := by
  filter_upwards [w_arith.ResidueBasisLifts.eventually_encoding_size_bounds_1 n (C₀ := C₀) (by omega),
    w_arith.ResidueBasisLifts.exists_prime_power_residue_map,
    w_arith.ResidueBasisLifts.successive_vanishing_ratio_le n h₀,
    w_arith.ResidueBasisLifts.eventually_le_scale 2 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num))] with s lie_representation_subquotient hat wrap blo_104 p k hk B
  obtain ⟨hX, hY, hi⟩ := uniform_pair_iff.1 (B.eventually_norm_sub_fderiv_le_second_variable (s.two_le_homogeneous_vanishing_bound _ _ _) (s.two_le_homogeneous_vanishing_bound _ _ _))
  obtain ⟨E₀, h_loc_16118⟩ := hat (lie_representation_subquotient _ B.Y ((Nat.le_self_pow hk _).trans (Nat.le_add_right _ _)) hY) p
  obtain ⟨E, hE, h_loc_17204, pow_mul_pow_mem⟩ := exists_invariant_residue_approximation B h_loc_16118
  refine ⟨E, hE, h_loc_17204, pow_mul_pow_mem, fun v wed_100 => (residue_difference_bound hX hi v).trans ?_⟩
  calc _ ≤ s.J⁻¹ ^ 4 + ((s.scale_cutoff_1 C₀ + 1 : ℕ) * (s.hom_100 n C₀ k : ℝ)) / s.hom_100 n C₀ (k + 1) := by gcongr; exact hE.2
    _ ≤ s.J⁻¹ ^ 3 * (2 * s.J⁻¹) := by linarith [wrap k]
    _ ≤ s.J⁻¹ ^ 3 := mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one]        <;> linarith)
theorem _root_.w_arith.ResidueBasisLifts.tower_bound_of_dense (n C₀ : ℕ)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (n : ℝ)] [w_arith.ResidueBasisLifts.has_normalized_inverse_data (C₀ : ℝ)] : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J) (W : prime_measure_space_2 p.1) [W.IsDense]
    (T : Tow_100 W n s.lam s.weight_pairing_of_twisted_conjugacy), ∀ j < n, ∀ L L', siegel_uniformization_1 L → siegel_uniformization_1 L' → thi_100 (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 →
    dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [w_arith.ResidueBasisLifts.eventually_bin_entropy_bound 2 (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.log_tuple_power_le n C₀,
    w_arith.ResidueBasisLifts.eventually_coefficient_and_scale_bounds,
    w_arith.ResidueBasisLifts.eventually_le_scale_parameter 8 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)),
    w_arith.ResidueBasisLifts.eventually_le_scale 2 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num))] with s exists_uniform_approximation_exponent log ⟨_, hi⟩ hl blo_104 p W _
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
theorem _root_.w_arith.ResidueBasisLifts.exists_uniform_scale_interval (n C₀ : ℕ)
    [w_arith.ResidueBasisLifts.has_normalized_inverse_data (n : ℝ)] : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J) (W : prime_measure_space_2 p.1) [W.IsDense]
    (T : Tow_100 W n s.lam s.weight_pairing_of_twisted_conjugacy), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 → ∀ E₁ E₂ c, siegel_uniformization_1 (exi_114 E₁ E₂) →
    dist (projective_residue_value T j E₁ E₂ c) ((projective_residue_value T j E₁ E₂ c).prime_weight_bound_of_uniform_estimate a) ≤ s.inu_100 17 := by
  filter_upwards [w_arith.ResidueBasisLifts.eventually_dist_bound_of_integrable 17 (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_coefficient_and_scale_bounds,
    w_arith.ResidueBasisLifts.eventually_scale_bounds,
    w_arith.ResidueBasisLifts.eval_threshold_atom (1600 * (n + 1)) (w_arith.ResidueBasisLifts.linear_bound_le_family_parameter n)] with s clip ⟨hw, hi⟩ ⟨h2, hl, _⟩ ht p W _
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
theorem _root_.w_arith.ResidueBasisLifts.prime_weight_bound_le : ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ {L : Type} [CompleteValuedLattice L] (x : Mri_100 L) (a : ℝ≥0), filtration_integrability_condition x → (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * isi_100 x ^ 2 ≤ a ^ 2 → nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam * dist x (x.prime_weight_bound_of_uniform_estimate a) ≤ s.inu_100 17 := by
  filter_upwards [w_arith.ResidueBasisLifts.eventually_dist_bound_of_integrable 19 (w_arith.ResidueBasisLifts.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.ResidueBasisLifts.eventually_scaled_shift_le 2 1 17 (w_arith.ResidueBasisLifts.le_threshold_of_le_million (by norm_num)),
    w_arith.ResidueBasisLifts.eventually_coefficient_and_scale_bounds,
    w_arith.ResidueBasisLifts.eventually_scale_bounds] with s clip inu_100 ⟨_, hi⟩ ⟨h2, hl, _⟩ L _ x a hx ha h
  have mab_100 := clip x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith) a.coe_nonneg).2
  exact (mul_le_mul hi mab_100 dist_nonneg (by linarith)).trans (by simpa using inu_100)
end Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting
