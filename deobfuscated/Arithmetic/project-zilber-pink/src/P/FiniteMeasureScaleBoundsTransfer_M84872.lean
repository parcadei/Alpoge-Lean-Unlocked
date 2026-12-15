module
public import P.LocalExponentSumSubCorrection_M52190
import P.ProfileComparisonSelfLe_M45505
import P.RationalUltrascale_M24752
import P.SevenLeScale_M02033
import P.FamilyBoundComponent_M59124
import P.ValuationMatrixNormLeSqrt_M12812
import P.FiniteWeightedFiberBound_M01786
import P.ExistsUniformWeightPowerBound_M38826
import P.BilinearFormLowerBound_M15707
import P.IndependentPairApproximation_M17583
import P.UniformizationPairInterchange_M15800
import P.DistMidSqLe_M89966
import P.ConcatenateIntervalsBound_M60849
import P.FullTruncationEqProfile_M10489
import P.EntropyDivLeLogModulus_M82334
import P.DistanceOfApproxAdditivity_M18643
public import P.SumFinTwo_M32198

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

theorem finite_measure_scale_bounds_transfer (hH : galois_field_measure_condition) (hR : galois_number_field_condition_4) :
    ∃ c : ℕ, ∀ (w : FlatUltrafilterModel) (sc sc₁ : RationalUltrascale) (g : FiniteSetWithZeroAndFinset),
      sc₁.n = 1 → sc₁.ω = sc.ω → sc₁.T = sc.T → sc₁.e = sc.e → sc₁.τ = sc.τ → sc₁.G = sc.G →
      sc₁.lo = sc.lo → sc₁.Y = sc.Y → FiniteMeasureScaleBounds c sc g →
    ∀ (q₀ : Nat.Primes), (q₀ : ℝ) ≤ sc.T →
    ∀ (L : ℕ) (exists_common_period_mod_ideal : Tow_100 g L) (iA is_term_binary_apply : ℕ), g.K ≤ 2 * L → Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T) →
      L ≤ iA → iA ≤ is_term_binary_apply → is_term_binary_apply ≤ g.K → (∀ i, iA ≤ i → i < is_term_binary_apply → exists_common_period_mod_ideal.exists_common_period_mod_ideal i = 1) → (∀ i, is_term_binary_apply ≤ i → exists_common_period_mod_ideal.exists_common_period_mod_ideal i = 0) →
      exists_common_period_mod_ideal.n ≤ sc.n →
    ∀ (n' b k : ℕ) (z : ℝ), exists_common_period_mod_ideal.n ≤ n' → n' + b ≤ k → sc.T ^ c ≤ (q₀ : ℝ) ^ b →
      sc.Y * (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ n' → k * Real.log q₀ ≤ z → z ≤ sc.T →
    ∀ (add_le_pow_add_succ representation_mem_of_pair : ℕ) [NeZero add_le_pow_add_succ] [NeZero representation_mem_of_pair], add_le_pow_add_succ = (q₀ : ℕ) ^ (n' + b) → representation_mem_of_pair = (q₀ : ℕ) ^ k →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ representation_mem_of_pair →
    ∀ (unit_scale_pair_approx : w.InvariantPairApproximation sc₁ add_le_pow_add_succ (g.ball_pair_weight iA is_term_binary_apply)) (JB : w.InvariantPairApproximation sc representation_mem_of_pair (exists_common_period_mod_ideal.measure_profile iA)),
    ∃ S : (characteristic_locus → ZMod representation_mem_of_pair) → w.A.M.F, Eqv S ∧
      (∀ X, siegel_uniformization_1 X → (S X).mul_volume_ball_le_lintegral_of_circle_average = 0) ∧
      (∀ X, siegel_uniformization_1 X → isi_100 (S X) ≤ 2 * Real.sqrt (2 * sc.T)) ∧
      (∀ X, siegel_uniformization_1 X → ∀ (Δ : Type) [Fintype Δ] (Z : characteristic_locus → Δ) (κ : Δ → ℤ), Indep X Z → Loc Z →
        H Z ≤ sc.T ^ 10 → (∀ d, |(κ d : ℝ)| ≤ sc.T) →
        dist (S (valuation_of_directional_difference X (κ ∘ Z)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) (S X ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ≤ (sc.T ^ 20)⁻¹) ∧
      (∀ X, siegel_uniformization_1 X → ∀ (Δ : Type) (Z : characteristic_locus → Δ), Loc Z → H Z ≤ sc.T ^ 10 →
        -(sc.T ^ 20)⁻¹ ≤ matrix_family_bilinear_form (S X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z)) ∧
      (∀ X, siegel_uniformization_1 X → matrix_family_bilinear_form (S X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (X ω).val / (q₀ : ℕ) ^ n')) ≤ (sc.T ^ 20)⁻¹) ∧
      ∀ X, siegel_uniformization_1 X →
        dist ((unit_scale_pair_approx.Y (fun ω => ((X ω).val : ZMod add_le_pow_add_succ)) ⊞₂
              (⌈sc.T ^ 3⌉₊ : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (X ω).val / (q₀ : ℕ) ^ n')) ⊞₂
            (JB.Y X ⊞₂ (⌈sc.T ^ 3⌉₊ : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (X ω).val / (q₀ : ℕ) ^ n')))
          (S X ⊞₂ (2 * ⌈sc.T ^ 3⌉₊ : ℝ≥0) • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun ω => (X ω).val / (q₀ : ℕ) ^ n')) ≤
          (sc.T ^ 3)⁻¹ := by
  obtain ⟨cH, h_mem_1800⟩ := exists_constant_of_galois_measure hH
  obtain ⟨cF, hcF⟩ := filtration_polynomial_data hH hR
  obtain ⟨m, h_arg_5314⟩ : ∃ m : ℕ, m = 20 * cF + 60 := ⟨_, rfl⟩
  obtain ⟨c, h_arg_12545⟩ : ∃ c : ℕ, c = 1000 * (m + 1) * (cH + 1) * (cF + 1) := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro w sc sc₁ g h_loc_17953 h_loc_14336 h_loc_24037 h_loc_7839 h_arg_2089 h_le_5345 h_arg_6609 h_loc_18984 h_loc_2028 q₀ hq₀ L exists_common_period_mod_ideal iA is_term_binary_apply hK h_loc_5586 h_loc_11844 h_loc_1265 htA h_finite_124 h_ne_zero_900
    h_arg_7329 n' b k z hn' hk hb h_arg_3414 h_loc_22265 h_loc_16434 add_le_pow_add_succ representation_mem_of_pair _ _ hlo_100 h_loc_18040 height_bound_scaled_monomial unit_scale_pair_approx JB
  obtain ⟨h_loc_22210, pol_110, adj_101, h_ne_zero_1056, hce, hc1, h_le_4144, h_le_100, parabolic_automorphism_and_mul_inv, h_le_8440, h_le_1699, hX1, h_le_169, h_le_1416, h_loc_7910, h_loc_17965, h_loc_19541, h_le_6472,
    h_le_2651, h_le_2928, he0, h_loc_5913, hm1, h_le_1337, definable_is_homogeneous, h_lt_813, hTm, hee, h_le_1370, h_le_2057, h_lt_228, h_le_6454, h_le_4595, h_loc_18192, h_le_4740, h_le_1475, h_loc_25220,
    h_loc_13399, h_loc_13118, h_loc_24628, combined_bound_eq, h_loc_15676, h_loc_9445, hTY, h_le_8038, h_loc_3555, h_loc_21628, h_le_3174, h_le_1684, h_le_5625, h_le_2004, h_loc_6056, h_le_3140, h_le_8108,
    h_le_3481, h_cont_91, h_le_3567, h_le_7126, h_loc_8423, h_loc_11234, h_loc_23601, h_loc_241, h_le_6134, h_loc_3922, h_le_6986, h_loc_9751, h_le_201, h_loc_19907, h_le_4424,
    h_le_1437, h_le_4504, hτ', h_loc_20888⟩ :=
    common_period_prime_bound cH cF m c h_arg_5314 h_arg_12545 sc g h_loc_2028 q₀ hq₀ L exists_common_period_mod_ideal iA is_term_binary_apply hK h_loc_5586 h_loc_11844 h_loc_1265 htA h_finite_124 h_ne_zero_900 h_arg_7329 n' b k
      z hn' hk hb h_arg_3414 h_loc_22265 h_loc_16434 add_le_pow_add_succ representation_mem_of_pair hlo_100 h_loc_18040 height_bound_scaled_monomial
  set T := sc.T with h_arg_14208
  set common_divisor_coordinates : ℝ := (T ^ m)⁻¹ with h_le_7546
  set HolomorphicTransformationLaw : ℝ := max sc.G ((g.β * T ^ m) ^ cH) with h_loc_23757
  have h_loc_15467 := h_loc_2028
  obtain ⟨⟨he, h_loc_15369⟩, h_le_363, h_loc_12435, h_loc_22088, h_loc_5345, h_le_5375, h_arg_13355, h_loc_5707, h_le_5311⟩ := h_loc_15467
  let exists_scalar_matrix : RationalUltrascale :=
    { ω := sc.ω, n := 1, T := T, e := common_divisor_coordinates, τ := g.β⁻¹, G := HolomorphicTransformationLaw, lo := sc.lo, Y := sc.Y, exists_computable_growth_exponent := sc.exists_computable_growth_exponent,
      one_le_parameter := le_rfl, log_bound_eq := by simpa using h_le_2651, hundred_le_thirtieth_power := sc.hundred_le_thirtieth_power, cubic_splitting_bound := h_le_1370, ramification_index_pos := h_lt_813,
      linear_count_le_log_cube := by rw [one_div]; exact inv_anti₀ adj_101 hTm, tau_pos := inv_pos.mpr h_ne_zero_1056, tau_eq_1 := h_cont_91,
      bound_trans_eq := by rw [h_le_7546, div_inv_eq_mul]; exact h_le_3481 }
  have h_mem_2414 : Nonempty (w.InvariantPairApproximation exists_scalar_matrix representation_mem_of_pair (g.ball_pair_weight iA is_term_binary_apply)) :=
    h_mem_1800 w exists_scalar_matrix g (T ^ m) hTm le_rfl
      ⟨h_le_363.trans hTm, h_loc_12435.trans hTm, h_le_3567, h_le_5625.trans (h_le_7126.trans h_loc_5345), h_le_5625.trans (h_le_7126.trans h_le_5375),
        h_arg_13355, h_loc_8423 (inv_anti₀ (by positivity)
          (by rw [← pow_mul]; exact h_loc_7910 h_le_8440)), h_le_5311⟩
      (le_max_right _ _) (inv_anti₀ (by positivity) h_le_3567) le_rfl _ representation_mem_of_pair
      h_loc_11234 h_loc_23601 h_loc_241
      (by
        show sc.Y ^ 1 * (g.β * T ^ m) ^ cH ≤ representation_mem_of_pair
        rw [pow_one]
        exact (mul_le_mul_of_nonneg_left (h_le_5625.trans (h_loc_17965 le_rfl)) (by positivity)).trans
          (h_loc_24628 h_le_8440))
      h_loc_13399
  obtain ⟨h_arg_4566⟩ := h_mem_2414
  obtain ⟨h_arg_5972, h_arg_13464⟩ := FlatUltrafilterModel.InvariantPairApproximation.small_range_specialization w unit_scale_pair_approx (sc' := exists_scalar_matrix) h_loc_14336.symm h_loc_17953.symm h_arg_6609.symm h_loc_18984.symm h_loc_24037.le
    (h_loc_7839.le.trans hee) (h_le_5345.le.trans (le_max_left _ _)) (h_loc_15369.trans h_arg_2089.symm.le)
    (by
      show 10 * sc.Y ^ 1 ≤ g.β⁻¹ * add_le_pow_add_succ
      rw [pow_one, ← div_eq_inv_mul, le_div_iff₀ h_ne_zero_1056]
      linarith only [h_le_201])
  set V : (characteristic_locus → ZMod representation_mem_of_pair) → characteristic_locus → ℕ := fun X ω => (X ω).val / (q₀ : ℕ) ^ n' with hV
  set r : ℝ≥0 := (⌈T ^ 3⌉₊ : ℝ≥0) with hr
  have hr1 : 1 ≤ r := by
    have h : 0 < ⌈T ^ 3⌉₊ := Nat.ceil_pos.mpr (by positivity)
    simp only [hr]
    exact_mod_cast h
  have h_loc_4251 : ∀ X : characteristic_locus → ZMod representation_mem_of_pair, siegel_uniformization_1 X →
      dist (unit_scale_pair_approx.Y (fun ω => ((X ω).val : ZMod add_le_pow_add_succ)) ⊞₂ r • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (V X))
        (h_arg_4566.Y X ⊞₂ r • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (V X)) ≤ 50 * common_divisor_coordinates := by
    intro X hX
    have h := FlatUltrafilterModel.InvariantPairApproximation.uniform_remainder w (sc := exists_scalar_matrix) (q := representation_mem_of_pair) (qc := add_le_pow_add_succ) (Ω := (q₀ : ℕ) ^ n')
      (u := (q₀ : ℕ) ^ b) (v' := (q₀ : ℕ) ^ (k - (n' + b)))
      (by rw [h_loc_18040, hlo_100, ← pow_add]; congr 1; omega) (by rw [hlo_100, pow_add]) rfl h_arg_4566 h_arg_5972 hX
      (c := fun ω => ((X ω).val : ZMod add_le_pow_add_succ)) (fun ω => by rw [ZMod.val_natCast])
      (by
        show 10 * sc.Y ≤ g.β⁻¹ * (((q₀ : ℕ) ^ n' : ℕ) : ℝ)
        push_cast
        rw [← div_eq_inv_mul, le_div_iff₀ h_ne_zero_1056]
        linarith only [h_le_6986]) hr1
    rw [h_arg_13464] at h
    exact h
  obtain ⟨h_arg_8003, h_arg_7923⟩ := FlatUltrafilterModel.EquivariantApproximation.scale_data_of_finite_set w h_loc_11234 h_arg_4566.toEquivariantApproximation
    (n := sc.n) sc.one_le_parameter
  obtain ⟨h_arg_543, h_arg_5805⟩ := FlatUltrafilterModel.EquivariantApproximation.mono w JB.toEquivariantApproximation (R' := HolomorphicTransformationLaw) (B' := HolomorphicTransformationLaw) (e' := common_divisor_coordinates) (τ' := g.β⁻¹)
    (ε' := common_divisor_coordinates) (le_max_left _ _) (le_max_left _ _) hee h_loc_15369 hee
  set e' : ℝ := 120 * common_divisor_coordinates with lie_bracket_eq_zero_of_ne
  set G' : ℝ := 10 ^ 6 * T ^ 20 * HolomorphicTransformationLaw with hG'
  let sc' : RationalUltrascale :=
    { ω := sc.ω, n := sc.n, T := T ^ 20, e := e', τ := g.β⁻¹, G := G', lo := sc.lo, Y := sc.Y,
      exists_computable_growth_exponent := sc.exists_computable_growth_exponent, one_le_parameter := sc.one_le_parameter, log_bound_eq := sc.log_bound_eq.trans h_loc_19907, hundred_le_thirtieth_power := h_loc_22210.trans h_loc_19907,
      cubic_splitting_bound := h_le_4424, ramification_index_pos := by positivity, linear_count_le_log_cube := h_le_4504, tau_pos := inv_pos.mpr h_ne_zero_1056, tau_eq_1 := hτ',
      bound_trans_eq := h_loc_20888 }
  set a : Fin 2 → ℕ → ℝ → ℝ≥0 := ![g.ball_pair_weight iA is_term_binary_apply, exists_common_period_mod_ideal.measure_profile iA] with ha
  let J : ∀ i : Fin 2, w.EquivariantApproximation sc'.ω representation_mem_of_pair sc'.n (a i) HolomorphicTransformationLaw HolomorphicTransformationLaw common_divisor_coordinates sc'.τ common_divisor_coordinates :=
    Fin.cases (motive := fun i => w.EquivariantApproximation sc'.ω representation_mem_of_pair sc'.n (a i) HolomorphicTransformationLaw HolomorphicTransformationLaw common_divisor_coordinates sc'.τ common_divisor_coordinates)
      h_arg_8003
      (Fin.cases (motive := fun i => w.EquivariantApproximation sc'.ω representation_mem_of_pair sc'.n (a i.succ) HolomorphicTransformationLaw HolomorphicTransformationLaw common_divisor_coordinates sc'.τ common_divisor_coordinates)
        h_arg_543 finZeroElim)
  have h_loc_24180 : (fun m μ => ∑ i : Fin 2, (fun _ => (1 : ℝ≥0)) i * a i m μ) = (exists_common_period_mod_ideal.trunc exists_common_period_mod_ideal.n).concatenate_intervals := by
    rw [Tow_100.full_truncation_eq_profile, ← periodic_cutoff_estimate exists_common_period_mod_ideal hK h_loc_11844 h_loc_1265 htA h_finite_124 h_ne_zero_900]
    funext m μ
    simp [a, Fin.sum_univ_two]
  obtain ⟨S', hS'⟩ := FlatUltrafilterModel.equivariant_approximation_sum w (sc := sc') Finset.univ (N := 2) (by simp) (by norm_num) a (fun _ => 1) J
    h_lt_813.le
    (by
      intro i _
      fin_cases i
      · exact ⟨h_loc_11234.1, h_loc_11234.2.1, h_loc_11234.2.2.1, fun m hm => h_loc_11234.2.2.2 m (sc.one_le_parameter.trans hm)⟩
      · exact JB.concatenate_intervals)
    (by
      intro i _
      fin_cases i
      · exact h_arg_4566.supp
      · exact JB.supp)
    (fun _ _ => le_rfl)
    (fun m μ => (congrFun (congrFun h_loc_24180 m) μ).le.trans (ValuativeRankOneBounds.concatenate_intervals_le_one _ m μ))
    h_lt_813
    (by
      show ((2 : ℕ) : ℝ) * common_divisor_coordinates + e' / 2 ≤ e'
      rw [lie_bracket_eq_zero_of_ne]; push_cast; linarith only [h_lt_813])
    (by
      show 60 * ((2 : ℕ) : ℝ) * common_divisor_coordinates ≤ e'
      rw [lie_bracket_eq_zero_of_ne]; push_cast; linarith only [h_lt_813])
    h_le_2057
    (by
      show Real.log (HolomorphicTransformationLaw / common_divisor_coordinates) ≤ T ^ 20
      rw [h_le_7546, div_inv_eq_mul]
      have h1 : (HolomorphicTransformationLaw * T ^ m) ^ 20 ≤ sc.Y ^ 2 := h_le_3481.trans sc.lambda_le_scale_sq
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_pow] at h2
      push_cast at h2
      linarith only [h2, h_le_2651, h_loc_19907, adj_101])
    (by
      show ((2 : ℕ) : ℝ) ≤ Real.exp (T ^ 20)
      have := Real.add_one_le_exp (T ^ 20)
      push_cast
      linarith only [this, h_loc_22210, h_loc_19907])
    (by
      show 10 ^ 5 * ((2 : ℕ) : ℝ) ^ 2 * T ^ 20 * HolomorphicTransformationLaw ≤ G'
      rw [hG']
      push_cast
      calc 10 ^ 5 * (2 : ℝ) ^ 2 * T ^ 20 * HolomorphicTransformationLaw = 4 * 10 ^ 5 * (T ^ 20 * HolomorphicTransformationLaw) := by ring
        _ ≤ 10 ^ 6 * (T ^ 20 * HolomorphicTransformationLaw) := mul_le_mul_of_nonneg_right (by norm_num) (by     positivity)
        _ = 10 ^ 6 * T ^ 20 * HolomorphicTransformationLaw := by ring)
    (by
      show 10 * sc.Y ^ sc.n ≤ g.β⁻¹ * representation_mem_of_pair
      rw [← div_eq_inv_mul, le_div_iff₀ h_ne_zero_1056]
      have h1 : (g.β * T) ^ c ≤ (g.β * T) ^ (c * (sc.n + 1)) :=
        h_loc_17965 (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      calc 10 * sc.Y ^ sc.n * g.β = sc.Y ^ sc.n * (10 * g.β) := by ring
        _ ≤ sc.Y ^ sc.n * (g.β * T) ^ (c * (sc.n + 1)) :=
            mul_le_mul_of_nonneg_left (h_le_6134.trans h1) (by positivity)
        _ ≤ representation_mem_of_pair := height_bound_scaled_monomial)
    (h_le_1475.trans h_loc_19907)
  obtain ⟨S'', hS''⟩ := FlatUltrafilterModel.InvariantPairApproximation.exists_invariant_approx_same_scale w h_loc_24180 S'
  have h_loc_6240 : ∀ X, S'.Y X = h_arg_4566.Y X ⊞₂ JB.Y X := by
    intro X
    rw [hS', sum_fin_two_1]
    simp only [one_smul]
    congr 1
    · show h_arg_8003.Y X = h_arg_4566.Y X
      rw [h_arg_7923]
    · show h_arg_543.Y X = JB.Y X
      rw [h_arg_5805]
  have h_loc_11553 : ∀ X : characteristic_locus → ZMod representation_mem_of_pair, siegel_uniformization_1 X → Loc (V X) :=
    fun X hX => Loc.comp' hX.1 (fun x : ZMod representation_mem_of_pair => x.val / (q₀ : ℕ) ^ n')
  have analytic_polynomial_condition_94 : ∀ X : characteristic_locus → ZMod representation_mem_of_pair, siegel_uniformization_1 X → H (V X) ≤ T := fun X hX => (entropy_div_le_log_modulus hX _).trans h_le_1475
  have h_le_4310 : g.β * T ^ 20 ≤ (g.β * T) ^ 20 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_1699 (by norm_num)) (by positivity)
  have h_le_5069 : 20 * cF ≤ c := h_le_100 (by omega)
  have h_le_8689 : (T ^ 20) ^ cF ≤ T ^ c := by rw [← pow_mul]; exact h_loc_7910 h_le_5069
  have h_le_8594 : (g.β * T ^ 20) ^ cF ≤ (g.β * T) ^ c := by
    calc (g.β * T ^ 20) ^ cF ≤ ((g.β * T) ^ 20) ^ cF := pow_le_pow_left₀ (by positivity) h_le_4310 cF
      _ = (g.β * T) ^ (20 * cF) := (pow_mul _ _ _).symm
      _ ≤ (g.β * T) ^ c := h_loc_17965 h_le_5069
  have h_loc_23243 : FiniteMeasureScaleBounds cF sc' g := by
    refine ⟨⟨?_, le_rfl⟩, h_le_363.trans h_loc_19907, h_loc_12435.trans h_loc_19907, h_le_8689.trans h_loc_22088, h_le_8594.trans h_loc_5345, h_le_8594.trans h_le_5375,
      h_arg_13355, h_loc_8423 (inv_anti₀ (by positivity) h_le_8689), h_le_5311⟩
    show 120 * common_divisor_coordinates ≤ ((T ^ 20) ^ cF)⁻¹
    have h1 : T ^ (20 * cF + 60) ≤ T ^ m := h_loc_7910 definable_is_homogeneous
    have h2 : (120 : ℝ) ≤ T ^ 60 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h_loc_22210 60)
    have h3 : 120 * T ^ (20 * cF) ≤ T ^ m := by
      calc 120 * T ^ (20 * cF) ≤ T ^ 60 * T ^ (20 * cF) := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = T ^ (20 * cF + 60) := by ring
        _ ≤ T ^ m := h1
    rw [h_le_7546, ← pow_mul, inv_eq_one_div, inv_eq_one_div, mul_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h3]
  have h_loc_8795 : ∀ X : characteristic_locus → ZMod representation_mem_of_pair, siegel_uniformization_1 X → matrix_family_bilinear_form (S'.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (V X)) ≤ (T ^ 20)⁻¹ := by
    intro X hX
    have key : ∀ (q : ℕ) [NeZero q], q = (q₀ : ℕ) ^ k → ∀ (J : w.InvariantPairApproximation sc' q (exists_common_period_mod_ideal.trunc exists_common_period_mod_ideal.n).concatenate_intervals)
        (X : characteristic_locus → ZMod q), siegel_uniformization_1 X →
        matrix_family_bilinear_form (J.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun ω => (X ω).val / (q₀ : ℕ) ^ n') ≤ 1 / sc'.T := by
      intro q _ hq J X hX
      subst hq
      refine hcF w sc' g h_loc_23243 q₀ (hq₀.trans h_loc_19907) L exists_common_period_mod_ideal h_arg_7329 ?_ k n' hn' (by omega) ?_ ?_ J X hX
      · refine h_loc_5586.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have : 1 / T ^ 20 ≤ 1 / T := one_div_le_one_div_of_le adj_101 h_loc_19907
        show 1 - 1 / T ≤ 1 - 1 / T ^ 20
        linarith only [this]
      · show sc.Y ^ sc.n * (g.β * T ^ 20) ^ (cF * (sc.n + 1)) ≤ ((q₀ : ℕ) : ℝ) ^ k
        have h1 : (g.β * T ^ 20) ^ (cF * (sc.n + 1)) ≤ (g.β * T) ^ (c * (sc.n + 1)) := by
          rw [pow_mul, pow_mul]
          exact pow_le_pow_left₀ (by positivity) h_le_8594 _
        calc sc.Y ^ sc.n * (g.β * T ^ 20) ^ (cF * (sc.n + 1)) ≤ sc.Y ^ sc.n * (g.β * T) ^ (c * (sc.n + 1)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ ≤ representation_mem_of_pair := height_bound_scaled_monomial
          _ = ((q₀ : ℕ) : ℝ) ^ k := by rw [h_loc_18192]
      · show ((q₀ : ℕ) : ℝ) ^ k ≤ Real.exp (T ^ 20)
        rw [← h_loc_18192]
        exact h_loc_13399.trans (Real.exp_le_exp.mpr h_loc_19907)
    have h := key representation_mem_of_pair h_loc_18040 S'' X hX
    rw [hS''] at h
    simpa [one_div] using h
  refine ⟨S'.Y, S'.eqv, fun X hX => S'.mean X hX, ?_, ?_, ?_, h_loc_8795, ?_⟩
  ·
    intro X hX
    have h := FlatUltrafilterModel.InvariantPairApproximation.abs_sq_sub_profile_le w S' hX
    have h_loc_3952 : profile_comparison sc'.n (fun m μ => ∑ i ∈ Finset.univ, (fun _ => (1 : ℝ≥0)) i * a i m μ)
        (fun m μ => ∑ i ∈ Finset.univ, (fun _ => (1 : ℝ≥0)) i * a i m μ) ≤ T := by
      rw [h_loc_24180]
      exact (profile_comparison_self_le_2 (ValuativeRankOneBounds.interval_condition_of_affine_relation _) (ValuativeRankOneBounds.concatenate_intervals_le_one _) S''.concatenate_intervals.1).trans h_loc_3555
    have hlo_101 : 100 * sc'.e * sc'.T ≤ 1 := by
      show 100 * e' * T ^ 20 ≤ 1
      rw [lie_bracket_eq_zero_of_ne, show 100 * (120 * common_divisor_coordinates) * T ^ 20 = 12000 * common_divisor_coordinates * T ^ 20 by ring]
      exact h_loc_9445 (by omega) (by norm_num) (by norm_num) h_lt_813.le le_rfl
    have h2 : isi_100 (S'.Y X) ^ 2 ≤ 8 * T := by
      have := (abs_le.mp h).2
      linarith only [this, h_loc_3952, hlo_101, pol_110]
    have h3 : Real.sqrt (8 * T) = 2 * Real.sqrt (2 * T) := by
      rw [show (8 : ℝ) * T = 2 ^ 2 * (2 * T) by ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [← h3, ← Real.sqrt_sq (matrix_norm_nonneg (S'.Y X))]
    exact Real.sqrt_le_sqrt h2
  ·
    intro X hX Δ _ Z κ hXZ int_109 h_mem_1333 hκ
    have hq4 : 4 * T * g.β ≤ representation_mem_of_pair := by
      have h1 : (g.β * T) ^ 2 ≤ (g.β * T) ^ c := h_loc_17965 (by omega)
      have h2 : sc.Y * (g.β * T) ^ c ≤ representation_mem_of_pair := h_loc_24628 le_rfl
      have h3 : (g.β * T) ^ c ≤ sc.Y * (g.β * T) ^ c := le_mul_of_one_le_left (by positivity) h_le_6454
      have h4 : 4 * T * g.β ≤ (g.β * T) ^ 2 := by
        rw [sq]; nlinarith only [hX1, h_le_169, h_loc_22210, h_ne_zero_1056, h_le_1416]
      linarith only [h1, h2, h3, h4]
    have h := FlatUltrafilterModel.InvariantPairApproximation.independent_pair_approximation w S' hX int_109 hXZ
      (h_mem_1333.trans ((h_loc_7910 (show 10 ≤ 20 by norm_num)).trans h_le_4424)) κ (fun d => by
        refine (hκ d).trans ?_
        show T ≤ g.β⁻¹ * representation_mem_of_pair / 4
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4), ← div_eq_inv_mul, le_div_iff₀ h_ne_zero_1056]
        linarith only [hq4])
    refine h.trans ?_
    show 50 * e' ≤ (T ^ 20)⁻¹
    rw [inv_eq_one_div, le_div_iff₀ (by positivity), lie_bracket_eq_zero_of_ne,
      show 50 * (120 * common_divisor_coordinates) * T ^ 20 = 6000 * common_divisor_coordinates * T ^ 20 by ring]
    exact h_loc_9445 (by omega) (by norm_num) (by norm_num) h_lt_813.le le_rfl
  ·
    intro X hX Δ Z int_109 h_mem_1333
    have h := FlatUltrafilterModel.InvariantPairApproximation.bilinear_form_lower_bound_1 w S' hX int_109 (h_mem_1333.trans (h_loc_7910 (show 10 ≤ 20 by norm_num)))
    refine le_trans ?_ h
    apply neg_le_neg
    show 100 * e' * T ^ 20 ≤ (T ^ 20)⁻¹
    rw [inv_eq_one_div, le_div_iff₀ (by positivity), lie_bracket_eq_zero_of_ne,
      show 100 * (120 * common_divisor_coordinates) * T ^ 20 * T ^ 20 = 12000 * common_divisor_coordinates * T ^ 40 by ring]
    exact h_loc_9445 (by omega) (by norm_num) (by norm_num) h_lt_813.le le_rfl
  ·
    intro X hX
    have hA2 : isi_100 (h_arg_4566.Y X) ^ 2 ≤ T + 1 := by
      have h := (abs_le.mp (FlatUltrafilterModel.InvariantPairApproximation.abs_sq_sub_profile_le w h_arg_4566 hX)).2
      have hg : profile_comparison exists_scalar_matrix.n (g.ball_pair_weight iA is_term_binary_apply) (g.ball_pair_weight iA is_term_binary_apply) ≤ T := by
        refine (profile_comparison_self_le_2 h_loc_23601 h_loc_241 h_loc_11234.1).trans ?_
        show ((1 : ℕ) : ℝ) * (g.K * g.η) ≤ T
        rw [Nat.cast_one, one_mul]; exact h_loc_21628
      have hlo_101 : 100 * exists_scalar_matrix.e * exists_scalar_matrix.T ≤ 1 := by
        show 100 * common_divisor_coordinates * T ≤ 1
        have := h_loc_9445 (j := 1) (C := 100) (by omega) (by norm_num) (by norm_num) h_lt_813.le le_rfl
        simpa using this
      linarith only [h, hg, hlo_101]
    have submodule_independence : isi_100 (JB.Y X) ^ 2 ≤ T + 1 := by
      have h := (abs_le.mp (FlatUltrafilterModel.InvariantPairApproximation.abs_sq_sub_profile_le w JB hX)).2
      have h_loc_12908 : g.is_ball_bound (exists_common_period_mod_ideal.measure_profile iA) := by
        rw [← exists_common_period_mod_ideal.concatenate_eq_measure_profile (h_loc_1265.trans htA)]; exact ValuativeRankOneBounds.interval_condition_of_affine_relation _
      have h_loc_22652 : ∀ m μ, exists_common_period_mod_ideal.measure_profile iA m μ ≤ 1 := by
        rw [← exists_common_period_mod_ideal.concatenate_eq_measure_profile (h_loc_1265.trans htA)]; exact ValuativeRankOneBounds.concatenate_intervals_le_one _
      have hg : profile_comparison sc.n (exists_common_period_mod_ideal.measure_profile iA) (exists_common_period_mod_ideal.measure_profile iA) ≤ T :=
        (profile_comparison_self_le_2 h_loc_12908 h_loc_22652 JB.concatenate_intervals.1).trans h_loc_3555
      have hlo_101 : 100 * sc.e * sc.T ≤ 1 := by
        have := h_loc_9445 (j := 1) (C := 100) (by omega) (by norm_num) (by norm_num) he0.le he
        simpa using this
      linarith only [h, hg, hlo_101]
    have hΔ : matrix_family_bilinear_form (h_arg_4566.Y X ⊞₂ JB.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (V X)) - matrix_family_bilinear_form (h_arg_4566.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (V X)) -
        matrix_family_bilinear_form (JB.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (V X)) ≤ 3 * (T ^ 20)⁻¹ := by
      have h1 : matrix_family_bilinear_form (h_arg_4566.Y X ⊞₂ JB.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (V X)) ≤ (T ^ 20)⁻¹ := by
        rw [← h_loc_6240 X]; exact h_loc_8795 X hX
      have h2 := FlatUltrafilterModel.InvariantPairApproximation.bilinear_form_lower_bound_1 w h_arg_4566 hX (h_loc_11553 X hX) (analytic_polynomial_condition_94 X hX)
      have h3 := FlatUltrafilterModel.InvariantPairApproximation.bilinear_form_lower_bound_1 w JB hX (h_loc_11553 X hX) (analytic_polynomial_condition_94 X hX)
      have h2' : 100 * exists_scalar_matrix.e * exists_scalar_matrix.T ≤ (T ^ 20)⁻¹ := by
        show 100 * common_divisor_coordinates * T ≤ (T ^ 20)⁻¹
        rw [inv_eq_one_div, le_div_iff₀ (by positivity),
          show 100 * common_divisor_coordinates * T * T ^ 20 = 100 * common_divisor_coordinates * T ^ 21 by ring]
        exact h_loc_9445 (by omega) (by norm_num) (by norm_num) h_lt_813.le le_rfl
      have h_loc_24669 : 100 * sc.e * sc.T ≤ (T ^ 20)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ (by positivity),
          show 100 * sc.e * T * T ^ 20 = 100 * sc.e * T ^ 21 by ring]
        exact h_loc_9445 (h_le_100 (by omega)) (by norm_num) (by norm_num) he0.le he
      linarith only [h1, h2, h3, h2', h_loc_24669]
    have hM := distance_of_approx_additivity (h_arg_4566.Y X) (JB.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (V X)) h_loc_22210 hA2 submodule_independence hΔ
    have hC := h_loc_4251 X hX
    rw [h_loc_6240 X]
    have hsplit : dist ((unit_scale_pair_approx.Y (fun ω => ((X ω).val : ZMod add_le_pow_add_succ)) ⊞₂ r • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (V X)) ⊞₂
          (JB.Y X ⊞₂ r • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (V X)))
        ((h_arg_4566.Y X ⊞₂ r • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (V X)) ⊞₂ (JB.Y X ⊞₂ r • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (V X))) ≤ 50 * common_divisor_coordinates := by
      refine (dist_translate_scaled_sum _ _ _ _).trans ?_
      rw [dist_self, add_zero]; exact hC
    have h_le_4474 : 50 * common_divisor_coordinates ≤ (T ^ 3)⁻¹ / 2 := by
      rw [inv_eq_one_div, div_div, le_div_iff₀ (by positivity),
        show 50 * common_divisor_coordinates * (T ^ 3 * 2) = 100 * common_divisor_coordinates * T ^ 3 by ring]
      exact h_loc_9445 (by omega) (by norm_num) (by norm_num) h_lt_813.le le_rfl
    calc _ ≤ _ := dist_triangle _ ((h_arg_4566.Y X ⊞₂ r • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (V X)) ⊞₂
            (JB.Y X ⊞₂ r • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (V X))) _
      _ ≤ 50 * common_divisor_coordinates + (T ^ 3)⁻¹ / 2 := add_le_add hsplit hM
      _ ≤ (T ^ 3)⁻¹ := by linarith only [h_le_4474]

end com_125
