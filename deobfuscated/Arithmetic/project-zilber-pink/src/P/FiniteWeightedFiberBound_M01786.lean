module
public import P.RationalUltrascale_M24752
public import P.DistResidueMapLe_M30227
public import P.WeightedFiberEstimateSmul_M14061
public import P.NonnegativeFamilyBoundZero_M16394
public import P.DistLeOfRareResidueError_M07926
public import P.PreservedUnderNonnegShift_M89056
public import P.PrimePowerLiftConditionReindex_M74183
public import P.ExistsGroupFactorization_M33830

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

variable (w : FlatUltrafilterModel) {sc : RationalUltrascale}

theorem FlatUltrafilterModel.finite_weighted_fiber_bound {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (x : ι → w.A.M.F) (c : ι → ℝ≥0) (ω : indexed_polynomial_family_parameter_condition) {R₀ B₀ e₀ e₁ S : ℝ} (hx0 : ∀ i ∈ s, (x i).mul_volume_ball_le_lintegral_of_circle_average = 0)
    (hx : ∀ i ∈ s, w.WeightedFiberEstimate (x i) R₀ B₀ e₀) (hc : ∀ i ∈ s, c i ≤ 1) (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀)
    (h_le_2209 : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : 8 * S * N ^ 3 * (N * B₀ + 2000 * N * S * Real.log (2 * S / e₀)) / e₁ ^ 3 ≤ ω.Λ) :
    w.WeightedFiberEstimate (prime_power_fiber_scaling_finset_sum s fun i => c i • x i) (2 * S) (N * B₀ + 2000 * N * S * Real.log (2 * S / e₀)) (20 * N * e₀) ∧
      ω.hol_101 e₁ fun P => dist (w.A.map_105 P (prime_power_fiber_scaling_finset_sum s fun i => c i • x i)) (prime_power_fiber_scaling_finset_sum s fun i => c i • w.A.map_105 P (x i)) ≤
        20 * N * e₀ + e₁ := by
  classical
  obtain ⟨K, h_loc_10744⟩ : ∃ K : ℝ, K = e₁ ^ 2 / (8 * S * N ^ 2) := ⟨_, rfl⟩
  set H := (N : ℝ) * B₀ + 2000 * N * S * Real.log (2 * S / e₀) with h_arg_11003
  set m := 2000 * S * Real.log (2 * S / e₀) with h_arg_5314
  have lie_103 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h_le_1119 : (0 : ℝ) < N := by linarith
  have root_relations : 3 * (N : ℝ) ≤ S := by rw [hS]; nlinarith
  have hS0 : 0 < S := by linarith
  have h_le_8800 : e₀ ≤ S := by linarith
  have hR₁ : 0 ≤ R₀ + 2 * e₀ := by linarith
  have h_loc_19003 : (N : ℝ) * (R₀ + 2 * e₀) ≤ S := by
    rw [hS]; exact mul_le_mul_of_nonneg_left (by linarith) h_le_1119.le
  have h_loc_9582 : 0 < 8 * S * (N : ℝ) ^ 2 := mul_pos (mul_pos (by norm_num) hS0) (pow_pos h_le_1119 2)
  have hK : 0 < K := by rw [h_loc_10744]; exact div_pos (pow_pos he₁ 2) h_loc_9582
  have hm0 : 0 ≤ m := mul_nonneg (by linarith) (Real.log_nonneg ((le_div_iff₀ he₀).2 (by linarith)))
  have h_ne_zero_173 : 0 ≤ H := by rw [h_arg_11003]; nlinarith
  have hex : ∀ i, ∃ y : w.A.M.F, i ∈ s → (w.A.type_a_weight_parity_condition y ∧ scale_radius_condition_1 y e₀ (R₀ + 2 * e₀) ∧ w.d.D y ≤ B₀ ∧
      |y.mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 * e₀ ∧ dist y (c i • x i) ≤ e₀ + 2 * e₀) := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨y, h1, h2, h3, h4, h5⟩ := w.exists_nearby_bounded_point (w.weighted_fiber_estimate_smul_1 (hx i hi) (hc i hi) (by linarith)) he₀
      exact ⟨y, fun _ => ⟨h1, h2, h3, h5, h4⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose z hz using hex
  have hlen : s.toList.length = s.card := Finset.length_toList s
  have hcard : (s.toList.length : ℝ) ≤ N := by rw [hlen]; exact_mod_cast hs
  have hlen0 : (0 : ℝ) ≤ s.toList.length := Nat.cast_nonneg _
  obtain ⟨valuation_cutoff_1, measure_normalization_constant, Ana_100, h_arg_9382, lift_radius, h_arg_8459⟩ := w.prime_measure_scale_estimate_1 ω z (fun i => c i • x i) (H := H) (K := K) (m := m)
    (B₀ := B₀) (e₀ := e₀) he₀ h_le_8800 hR₁ h_loc_19003 hK rfl (le_of_eq (by rw [h_arg_11003]; ring)) s.toList
    (by rw [hlen]; exact hs) fun i hi => hz i (Finset.mem_toList.1 hi)
  refine ⟨⟨((s.toList.map z).foldr (· ⊞₂ ·) 0).exists_maximal_ideal_of_valuation, ?_, ?_⟩, ?_⟩
  · have hr : filtration_level_condition ((s.toList.map z).foldr (· ⊞₂ ·) 0) (s.toList.length * (R₀ + 2 * e₀)) := by
      unfold scale_radius_condition_1 at measure_normalization_constant
      unfold filtration_level_condition
      exact ⟨measure_normalization_constant.2.1, measure_normalization_constant.2.2⟩
    refine (IsRat.exists_maximal_ideal_of_valuation w.exists_bihomogeneous_coordinates valuation_cutoff_1 hr).mono ?_ ?_
    · have h1 : (s.toList.length : ℝ) * (R₀ + 2 * e₀) ≤ S :=
        le_trans (mul_le_mul_of_nonneg_right hcard hR₁) h_loc_19003
      have h2 : (s.toList.length : ℝ) * (2 * e₀) ≤ S := by nlinarith
      linarith
    · calc _ ≤ (s.toList.length : ℝ) * (B₀ + m) := Ana_100
        _ ≤ N * (B₀ + m) := mul_le_mul_of_nonneg_right hcard (by linarith)
        _ = H := by rw [h_arg_11003, h_arg_5314]; ring
  · calc _ ≤ dist ((s.toList.map z).foldr (· ⊞₂ ·) 0).exists_maximal_ideal_of_valuation ((s.toList.map z).foldr (· ⊞₂ ·) 0) +
          dist ((s.toList.map z).foldr (· ⊞₂ ·) 0) (prime_power_fiber_scaling_finset_sum s fun i => c i • x i) := dist_triangle _ _ _
      _ ≤ s.toList.length * (2 * e₀) + s.toList.length * (e₀ + 2 * e₀) := by
          refine add_le_add ?_ lift_radius
          rw [polynomial_point_condition.dist_normalized_eq_abs_shift (paired_integrals_unit w.A)]
          exact h_arg_9382
      _ ≤ 20 * N * e₀ := by nlinarith [mul_le_mul_of_nonneg_right hcard he₀.le]
  · have h_loc_24654 : √(8 * S * K) = e₁ / N := by
      rw [h_loc_10744, show 8 * S * (e₁ ^ 2 / (8 * S * N ^ 2)) = (e₁ / N) ^ 2 by
        field_simp [hS0.ne', h_le_1119.ne']]
      exact Real.sqrt_sq (div_pos he₁ h_le_1119).le
    have key := (div_le_iff₀ (pow_pos he₁ 3)).1 hΛ
    have h_loc_13512 : (s.toList.length : ℝ) * (H / (K * ω.Λ)) ≤ e₁ := by
      have h_le_72 : 0 < K * ω.Λ := mul_pos hK ω.lambda_pos
      refine le_trans (mul_le_mul_of_nonneg_right hcard (div_nonneg h_ne_zero_173 h_le_72.le)) ?_
      rw [← mul_div_assoc, div_le_iff₀ h_le_72, h_loc_10744,
        show e₁ * (e₁ ^ 2 / (8 * S * N ^ 2) * ω.Λ) = e₁ ^ 3 * ω.Λ / (8 * S * N ^ 2) by ring, le_div_iff₀ h_loc_9582]
      have : (N : ℝ) * H * (8 * S * N ^ 2) = 8 * S * N ^ 3 * H := by ring
      rw [this]
      linarith
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω h_arg_8459 h_loc_13512 fun P _ hP => ?_
    have h1 : dist (w.A.map_105 P (prime_power_fiber_scaling_finset_sum s fun i => c i • x i)) (w.A.map_105 P ((s.toList.map z).foldr (· ⊞₂ ·) 0)) ≤
        s.toList.length * (e₀ + 2 * e₀) := by
      refine (w.dist_residue_map_le_1 P _ _).trans ?_
      rw [dist_comm]
      exact lift_radius
    have h3 : dist ((s.toList.map fun i => w.A.map_105 P (z i)).foldr (· ⊞₂ ·) 0)
        (prime_power_fiber_scaling_finset_sum s fun i => c i • w.A.map_105 P (x i)) ≤ s.toList.length * (e₀ + 2 * e₀) := by
      show dist (prime_power_fiber_scaling_finset_sum s fun i => w.A.map_105 P (z i)) _ ≤ _
      refine (dist_finset_sum_le_sum_dist_1 s _ _).trans ?_
      calc ∑ i ∈ s, dist (w.A.map_105 P (z i)) (c i • w.A.map_105 P (x i)) ≤ ∑ _i ∈ s, (e₀ + 2 * e₀) := by
            refine Finset.sum_le_sum fun i hi => ?_
            rw [← DenseRationalPlaceSystem.map_to_residue_field_smul_2]
            exact (w.dist_residue_map_le_1 P _ _).trans (hz i hi).2.2.2.2
        _ = s.toList.length * (e₀ + 2 * e₀) := by rw [Finset.sum_const, nsmul_eq_mul, hlen]
    have h4 : (s.toList.length : ℝ) * (e₁ / N) ≤ e₁ := by
      calc (s.toList.length : ℝ) * (e₁ / N) ≤ N * (e₁ / N) :=
            mul_le_mul_of_nonneg_right hcard (div_pos he₁ h_le_1119).le
        _ = e₁ := by field_simp
    rw [h_loc_24654] at hP
    calc _ ≤ _ := dist_triangle4 _ (w.A.map_105 P ((s.toList.map z).foldr (· ⊞₂ ·) 0))
          ((s.toList.map fun i => w.A.map_105 P (z i)).foldr (· ⊞₂ ·) 0) _
      _ ≤ s.toList.length * (e₀ + 2 * e₀) + s.toList.length * (e₁ / N) + s.toList.length * (e₀ + 2 * e₀) :=
          add_le_add (add_le_add h1 hP) h3
      _ ≤ 20 * N * e₀ + e₁ := by nlinarith [mul_le_mul_of_nonneg_right hcard he₀.le]

theorem FlatUltrafilterModel.equivariant_approximation_family {ω : indexed_polynomial_family_parameter_condition} {q n : ℕ} [NeZero q] {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N)
    (hN : 1 ≤ N) (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0) {R₀ B₀ e₀ τ ε₀ e₁ S : ℝ}
    (J : ∀ i, w.EquivariantApproximation ω q n (a i) R₀ B₀ e₀ τ ε₀) (hε₀ : 0 ≤ ε₀) (ha : ∀ i ∈ s, nonnegative_function_family_bound n (a i)) (hc : ∀ i ∈ s, c i ≤ 1)
    (hR₀ : 1 ≤ R₀) (hB₀ : 0 ≤ B₀) (he₀ : 0 < e₀) (h_le_2209 : e₀ ≤ 1) (he₁ : 0 < e₁) (hS : S = N * (R₀ + 2))
    (hΛ : 8 * S * N ^ 3 * (N * B₀ + 2000 * N * S * Real.log (2 * S / e₀)) / e₁ ^ 3 ≤ ω.Λ) :
    ∃ J' : w.EquivariantApproximation ω q n (fun m μ => ∑ i ∈ s, c i * a i m μ) (2 * S)
        (N * B₀ + 2000 * N * S * Real.log (2 * S / e₀)) (30 * N * e₀ + e₁) τ (N * ε₀ + e₁),
      ∀ X, J'.Y X = prime_power_fiber_scaling_finset_sum s fun i => c i • (J i).Y X := by
  classical
  have hcard : (s.card : ℝ) ≤ N := by exact_mod_cast hs
  have lie_103 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsum := fun X (hX : siegel_uniformization_1 X) => w.finite_weighted_fiber_bound s hs hN (fun i => (J i).Y X) c ω
    (fun i _ => (J i).mean X hX) (fun i _ => (J i).approx X hX) hc hR₀ hB₀ he₀ h_le_2209 he₁ hS hΛ
  refine ⟨{ Y := fun X => prime_power_fiber_scaling_finset_sum s fun i => c i • (J i).Y X
            eqv := ?_
            mean := fun X hX => w.projection_weighted_sum_eq_zero s c _ fun i _ => (J i).mean X hX
            fix := ?_
            approx := fun X hX => (hsum X hX).1.mono (w := w) le_rfl le_rfl (by nlinarith)
            names := ?_ }, fun X => rfl⟩
  · intro g E hE
    show g • prime_power_fiber_scaling_finset_sum s (fun i => c i • (J i).Y E) = prime_power_fiber_scaling_finset_sum s fun i => c i • (J i).Y (prime_power_lift_condition_reindex g E)
    rw [smul_finset_sum_character_1]
    exact congrArg (prime_power_fiber_scaling_finset_sum s) (funext fun i => by rw [smul_comm, (J i).eqv g E hE])
  · intro X hX g hg
    show g • prime_power_fiber_scaling_finset_sum s (fun i => c i • (J i).Y X) = prime_power_fiber_scaling_finset_sum s fun i => c i • (J i).Y X
    rw [smul_finset_sum_character_1]
    exact congrArg (prime_power_fiber_scaling_finset_sum s) (funext fun i => by rw [smul_comm, (J i).fix X hX g hg])
  · intro X hX
    have szp_100 := indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset ω s (fun _ => ε₀)
      (fun i P => ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ n), modular_event_bound τ E (exists_uniform_adjoint_residual_bound X) → dist (w.A.map_105 P ((J i).Y X)) (w.con_100 P n (a i) E) ≤ e₀)
      fun i _ => (J i).names X hX
    refine indexed_polynomial_family_parameter_condition.hol_101.mono ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 ω szp_100 (hsum X hX).2) ?_ fun P _ hP E hE => ?_
    · rw [Finset.sum_const, nsmul_eq_mul]
      nlinarith
    · obtain ⟨h1, h2⟩ := hP
      show dist (w.A.map_105 P (prime_power_fiber_scaling_finset_sum s fun i => c i • (J i).Y X)) (w.con_100 P n (fun m μ => ∑ i ∈ s, c i * a i m μ) E) ≤ _
      rw [w.cone_finset_sum P s a c ha hE.1]
      have h3 : dist (prime_power_fiber_scaling_finset_sum s fun i => c i • w.A.map_105 P ((J i).Y X)) (prime_power_fiber_scaling_finset_sum s fun i => c i • w.con_100 P n (a i) E) ≤
          s.card * e₀ := by
        refine (dist_finset_sum_le_sum_dist_1 s _ _).trans ?_
        calc ∑ i ∈ s, dist (c i • w.A.map_105 P ((J i).Y X)) (c i • w.con_100 P n (a i) E) ≤ ∑ _i ∈ s, e₀ := by
              refine Finset.sum_le_sum fun i hi => ?_
              rw [Ari_102.MetricCone.dist_smul_smul]
              have hci : (c i : ℝ) ≤ 1 := by exact_mod_cast hc i hi
              exact (mul_le_of_le_one_left dist_nonneg hci).trans (h1 i hi E hE)
          _ = s.card * e₀ := by rw [Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ _ := dist_triangle _ (prime_power_fiber_scaling_finset_sum s fun i => c i • w.A.map_105 P ((J i).Y X)) _
        _ ≤ (20 * N * e₀ + e₁) + s.card * e₀ := add_le_add h2 h3
        _ ≤ 30 * N * e₀ + e₁ := by nlinarith

theorem FlatUltrafilterModel.equivariant_approximation_sum {q : ℕ} [NeZero q] {ι : Type} (s : Finset ι) {N : ℕ} (hs : s.card ≤ N) (hN : 1 ≤ N)
    (a : ι → ℕ → ℝ → ℝ≥0) (c : ι → ℝ≥0) {G₀ e₀ ε₀ : ℝ}
    (J : ∀ i, w.EquivariantApproximation sc.ω q sc.n (a i) G₀ G₀ e₀ sc.τ ε₀) (hε₀ : 0 ≤ ε₀) (ha : ∀ i ∈ s, nonnegative_function_family_bound sc.n (a i))
    (hsupp : ∀ i ∈ s, ∀ m μ, a i m μ ≠ 0 → 1 < μ ∧ μ < sc.lo) (hc : ∀ i ∈ s, c i ≤ 1)
    (hle : ∀ m μ, ∑ i ∈ s, c i * a i m μ ≤ 1) (he₀ : 0 < e₀) (hε : N * ε₀ + sc.e / 2 ≤ sc.e)
    (he : 60 * N * e₀ ≤ sc.e) (hG₀ : 1 ≤ G₀) (h_arg_3695 : Real.log (G₀ / e₀) ≤ sc.T)
    (hN' : (N : ℝ) ≤ Real.exp sc.T) (hG : 10 ^ 5 * N ^ 2 * sc.T * G₀ ≤ sc.G)
    (height_bound_scaled_monomial : 10 * sc.Y ^ sc.n ≤ sc.τ * q) (hq : Real.log q ≤ sc.T) :
    ∃ J' : w.InvariantPairApproximation sc q (fun m μ => ∑ i ∈ s, c i * a i m μ), ∀ X, J'.Y X = prime_power_fiber_scaling_finset_sum s fun i => c i • (J i).Y X := by
  classical
  have hT := sc.hundred_le_thirtieth_power
  have hle_120 := sc.cubic_splitting_bound
  have h_lt_18 := sc.ramification_index_pos
  have h_loc_6344 := sc.linear_count_le_log_cube
  have h_loc_3103 := sc.bound_trans_eq
  have lie_103 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have adj_101 : 0 < sc.T := by linarith
  have he1 : sc.e ≤ 1 := h_loc_6344.trans (by rw [div_le_one adj_101]; linarith)
  have h_le_2209 : e₀ ≤ 1 := by nlinarith
  have hne_106 : 0 < sc.G := by linarith
  have h_loc_17465 : (1 : ℝ) ≤ N * sc.T := by nlinarith
  have h_loc_18399 : (N : ℝ) * G₀ ≤ N ^ 2 * sc.T * G₀ := by
    have : (N : ℝ) * G₀ * 1 ≤ N * G₀ * (N * sc.T) := mul_le_mul_of_nonneg_left h_loc_17465 (by nlinarith)
    nlinarith
  set S := (N : ℝ) * (G₀ + 2) with h_loc_17124
  have hS0 : 0 < S := by rw [h_loc_17124]; nlinarith
  have root_relations : S ≤ 3 * N * G₀ := by rw [h_loc_17124]; nlinarith
  have hle_124 : 0 ≤ Real.log (2 * S / e₀) := Real.log_nonneg ((le_div_iff₀ he₀).2 (by linarith))
  have h_le_5243 : Real.log N ≤ sc.T := (Real.log_le_iff_le_exp (by linarith)).2 hN'
  have exh_100 : Real.log (2 * S / e₀) ≤ 3 * sc.T := by
    have abv_100 : 2 * S / e₀ ≤ 6 * N * (G₀ / e₀) := by
      rw [div_le_iff₀ he₀, mul_assoc, div_mul_cancel₀ _ he₀.ne']
      linarith
    have hpos : 0 < 2 * S / e₀ := div_pos (by linarith) he₀
    have h_lt_900 : 0 < G₀ / e₀ := div_pos (by linarith) he₀
    calc Real.log (2 * S / e₀) ≤ Real.log (6 * N * (G₀ / e₀)) := Real.log_le_log hpos abv_100
      _ = Real.log 6 + Real.log N + Real.log (G₀ / e₀) := by
          rw [Real.log_mul (by positivity) h_lt_900.ne', Real.log_mul (by norm_num) (by positivity)]
      _ ≤ 5 + sc.T + sc.T := by
          have : Real.log 6 ≤ 6 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
          linarith
      _ ≤ 3 * sc.T := by linarith
  have hmid : 2000 * N * S * Real.log (2 * S / e₀) ≤ 2000 * N * (3 * N * G₀) * (3 * sc.T) :=
    mul_le_mul (mul_le_mul_of_nonneg_left root_relations (by positivity)) exh_100 hle_124 (by nlinarith)
  have hH : (N : ℝ) * G₀ + 2000 * N * S * Real.log (2 * S / e₀) ≤ sc.G := by nlinarith
  have h_le_950 : 2 * S ≤ sc.G := by nlinarith
  have hΛ : 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) / (sc.e / 2) ^ 3 ≤ sc.ω.Λ := by
    refine le_trans ?_ h_loc_3103
    have hN2 : (N : ℝ) ^ 2 ≤ sc.G := by nlinarith
    have size_le_theta_pow : (N : ℝ) ^ 3 ≤ sc.G ^ 2 := by
      calc (N : ℝ) ^ 3 ≤ N ^ 4 := pow_le_pow_right₀ lie_103 (by norm_num)
        _ = (N ^ 2) ^ 2 := by ring
        _ ≤ sc.G ^ 2 := pow_le_pow_left₀ (by positivity) hN2 2
    have h_loc_22808 : S ≤ sc.G := by linarith
    have h_lt_1015 : 0 ≤ (N : ℝ) * G₀ + 2000 * N * S * Real.log (2 * S / e₀) := by positivity
    have hnum : 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) ≤ 8 * sc.G ^ 4 := by
      calc 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) ≤ 8 * sc.G * sc.G ^ 2 * sc.G := by
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h_loc_22808 (by norm_num)) size_le_theta_pow (by positivity)
              (by positivity)) hH h_lt_1015 (by positivity)
        _ = 8 * sc.G ^ 4 := by ring
    have h_loc_4200 : 0 < (sc.e / 2) ^ 3 := by positivity
    calc 8 * S * N ^ 3 * (N * G₀ + 2000 * N * S * Real.log (2 * S / e₀)) / (sc.e / 2) ^ 3 ≤
          8 * sc.G ^ 4 / (sc.e / 2) ^ 3 := div_le_div_of_nonneg_right hnum h_loc_4200.le
      _ = 64 * (sc.G / sc.e) ^ 3 * sc.G := by field_simp; ring
      _ ≤ 64 * (sc.G / sc.e) ^ 3 * (sc.G / sc.e) :=
          mul_le_mul_of_nonneg_left (le_div_self hne_106.le h_lt_18 he1)
            (mul_nonneg (by norm_num) (pow_nonneg (div_pos hne_106 h_lt_18).le 3))
      _ = 64 * (sc.G / sc.e) ^ 4 := by ring
      _ ≤ (sc.G / sc.e) ^ 16 * (sc.G / sc.e) ^ 4 := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (div_pos hne_106 h_lt_18).le 4)
          have hr : (100 : ℝ) ≤ sc.G / sc.e := by linarith [le_div_self hne_106.le h_lt_18 he1]
          calc (64 : ℝ) ≤ sc.G / sc.e := by linarith
            _ ≤ (sc.G / sc.e) ^ 16 := le_self_pow₀ (by linarith) (by norm_num)
      _ = (sc.G / sc.e) ^ 20 := by ring
  obtain ⟨J', hJ'⟩ := w.equivariant_approximation_family s hs hN a c J hε₀ ha hc hG₀ (by linarith) he₀ h_le_2209 (half_pos h_lt_18) h_loc_17124 hΛ
  obtain ⟨invariant_pair_approx, h_loc_16190⟩ := J'.mono (w := w) (R' := sc.G) (B' := sc.G) (e' := sc.e) (τ' := sc.τ) (ε' := sc.e)
    h_le_950 hH (by linarith) le_rfl (by linarith)
  have h_loc_24996 : (fun m μ => ∑ i ∈ s, c i * a i m μ) = (s.toList.map fun i => c i • a i).sum := by
    rw [Finset.sum_map_toList]
    funext m μ
    simp [Finset.sum_apply, smul_eq_mul]
  refine ⟨{ toEquivariantApproximation := invariant_pair_approx, concatenate_intervals := ?_, le_one := hle, supp := ?_, hat := height_bound_scaled_monomial, measure_eq_1 := hq }, fun X => ?_⟩
  · rw [h_loc_24996]
    exact nonnegative_family_list_sum _ _ fun i hi => (ha i (Finset.mem_toList.1 hi)).smul (c i)
  · intro m μ h
    obtain ⟨i, hi, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact hsupp i hi m μ (right_ne_zero_of_mul eva_108)
  · show invariant_pair_approx.Y X = _
    rw [h_loc_16190]
    exact hJ' X

theorem FlatUltrafilterModel.EquivariantApproximation.scale_data_of_finite_set {ω : indexed_polynomial_family_parameter_condition} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound 1 a)
    {R B e τ ε : ℝ} (J : w.EquivariantApproximation ω q 1 a R B e τ ε) {n : ℕ} (hn : 1 ≤ n) :
    ∃ J' : w.EquivariantApproximation ω q n a R B e τ ε, J'.Y = J.Y := by
  refine ⟨{ Y := J.Y, eqv := J.eqv, mean := J.mean, fix := J.fix, approx := J.approx, names := ?_ }, rfl⟩
  intro X hX
  refine indexed_polynomial_family_parameter_condition.hol_101.mono ω (J.names X hX) le_rfl fun P _ hP E hE => ?_
  have number_field_polynomial_4 : siegel_uniformization_1 (dist_le_of_rare_residue_error (P : ℕ) 1 ∘ E) := hE.1.comp (residue_map_of_le (p := (P : ℕ)) hn)
  have h_loc_10644 : ∀ ω', E ω' = derivation_residue_set ((P : ℕ) ^ n) (exists_uniform_adjoint_residual_bound X) ω' → (dist_le_of_rare_residue_error (P : ℕ) 1 ∘ E) ω' = derivation_residue_set ((P : ℕ) ^ 1) (exists_uniform_adjoint_residual_bound X) ω' := by
    intro ω' h
    simp only [Function.comp_apply, h, derivation_residue_set, dist_le_of_rare_residue_error]
    rw [ZMod.natCast_val, ZMod.cast_intCast (pow_dvd_pow (P : ℕ) hn)]
  have hpr : thi_100 (fun ω' => (dist_le_of_rare_residue_error (P : ℕ) 1 ∘ E) ω' ≠ derivation_residue_set ((P : ℕ) ^ 1) (exists_uniform_adjoint_residual_bound X) ω') ≤
      thi_100 (fun ω' => E ω' ≠ derivation_residue_set ((P : ℕ) ^ n) (exists_uniform_adjoint_residual_bound X) ω') :=
    MeasureTheory.measureReal_mono (fun ω' h h' => h (h_loc_10644 ω' h')) (MeasureTheory.measure_ne_top _ _)
  have hcone : w.con_100 P n a E = w.con_100 P 1 a (dist_le_of_rare_residue_error (P : ℕ) 1 ∘ E) := by
    unfold FlatUltrafilterModel.con_100
    by_cases h7 : 7 ≤ (P : ℕ)
    · simp only [dif_pos h7]
      rw [(Cone.filtration_sum_descends (w.sys P h7) ha hn hE.1).2]
    · simp only [dif_neg h7]
  rw [hcone]
  exact hP _ ⟨number_field_polynomial_4, hpr.trans hE.2⟩

end com_125
