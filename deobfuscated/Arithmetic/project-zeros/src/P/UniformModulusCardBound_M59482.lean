module

public import P.RationalUltrascale_M24752
public import P.DistResidueMapLe_M30227
public import P.EventuallyNormSubFderivLeSecondVariabl_M23836
public import P.ExistsUniformWeightPowerBound_M38826
public import P.WeightedFiberEstimateOfEntropy_M61922
public import P.FiniteWeightedFiberBound_M01786
public import P.ConeSumLeAdd_M07095
public import P.SiegelUniformizationCoordinate_M48199
public import P.LogarithmicGrowthEstimate_M24400
public import P.DistFinsetSumCharacterLe_M33631

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.LocalMeasureComparison_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable (w : com_125.FlatUltrafilterModel) {σ : Type} [Fintype σ] [DecidableEq σ]

set_option maxHeartbeats 800000 in
theorem uniform_modulus_card_bound {sc : RationalUltrascale} {q : σ → ℕ} [∀ α, NeZero (q α)] {s : σ → ℕ → ℝ → ℝ≥0}
    (J : ∀ α, w.InvariantPairApproximation sc (q α) (s α)) {B : ∀ α, characteristic_locus → ZMod (q α)} (hB : siegel_uniformization_1 fun ω α => B α ω)
    (hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / q α) ≤ sc.τ / 4)
    (hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T) {Γ : Type} {V : characteristic_locus → Γ}
    (hV : Loc V) (analytic_polynomial_condition_94 : H V ≤ sc.T) (x : w.A.M.F) {A δ : ℝ} (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hP : sc.ω.hol_101 (1 / 4) fun P =>
      ∀ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 (fun ω α => E α ω) →
        (∀ α, thi_100 (fun ω => E α ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (B α)) ω) ≤ sc.τ) →
        matrix_family_bilinear_form (w.A.map_105 P x) (witt_lift_matrix_condition (w.A.res P) V) ≤
          A * matrix_family_bilinear_form (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (s α) (E α)) (witt_lift_matrix_condition (w.A.res P) V) + δ) :
    matrix_family_bilinear_form x (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) ≤
      A * matrix_family_bilinear_form (w.invariant_approximation_element J B) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) + δ + 100 * A * sc.e * sc.T * Fintype.card σ := by
  classical
  set N := Fintype.card σ with h_arg_2983
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have he : 0 < sc.e := sc.ramification_index_pos
  have h_loc_6344 : sc.e ≤ 1 / sc.T := sc.linear_count_le_log_cube
  have he1 : sc.e ≤ 1 / 100 := h_loc_6344.trans (one_div_le_one_div_of_le (by norm_num) hT)
  have hG : 100 ≤ sc.G := hT.trans hle_120
  have h_loc_1361 : √sc.T ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have h_le_2031 : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have h_loc_23778 : 1 ≤ √sc.T := by nlinarith only [h_loc_1361, h_le_2031, hT]
  have hsq : √sc.T ≤ sc.T := by nlinarith only [h_loc_23778, h_le_2031, h_loc_1361]
  set f := witt_lift_matrix_condition w.A.toNormalizedMeasureAction V with h_arg_849
  have h_loc_17863 : isi_100 f ^ 2 = H V := local_value_sq_eq hV
  have exists_normalized_inverse_1 : 0 ≤ isi_100 f := matrix_norm_nonneg f
  have exists_bounded_lattice_generators_1 : isi_100 f ≤ √sc.T := by nlinarith only [h_loc_17863, analytic_polynomial_condition_94, h_loc_1361, exists_normalized_inverse_1, h_le_2031]
  have h_loc_3218 : ∀ (P : Nat.Primes) (a b : w.A.M.F), matrix_family_bilinear_form a b ≤ matrix_family_bilinear_form (w.A.map_105 P a) (w.A.map_105 P b) := by
    intro P a b
    have h1 := dist_sq_eq_symm_integral a b
    have h2 := dist_sq_eq_symm_integral (w.A.map_105 P a) (w.A.map_105 P b)
    rw [DenseRationalPlaceSystem.integrality_test_map_residue, DenseRationalPlaceSystem.integrality_test_map_residue] at h2
    have h3 := w.dist_residue_map_le_1 P a b
    have h4 := dist_nonneg (x := w.A.map_105 P a) (y := w.A.map_105 P b)
    nlinarith
  have exists_uniform_witt_lifts : ∀ P ∈ sc.ω.S, ∃ E : σ → characteristic_locus → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 (fun ω α => E α ω) ∧
      ∀ α, thi_100 (fun ω => E α ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound (B α)) ω) ≤ sc.τ := by
    intro P hP
    haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
    have hP0 : (0 : ℝ) ≤ P := by positivity
    have h_mem_1963 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.Y ^ sc.n := by
      push_cast
      exact pow_le_pow_left₀ hP0 h_loc_19448 _
    have h_mem_1528 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_mem_1963
    have hle : ∀ α, (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ sc.τ * q α := fun α => by
      have := (J α).hat
      linarith
    have hm : ∀ α, (P : ℕ) ^ sc.n ≤ q α := fun α => by
      have h1 := hle α
      have tan_101 : (0 : ℝ) ≤ q α := Nat.cast_nonneg _
      have h_le_4907 := sc.tau_pos
      have hτ1 : sc.τ ≤ 1 := by
        have h0 : 0 ≤ sc.e / sc.T := div_nonneg he.le (by linarith)
        have h1 : sc.e / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        exact sc.tau_eq_1.trans (pow_le_one₀ h0 h1)
      have h2 : sc.τ * q α ≤ q α := by nlinarith
      have h3 : (((P : ℕ) ^ sc.n : ℕ) : ℝ) ≤ q α := h1.trans h2
      exact_mod_cast h3
    obtain ⟨E, h_loc_22855, h_loc_18923⟩ := uniform_coordinates_at_good_prime hB hm
    refine ⟨E, h_loc_22855, fun α => (h_loc_18923 α).trans ?_⟩
    have tan_101 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    rw [div_le_iff₀ tan_101]
    exact hle α
  rcases isEmpty_or_nonempty σ with hσ | hσ
  ·
    have h_loc_18177 : w.invariant_approximation_element J B = 0 := by
      unfold FlatUltrafilterModel.invariant_approximation_element prime_power_fiber_scaling_finset_sum
      simp [Finset.univ_eq_empty]
    obtain ⟨P, h_loc_14536, h_loc_18133⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists sc.ω hP (by norm_num)
    obtain ⟨E, h_loc_22855, h_loc_18923⟩ := exists_uniform_witt_lifts P h_loc_14536
    have analytic_geometry : (prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (s α) (E α)) = 0 := by
      unfold prime_power_fiber_scaling_finset_sum
      simp [Finset.univ_eq_empty]
    have h1 := h_loc_18133 E h_loc_22855 h_loc_18923
    rw [analytic_geometry] at h1
    have h2 : matrix_family_bilinear_form (0 : (w.A.res P).M.F) (witt_lift_matrix_condition (w.A.res P) V) = 0 := by simp
    have h3 : matrix_family_bilinear_form (0 : w.A.M.F) f = 0 := by simp
    have h4 : matrix_family_bilinear_form x f ≤ matrix_family_bilinear_form (w.A.map_105 P x) (witt_lift_matrix_condition (w.A.res P) V) := by
      rw [← residue_map_valuation_matrix P hV]
      exact h_loc_3218 P x f
    have lie_103 : (N : ℝ) = 0 := by simp [h_arg_2983, Fintype.card_eq_zero]
    rw [h_loc_18177, h3, lie_103]
    rw [h2] at h1
    linarith
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Fintype.card_pos
  have h_le_7522 : sc.e ≤ N * sc.e := le_mul_of_one_le_left he.le hN1
  have hNe : (N : ℝ) * sc.e ≤ 1 / 10 := by
    have h1 : (N : ℝ) * sc.e ≤ N * (1 / sc.T) := mul_le_mul_of_nonneg_left h_loc_6344 (by positivity)
    have h2 : (N : ℝ) * (1 / sc.T) ≤ 1 / 10 := by
      rw [mul_one_div, div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have h_loc_18399 : 10 * (N : ℝ) ≤ sc.G := hN.trans hle_120
  have h_loc_3686 : ∀ α, siegel_uniformization_1 (B α) := siegel_uniformization_coordinate_3 hB
  obtain ⟨h_loc_15095, hcomm⟩ := w.finite_weighted_fiber_bound Finset.univ (N := N) le_rfl Fintype.card_pos
    (fun α => (J α).Y (B α)) (fun _ => 1) sc.ω (R₀ := sc.G) (B₀ := sc.G) (e₀ := sc.e) (e₁ := sc.e / 4)
    (S := N * (sc.G + 2)) (fun α _ => (J α).mean _ (h_loc_3686 α)) (fun α _ => (J α).approx _ (h_loc_3686 α))
    (fun _ _ => le_rfl) (by linarith) (by linarith) he (by linarith) (by positivity) rfl
    (logarithmic_growth_estimate_1 hG he he1 hN1 h_loc_18399 sc.bound_trans_eq)
  simp only [one_smul] at h_loc_15095 hcomm
  obtain ⟨subgroup_coefficient_ring, h_loc_19980⟩ : ∃ b : ℝ, b = (N : ℝ) * sc.G + 2000 * N * (N * (sc.G + 2)) *
      Real.log (2 * (N * (sc.G + 2)) / sc.e) := ⟨_, rfl⟩
  have h_loc_9239 : w.WeightedFiberEstimate (w.invariant_approximation_element J B) (2 * (N * (sc.G + 2))) subgroup_coefficient_ring (20 * N * sc.e) := by
    rw [h_loc_19980]
    exact h_loc_15095
  obtain ⟨ProductCoordinateModel, hBf⟩ : ∃ b : ℝ, b = 2000 * (√sc.T + 1) := ⟨_, rfl⟩
  have hf : w.WeightedFiberEstimate f (10 * √sc.T ^ 2 / sc.e) ProductCoordinateModel sc.e := by
    rw [hBf]
    exact weighted_fiber_estimate_of_entropy w hV h_loc_23778 he (by linarith) (by rw [h_loc_1361]; exact analytic_polynomial_condition_94)
  have h_le_5774 : isi_100 (w.invariant_approximation_element J B) ≤ 2 * N * √sc.T := by
    have h1 := com_125.FinitePrimeSets_1.norm_finset_sum_le_1 Finset.univ fun α => (J α).Y (B α)
    have h2 : ∑ α ∈ Finset.univ, isi_100 ((J α).Y (B α)) ≤ ∑ _α ∈ Finset.univ, 2 * √sc.T :=
      Finset.sum_le_sum fun α _ => (J α).exists_uniform_weight_power_bound w (h_loc_3686 α)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_arg_2983] at h2
    have h3 : isi_100 (w.invariant_approximation_element J B) = isi_100 (prime_power_fiber_scaling_finset_sum Finset.univ fun α => (J α).Y (B α)) := rfl
    linarith
  obtain ⟨u, h_arg_6372⟩ : ∃ u, u = sc.G / sc.e := ⟨_, rfl⟩
  have h_loc_5603 : u * sc.e = sc.G := by rw [h_arg_6372, div_mul_cancel₀ _ he.ne']
  have hu : 10 ^ 4 ≤ u := by rw [h_arg_6372, le_div_iff₀ he]; linarith only [he1, hG]
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hΛ : u ^ 20 ≤ sc.ω.Λ := by rw [h_arg_6372]; exact sc.bound_trans_eq
  have h_loc_17460 : 100 * sc.G ≤ u := by nlinarith [h_loc_5603, he1, hu0]
  have hu2 : 10 ^ 8 ≤ u ^ 2 := by nlinarith [hu]
  have h_loc_10416 : (N : ℝ) * (sc.G + 2) ≤ sc.G * sc.G := by
    have h1 := mul_le_mul (show (N : ℝ) ≤ sc.G / 10 by linarith) (show sc.G + 2 ≤ 2 * sc.G by linarith)
      (by linarith) (by linarith)
    have h2 := mul_self_nonneg sc.G
    linarith
  have h_le_6210 : sc.G * sc.G ≤ u ^ 2 := by
    have h_loc_9054 : sc.G ≤ u := by linarith
    have h1 := mul_le_mul h_loc_9054 h_loc_9054 (by linarith) (by linarith)
    nlinarith only [h1]
  have h_loc_15685 : (N : ℝ) * (sc.G + 2) ≤ u ^ 2 := h_loc_10416.trans h_le_6210
  obtain ⟨GermExpressionBound, hSp⟩ : ∃ S : ℝ, S = 3 * u ^ 2 := ⟨_, rfl⟩
  obtain ⟨h_arg_11404, h_mem_1783⟩ : ∃ d : ℝ, d = sc.e / 100 := ⟨_, rfl⟩
  have h_ne_zero_960 : 0 < h_arg_11404 := by rw [h_mem_1783]; positivity
  have hS1 : 2 * (N * (sc.G + 2)) + 2 * h_arg_11404 ≤ GermExpressionBound := by rw [hSp, h_mem_1783]; linarith
  have h_loc_22674 : 10 * √sc.T ^ 2 / sc.e ≤ 10 * u := by
    rw [h_loc_1361, h_arg_6372, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle_120 he.le) (by norm_num)
  have hS2 : 10 * √sc.T ^ 2 / sc.e + 2 * h_arg_11404 ≤ GermExpressionBound := by
    have h1 := mul_le_mul_of_nonneg_left hu hu0.le
    have h2 : u * u = u ^ 2 := by ring
    rw [hSp, h_mem_1783]; linarith
  obtain ⟨y, z, hy, hz, -, -, -, hrp⟩ := w.exists_nearby_pair h_loc_9239 hf h_ne_zero_960 hS1 hS2
  obtain ⟨K, h_arg_5142⟩ : ∃ K : ℝ, K = sc.e / (8 * GermExpressionBound) := ⟨_, rfl⟩
  have h_lt_425 : 0 < GermExpressionBound := by rw [hSp]; positivity
  have hK : 0 < K := by rw [h_arg_5142]; positivity
  have h_loc_9181 : 8 * GermExpressionBound * K = sc.e := by rw [h_arg_5142]; field_simp
  have h_loc_13512 : (subgroup_coefficient_ring + ProductCoordinateModel + 2000 * GermExpressionBound * (2 * GermExpressionBound / h_arg_11404)) / (K * sc.ω.Λ) ≤ 1 / 10 := by
    have hpos : 0 < 2 * (N * (sc.G + 2)) / sc.e := by positivity
    have exh_100 := Real.log_le_sub_one_of_pos hpos
    have hle_124 : 0 ≤ Real.log (2 * (N * (sc.G + 2)) / sc.e) :=
      Real.log_nonneg (by
        have h1 := mul_le_mul hN1 hG (by norm_num) (by linarith)
        rw [le_div_iff₀ he]; linarith)
    have h_loc_389 : u ^ 3 * sc.e = u ^ 2 * sc.G := by rw [← h_loc_5603]; ring
    have hA : 2 * (N * (sc.G + 2)) / sc.e ≤ 2 * u ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hG (sq_nonneg u)
      rw [div_le_iff₀ he]; linarith
    have h_le_634 : (N : ℝ) ≤ u := by linarith
    have hB1 : 2000 * N * (N * (sc.G + 2)) * Real.log (2 * (N * (sc.G + 2)) / sc.e) ≤
        2000 * u * u ^ 2 * (2 * u ^ 3) := by
      have a1 : 2000 * (N : ℝ) ≤ 2000 * u := by linarith
      have a2 : 2000 * (N : ℝ) * (N * (sc.G + 2)) ≤ 2000 * u * u ^ 2 :=
        mul_le_mul a1 h_loc_15685 (by positivity) (by positivity)
      exact mul_le_mul a2 (by linarith) hle_124 (by positivity)
    have submodule_independence : (N : ℝ) * sc.G ≤ u ^ 2 := by
      have h0 : (0 : ℝ) ≤ N := by positivity
      linarith
    have h_le_5567 : subgroup_coefficient_ring ≤ u ^ 2 + 4000 * u ^ 6 := by
      rw [h_loc_19980]
      have : 2000 * u * u ^ 2 * (2 * u ^ 3) = 4000 * u ^ 6 := by ring
      linarith
    have h_loc_2004 : ProductCoordinateModel ≤ 4000 * u := by rw [hBf]; linarith
    have hq3 : 2 * GermExpressionBound / h_arg_11404 ≤ 600 * u ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left hG (sq_nonneg u)
      rw [div_le_iff₀ h_ne_zero_960, hSp, h_mem_1783]; linarith
    have root_relations : 2000 * GermExpressionBound * (2 * GermExpressionBound / h_arg_11404) ≤ 3600000 * u ^ 5 := by
      have := mul_le_mul_of_nonneg_left hq3 (by positivity : (0 : ℝ) ≤ 2000 * GermExpressionBound)
      have integral_polynomial_hypothesis_of_aux_conditions : 2000 * (3 * u ^ 2) * (600 * u ^ 3) = 3600000 * u ^ 5 := by ring
      rw [hSp] at this ⊢
      linarith
    have hp2 : u ^ 2 ≤ u ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have hp1 : u ^ 1 ≤ u ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have five_le_prime_1 : u ^ 5 ≤ u ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
    rw [pow_one] at hp1
    have hHs : subgroup_coefficient_ring + ProductCoordinateModel + 2000 * GermExpressionBound * (2 * GermExpressionBound / h_arg_11404) ≤ 10 ^ 7 * u ^ 6 := by linarith
    have h_le_72 : K * u ^ 20 ≤ K * sc.ω.Λ := mul_le_mul_of_nonneg_left hΛ hK.le
    have h_loc_11546 : K * u ^ 20 = sc.G * u ^ 17 / 24 := by
      rw [h_arg_5142, hSp, ← h_loc_5603]; field_simp; ring
    have h_loc_1598 : 10 ^ 8 ≤ u ^ 11 := by
      have := pow_le_pow_left₀ (by norm_num) hu 11
      norm_num at this
      linarith
    have abv_100 : 0 ≤ u ^ 6 := by positivity
    have h_loc_7572 : u ^ 6 * 10 ^ 8 ≤ u ^ 17 := by
      have := mul_le_mul_of_nonneg_left h_loc_1598 abv_100
      have h_le_6009 : u ^ 6 * u ^ 11 = u ^ 17 := by ring
      linarith
    have h_loc_19106 : 100 * u ^ 17 ≤ sc.G * u ^ 17 := mul_le_mul_of_nonneg_right hG (by positivity)
    rw [div_le_iff₀ (mul_pos hK (lt_of_lt_of_le (by positivity) hΛ))]
    linarith
  have h_loc_15201 : sc.ω.hol_101 (∑ _α ∈ Finset.univ, sc.e) fun P => ∀ α ∈ Finset.univ,
      ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), modular_event_bound sc.τ E (exists_uniform_adjoint_residual_bound (B α)) →
        dist (w.A.map_105 P ((J α).Y (B α))) (w.con_100 P sc.n (s α) E) ≤ sc.e :=
    indexed_polynomial_family_parameter_condition.holds_outside_small_exception_finset sc.ω Finset.univ (fun _ => sc.e)
      (fun α P => ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), modular_event_bound sc.τ E (exists_uniform_adjoint_residual_bound (B α)) →
        dist (w.A.map_105 P ((J α).Y (B α))) (w.con_100 P sc.n (s α) E) ≤ sc.e)
      fun α _ => (J α).names (B α) (h_loc_3686 α)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_arg_2983] at h_loc_15201
  have szp_100 := indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω hP h_loc_15201) hcomm)
    (indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω (hrp sc.ω K hK) h_loc_13512 fun _ _ h => h)
  obtain ⟨P, h_loc_14536, ⟨⟨h_loc_18133, h_mem_1963⟩, hPc⟩, h_loc_13041⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists sc.ω szp_100 (by linarith)
  obtain ⟨E, h_loc_22855, h_loc_18923⟩ := exists_uniform_witt_lifts P h_loc_14536
  set semiring_polynomial := witt_lift_matrix_condition (w.A.res P) V with h_arg_8580
  have hrf : w.A.map_105 P f = semiring_polynomial := residue_map_valuation_matrix P hV
  have h_loc_19679 : isi_100 semiring_polynomial = isi_100 f := by rw [← hrf, DenseRationalPlaceSystem.integrality_test_map_residue]
  set pop := w.invariant_approximation_element J B with h_arg_1587
  set C := prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.con_100 P sc.n (s α) (E α) with h_arg_4861
  set complex_evaluation_subring := prime_power_fiber_scaling_finset_sum Finset.univ fun α => w.A.map_105 P ((J α).Y (B α)) with h_arg_2031
  have s1 : matrix_family_bilinear_form x f ≤ matrix_family_bilinear_form (w.A.map_105 P x) semiring_polynomial := by rw [← hrf]; exact h_loc_3218 P x f
  have s2 : matrix_family_bilinear_form (w.A.map_105 P x) semiring_polynomial ≤ A * matrix_family_bilinear_form C semiring_polynomial + δ := h_loc_18133 E h_loc_22855 h_loc_18923
  have projective_scalar_extension : dist C complex_evaluation_subring ≤ N * sc.e := by
    have h1 := ExtendedRiemannHypothesis_1.PrimeLogarithm.dist_finset_sum_character_le Finset.univ
      (fun α => w.con_100 P sc.n (s α) (E α)) (fun α => w.A.map_105 P ((J α).Y (B α)))
    have h2 : ∑ α ∈ Finset.univ, dist (w.con_100 P sc.n (s α) (E α)) (w.A.map_105 P ((J α).Y (B α))) ≤
        ∑ _α ∈ Finset.univ, sc.e := Finset.sum_le_sum fun α hα => by
      rw [dist_comm]
      exact h_mem_1963 α hα (E α) ⟨siegel_uniformization_coordinate_3 h_loc_22855 α, h_loc_18923 α⟩
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← h_arg_2983] at h2
    linarith only [h1, h2]
  have h_le_4187 : dist complex_evaluation_subring (w.A.map_105 P pop) ≤ 20 * N * sc.e + sc.e / 4 := by
    rw [dist_comm]; exact hPc
  have h_loc_9808 : dist C (w.A.map_105 P pop) ≤ 22 * (N * sc.e) := by
    refine (dist_triangle C complex_evaluation_subring (w.A.map_105 P pop)).trans ((add_le_add projective_scalar_extension h_le_4187).trans ?_)
    linarith only [h_le_7522, he]
  have mul_vec_eq_zero_of_det_ne_zero : matrix_family_bilinear_form C semiring_polynomial ≤ matrix_family_bilinear_form (w.A.map_105 P pop) semiring_polynomial + isi_100 semiring_polynomial * dist C (w.A.map_105 P pop) := by
    have h1 := pairing_sub_le_dist_mul_norm semiring_polynomial C (w.A.map_105 P pop)
    rw [matrix_family_pairing_comm semiring_polynomial, matrix_family_pairing_comm semiring_polynomial] at h1
    exact sub_le_iff_le_add'.mp h1
  have hd := h_loc_13041.2
  rw [h_loc_9181] at hd
  have u1 : matrix_family_bilinear_form (w.A.map_105 P pop) semiring_polynomial ≤
      matrix_family_bilinear_form (w.A.map_105 P y) semiring_polynomial + isi_100 semiring_polynomial * dist (w.A.map_105 P pop) (w.A.map_105 P y) := by
    have h1 := pairing_sub_le_dist_mul_norm semiring_polynomial (w.A.map_105 P pop) (w.A.map_105 P y)
    rw [matrix_family_pairing_comm semiring_polynomial, matrix_family_pairing_comm semiring_polynomial] at h1
    exact sub_le_iff_le_add'.mp h1
  have mem_subfield_of_algebraic_sequence : matrix_family_bilinear_form (w.A.map_105 P y) semiring_polynomial ≤
      matrix_family_bilinear_form (w.A.map_105 P y) (w.A.map_105 P z) + isi_100 (w.A.map_105 P y) * dist semiring_polynomial (w.A.map_105 P z) := by
    have h1 := pairing_sub_le_dist_mul_norm (w.A.map_105 P y) semiring_polynomial (w.A.map_105 P z)
    exact sub_le_iff_le_add'.mp h1
  have triple_sub_one_mul_eq_zero : matrix_family_bilinear_form (w.A.map_105 P y) (w.A.map_105 P z) ≤ matrix_family_bilinear_form y z + sc.e / 2 := by
    have h1 := dist_sq_eq_symm_integral y z
    have h2 := dist_sq_eq_symm_integral (w.A.map_105 P y) (w.A.map_105 P z)
    rw [DenseRationalPlaceSystem.integrality_test_map_residue, DenseRationalPlaceSystem.integrality_test_map_residue] at h2
    linarith only [h1, h2, hd]
  have u4 : matrix_family_bilinear_form y z ≤ matrix_family_bilinear_form pop z + isi_100 z * dist y pop := by
    have h1 := pairing_sub_le_dist_mul_norm z y pop
    rw [matrix_family_pairing_comm z, matrix_family_pairing_comm z] at h1
    exact sub_le_iff_le_add'.mp h1
  have h_loc_20248 : matrix_family_bilinear_form pop z ≤ matrix_family_bilinear_form pop f + isi_100 pop * dist z f := by
    have h1 := pairing_sub_le_dist_mul_norm pop z f
    exact sub_le_iff_le_add'.mp h1
  have h_loc_17465 : (N : ℝ) ≤ N * sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
  have h_loc_6101 : (N : ℝ) * sc.e ≤ N / 100 := by
    have := mul_le_mul_of_nonneg_left he1 (by positivity : (0 : ℝ) ≤ N)
    linarith only [this]
  have congruent_one_pow : dist y pop ≤ 21 * (N * sc.e) := by rw [h_mem_1783] at hy; exact hy.trans (by linarith only [h_le_7522, he])
  have hε2 : dist z f ≤ 2 * sc.e := by rw [h_mem_1783] at hz; exact hz.trans (by linarith only [he])
  have hb1 : dist (w.A.map_105 P pop) (w.A.map_105 P y) ≤ 21 * (N * sc.e) := by
    rw [dist_comm]; exact (w.dist_residue_map_le_1 P y pop).trans congruent_one_pow
  have hb2 : dist semiring_polynomial (w.A.map_105 P z) ≤ 2 * sc.e := by
    rw [← hrf]; exact (w.dist_residue_map_le_1 P f z).trans (by rw [dist_comm]; exact hε2)
  have h_le_5943 : isi_100 pop ≤ 2 * N * sc.T := by
    have : 2 * (N : ℝ) * √sc.T ≤ 2 * N * sc.T := mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith only [this, h_le_5774]
  have hny : isi_100 (w.A.map_105 P y) ≤ 3 * N * sc.T := by
    rw [DenseRationalPlaceSystem.integrality_test_map_residue]
    have h1 := dist_triangle y pop 0
    have h2 : isi_100 y = dist y 0 := rfl
    have h3 : isi_100 pop = dist pop 0 := rfl
    linarith only [h1, h2, h3, h_le_5943, congruent_one_pow, h_loc_6101, h_loc_17465, hN1]
  have hnz : isi_100 z ≤ 2 * sc.T := by
    have h1 := dist_triangle z f 0
    have h2 : isi_100 z = dist z 0 := rfl
    have h3 : isi_100 f = dist f 0 := rfl
    linarith only [h1, h2, h3, exists_bounded_lattice_generators_1, hε2, hsq, he1, hT]
  have h_le_679 : isi_100 semiring_polynomial ≤ sc.T := by rw [h_loc_19679]; linarith only [exists_bounded_lattice_generators_1, hsq]
  have adj_101 : 0 ≤ sc.T := by linarith only [hT]
  have scaled_corrections_mem_valuation_subring : isi_100 semiring_polynomial * dist C (w.A.map_105 P pop) ≤ 22 * (N * sc.e * sc.T) := by
    have := mul_le_mul h_le_679 h_loc_9808 dist_nonneg adj_101
    linarith only [this]
  have BinaryPolynomial_1 : isi_100 semiring_polynomial * dist (w.A.map_105 P pop) (w.A.map_105 P y) ≤ 21 * (N * sc.e * sc.T) := by
    have := mul_le_mul h_le_679 hb1 dist_nonneg adj_101
    linarith only [this]
  have finite_place_chordal_distance_properties : isi_100 (w.A.map_105 P y) * dist semiring_polynomial (w.A.map_105 P z) ≤ 6 * (N * sc.e * sc.T) := by
    have := mul_le_mul hny hb2 dist_nonneg (by positivity)
    linarith only [this]
  have height_condition_finitely_generated_subfield : isi_100 z * dist y pop ≤ 42 * (N * sc.e * sc.T) := by
    have := mul_le_mul hnz congruent_one_pow dist_nonneg (by positivity)
    linarith only [this]
  have exists_embedding_of_dvd_discr : isi_100 pop * dist z f ≤ 4 * (N * sc.e * sc.T) := by
    have := mul_le_mul h_le_5943 hε2 dist_nonneg (by positivity)
    linarith only [this]
  have is_admissible_complex_tuple : sc.e / 2 ≤ N * sc.e * sc.T := by
    have : N * sc.e ≤ N * sc.e * sc.T := le_mul_of_one_le_right (by positivity) (by linarith)
    linarith only [this, h_le_7522, he]
  have hchain : matrix_family_bilinear_form C semiring_polynomial ≤ matrix_family_bilinear_form pop f + 100 * (N * sc.e * sc.T) := by
    have h0 : 0 ≤ N * sc.e * sc.T := by positivity
    linarith only [mul_vec_eq_zero_of_det_ne_zero, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, h_loc_20248, scaled_corrections_mem_valuation_subring, BinaryPolynomial_1, finite_place_chordal_distance_properties, height_condition_finitely_generated_subfield, exists_embedding_of_dvd_discr, is_admissible_complex_tuple, h0]
  have hA' := mul_le_mul_of_nonneg_left hchain hA
  linarith only [s1, s2, hA']

end ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.LocalMeasureComparison_1
