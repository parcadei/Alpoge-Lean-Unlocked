module

public import P.RationalUltrascale_M24752
public import P.DistResidueMapLe_M30227
public import P.EventuallyNormSubFderivLeSecondVariabl_M23836
public import P.ExistsUniformWeightPowerBound_M38826
public import P.WeightedFiberEstimateOfEntropy_M61922
public import P.UltrascaleWeightedFiberEstimate_M30471
public import P.EquivariantResidueFamilyEstimate_M14253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable (w : com_125.FlatUltrafilterModel)

theorem bilinear_form_le_residue (P : Nat.Primes) (a b : w.A.M.F) :
    matrix_family_bilinear_form a b ≤ matrix_family_bilinear_form (w.A.map_105 P a) (w.A.map_105 P b) := by
  have h1 := dist_sq_eq_symm_integral a b
  have h2 := dist_sq_eq_symm_integral (w.A.map_105 P a) (w.A.map_105 P b)
  rw [DenseRationalPlaceSystem.integrality_test_map_residue, DenseRationalPlaceSystem.integrality_test_map_residue] at h2
  have h3 := w.dist_residue_map_le_1 P a b
  have h4 := dist_nonneg (x := w.A.map_105 P a) (y := w.A.map_105 P b)
  nlinarith

theorem prime_uniformization_estimate (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {ξ η : ℕ → ℝ → ℝ≥0} (hξ : nonnegative_function_family_bound n ξ)
    (hη : nonnegative_function_family_bound n η) (hle : ∀ m μ, ξ m μ ≤ η m μ) {E : characteristic_locus → ZMod ((P : ℕ) ^ n)} (hE : siegel_uniformization_1 E)
    {Γ : Type} {V : characteristic_locus → Γ} (hV : Loc V) :
    matrix_family_bilinear_form (w.con_100 P n ξ E) (witt_lift_matrix_condition (w.A.res P) V) ≤ matrix_family_bilinear_form (w.con_100 P n η E) (witt_lift_matrix_condition (w.A.res P) V) := by
  unfold FlatUltrafilterModel.con_100
  rw [dif_pos h7, dif_pos h7, ← (w.core P).map_valuation_matrix_of_loc hV, ((w.core P).preserves_pairing_and_invariant _ _).1,
    ((w.core P).preserves_pairing_and_invariant _ _).1]
  exact dist_filtration_increments_le (w.sys P h7) hξ hη hle hE hV

theorem exists_modular_event_bound {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q a)
    {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    ∃ E : characteristic_locus → ZMod ((P : ℕ) ^ sc.n), modular_event_bound sc.τ E (exists_uniform_adjoint_residual_bound X) := by
  haveI : NeZero ((P : ℕ) ^ sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨E, hE⟩ := exists_prime_power_coordinate_pair (m := (P : ℕ) ^ sc.n) hX
  refine ⟨E, hE.mono ?_⟩
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P hP).2
  have hP0 : (0 : ℝ) ≤ P := by positivity
  have h_mem_1963 : ((P : ℕ) ^ sc.n : ℕ) ≤ sc.Y ^ sc.n := by
    push_cast
    exact pow_le_pow_left₀ hP0 h_loc_19448 _
  have height_bound_scaled_monomial := J.hat
  have hτ := sc.tau_pos
  rw [div_le_iff₀ hq]
  have h_mem_1528 : 0 ≤ sc.Y ^ sc.n := le_trans (by positivity) h_mem_1963
  push_cast at h_mem_1963 ⊢
  nlinarith

theorem ultrascale_uniformization_estimate {sc : RationalUltrascale} {q : ℕ} [NeZero q] {ξ η : ℕ → ℝ → ℝ≥0} (J : w.InvariantPairApproximation sc q ξ)
    (J' : w.InvariantPairApproximation sc q η) (hle : ∀ m μ, ξ m μ ≤ η m μ) {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) {Γ : Type}
    {V : characteristic_locus → Γ} (hV : Loc V) (analytic_polynomial_condition_94 : H V ≤ sc.T) :
    matrix_family_bilinear_form (J.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) ≤ matrix_family_bilinear_form (J'.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction V) + 1000 * sc.e * sc.T := by
  have hT : 100 ≤ sc.T := sc.hundred_le_thirtieth_power
  have hle_120 : sc.T ≤ sc.G := sc.cubic_splitting_bound
  have he : 0 < sc.e := sc.ramification_index_pos
  have h_loc_6344 : sc.e ≤ 1 / sc.T := sc.linear_count_le_log_cube
  have he1 : sc.e ≤ 1 / 100 :=
    le_trans h_loc_6344 (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)
  have hG : 100 ≤ sc.G := le_trans hT hle_120
  have hΛ : (sc.G / sc.e) ^ 20 ≤ sc.ω.Λ := sc.bound_trans_eq
  obtain ⟨t, h_arg_6956⟩ : ∃ t, t = sc.G / sc.e := ⟨_, rfl⟩
  rw [← h_arg_6956] at hΛ
  have h_le_4013 : t * sc.e = sc.G := by rw [h_arg_6956, div_mul_cancel₀ _ he.ne']
  have ht : 10 ^ 4 ≤ t := by rw [h_arg_6956, le_div_iff₀ he]; linarith only [he1, hG]
  have h_loc_2815 : sc.G ≤ t := by
    rw [h_arg_6956, le_div_iff₀ he]
    have h1 := mul_le_mul_of_nonneg_left he1 (by linarith : (0 : ℝ) ≤ sc.G)
    linarith only [h1, hG]
  have exc_101 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  have height_affine_pair_le : t ≤ t ^ 3 := by
    have h1 : (1 : ℝ) ≤ t := by linarith
    nlinarith [mul_nonneg (mul_nonneg exc_101.le (sub_nonneg.2 h1)) (by linarith : (0 : ℝ) ≤ t + 1)]
  have h_loc_1361 : √sc.T ^ 2 = sc.T := Real.sq_sqrt (by linarith)
  have h_le_2031 : 0 ≤ √sc.T := Real.sqrt_nonneg _
  have h_loc_23778 : 1 ≤ √sc.T := by nlinarith only [h_loc_1361, h_le_2031, hT]
  have hsq : √sc.T ≤ sc.T := by nlinarith only [h_loc_23778, h_le_2031, h_loc_1361]
  set f := witt_lift_matrix_condition w.A.toNormalizedMeasureAction V with h_arg_849
  have h_loc_17863 : isi_100 f ^ 2 = H V := local_value_sq_eq hV
  have exists_normalized_inverse_1 : 0 ≤ isi_100 f := matrix_norm_nonneg f
  have exists_bounded_lattice_generators_1 : isi_100 f ≤ √sc.T := by nlinarith only [h_loc_17863, analytic_polynomial_condition_94, h_loc_1361, exists_normalized_inverse_1, h_le_2031]
  have hf : w.WeightedFiberEstimate f (10 * √sc.T ^ 2 / sc.e) (2000 * (√sc.T + 1)) sc.e :=
    weighted_fiber_estimate_of_entropy w hV h_loc_23778 he (by linarith) (by rw [h_loc_1361]; exact analytic_polynomial_condition_94)
  have hx' : w.WeightedFiberEstimate (J'.Y X) sc.G sc.G sc.e := J'.approx X hX
  have h_loc_18170 : isi_100 (J'.Y X) ≤ 2 * √sc.T := J'.exists_uniform_weight_power_bound w hX
  obtain ⟨δ, h_arg_4088⟩ : ∃ δ, δ = sc.e / 100 := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [h_arg_4088]; positivity
  have hS1 : sc.G + 2 * δ ≤ 12 * t := by rw [h_arg_4088]; linarith
  have h_loc_10696 : sc.T / sc.e ≤ t := by rw [h_arg_6956]; exact div_le_div_of_nonneg_right hle_120 he.le
  have hS2 : 10 * √sc.T ^ 2 / sc.e + 2 * δ ≤ 12 * t := by
    have hlo_156 : 10 * √sc.T ^ 2 / sc.e = 10 * (sc.T / sc.e) := by rw [h_loc_1361]; ring
    rw [hlo_156, h_arg_4088]; linarith
  obtain ⟨y, z, hy, hz, -, -, -, hm⟩ := w.exists_nearby_pair hx' hf hδ hS1 hS2
  obtain ⟨K, h_arg_5142⟩ : ∃ K, K = sc.e ^ 2 / (8 * (12 * t)) := ⟨_, rfl⟩
  have hK : 0 < K := by rw [h_arg_5142]; positivity
  have hSK : 8 * (12 * t) * K = sc.e ^ 2 := by rw [h_arg_5142]; field_simp
  have hq : 2 * (12 * t) / δ ≤ 2400 * t ^ 2 := by
    have h1 : 2400 * t ^ 2 * δ = 24 * t * sc.G := by rw [h_arg_4088, ← h_le_4013]; ring
    rw [div_le_iff₀ hδ, h1]; nlinarith only [exc_101, hG]
  have hH : sc.G + 2000 * (√sc.T + 1) + 2000 * (12 * t) * (2 * (12 * t) / δ) ≤ 10 ^ 8 * t ^ 3 := by
    have h1 : 2000 * (12 * t) * (2 * (12 * t) / δ) ≤ 2000 * (12 * t) * (2400 * t ^ 2) :=
      mul_le_mul_of_nonneg_left hq (by linarith)
    have h2 : 2000 * (12 * t) * (2400 * t ^ 2) = 57600000 * t ^ 3 := by ring
    linarith only [h1, h2, hsq, hle_120, h_loc_2815, height_affine_pair_le, exc_101, ht]
  have h_le_1872 : 1 ≤ K * t ^ 4 := by
    have h1 : K * t ^ 4 = sc.G ^ 2 * t / 96 := by rw [h_arg_5142, ← h_le_4013]; field_simp; ring
    have differential_eq : (10 : ℝ) ^ 4 ≤ sc.G ^ 2 := by nlinarith only [hG]
    rw [h1, le_div_iff₀ (by norm_num)]; nlinarith only [differential_eq, ht]
  have h_loc_13512 := height_ratio_le_tenth ht (by norm_num) hH h_le_1872 hΛ
  have h_loc_22551 := indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (indexed_polynomial_family_parameter_condition.hol_101.eve_100 sc.ω (J.names X hX) (J'.names X hX)) (hm sc.ω K hK)
  obtain ⟨P, hP, ⟨h_mem_733, h_loc_14397⟩, -, hd⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists sc.ω h_loc_22551 (by linarith)
  rw [hSK] at hd
  obtain ⟨E, hE⟩ := exists_modular_event_bound w J hX hP
  have h7 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
  set semiring_polynomial := witt_lift_matrix_condition (w.A.res P) V with h_arg_8580
  have hrf : w.A.map_105 P f = semiring_polynomial := residue_map_valuation_matrix P hV
  have h_loc_19679 : isi_100 semiring_polynomial = isi_100 f := by rw [← hrf, DenseRationalPlaceSystem.integrality_test_map_residue]
  have hx := h_mem_733 E hE
  have h_loc_20212 := h_loc_14397 E hE
  have s1 : matrix_family_bilinear_form (J.Y X) f ≤ matrix_family_bilinear_form (w.A.map_105 P (J.Y X)) semiring_polynomial := by
    rw [← hrf]; exact bilinear_form_le_residue w P _ _
  have s2 : matrix_family_bilinear_form (w.A.map_105 P (J.Y X)) semiring_polynomial ≤ matrix_family_bilinear_form (w.con_100 P sc.n ξ E) semiring_polynomial + isi_100 semiring_polynomial * sc.e := by
    have h1 := pairing_sub_le_dist_mul_norm semiring_polynomial (w.A.map_105 P (J.Y X)) (w.con_100 P sc.n ξ E)
    rw [matrix_family_pairing_comm semiring_polynomial, matrix_family_pairing_comm semiring_polynomial] at h1
    have h2 := mul_le_mul_of_nonneg_left hx (matrix_norm_nonneg semiring_polynomial)
    linarith only [h1, h2]
  have mul_vec_eq_zero_of_det_ne_zero := prime_uniformization_estimate w P h7 J.concatenate_intervals J'.concatenate_intervals hle hE.eventually_norm_sub_fderiv_le_second_variable hV
  have determinant_product_equations_of_pos : matrix_family_bilinear_form (w.con_100 P sc.n η E) semiring_polynomial ≤ matrix_family_bilinear_form (w.A.map_105 P (J'.Y X)) semiring_polynomial + isi_100 semiring_polynomial * sc.e := by
    have h1 := pairing_sub_le_dist_mul_norm semiring_polynomial (w.con_100 P sc.n η E) (w.A.map_105 P (J'.Y X))
    rw [matrix_family_pairing_comm semiring_polynomial, matrix_family_pairing_comm semiring_polynomial, dist_comm] at h1
    have h2 := mul_le_mul_of_nonneg_left h_loc_20212 (matrix_norm_nonneg semiring_polynomial)
    linarith only [h1, h2]
  have h_loc_23522 : dist (w.A.map_105 P y) (w.A.map_105 P (J'.Y X)) ≤ sc.e + 2 * δ :=
    (w.dist_residue_map_le_1 P y _).trans hy
  have h_ne_zero_640 : dist (w.A.map_105 P z) semiring_polynomial ≤ sc.e + 2 * δ := by
    rw [← hrf]; exact (w.dist_residue_map_le_1 P z f).trans hz
  have h_le_1966 : dist (w.A.map_105 P y) (w.A.map_105 P z) ≤
      dist (w.A.map_105 P (J'.Y X)) semiring_polynomial + 2 * (sc.e + 2 * δ) := by
    have h1 := dist_triangle4 (w.A.map_105 P y) (w.A.map_105 P (J'.Y X)) semiring_polynomial (w.A.map_105 P z)
    rw [dist_comm semiring_polynomial] at h1
    linarith
  have hD0 : 0 ≤ dist (w.A.map_105 P (J'.Y X)) semiring_polynomial := dist_nonneg
  have hyz : dist y z ≤ dist (w.A.map_105 P (J'.Y X)) semiring_polynomial + 2 * (sc.e + 2 * δ) + sc.e := by
    have h0 : 0 ≤ dist y z := dist_nonneg
    have h1 : 0 ≤ dist (w.A.map_105 P y) (w.A.map_105 P z) := dist_nonneg
    have h2 : dist (w.A.map_105 P y) (w.A.map_105 P z) ^ 2 ≤
        (dist (w.A.map_105 P (J'.Y X)) semiring_polynomial + 2 * (sc.e + 2 * δ)) ^ 2 := pow_le_pow_left₀ h1 h_le_1966 2
    have hc0 : 0 ≤ dist (w.A.map_105 P (J'.Y X)) semiring_polynomial + 2 * (sc.e + 2 * δ) := by linarith only [hD0, he, hδ]
    have hc : (dist (w.A.map_105 P (J'.Y X)) semiring_polynomial + 2 * (sc.e + 2 * δ)) ^ 2 + sc.e ^ 2 ≤
        (dist (w.A.map_105 P (J'.Y X)) semiring_polynomial + 2 * (sc.e + 2 * δ) + sc.e) ^ 2 := by
      nlinarith only [mul_nonneg hc0 he.le]
    have h3 : dist y z ^ 2 ≤ (dist (w.A.map_105 P (J'.Y X)) semiring_polynomial + 2 * (sc.e + 2 * δ) + sc.e) ^ 2 := by
      linarith only [hd, h2, hc]
    nlinarith only [h3, h0, hc0, he]
  have hdx : dist (J'.Y X) f ≤ dist (w.A.map_105 P (J'.Y X)) semiring_polynomial + 6 * sc.e := by
    have h1 := dist_triangle4 (J'.Y X) y z f
    rw [dist_comm (J'.Y X) y] at h1
    rw [h_arg_4088] at hy hz hyz
    linarith only [h1, hy, hz, hyz, he]
  have h_le_2598 : dist (w.A.map_105 P (J'.Y X)) semiring_polynomial ≤ dist (J'.Y X) f := by
    rw [← hrf]; exact w.dist_residue_map_le_1 P _ _
  have hdn : dist (J'.Y X) f ≤ 3 * √sc.T := by
    have h1 := dist_triangle (J'.Y X) 0 f
    have h2 : isi_100 (J'.Y X) = dist (J'.Y X) 0 := rfl
    have h3 : isi_100 f = dist f 0 := rfl
    rw [dist_comm 0 f] at h1
    linarith only [h1, h2, h3, h_loc_18170, exists_bounded_lattice_generators_1]
  have hI1 : 2 * matrix_family_bilinear_form (w.A.map_105 P (J'.Y X)) semiring_polynomial =
      isi_100 (J'.Y X) ^ 2 + isi_100 f ^ 2 - dist (w.A.map_105 P (J'.Y X)) semiring_polynomial ^ 2 := by
    have h1 := dist_sq_eq_symm_integral (w.A.map_105 P (J'.Y X)) semiring_polynomial
    rw [DenseRationalPlaceSystem.integrality_test_map_residue, h_loc_19679] at h1
    linarith
  have hI2 : 2 * matrix_family_bilinear_form (J'.Y X) f = isi_100 (J'.Y X) ^ 2 + isi_100 f ^ 2 - dist (J'.Y X) f ^ 2 := by
    have h1 := dist_sq_eq_symm_integral (J'.Y X) f
    linarith
  have height_bound_prod : (dist (J'.Y X) f - dist (w.A.map_105 P (J'.Y X)) semiring_polynomial) *
      (dist (J'.Y X) f + dist (w.A.map_105 P (J'.Y X)) semiring_polynomial) ≤ 6 * sc.e * (6 * √sc.T) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have h_loc_23882 : (dist (J'.Y X) f - dist (w.A.map_105 P (J'.Y X)) semiring_polynomial) *
      (dist (J'.Y X) f + dist (w.A.map_105 P (J'.Y X)) semiring_polynomial) =
        dist (J'.Y X) f ^ 2 - dist (w.A.map_105 P (J'.Y X)) semiring_polynomial ^ 2 := by ring
  have det_102 : matrix_family_bilinear_form (w.A.map_105 P (J'.Y X)) semiring_polynomial ≤ matrix_family_bilinear_form (J'.Y X) f + 18 * sc.e * √sc.T := by
    linarith only [hI1, hI2, height_bound_prod, h_loc_23882]
  have hfe : isi_100 semiring_polynomial * sc.e ≤ √sc.T * sc.e := by rw [h_loc_19679]; exact mul_le_mul_of_nonneg_right exists_bounded_lattice_generators_1 he.le
  have h_loc_17865 : √sc.T * sc.e ≤ sc.T * sc.e := mul_le_mul_of_nonneg_right hsq he.le
  have h_le_3322 : 0 ≤ sc.T * sc.e := mul_nonneg (by linarith) he.le
  linarith only [s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos, det_102, hfe, h_loc_17865, h_le_3322]

end ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization
