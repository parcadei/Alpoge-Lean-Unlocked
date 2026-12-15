module
public import P.ExtendCoordinateFamily_M91243
public import P.MapProductLeDegreeFiltration_M98476
public import P.MaskedCoefficientConditionOfBounds_M59638
public import P.DistFixedTripotentLe_M14136
public import P.CompactCharacterKernelBound_M44019
public import P.ResidueCongrMul_M65960
public import P.ExistsUniformValuationBoundOfIsAlgebra_M38995
public import P.DistNormalizeLeOfZero_M88122

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.FieldVolume
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

theorem exists_dyadic_between_four_and_eight {x : ℝ} (hx : 1 ≤ x) :
    ∃ K : ℕ, 1 ≤ K ∧ 4 * x < 2 ^ (K + 1) ∧ (2 : ℝ) ^ (K + 1) ≤ 8 * x := by
  obtain ⟨m, hm1, par_101⟩ := exists_nat_pow_near (show 1 ≤ 4 * x by linarith) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨m, ?_, par_101, ?_⟩
  · by_contra h
    push_neg at h
    rcases Nat.lt_one_iff.mp h with rfl
    norm_num at par_101
    linarith
  · rw [pow_succ]
    linarith

theorem dyadic_index_le_log {x : ℝ} {K : ℕ} (h : (2 : ℝ) ^ (K + 1) ≤ 8 * x) :
    4 * ((K : ℝ) + 1) ≤ 6 * Real.log (8 * x) := by
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at h2
  push_cast at h2
  have hl := Real.log_two_gt_d9
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ (K : ℝ) + 1 := by positivity
  nlinarith

theorem pow_ratio_le_inv_pow {x β C : ℝ} {s r t : ℕ} (hx : 0 < x) (hβ : 0 ≤ β) (hC : 6 * C ≤ x ^ r)
    (ht : t = s + 50 + r) : C * β * x ^ s / x ^ t ≤ β * (x ^ 50)⁻¹ / 6 := by
  subst ht
  rw [div_le_div_iff₀ (by positivity) (by norm_num), pow_add, pow_add]
  have h_le_4474 : (x ^ 50)⁻¹ * x ^ 50 = 1 := inv_mul_cancel₀ (by positivity)
  have hbs : 0 ≤ β * x ^ s := by positivity
  calc C * β * x ^ s * 6 = β * x ^ s * (6 * C) := by ring
    _ ≤ β * x ^ s * x ^ r := mul_le_mul_of_nonneg_left hC hbs
    _ = β * (x ^ 50)⁻¹ * (x ^ s * x ^ 50 * x ^ r) := by
        rw [show β * (x ^ 50)⁻¹ * (x ^ s * x ^ 50 * x ^ r) = β * x ^ s * x ^ r * ((x ^ 50)⁻¹ * x ^ 50) by ring,
          h_le_4474, mul_one]

theorem ultrascale_sqrt_bound {x β : ℝ} (hx : 100 ≤ x) (hβ : 0 ≤ β) :
    16 * β * x ^ 9 / x ^ 60 + 8 * β * x ^ 6 / x ^ 270 + 24 * β * x ^ 0 / x ^ 870 ≤ β * x ^ (-50 : ℤ) / 2 := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have e1 := pow_ratio_le_inv_pow (C := 16) (s := 9) (r := 1) (t := 60) hx0 hβ (by rw [pow_one]; linarith) rfl
  have e2 := pow_ratio_le_inv_pow (C := 8) (s := 6) (r := 214) (t := 270) hx0 hβ
    (by have := le_self_pow₀ hx1 (show (214 : ℕ) ≠ 0 by norm_num); linarith) rfl
  have spe_100 := pow_ratio_le_inv_pow (C := 24) (s := 0) (r := 820) (t := 870) hx0 hβ
    (by
      have h2 := pow_le_pow_right₀ hx1 (show 2 ≤ 820 by norm_num)
      nlinarith) rfl
  have hz : x ^ (-50 : ℤ) = (x ^ 50)⁻¹ := by rw [zpow_neg, zpow_ofNat]
  rw [hz]
  linarith

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem finite_ball_family_estimate {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458]
    {N : ℕ} [NeZero N] {Alg_100 : σ₀ ⊕ σ₁ → ℕ} [∀ γ, NeZero (Alg_100 γ)] (integer_index_set : NumberFieldScaleData w sc g c σ₀ σ₁ h_arg_11094 h_arg_10458 N Alg_100)
    (scalar_extension_condition_1 : PairedUltrafilterData integer_index_set ∅) (h_loc_2028 : w.ball_scale_condition c sc g) (hc : 1000 ≤ c) (measure_eq_2 : ℝ) (hT : sc.T = measure_eq_2 ^ 30)
    (h_loc_13560 : 100 ≤ measure_eq_2) (hβ : measure_eq_2 ^ 39 ≤ g.β) (h_le_2928 : Real.log g.β ≤ sc.T) (p : PadicComplexValuation L) (hP : (place_index p : ℝ) ≤ measure_eq_2) (h_measurable_7 : integer_index_set.fin_100 = g.β)
    (z : w.W.M.F) (hz : satisfies_masked_bounds w.toMaskedCoefficientBounds z) (hme_111 : isi_100 z ≤ g.β * measure_eq_2 ^ 3) (xs : ℕ → w.W.M.F)
    (hxs : ∀ u : ℕ, (u : ℝ) ≤ 8 * place_index p * g.β * sc.T ^ 2 →
      dist (((scalar_extension_condition_1.k : ℝ≥0))⁻¹ • (scalar_extension_condition_1.D.exi_107.exi_113 (((u : 𝓞 L) : L), 1)).exists_maximal_ideal_of_valuation) (integer_index_set.fin_100.toNNReal • xs u) ≤ g.β / sc.T ^ 9)
    (hxn : ∀ u, isi_100 (xs u) ≤ measure_eq_2 ^ 3) :
    ∃ u₀ u₁ : ℕ, u₀ % place_index p = 0 ∧ u₁ % place_index p = 1 ∧ (u₀ : ℝ) ≤ 8 * place_index p * g.β * sc.T ^ 2 ∧
      (u₁ : ℝ) ≤ 8 * place_index p * g.β * sc.T ^ 2 ∧
      (w.exists_alg_closed_valuation_extension p).b (xs u₀) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent z) ≤ (w.exists_alg_closed_valuation_extension p).b (xs u₁) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent z) +
        6 * Real.log (8 * g.β * sc.T ^ 2) * max integer_index_set.D₁ 0 / g.β + g.β * measure_eq_2 ^ (-50 : ℤ) / 2 := by
  classical
  have hm : paired_integrals_eq_diagonal (w.W.M.Sub Unit) = 1 := (w.exists_alg_closed_valuation_extension p).pairing_singleton_eq_integral
  have adj_101 : 0 < measure_eq_2 := by linarith
  have pol_110 : (1 : ℝ) ≤ measure_eq_2 := by linarith
  have h_loc_8039 : measure_eq_2 ≤ sc.T := by rw [hT]; exact le_self_pow₀ pol_110 (by norm_num)
  have h_loc_10516 : (1 : ℝ) ≤ sc.T := pol_110.trans h_loc_8039
  have h_ne_zero_1056 : 0 < g.β := g.beta_condition
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ pol_110).trans hβ
  have harnack_imaginary_part : 1 ≤ g.β * sc.T ^ 2 := one_le_mul_of_one_le_of_one_le h_le_1699 (one_le_pow₀ h_loc_10516)
  have ha0 : 0 < g.β * sc.T ^ 2 := by linarith
  obtain ⟨n, form_nonneg_of_mem, hnb, hnd⟩ := GaloisNumberField.valuation_extension_dist_bound w.toMaskedCoefficientBounds p hz
    (a := (g.β * sc.T ^ 2).toNNReal) (by simpa using ha0)
  rw [Real.coe_toNNReal _ ha0.le] at hnb hnd
  set D := 4 * isi_100 z ^ 2 / (g.β * sc.T ^ 2) with h_arg_1973
  have h_le_6077 : 0 ≤ isi_100 z := dist_nonneg
  have hD0 : 0 ≤ D := by positivity
  have h_loc_24569 : sc.T ^ 2 = measure_eq_2 ^ 60 := by rw [hT]; ring
  have hD : D ≤ 4 * g.β * measure_eq_2 ^ 6 / measure_eq_2 ^ 60 := by
    have hz2 : isi_100 z ^ 2 ≤ (g.β * measure_eq_2 ^ 3) ^ 2 := pow_le_pow_left₀ h_le_6077 hme_111 2
    rw [h_arg_1973, ← h_loc_24569, div_le_div_iff₀ ha0 (by positivity)]
    have h4 : 4 * isi_100 z ^ 2 * sc.T ^ 2 ≤ 4 * (g.β * measure_eq_2 ^ 3) ^ 2 * sc.T ^ 2 := by gcongr
    linarith [h4, show 4 * (g.β * measure_eq_2 ^ 3) ^ 2 * sc.T ^ 2 = 4 * g.β * measure_eq_2 ^ 6 * (g.β * sc.T ^ 2) by ring]
  have hne_103 : D ≤ g.β * measure_eq_2 ^ 6 := by
    have h_le_2297 : (4 : ℝ) ≤ measure_eq_2 ^ 60 := by
      have := le_self_pow₀ pol_110 (show (60 : ℕ) ≠ 0 by norm_num); linarith
    have : 4 * g.β * measure_eq_2 ^ 6 / measure_eq_2 ^ 60 ≤ g.β * measure_eq_2 ^ 6 := by
      rw [div_le_iff₀ (by positivity)]
      have : 0 ≤ g.β * measure_eq_2 ^ 6 := by positivity
      nlinarith
    linarith
  have hno : dist n ProjectiveKobayashiChain.o ≤ D + g.β * measure_eq_2 ^ 3 := by
    have h1 := dist_triangle n ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent z) ProjectiveKobayashiChain.o
    rw [(w.exists_alg_closed_valuation_extension p).dist_basepoint_eq_filtration_value z] at h1
    have h2 := Mri_100.size_le_of_bounded_filtration hm z
    linarith
  obtain ⟨K, hK1, hK2, h_loc_1336⟩ := exists_dyadic_between_four_and_eight harnack_imaginary_part
  obtain ⟨ib, hib⟩ := com_125.Field.NumberFieldPrimeSets.exists_prime_ideal_subobject (w.eval_sum_elim_eq_algebra_map_mul p)
  have hPp : (place_index p).Prime := p.1.P.2
  have h_loc_14065 : (w.exists_alg_closed_valuation_extension p).T.matrix_measure_condition (place_index p) := (w.eval_sum_elim_eq_algebra_map_mul p).prime_condition_of_integral_family
  obtain ⟨j₀, degree_budget, j₁, hj₁, h_loc_16055⟩ := com_125.Field.NumberFieldPrimeSets.compact_character_kernel_bound (w.exists_alg_closed_valuation_extension p) ib (fun S => hib Unit S) hPp h_loc_14065
    hK1 n form_nonneg_of_mem hnb (by linarith) scalar_extension_condition_1.D.exi_107 0 1
  have hlo_133 : ∀ u : ℕ, scalar_extension_condition_1.D.exi_107.exi_113 ((((u : ℤ)) : L), 1) = scalar_extension_condition_1.D.exi_107.exi_113 ((((u : 𝓞 L)) : L), 1) := by
    intro u
    rw [show (((u : ℤ)) : L) = (((u : 𝓞 L)) : L) by simp]
  have c0 : ((0 : ℤ) + (place_index p : ℤ) * (j₀ : ℤ)) = ((place_index p * j₀ : ℕ) : ℤ) := by push_cast; ring
  have c1 : ((1 : ℤ) + (place_index p : ℤ) * (j₁ : ℤ)) = ((1 + place_index p * j₁ : ℕ) : ℤ) := by push_cast; ring
  rw [c0, c1, hlo_133, hlo_133] at h_loc_16055
  have h_le_7967 : (2 : ℝ) ≤ place_index p := by exact_mod_cast hPp.two_le
  have ten_101 : (2 : ℝ) ^ (K + 1) = 4 * 2 ^ (K - 1) := by
    rw [show K + 1 = (K - 1) + 2 by omega, pow_add]; ring
  have h2K : (2 : ℝ) ^ (K - 1) ≤ 2 * (g.β * sc.T ^ 2) := by linarith
  have hPa : 0 ≤ (place_index p : ℝ) * (g.β * sc.T ^ 2) := by positivity
  have h_le_3365 : 2 ≤ (place_index p : ℝ) * (g.β * sc.T ^ 2) := by nlinarith
  have hu0 : ((place_index p * j₀ : ℕ) : ℝ) ≤ 8 * place_index p * g.β * sc.T ^ 2 := by
    have hj : (j₀ : ℝ) + 1 ≤ 2 ^ (K - 1) := by exact_mod_cast Nat.lt_iff_add_one_le.mp degree_budget
    have := mul_le_mul_of_nonneg_left (show (j₀ : ℝ) ≤ 2 * (g.β * sc.T ^ 2) by linarith)
      (show (0 : ℝ) ≤ place_index p by linarith)
    push_cast
    nlinarith
  have hu1 : ((1 + place_index p * j₁ : ℕ) : ℝ) ≤ 8 * place_index p * g.β * sc.T ^ 2 := by
    have hj : (j₁ : ℝ) + 1 ≤ 2 ^ (K - 1) := by exact_mod_cast Nat.lt_iff_add_one_le.mp hj₁
    have := mul_le_mul_of_nonneg_left (show (j₁ : ℝ) ≤ 2 * (g.β * sc.T ^ 2) by linarith)
      (show (0 : ℝ) ≤ place_index p by linarith)
    push_cast
    nlinarith
  have hk : (sc.T ^ 60 : ℝ) ≤ scalar_extension_condition_1.k := by rw [scalar_extension_condition_1.hk]; exact Nat.le_ceil _
  have matrix_comparison_of_local_data : (0 : ℝ) < scalar_extension_condition_1.k := lt_of_lt_of_le (by positivity) hk
  have hbs : ∀ (ξ : ℝ≥0) (y : w.W.M.F) (m : (w.exists_alg_closed_valuation_extension p).T.toCommensurableSublatticeFamily.X),
      (w.exists_alg_closed_valuation_extension p).b (ξ • y) m = ξ * (w.exists_alg_closed_valuation_extension p).b y m := by
    intro ξ y m
    simpa using (w.exists_alg_closed_valuation_extension p).bound_smul ξ 0 y m
  have h_mem_2130 : ∀ (y : w.W.M.F) (m : (w.exists_alg_closed_valuation_extension p).T.toCommensurableSublatticeFamily.X), (w.exists_alg_closed_valuation_extension p).b y.exists_maximal_ideal_of_valuation m = (w.exists_alg_closed_valuation_extension p).b y m := by
    intro y m
    have h' := (w.exists_alg_closed_valuation_extension p).bound_smul 1 (-y.mul_volume_ball_le_lintegral_of_circle_average) y m
    rw [one_smul, NNReal.coe_one, one_mul] at h'
    exact h'
  have hY : ∀ u : ℕ, (u : ℝ) ≤ 8 * place_index p * g.β * sc.T ^ 2 →
      dist (xs u) ((g.β.toNNReal)⁻¹ • (((scalar_extension_condition_1.k : ℝ≥0))⁻¹ • (scalar_extension_condition_1.D.exi_107.exi_113 (((u : 𝓞 L) : L), 1)).exists_maximal_ideal_of_valuation)) ≤
        (sc.T ^ 9)⁻¹ := by
    intro u hu
    have h1 := hxs u hu
    rw [h_measurable_7] at h1
    have hb' : g.β.toNNReal ≠ 0 := by simpa using h_ne_zero_1056
    have eva_108 := h_ne_zero_1056.ne'
    rw [← inv_smul_smul₀ hb' (xs u), Ari_102.MetricCone.dist_smul_smul_1, dist_comm, NNReal.coe_inv,
      Real.coe_toNNReal _ h_ne_zero_1056.le]
    calc g.β⁻¹ * dist _ _ ≤ g.β⁻¹ * (g.β / sc.T ^ 9) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (sc.T ^ 9)⁻¹ := by field_simp
  have h_loc_2453 : ∀ u : ℕ,
      (w.exists_alg_closed_valuation_extension p).b ((g.β.toNNReal)⁻¹ • (((scalar_extension_condition_1.k : ℝ≥0))⁻¹ • (scalar_extension_condition_1.D.exi_107.exi_113 (((u : 𝓞 L) : L), 1)).exists_maximal_ideal_of_valuation)) n =
        g.β⁻¹ * ((scalar_extension_condition_1.k : ℝ)⁻¹ * (w.exists_alg_closed_valuation_extension p).b (scalar_extension_condition_1.D.exi_107.exi_113 (((u : 𝓞 L) : L), 1)) n) := by
    intro u
    rw [hbs, hbs, h_mem_2130, NNReal.coe_inv, Real.coe_toNNReal _ h_ne_zero_1056.le, NNReal.coe_inv, NNReal.coe_natCast]
  have hR : ∀ u : ℕ, |(w.exists_alg_closed_valuation_extension p).b (xs u) n - (w.exists_alg_closed_valuation_extension p).b (xs u) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent z)| ≤
      2 * measure_eq_2 ^ 3 * D := by
    intro u
    refine ((w.exists_alg_closed_valuation_extension p).lipschitz_difference_bound (xs u) form_nonneg_of_mem (GaloisNumberField.chart_density_eq_zero _ z)).trans ?_
    have h3 := hxn u
    have hd := hnd
    gcongr
  have hL : ∀ u : ℕ, (u : ℝ) ≤ 8 * place_index p * g.β * sc.T ^ 2 →
      |(w.exists_alg_closed_valuation_extension p).b (xs u) n -
        (w.exists_alg_closed_valuation_extension p).b ((g.β.toNNReal)⁻¹ • (((scalar_extension_condition_1.k : ℝ≥0))⁻¹ • (scalar_extension_condition_1.D.exi_107.exi_113 (((u : 𝓞 L) : L), 1)).exists_maximal_ideal_of_valuation)) n| ≤
        2 * (sc.T ^ 9)⁻¹ * (D + g.β * measure_eq_2 ^ 3) := by
    intro u hu
    refine ((w.exists_alg_closed_valuation_extension p).boundary_difference_distance_bound _ _ form_nonneg_of_mem).trans ?_
    have h3 := hY u hu
    gcongr
  have h_le_2147 : scalar_extension_condition_1.D.exi_107.coefficient_bound_of_algebraic_independence ≤ (scalar_extension_condition_1.k : ℝ) * max integer_index_set.D₁ 0 + scalar_extension_condition_1.err := by
    have := mul_le_mul_of_nonneg_left (le_max_left integer_index_set.D₁ 0) matrix_comparison_of_local_data.le
    linarith [scalar_extension_condition_1.index_le_of_coeff_not_dvd]
  have h_loc_4558 : 4 * ((K : ℝ) + 1) ≤ 6 * Real.log (8 * g.β * sc.T ^ 2) := by
    have := dyadic_index_le_log h_loc_1336
    rwa [← mul_assoc] at this
  have h_loc_3903 : Real.log (8 * g.β * sc.T ^ 2) ≤ 4 * sc.T := by
    have h_loc_9582 : (0 : ℝ) < 8 * g.β := by positivity
    rw [Real.log_mul h_loc_9582.ne' (by positivity), Real.log_mul (by norm_num) h_ne_zero_1056.ne', Real.log_pow]
    have h_loc_10482 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 8 by norm_num)
    have h_le_7708 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < sc.T by linarith)
    push_cast
    linarith
  have h_loc_4029 : g.β⁻¹ * ((scalar_extension_condition_1.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * scalar_extension_condition_1.D.exi_107.coefficient_bound_of_algebraic_independence)) ≤
      6 * Real.log (8 * g.β * sc.T ^ 2) * max integer_index_set.D₁ 0 / g.β + 24 * g.β * measure_eq_2 ^ 0 / measure_eq_2 ^ 870 := by
    have h_ne_zero_861 : (0 : ℝ) ≤ 4 * ((K : ℝ) + 1) := by positivity
    have eva_108 := h_ne_zero_1056.ne'
    have h_ne_210 := matrix_comparison_of_local_data.ne'
    have rational_function_derivation_identity : g.β⁻¹ * ((scalar_extension_condition_1.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * scalar_extension_condition_1.D.exi_107.coefficient_bound_of_algebraic_independence)) ≤
        g.β⁻¹ * ((scalar_extension_condition_1.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * ((scalar_extension_condition_1.k : ℝ) * max integer_index_set.D₁ 0 + scalar_extension_condition_1.err))) := by
      gcongr
    have rat_func_derivation_identity : g.β⁻¹ * ((scalar_extension_condition_1.k : ℝ)⁻¹ * (4 * ((K : ℝ) + 1) * ((scalar_extension_condition_1.k : ℝ) * max integer_index_set.D₁ 0 + scalar_extension_condition_1.err))) =
        4 * ((K : ℝ) + 1) * max integer_index_set.D₁ 0 / g.β + 4 * ((K : ℝ) + 1) * scalar_extension_condition_1.err / (g.β * scalar_extension_condition_1.k) := by
      field_simp
    have step3 : 4 * ((K : ℝ) + 1) * max integer_index_set.D₁ 0 / g.β ≤ 6 * Real.log (8 * g.β * sc.T ^ 2) * max integer_index_set.D₁ 0 / g.β := by
      have := le_max_right integer_index_set.D₁ 0
      gcongr
    have step4 : 4 * ((K : ℝ) + 1) * scalar_extension_condition_1.err / (g.β * scalar_extension_condition_1.k) ≤ 24 * g.β * measure_eq_2 ^ 0 / measure_eq_2 ^ 870 := by
      have h_loc_5092 : 4 * ((K : ℝ) + 1) ≤ 24 * sc.T := by linarith
      have hnum : 4 * ((K : ℝ) + 1) * scalar_extension_condition_1.err ≤ (24 * sc.T) * (g.β ^ 2 * sc.T ^ 30) :=
        mul_le_mul h_loc_5092 scalar_extension_condition_1.valuation_derivation_change_le scalar_extension_condition_1.error_bound_nonneg (by positivity)
      have hden : g.β * sc.T ^ 60 ≤ g.β * scalar_extension_condition_1.k := mul_le_mul_of_nonneg_left hk h_ne_zero_1056.le
      calc 4 * ((K : ℝ) + 1) * scalar_extension_condition_1.err / (g.β * scalar_extension_condition_1.k) ≤ (24 * sc.T) * (g.β ^ 2 * sc.T ^ 30) / (g.β * sc.T ^ 60) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
        _ = 24 * g.β * measure_eq_2 ^ 0 / measure_eq_2 ^ 870 := by
            have h_loc_8855 := adj_101.ne'
            have h_loc_6294 : sc.T ^ 30 = measure_eq_2 ^ 900 := by rw [hT]; ring
            have h_loc_11995 : sc.T ^ 60 = measure_eq_2 ^ 1800 := by rw [hT]; ring
            rw [h_loc_6294, h_loc_11995, hT]
            field_simp
    linarith
  have number_field_polynomial_4 : 4 * measure_eq_2 ^ 3 * D ≤ 16 * g.β * measure_eq_2 ^ 9 / measure_eq_2 ^ 60 := by
    calc 4 * measure_eq_2 ^ 3 * D ≤ 4 * measure_eq_2 ^ 3 * (4 * g.β * measure_eq_2 ^ 6 / measure_eq_2 ^ 60) := by gcongr
      _ = 16 * g.β * measure_eq_2 ^ 9 / measure_eq_2 ^ 60 := by ring
  have double_block_equiv_1 : 4 * (sc.T ^ 9)⁻¹ * (D + g.β * measure_eq_2 ^ 3) ≤ 8 * g.β * measure_eq_2 ^ 6 / measure_eq_2 ^ 270 := by
    have h_loc_21707 : g.β * measure_eq_2 ^ 3 ≤ g.β * measure_eq_2 ^ 6 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) h_ne_zero_1056.le
    calc 4 * (sc.T ^ 9)⁻¹ * (D + g.β * measure_eq_2 ^ 3) ≤ 4 * (sc.T ^ 9)⁻¹ * (2 * (g.β * measure_eq_2 ^ 6)) := by
          gcongr
          linarith
      _ = 8 * g.β * measure_eq_2 ^ 6 / measure_eq_2 ^ 270 := by
          have h_loc_102 : sc.T ^ 9 = measure_eq_2 ^ 270 := by rw [hT]; ring
          rw [h_loc_102]; ring
  have h_loc_12195 := ultrascale_sqrt_bound h_loc_13560 h_ne_zero_1056.le
  refine ⟨place_index p * j₀, 1 + place_index p * j₁, Nat.mul_mod_right _ _, ?_, hu0, hu1, ?_⟩
  · rw [Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt hPp.one_lt
  · have tendsto_inv_pow_at_top_zero := abs_le.mp (hR (place_index p * j₀))
    have r1 := abs_le.mp (hR (1 + place_index p * j₁))
    have analytic_at_of_local_condition := abs_le.mp (hL _ hu0)
    have l1 := abs_le.mp (hL _ hu1)
    have frame_residual := h_loc_2453 (place_index p * j₀)
    have mixed_anticommutator_eq_scaled_delta := h_loc_2453 (1 + place_index p * j₁)
    have h_loc_5392 : (0 : ℝ) ≤ g.β⁻¹ := by positivity
    have hki : (0 : ℝ) ≤ (scalar_extension_condition_1.k : ℝ)⁻¹ := by positivity
    have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_loc_16055 hki) h_loc_5392
    linarith

end com_125.Field.Quantitative_1.subspace_bound_condition.FieldVolume
