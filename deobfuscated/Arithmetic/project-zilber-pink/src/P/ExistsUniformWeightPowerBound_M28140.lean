import P.HilbertGrowthAndCardBound_M47030
import P.PrimeDecomposition_M05414
import P.ExistsCommonExceptionalInteger_M45260
import P.SumLogBlockBoundsLe_M52947
import P.ScaleRadiusOneIff_M73340

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace PrimeSplitting
variable {A : MaskedCoefficientBounds} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem affine_ratio_eq_sub (C : A.FixedPairDecomposition k R H N z) (u : ℕ) (v : Fin k) :
    PrimeDistributions.affine_function_ratio C.E v ((u : ℤ), 1) = u - N v := by
  simp [PrimeDistributions.affine_function_ratio, C.exists_factorial_unit_threshold_of_std v, PrimeResidues_4.prime_ideal_extension_step, sub_eq_add_neg]

theorem exists_uniform_weight_power_bound {y : A.M.F} {R : ℕ} (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) : isi_100 y ≤ R :=
  (scale_radius_one_iff.2 hy).exists_computable_growth_exponent.exists_uniform_weight_power_bound R.cast_nonneg A.paired_integrals_eq_diagonal.le

theorem size_le_of_bounded_filtration {y : A.M.F} {R : ℕ} (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) : isi_100 y.exists_maximal_ideal_of_valuation ≤ R :=
  (Mri_100.size_le_of_bounded_filtration (L := A.M.Sub Unit) A.paired_integrals_eq_diagonal y).trans (exists_uniform_weight_power_bound hy)

theorem abs_projection_le_of_bounded {y : A.M.F} {R : ℕ} (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) : |y.mul_volume_ball_le_lintegral_of_circle_average| ≤ R :=
  (Mri_100.abs_coordinate_le_norm (L := A.M.Sub Unit) A.paired_integrals_eq_diagonal y).trans (exists_uniform_weight_power_bound hy)

theorem integral_local_product_formula (ℓ : Nat.Primes) (m : ℕ) (y x : A.M.F) :
    Real.log ℓ * (A.exi_101 ℓ).b y ((A.exi_101 ℓ).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • x)) ≤ m * Real.log ℓ * (isi_100 x.exists_maximal_ideal_of_valuation * isi_100 y.exists_maximal_ideal_of_valuation) := by
  have h := (A.exi_101 ℓ).abs_coordinate_le_mul_dist y ((A.exi_101 ℓ).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • x))
  rw [Place_1.dist_basepoint_eq_filtration_value, Mri_100.filtration_value_smul, gauss_valuation_smul, NNReal.coe_natCast] at h
  calc Real.log ℓ * (A.exi_101 ℓ).b y ((A.exi_101 ℓ).exists_fixed_tripotent_of_idempotent ((m : ℝ≥0) • x))
      ≤ Real.log ℓ * (isi_100 y.exists_maximal_ideal_of_valuation * (m * isi_100 x.exists_maximal_ideal_of_valuation)) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans h) (Real.log_natCast_nonneg _)
    _ = m * Real.log ℓ * (isi_100 x.exists_maximal_ideal_of_valuation * isi_100 y.exists_maximal_ideal_of_valuation) := by ring

theorem quadratic_prime_measure_estimate {E : A.B.IntegralUnimodularTuple k} {q : A.F × A.F} (hp : E.uniform_polynomial_criterion q) (hR : ∀ v, E.R v = R) (t : ℝ)
    {ln δ : Fin k → ℝ} (hδ : ∀ v, 0 ≤ δ v) (h : ∀ v, t - δ v ≤ ln v) :
    t * isi_100 (E.exi_113 q).exists_maximal_ideal_of_valuation ^ 2 - 4 * k * R ^ 2 * ∑ v, δ v ≤ t * (isi_100 (E.exi_113 q) ^ 2 - E.arithmetic_compatibility_of_three_comparisons ^ 2) +
      (E.arithmetic_compatibility_of_three_comparisons + (E.exi_113 q).mul_volume_ball_le_lintegral_of_circle_average) * ∑ v, (E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * ln v := by
  have arithmetic_compatibility_of_three_comparisons : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, hR]
  have outside_exceptional_primes : weighted_atlas_transform.is_bounded_integral_filtration (E.exi_113 q) E.arithmetic_compatibility_of_three_comparisons := E.fiber_value_eq_of_criterion hp ▸ E.integral_filtration_at_infty hp.1
  have h_loc_21451 : (E.exi_113 q).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (E.z v).mul_volume_ball_le_lintegral_of_circle_average := E.fiber_value_eq_of_criterion hp ▸ E.projection_weight_eq_sum_1 hp.1
  have inner : t * (E.arithmetic_compatibility_of_three_comparisons - (E.exi_113 q).mul_volume_ball_le_lintegral_of_circle_average) - 2 * R * ∑ v, δ v ≤ ∑ v, (E.R v - (E.z v).mul_volume_ball_le_lintegral_of_circle_average) * ln v := by
    rw [h_loc_21451, weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    obtain ⟨low, high⟩ := abs_le.1 (abs_projection_le_of_bounded (E.int v))
    have := mul_le_mul_of_nonneg_left (h v) (sub_nonneg.2 high)
    have := mul_le_mul_of_nonneg_right low (hδ v)
    rw [← hR v]
    linarith
  obtain ⟨low, high⟩ := abs_le.1 (abs_projection_le_of_bounded outside_exceptional_primes)
  have paired_bounds_of_iterate_le := mul_le_mul_of_nonneg_left inner (neg_le_iff_add_nonneg'.1 low)
  have range := mul_le_mul_of_nonneg_right high
    (mul_nonneg R.cast_nonneg (Finset.sum_nonneg fun v (_ : v ∈ Finset.univ) => hδ v))
  rw [Mri_100.centered_norm_sq (show paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 from A.paired_integrals_eq_diagonal)]
  rw [arithmetic_compatibility_of_three_comparisons] at paired_bounds_of_iterate_le range ⊢
  linarith

theorem exists_pairwise_disjoint_prime_sets (hN : Function.Injective N) (hH : ∀ v, |N v| ≤ H) {u : ℤ} (hu : ∀ v, u - N v ≠ 0) :
    ∃ 𝔓 : Fin k → Finset Nat.Primes, (Pairwise fun v w => Disjoint (𝔓 v) (𝔓 w)) ∧ ∀ v,
      Real.log |((u - N v : ℤ) : ℝ)| - k * Real.log (2 * H) ≤
        ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (u - N v) * Real.log ℓ := by
  classical
  have det : Pairwise fun v w => ∃ D : ℤ, D ≠ 0 ∧ Real.log |(D : ℝ)| ≤ Real.log (2 * H) ∧
      ∀ m, m ∣ u - N v → m ∣ u - N w → m ∣ D := fun v w hvw => by
    have ne : N w - N v ≠ 0 := sub_ne_zero.2 fun e => hvw (hN e.symm)
    have le : |N w - N v| ≤ 2 * H := by
      have := abs_le.1 (hH v)
      have := abs_le.1 (hH w)
      exact abs_le.2 ⟨by omega, by omega⟩
    refine ⟨N w - N v, ne, Real.log_le_log (abs_pos.2 (Int.cast_ne_zero.2 ne)) ?_, fun m h h' => ?_⟩
    · rw [← Int.cast_abs]
      exact_mod_cast le
    · have := dvd_sub h h'
      rwa [show u - N v - (u - N w) = N w - N v by ring] at this
  obtain ⟨𝔓, 𝔔, hd, h⟩ :=
    PrimeMatrixConstructions.exists_pairwise_disjoint_prime_sets hu (Real.log_natCast_nonneg (2 * H) |>.trans_eq (by push_cast; rfl)) det
  refine ⟨𝔓, hd, fun v => ?_⟩
  obtain ⟨disjoint_span_image_1, mem, prime_density_constant⟩ := h v
  have all : ∀ ℓ : Nat.Primes, ((ℓ : ℕ) : ℤ) ∣ u - N v → ℓ ∈ 𝔓 v ∪ 𝔔 v := fun ℓ hℓ =>
    Finset.mem_union.2 ((mem ℓ).1 hℓ)
  rw [← PrimeMatrixConstructions.sum_log_mul_factorization_eq_log all, Finset.sum_union disjoint_span_image_1]
  linarith

theorem log_abs_sub_neg_le {u : ℕ} {n : ℤ} (hu : 0 < u) (hH : 1 ≤ H) (hn : n < 0) (h_le_2403 : |n| ≤ H) :
    Real.log |((u - n : ℤ) : ℝ)| ≤ Real.log u + Real.log (2 * H) := by
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have h_le_7456 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hn' : (-n : ℝ) ≤ H := by have := (abs_le.1 h_le_2403).1; exact_mod_cast (by omega : -n ≤ (H : ℤ))
  have pos : (0 : ℝ) < ((u - n : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < u - n)
  rw [abs_of_pos pos, ← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log pos ?_
  push_cast
  nlinarith

theorem log_le_log_abs_sub_neg {u : ℕ} {n : ℤ} (hu : 0 < u) (hn : n < 0) : Real.log u ≤ Real.log |((u - n : ℤ) : ℝ)| := by
  have pos : (0 : ℝ) < u := by exact_mod_cast hu
  refine Real.log_le_log pos ?_
  rw [← Int.cast_abs, abs_of_pos (by omega : (0 : ℤ) < u - n)]
  exact_mod_cast (by omega : (u : ℤ) ≤ u - n)

theorem height_eq_of_complex_coordinates_eq {u : ℕ} (hu : 0 < u) : ht ((u : ℤ), 1) = Real.log u := by
  simp [ht, Nat.max_eq_left hu]

end PrimeSplitting

open PrimeSplitting in
theorem log_bound_of_prime_estimates (h_loc_11712 : PrimeDistributions.weighted_log_prime_sum_lower_bound) (h_loc_3106 : PrimeDistributions.unimodular_tuple_degree_lower_bound) : finite_prime_family_condition := by
  intro A k R H N z C u hu hneg
  set E := C.E
  set p : ℤ × ℤ := ((u : ℤ), 1)
  have hs : ∀ v, (u : A.Pol_101) ≠ N v := fun v h => by
    have h' := congrArg (fun x : A.Pol_101 => (x : A.F)) h
    simp only [map_natCast, map_intCast] at h'
    have : (u : ℤ) = N v := by exact_mod_cast h'
    have := hneg v
    omega
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ((p.1 : A.F), (p.2 : A.F)) = (((u : A.Pol_101) : A.F), 1) := by simp [p]
  have hp : E.uniform_polynomial_criterion ((p.1 : A.F), (p.2 : A.F)) := exists_ad_nilpotent_eigenvector_of_row_pairings ▸ NumberFieldPrimeMeasures.finite_arithmetic_condition.exists_common_exceptional_integer C hs
  have hlo_133 : C.exi_113 u = E.exi_113 ((p.1 : A.F), (p.2 : A.F)) := by rw [exists_ad_nilpotent_eigenvector_of_row_pairings]; rfl
  have h_loc_4634 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * R := by simp [E, weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, C.range]
  have outside_exceptional_primes : weighted_atlas_transform.is_bounded_integral_filtration (E.exi_113 ((p.1 : A.F), (p.2 : A.F))) E.arithmetic_compatibility_of_three_comparisons := E.fiber_value_eq_of_criterion hp ▸ E.integral_filtration_at_infty hp.1
  have hz : 0 ≤ ∑ v, A.D (z v) := Finset.sum_nonneg fun v _ => A.degree_nonneg_of_rank_zero (C.scaled_pair_sum v ▸ C.E.fin v)
  have hL : 0 ≤ Real.log (2 * (H : ℝ)) := by exact_mod_cast Real.log_natCast_nonneg (2 * H)
  have hM : 0 ≤ Real.log (2 * (k : ℝ) * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
  have hlo_101 : 0 ≤ prime_measure_bound 2000 k R H := by unfold prime_measure_bound; positivity
  have h_le_4214 : prime_measure_bound 2000 k R H ≤ (k + 1) * prime_measure_bound 2000 k R H := by
    nlinarith [mul_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) hlo_101]
  have hny := size_le_of_bounded_filtration outside_exceptional_primes
  have h_loc_2109 := matrix_norm_nonneg (E.exi_113 ((p.1 : A.F), (p.2 : A.F))).exists_maximal_ideal_of_valuation
  rw [hlo_133]
  rcases Nat.eq_zero_or_pos E.arithmetic_compatibility_of_three_comparisons with h0 | hR1
  · have hD := PrimeDistributions.prime_decomposition_1 A _ E.arithmetic_compatibility_of_three_comparisons (hlo_133 ▸ NumberFieldPrimeMeasures.finite_arithmetic_condition.fin C hs) outside_exceptional_primes
    rw [h0] at hD hny
    simp only [CharP.cast_eq_zero, neg_zero, Finset.Ioc_self, Finset.sum_empty] at hD hny
    have : isi_100 (E.exi_113 ((p.1 : A.F), (p.2 : A.F))).exists_maximal_ideal_of_valuation = 0 := le_antisymm hny h_loc_2109
    rw [hD, this]
    nlinarith
  have hk : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · have : E.arithmetic_compatibility_of_three_comparisons = 0 := by simp [E, weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, h]
      omega
    · exact h
  have hH : 1 ≤ H := by
    have := C.le ⟨0, hk⟩
    have := hneg ⟨0, hk⟩
    have : (1 : ℤ) ≤ H := by rw [abs_of_neg (by assumption)] at *; omega
    exact_mod_cast this
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR' : (1 : ℝ) ≤ k * R := by rw [← h_loc_4634]; exact_mod_cast hR1
  have hnz : ∀ v, isi_100 (E.z v).exists_maximal_ideal_of_valuation ≤ R := fun v => (size_le_of_bounded_filtration (E.int v)).trans_eq (by rw [C.range])
  obtain ⟨𝔓, hd, share⟩ := exists_pairwise_disjoint_prime_sets (u := (u : ℤ)) C.inj C.le fun v => by have := hneg v; omega
  have integral_field_realization_norm_of_coords : ∀ v, PrimeDistributions.affine_function_ratio E v p = u - N v := affine_ratio_eq_sub C u
  have main := h_loc_11712 A E p 𝔓 isCoprime_one_right hp hd
  have sec := h_loc_3106 A E (2 * E.arithmetic_compatibility_of_three_comparisons) (by omega) hR1
  simp only [integral_field_realization_norm_of_coords] at main
  rw [height_eq_of_complex_coordinates_eq hu] at main
  set y := E.exi_113 ((p.1 : A.F), (p.2 : A.F)) with hy
  set t := Real.log u
  set L := Real.log (2 * (H : ℝ))
  have mid := quadratic_prime_measure_estimate hp C.range t (ln := fun v => ∑ ℓ ∈ 𝔓 v, padicValInt ℓ (u - N v) * Real.log ℓ)
    (δ := fun _ => k * L) (fun _ => by positivity) fun v => by
      have := share v
      have := log_le_log_abs_sub_neg hu (hneg v)
      linarith
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at mid
  have auxiliary_bound_of_induction : ∑ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.exi_101 ℓ).b y ((A.exi_101 ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ (u - N v) : ℝ≥0) • E.z v)) ≤
      t * (isi_100 y.exists_maximal_ideal_of_valuation * ∑ v, isi_100 (E.z v).exists_maximal_ideal_of_valuation) + L * (isi_100 y.exists_maximal_ideal_of_valuation * ∑ v, isi_100 (E.z v).exists_maximal_ideal_of_valuation) := by
    have one : ∀ v, ∑ ℓ ∈ 𝔓 v, Real.log ℓ * (A.exi_101 ℓ).b y ((A.exi_101 ℓ).exists_fixed_tripotent_of_idempotent ((padicValInt ℓ (u - N v) : ℝ≥0) • E.z v)) ≤
        (t + L) * (isi_100 (E.z v).exists_maximal_ideal_of_valuation * isi_100 y.exists_maximal_ideal_of_valuation) := fun v => by
      refine (Finset.sum_le_sum fun ℓ _ => integral_local_product_formula ℓ _ y (E.z v)).trans ?_
      rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (matrix_norm_nonneg _) h_loc_2109)
      exact (PrimeMatrixConstructions.sum_log_block_bounds_le _ _).trans (log_abs_sub_neg_le hu hH (hneg v) (C.le v))
    refine (Finset.sum_le_sum fun v _ => one v).trans_eq ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hS : ∑ v, isi_100 (E.z v).exists_maximal_ideal_of_valuation ≤ k * R := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun v => isi_100 (E.z v).exists_maximal_ideal_of_valuation) R fun v _ => hnz v
    simpa using this
  have hS0 : 0 ≤ ∑ v, isi_100 (E.z v).exists_maximal_ideal_of_valuation := Finset.sum_nonneg fun v _ => matrix_norm_nonneg _
  have prod : L * (isi_100 y.exists_maximal_ideal_of_valuation * ∑ v, isi_100 (E.z v).exists_maximal_ideal_of_valuation) ≤ L * ((k * R) * (k * R)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul (hny.trans_eq h_loc_4634) hS hS0 (by positivity)) hL
  have h_le_6468 : Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ L + Real.log (2 * (k : ℝ) * R) := by
    rw [C.bounded_weight_decomposition, h_loc_4634, show (2 : ℝ) * H * (k * R) = (2 * H) * (k * R) by ring,
      Real.log_mul (by positivity) (by positivity)]
    have : Real.log ((k : ℝ) * R) ≤ Real.log (2 * (k : ℝ) * R) := Real.log_le_log (by positivity) (by linarith)
    linarith
  have h_le_3768 : Real.log (2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ)) = Real.log (2 * (k : ℝ) * R) := by rw [h_loc_4634, mul_assoc]
  rw [h_le_3768, h_loc_4634] at main
  rw [h_loc_4634] at mid sec h_le_6468
  simp only [← hy] at mid
  have scaled_pair_sum : ∀ v, A.D (E.z v) = A.D (z v) := fun v => by rw [C.scaled_pair_sum]
  have h_loc_13111 : ∀ v, isi_100 (E.z v).exists_maximal_ideal_of_valuation = isi_100 (z v).exists_maximal_ideal_of_valuation := fun v => by rw [C.scaled_pair_sum]
  simp only [Finset.sum_neg_distrib, scaled_pair_sum] at sec
  simp only [h_loc_13111] at auxiliary_bound_of_induction prod hS0 ⊢
  have mem_of_coordinate_extension : (k : ℝ) ^ 2 * R ^ 2 * L ≤ k ^ 3 * R ^ 2 * L := by
    have : (k : ℝ) ^ 2 ≤ k ^ 3 := by nlinarith
    have := mul_le_mul_of_nonneg_right this (mul_nonneg (sq_nonneg (R : ℝ)) hL)
    linarith
  have h_le_2427 : 0 ≤ ((k : ℝ) * R) ^ 2 * Real.log (2 * (k : ℝ) * R) := by positivity
  have h_loc_24382 := mul_le_mul_of_nonneg_right h_le_6468 (sq_nonneg ((k : ℝ) * R))
  have h_loc_19256 : prime_measure_bound 2000 k R H =
      2000 * (k ^ 3 * R ^ 2 * L) + 2000 * (((k : ℝ) * R) ^ 2 * Real.log (2 * (k : ℝ) * R)) := by
    unfold prime_measure_bound; ring
  have ad_cube_eq_zero_of_eigenvector : 0 ≤ (k : ℝ) ^ 3 * R ^ 2 * L := by positivity
  linarith
end w_arith.AllDegreesForm_1.EquivariantRadialContraction
