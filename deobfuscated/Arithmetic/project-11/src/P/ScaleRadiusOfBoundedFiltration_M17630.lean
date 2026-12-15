import P.ExistsThresholdForLogBound_M45441
import P.ScaleRadiusOfBoundedFiltration_M41166
import P.WeightedSumOnCountFibre_M95182
import P.UnimodularTupleEstimate_M58553
import P.CompactChartDensityGluing_M24585

section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4
open Ari_102
open MetricCone Had_100
namespace coprime_power_twist_height_bound
open Ari_102.coprime_power_twist_height_bound
private theorem quadratic_error_bound {β B a ϱ ε t : ℝ} (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (ha : 0 < a)
    (h_loc_1054 : 0 < ϱ) (hε : 0 ≤ ε) {Λ : ℝ} (hΛ : Λ = 2 * β * a / ϱ)
             (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε / Λ)) ^ 2) :
    Λ / 2 * ϱ ^ 2 + ε + B * a * t ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by
  have h_ne_zero_720 : 0 < β := one_pos.trans_le hβ
  have h_loc_11639 : 0 < Λ := by rw [hΛ]; positivity
  have hs : √(ε / Λ) ^ 2 = ε / Λ := Real.sq_sqrt (by positivity)
  have s0 := Real.sqrt_nonneg (ε / Λ)
  set s := √(ε / Λ)
  have local_exponent_sum_sub_correction : B * a * t ≤ β ^ 2 * a * (2 * a / Λ + 8 * s) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (B * a * t) ^ 2 = B ^ 2 * a ^ 2 * t ^ 2 := by ring
      _ ≤ B ^ 2 * a ^ 2 * (B * (2 * a / Λ + 8 * s) ^ 2) := by gcongr
      _ = B ^ 3 * (a * (2 * a / Λ + 8 * s)) ^ 2 := by ring
      _ = _ := by rw [← hB]; ring
  have first : Λ / 2 * ϱ ^ 2 = β * a * ϱ := by rw [hΛ]; field_simp
  have second : β ^ 2 * a * (2 * a / Λ) = β * a * ϱ := by rw [hΛ]; field_simp
  have analytic_coordinates_of_denominator_ne_zero : β ^ 2 * a * (8 * s) ≤ β * a * ϱ + 8 * (β ^ 2 * ε) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have : (β ^ 2 * a * (8 * s)) ^ 2 = 32 * (β * a * ϱ) * (β ^ 2 * ε) := by
      rw [mul_pow, mul_pow 8, hs, hΛ]; field_simp; ring
    nlinarith [sq_nonneg (β * a * ϱ - 8 * (β ^ 2 * ε))]
  have : ε ≤ β ^ 2 * ε := le_mul_of_one_le_left hε (one_le_pow₀ hβ)
  linarith

private theorem log_ceiling_product_le {R B a : ℝ} (hR : 1 ≤ R) (hB : 1 ≤ B) (ha : 1 ≤ a) :
    Real.log (2 * R * ⌈2 * B * a ^ 2⌉₊) ≤ 4 * Real.log (2 + R * B * a) := by
  have one : 1 ≤ B * a ^ 2 := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ ha)
  have low : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have high : (⌈2 * B * a ^ 2⌉₊ : ℝ) ≤ 3 * (B * a ^ 2) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * B * a ^ 2 by positivity)]
  have t0 : 0 ≤ R * B * a := by positivity
  rw [show (4 : ℝ) = (4 : ℕ) by norm_num, ← Real.log_pow]
  refine Real.log_le_log (mul_pos (by positivity) (by linarith)) ?_
  calc 2 * R * ⌈2 * B * a ^ 2⌉₊ ≤ 2 * R * (3 * (B * a ^ 2)) := by gcongr
    _ = 6 * (R * B * a ^ 2) * 1 := by ring
    _ ≤ 6 * (R * B * a ^ 2) * (R * B) := by gcongr; exact one_le_mul_of_one_le_of_one_le hR hB
    _ = 6 * (R * B * a) ^ 2 := by ring
    _ ≤ (2 + R * B * a) ^ 4 := by nlinarith [pow_nonneg t0 2, pow_nonneg t0 3, pow_nonneg t0 4]

private theorem scale_radius_of_bounded_filtration {K : Type} [Field K] {M : Fin_101.{0} K} {y : M.F}
    {R N : ℕ} (hN : 0 < N)
    (h : weighted_atlas_transform.is_bounded_integral_filtration y R) : scale_radius_condition_1 y (N : ℝ)⁻¹ R := by
  refine ⟨fun a => ?_, (scale_radius_one_iff.2 h).2⟩
  have is_compatible_lie_extension : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have sta_101 : ⌈(⌈a * N⌉ : ℝ) / N⌉ = ⌈a⌉ := eq_of_forall_ge_iff fun k => by
    rw [Int.ceil_le, Int.ceil_le, div_le_iff₀ is_compatible_lie_extension, ← Int.cast_natCast, ← Int.cast_mul,
        Int.cast_le, Int.ceil_le,
      Int.cast_mul, Int.cast_natCast, mul_le_mul_iff_left₀ is_compatible_lie_extension]
  rw [h.1 a, h.1 (_ * _), div_inv_eq_mul, inv_mul_eq_div, sta_101]

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (ν : A.LocalDivisorSpaces) {B : ℕ} (c : Nat.Primes → Fin B)
    {a : ℝ} {y : A.M.F}

private theorem disjoint_prime_blocks_estimate [NeZero B] {I : Fin B → Finset prime_measure_index}
    (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
        (size_le : ∀ i, size ν c i ≤ a)
    {C β : ℝ} (hC : d.measure_bound_condition C) (C0 : 0 ≤ C) (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3)
        (h_loc_11862 : β ≤ B) (ha : 1 ≤ a)
    {R : ℕ} (hR : (1 : ℝ) ≤ R) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) :
    -d.local_divisor_weight ν y ≤ 3 * β * a * isi_100 y.exists_maximal_ideal_of_valuation + (18 * C + 33) * β ^ 2 * R * Real.log (2 + R * B * a) := by
  have vector_submodule_of_matrix : (1 : ℝ) ≤ B := hβ.trans h_loc_11862
  have h_loc_4182 := log_ceiling_product_le hR vector_submodule_of_matrix ha
  have mat_110 : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos
                   (le_add_of_nonneg_right (by positivity)))
  have h_le_333 : 2 * B * a ^ 2 ≤ ⌈2 * B * a ^ 2⌉₊ := Nat.le_ceil _
  have hN : 0 < ⌈2 * B * a ^ 2⌉₊ := Nat.ceil_pos.2 (by positivity)
  set N := ⌈2 * B * a ^ 2⌉₊
  set L := Real.log (2 + R * B * a)
  have exists_symplectic_action_with_shift : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have range : ((R * N : ℕ) : ℝ) * (N : ℝ)⁻¹ = R := by push_cast; field_simp
  have frame_residual := matrix_norm_nonneg y.exists_maximal_ideal_of_valuation
  set ϱ := isi_100 y.exists_maximal_ideal_of_valuation + a⁻¹ with h_loc_1054
  have h_loc_21346 : a * ϱ = a * isi_100 y.exists_maximal_ideal_of_valuation + 1 := by rw [h_loc_1054]; field_simp
  have h_lt_242 : 0 < ϱ := by positivity
  set Λ := 2 * β * a / ϱ with hΛ
  have h_loc_11639 : 0 < Λ := by positivity
  have h_loc_3345 : Λ * (N : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one (by positivity), hΛ, div_le_iff₀ h_lt_242]
    calc 2 * β * a = 2 * β * a * 1 := by ring
      _ ≤ 2 * B * a * (a * ϱ) := by gcongr; rw [h_loc_21346]; exact le_add_of_nonneg_left (by positivity)
      _ = 2 * B * a ^ 2 * ϱ := by ring
      _ ≤ N * ϱ := by gcongr
  obtain ⟨t, ht, le⟩ := exists_lipschitz_remainder d ν c hI fixed size_le (z := y) (ε := (2 * C + 3) * R * L)
      (r := R * N) hC
    (δ := (N : ℝ)⁻¹) (by positivity) h_loc_11639 (by positivity)
                           (by rw [range]; exact (inv_le_one_of_one_le₀ exists_symplectic_action_with_shift).trans hR)
    (by
      rw [range, div_inv_eq_mul]
      have := mul_le_mul_of_nonneg_left h_loc_4182 (show 0 ≤ C * R by positivity)
      have := mul_le_mul_of_nonneg_left h_loc_3345 (show (0 : ℝ) ≤ R by positivity)
      have := mul_le_mul_of_nonneg_left mat_110 (show (0 : ℝ) ≤ R by positivity)
      linarith)
    ⟨exists_map_of_commuting_action, by rw [range]; exact scale_radius_of_bounded_filtration hN hy⟩
  have total := quadratic_error_bound hβ hB (by positivity) h_lt_242 (by positivity) hΛ ht
  have penalty : Λ / 2 * isi_100 y.exists_maximal_ideal_of_valuation ^ 2 ≤ Λ / 2 * ϱ ^ 2 := by
    gcongr; exact le_add_of_nonneg_right (by positivity)
  have com_108 : β * 1 * 1 * (1 / 2) ≤ β * β * R * L := by gcongr
  have split : β * (a * ϱ) = β * (a * isi_100 y.exists_maximal_ideal_of_valuation + 1) := by rw [h_loc_21346]
  linarith

private theorem two_power_growth_bound [NeZero B] (size_le : ∀ i, size ν c i ≤ a) {R : ℕ}
    (small : a ≤ 1 ∨ R = 0)
    (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) : -d.local_divisor_weight ν y ≤ B * R := by
  have a0 : 0 ≤ a := (log_bound_add_nonneg ν c 0).trans (size_le 0)
  have le := neg_local_divisor_weight_le d ν c size_le .univ exists_map_of_commuting_action
  have range := norm_le_of_filtration (pairing_singleton_eq_integral A) R.cast_nonneg (scale_radius_one_iff.2 hy)
  rw [filtered_generator_evaluation] at le
  refine le.trans ((mul_le_mul_of_nonneg_left range (by positivity)).trans ?_)
  rcases small with h | rfl
  · calc B * a * R ≤ B * 1 * R := by gcongr
      _ = B * R := by ring
  · simp

private theorem bound [NeZero B] {I : Fin B → Finset prime_measure_index}
    (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (I (c ℓ))), h • ν.n ℓ = ν.n ℓ)
        (size_le : ∀ i, size ν c i ≤ a)
    {C₀ C : ℝ} (hC₀ : d.measure_bound_condition C₀) (C0 : 0 ≤ C₀) (hC : 18 * C₀ + 33 ≤ C) {R : ℕ} (exists_map_of_commuting_action : A.type_a_weight_parity_condition y)
    (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) : -d.local_divisor_weight ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * isi_100 y.exists_maximal_ideal_of_valuation + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log
          (2 + R * B * a) := by
  have a0 : 0 ≤ a := (log_bound_add_nonneg ν c 0).trans (size_le 0)
  have vector_submodule_of_matrix : (1 : ℝ) ≤ B := by exact_mod_cast NeZero.one_le
  have hβ : 1 ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow vector_submodule_of_matrix (by norm_num)
  have h_loc_11862 : (B : ℝ) ^ (3 / 4 : ℝ) ≤ B := by
    simpa using Real.rpow_le_rpow_of_exponent_le vector_submodule_of_matrix (by norm_num : 3 / 4 ≤ (1 : ℝ))
  have h_le_4317 : B ≤ (B : ℝ) ^ (3 / 2 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le vector_submodule_of_matrix (by norm_num : (1 : ℝ) ≤ 3 / 2)
  have two : (B : ℝ) ^ (3 / 2 : ℝ) = ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg]; norm_num
  have four : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = B ^ 3 := by
    rw [← Real.rpow_mul_natCast B.cast_nonneg, ← Real.rpow_natCast]; norm_num
  have mat_110 : 1 / 2 ≤ Real.log (2 + R * B * a) :=
    le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log two_pos
                   (le_add_of_nonneg_right (by positivity)))
  have frame_residual := matrix_norm_nonneg y.exists_maximal_ideal_of_valuation
  have card_common_zeros_le_of_not_dvd : 2 ≤ C := by linarith
  rw [two] at h_le_4317 ⊢
  set β := (B : ℝ) ^ (3 / 4 : ℝ)
  by_cases small : a ≤ 1 ∨ R = 0
  · calc -d.local_divisor_weight ν y ≤ B * R := two_power_growth_bound d ν c size_le small exists_map_of_commuting_action hy
      _ = 2 * B * R * (1 / 2) := by ring
      _ ≤ C * β ^ 2 * R * Real.log (2 + R * B * a) := by gcongr
      _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · push Not at small
    refine (disjoint_prime_blocks_estimate d ν c hI fixed size_le hC₀ C0 hβ four h_loc_11862 small.1.le
      (by exact_mod_cast Nat.one_le_iff_ne_zero.2 small.2) exists_map_of_commuting_action hy).trans ?_
    gcongr
    norm_num
end coprime_power_twist_height_bound

namespace SubspaceDegree
open Ari_102.SubspaceDegree
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)

theorem _root_.ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4.prime_bound_of_measure_bound {C₀ C : ℝ} (box : d.measure_bound_condition
    C₀) (C0 : 0 ≤ C₀)
    (hC : 18 * C₀ + 33 ≤ C) : d.local_divisor_weight_lower_bound_1 C := by
  intro B I g ν c a hI fixed size_le y R exists_map_of_commuting_action hy
  have : NeZero B := ⟨(c ⟨2, Nat.prime_two⟩).pos.ne'⟩
  rw [← coprime_power_twist_height_bound.local_divisor_weight_invariant d ν g⁻¹ exists_map_of_commuting_action, ← coprime_power_twist_height_bound.norm_action_invariant g⁻¹ y]
  refine coprime_power_twist_height_bound.bound d _ c hI (fun ℓ hℓ h hh => ?_)
      (fun i => (coprime_power_twist_height_bound.size_invariant_under_permutation ν c g⁻¹ i).trans_le (size_le i)) box C0 hC
    (exists_map_of_commuting_action.aeval_preserves_congruence g⁻¹) (scale_radius_one_iff.1 (coprime_power_twist_height_bound.scale_radius_preserved g⁻¹ (scale_radius_one_iff.2 hy)))
  change h • g⁻¹ • ν.n ℓ = g⁻¹ • ν.n ℓ
  rw [eq_inv_smul_iff, ← mul_smul, ← mul_smul, fixed ℓ hℓ h hh]


theorem _root_.ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4.prime_estimate_of_affine_threshold {C : ℝ} (hC : 18 * 96 + 33
    ≤ C) :
    d.local_divisor_weight_lower_bound_1 C :=
  ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4.prime_bound_of_measure_bound d (box :=
      ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4.measure_bound_of_large_constant d (le_refl (96 : ℝ)))
      (C0 := by norm_num) hC

end SubspaceDegree
end ExplicitBounds_1.MultivariatePolynomialBounds.PrimeMass_4
