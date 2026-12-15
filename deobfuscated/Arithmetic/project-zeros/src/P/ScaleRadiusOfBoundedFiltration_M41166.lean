module
public import P.ExistsThresholdForLogBound_M45441
import P.WeightedSumOnCountFibre_M95182

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace coprime_power_twist_height_bound

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (ν : A.LocalDivisorSpaces) {B : ℕ} (c : Nat.Primes →
    Fin B) {a : ℝ} {y : A.M.F}

end coprime_power_twist_height_bound

namespace SubspaceDegree
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)

section Helpers
variable (ν : A.LocalDivisorSpaces) {B : ℕ} (c : Nat.Primes → Fin B) {a : ℝ} {y : A.M.F}

private theorem quadratic_error_le_linear {B β a ϱ ε t Λ : ℝ} (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (ha : 0 < a)
    (h_loc_1054 : 0 < ϱ) (hε : 0 ≤ ε) (hΛ : Λ = 2 * β * a / ϱ) (ht : t ^ 2 ≤ B * (2 * a / Λ + 8 * √(ε /
             Λ)) ^ 2) :
    Λ / 2 * ϱ ^ 2 + ε + B * a * t ≤ 3 * β * a * ϱ + 9 * β ^ 2 * ε := by
  have h_ne_zero_720 : 0 < β := by linarith
  have h_loc_11639 : 0 < Λ := by
    rw [hΛ]
    positivity
  set s := √(ε / Λ)
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have s2 : s ^ 2 = ε * ϱ / (2 * β * a) := by
    rw [Real.sq_sqrt (by positivity), hΛ]
    field_simp
  have e1 : Λ / 2 * ϱ ^ 2 = β * a * ϱ := by
    rw [hΛ]
    field_simp
  have e2 : 2 * a / Λ = ϱ / β := by
    rw [hΛ]
    field_simp
  rw [e2] at ht
  have differential_growth_estimate : B * t ≤ β ^ 2 * (ϱ / β + 8 * s) := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    calc (B * t) ^ 2 = B ^ 2 * t ^ 2 := by ring
      _ ≤ B ^ 2 * (B * (ϱ / β + 8 * s) ^ 2) := by gcongr
      _ = (β ^ 2 * (ϱ / β + 8 * s)) ^ 2 := by
        rw [mul_pow, ← pow_mul, hB]
        ring
  have am : 8 * β ^ 2 * a * s ≤ β * a * ϱ + 8 * β ^ 2 * ε := by
    refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
    have e : (8 * β ^ 2 * a * s) ^ 2 = 32 * (β * a * ϱ) * (β ^ 2 * ε) := by
      rw [mul_pow, s2]
      field_simp
      ring
    rw [e]
    nlinarith [sq_nonneg (β * a * ϱ - 8 * (β ^ 2 * ε))]
  have spe_100 : a * (β ^ 2 * (ϱ / β + 8 * s)) = β * a * ϱ + 8 * β ^ 2 * a * s := by field_simp
  have := mul_le_mul_of_nonneg_left differential_growth_estimate ha.le
  have := le_mul_of_one_le_left hε (one_le_pow₀ (n := 2) hβ)
  linarith

private theorem scale_radius_one_div {R : ℝ} {N : ℕ} (hN : 0 < N) (hy : scale_radius_condition_1 y 1 R) : scale_radius_condition_1 y (1 / N) R := by
  refine ⟨fun b => ?_, hy.2⟩
  have is_compatible_lie_extension : (0 : ℝ) < N := Nat.cast_pos.2 hN
  rw [show b / (1 / (N : ℝ)) = b * N by field_simp]
  have h1 : b ≤ 1 / (N : ℝ) * (⌈b * N⌉ : ℝ) := by
    rw [one_div_mul_eq_div, le_div_iff₀ is_compatible_lie_extension]
    exact Int.le_ceil _
  have h2 : 1 / (N : ℝ) * (⌈b * N⌉ : ℝ) ≤ (⌈b⌉ : ℝ) := by
    rw [one_div_mul_eq_div, div_le_iff₀ is_compatible_lie_extension]
    have : ⌈b * N⌉ ≤ ⌈b⌉ * (N : ℤ) :=
      Int.ceil_le.2 (by push_cast; exact mul_le_mul_of_nonneg_right (Int.le_ceil b) is_compatible_lie_extension.le)
    exact_mod_cast this
  have hb : y.step b = y.step ⌈b⌉ := by simpa using hy.1 b
  exact le_antisymm (hb.le.trans (y.anti h2)) (y.anti h1)

private theorem disjoint_prime_blocks_estimate [NeZero B] {I : Fin B →
    Finset prime_measure_index} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (hs : ∀ i,
        coprime_power_twist_height_bound.size ν c i ≤ a)
    {C₀ β : ℝ} (hC₀ : d.measure_bound_condition C₀) (C0 : 0 ≤ C₀) (hβ : 1 ≤ β) (hB : β ^ 4 = B ^ 3) (h_loc_11862 : β ≤
        B) (ha : 1 < a)
    {R : ℕ} (hR : (1 : ℝ) ≤ R) (exists_map_of_commuting_action : A.type_a_weight_parity_condition y) (hy : scale_radius_condition_1 y 1 R) :
    -d.local_divisor_weight ν y ≤ 3 * β * a * isi_100 y.exists_maximal_ideal_of_valuation + (18 * C₀ + 33) * β ^ 2 * R * Real.log (2 + R * B * a) := by
  have vector_submodule_of_matrix : (1 : ℝ) ≤ B := Nat.one_le_cast.2 (Nat.pos_of_ne_zero (NeZero.ne B))
  set L := Real.log (2 + R * B * a)
  set n := isi_100 y.exists_maximal_ideal_of_valuation
  have n0 : 0 ≤ n := matrix_norm_nonneg _
  have x1 : 1 ≤ (R : ℝ) * B * a := by nlinarith [one_le_mul_of_one_le_of_one_le hR vector_submodule_of_matrix]
  have hL : 1 / 2 ≤ L := by
    have := Real.log_le_log two_pos (show (2 : ℝ) ≤ 2 + R * B * a by linarith)
    linarith [Real.log_two_gt_d9]
  set N := ⌈2 * (B : ℝ) * a ^ 2⌉₊
  have N2 : 2 * (B : ℝ) * a ^ 2 ≤ N := Nat.le_ceil _
  have integral_block_form : (N : ℝ) ≤ 3 * B * a ^ 2 := by
    have := Nat.ceil_lt_add_one (show 0 ≤ 2 * (B : ℝ) * a ^ 2 by positivity)
    nlinarith
  have is_compatible_lie_extension : (0 : ℝ) < N := by nlinarith
  have hN : 0 < N := Nat.cast_pos.1 is_compatible_lie_extension
  have exh_100 : Real.log (2 * R * N) ≤ 4 * L := by
    have key : 2 * R * N ≤ (2 + R * B * a) ^ 4 := by
      calc 2 * R * N ≤ 2 * R * (3 * B * a ^ 2) := by gcongr
        _ ≤ 6 * (R * B * a) ^ 2 := by nlinarith [one_le_mul_of_one_le_of_one_le hR vector_submodule_of_matrix]
        _ ≤ (2 + R * B * a) ^ 4 := by nlinarith [sq_nonneg (R * B * a), sq_nonneg (R * B * a - 2)]
    calc _ ≤ Real.log ((2 + R * B * a) ^ 4) := Real.log_le_log (by positivity) key
      _ = 4 * L := by
        rw [Real.log_pow]
        norm_num
        rfl
  set ϱ := n + 1 / a with h_loc_1054
  have h_loc_21346 : a * ϱ = a * n + 1 := by
    rw [h_loc_1054]
    field_simp
  have h_lt_242 : 0 < ϱ := by positivity
  set Λ := 2 * β * a / ϱ with hΛ
  have h_loc_11639 : 0 < Λ := by positivity
  have h_loc_3345 : Λ ≤ N := by
    have : Λ ≤ 2 * β * a * a := by
      have : 1 ≤ a * ϱ := by
        rw [h_loc_21346]
        nlinarith
      rw [hΛ, div_le_iff₀ h_lt_242]
      nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * β * a)]
    nlinarith [mul_le_mul_of_nonneg_right h_loc_11862 (sq_nonneg a)]
  set ε := (2 * C₀ + 3) * R * L
  have h_loc_19327 : 0 < L := by linarith
  have ε0 : 0 < ε := by positivity
  have e : ((R * N : ℕ) : ℝ) * (1 / N) = R := by
    push_cast
    field_simp
  obtain ⟨t, ht, hD⟩ := coprime_power_twist_height_bound.exists_lipschitz_remainder (r := R *
      N) d ν c hI fixed hs hC₀ (by positivity : (0 : ℝ) < 1 / N)
    h_loc_11639 ε0 (by rw [e, div_le_iff₀ is_compatible_lie_extension]; nlinarith)
    (by
      rw [e, show 2 * (R : ℝ) / (1 / N) = 2 * R * N by field_simp]
      have := mul_le_mul_of_nonneg_left exh_100 (mul_nonneg C0 (by linarith : (0 : ℝ) ≤ R))
      have : Λ * (1 / N) ≤ 1 := by
        rw [mul_one_div, div_le_one is_compatible_lie_extension]
        exact h_loc_3345
      nlinarith)
    (by rw [e]; exact ⟨exists_map_of_commuting_action, scale_radius_one_div hN hy⟩)
  have hc := quadratic_error_le_linear hβ hB (by linarith) h_lt_242 ε0.le hΛ ht
  have : Λ / 2 * n ^ 2 ≤ Λ / 2 * ϱ ^ 2 := by
    gcongr
    have := one_div_pos.2 (by linarith : 0 < a)
    linarith
  have : β * (a * ϱ) = β * a * n + β := by
    rw [h_loc_21346]
    ring
  have h_le_2799 : 1 ≤ 2 * R * L := by
    have := mul_le_mul hR hL (by norm_num) (by linarith)
    linarith
  have : β ≤ β ^ 2 * (2 * R * L) :=
    (le_self_pow₀ hβ two_ne_zero).trans (le_mul_of_one_le_right (sq_nonneg β) h_le_2799)
  linarith

private theorem bound {I : Fin B → Finset prime_measure_index} (hI : Pairwise fun i j => Disjoint (I i) (I j))
    (fixed : ∀ ℓ ∈ ν.supp, ∀ h ∈ trace_span_of_paired_scalars (exists_integral_tuple_of_valuation_bound (I (c ℓ))), h • ν.n ℓ = ν.n ℓ) (hs : ∀ i,
        coprime_power_twist_height_bound.size ν c i ≤ a)
    {C₀ C : ℝ} (hC₀ : d.measure_bound_condition C₀) (C0 : 0 ≤ C₀) (hC : 18 * C₀ + 33 ≤ C) {R : ℕ} (exists_map_of_commuting_action : A.type_a_weight_parity_condition y)
    (hy : scale_radius_condition_1 y 1 R) : -d.local_divisor_weight ν y ≤
      5 * (B : ℝ) ^ (3 / 4 : ℝ) * a * isi_100 y.exists_maximal_ideal_of_valuation + C * (B : ℝ) ^ (3 / 2 : ℝ) * R * Real.log (2 + R *
          B * a) := by
  have constantZero_1 : 0 < B := Nat.pos_of_ne_zero fun h => by
    subst h
    exact (c ⟨2, Nat.prime_two⟩).elim0
  have : NeZero B := ⟨constantZero_1.ne'⟩
  have vector_submodule_of_matrix : (1 : ℝ) ≤ B := Nat.one_le_cast.2 constantZero_1
  have a0 : 0 ≤ a := (coprime_power_twist_height_bound.log_bound_add_nonneg ν c ⟨0, constantZero_1⟩).trans (hs _)
  have e2 : (B : ℝ) ^ (3 / 2 : ℝ) = ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have finite_prime_condition_of_max_valuation_diff : ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 4 = (B : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    norm_num
  have h_le_6287 : 1 ≤ (B : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow vector_submodule_of_matrix (by norm_num)
  have h_loc_11862 : (B : ℝ) ^ (3 / 4 : ℝ) ≤ B := Real.rpow_le_self_of_one_le vector_submodule_of_matrix (by norm_num)
  have h_le_4317 : (B : ℝ) ≤ ((B : ℝ) ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [← e2]
    exact Real.self_le_rpow_of_one_le vector_submodule_of_matrix (by norm_num)
  rw [e2]
  generalize (B : ℝ) ^ (3 / 4 : ℝ) = β at finite_prime_condition_of_max_valuation_diff h_le_6287 h_loc_11862 h_le_4317 ⊢
  have n0 : 0 ≤ isi_100 y.exists_maximal_ideal_of_valuation := matrix_norm_nonneg _
  have L : 1 / 2 ≤ Real.log (2 + R * B * a) := by
    have : 0 ≤ (R : ℝ) * B * a := by positivity
    linarith [Real.log_le_log two_pos (show (2 : ℝ) ≤ 2 + R * B * a by linarith),
        Real.log_two_gt_d9]
  have local_pair_relation : (0 : ℝ) ≤ R := R.cast_nonneg
  have P0 : 0 ≤ β ^ 2 * R * Real.log (2 + R * B * a) := by positivity
  by_cases small : a ≤ 1 ∨ R = 0
  ·
    have hp := coprime_power_twist_height_bound.neg_local_divisor_weight_le d ν c hs .univ exists_map_of_commuting_action
    rw [coprime_power_twist_height_bound.filtered_generator_evaluation] at hp
    have nR : isi_100 y.exists_maximal_ideal_of_valuation ≤ R := coprime_power_twist_height_bound.norm_le_of_filtration (coprime_power_twist_height_bound.pairing_singleton_eq_integral A) R.cast_nonneg hy
    have ana_103 : a * isi_100 y.exists_maximal_ideal_of_valuation ≤ R := by
      rcases small with h | h
      · nlinarith
      · subst h
        push_cast at nR ⊢
        nlinarith
    have := mul_le_mul h_le_4317 ana_103 (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_left (show 1 ≤ C * Real.log (2 + R * B * a) by nlinarith) (show 0 ≤
        β ^ 2 * R by positivity)
    have : 0 ≤ β * a * isi_100 y.exists_maximal_ideal_of_valuation := by positivity
    nlinarith
  · push Not at small
    have := disjoint_prime_blocks_estimate d ν c hI fixed hs hC₀ C0 h_le_6287 finite_prime_condition_of_max_valuation_diff h_loc_11862 small.1 (Nat.one_le_cast.2
        (Nat.pos_of_ne_zero small.2)) exists_map_of_commuting_action hy
    have := mul_le_mul_of_nonneg_right hC P0
    have : 0 ≤ β * a * isi_100 y.exists_maximal_ideal_of_valuation := by positivity
    nlinarith

end Helpers

theorem eventually_prime_set_condition : ∀ᶠ C in atTop, d.local_divisor_weight_lower_bound_1 C := by
  obtain ⟨C₀, hC₀, C0⟩ := (d.exists_threshold_for_log_bound.and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (18 * C₀ + 33)] with C hC B I g ν c a hI fixed hs y R exists_map_of_commuting_action hy
  rw [← coprime_power_twist_height_bound.local_divisor_weight_invariant d ν g⁻¹ exists_map_of_commuting_action, ← coprime_power_twist_height_bound.norm_action_invariant g⁻¹ y]
  refine bound d (coprime_power_twist_height_bound.move ν g⁻¹) c hI (fun ℓ hℓ h hh => ?_)
    (fun i => (coprime_power_twist_height_bound.size_invariant_under_permutation ν c g⁻¹ i).trans_le (hs i)) hC₀ C0 hC (exists_map_of_commuting_action.aeval_preserves_congruence g⁻¹)
    (coprime_power_twist_height_bound.scale_radius_preserved g⁻¹ (scale_radius_one_iff.2 hy))
  change h • g⁻¹ • ν.n ℓ = g⁻¹ • ν.n ℓ
  conv_rhs => rw [← fixed ℓ hℓ h hh]
  rw [smul_smul, smul_smul]
  congr 1
  group

end SubspaceDegree
end Ari_102
