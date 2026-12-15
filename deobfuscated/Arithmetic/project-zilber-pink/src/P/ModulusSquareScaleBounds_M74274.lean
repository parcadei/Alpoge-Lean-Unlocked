module
public import P.UltrafilterScaleData_M14558

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped BigOperators
noncomputable section
namespace com_125.Field.Quantitative_1.GaloisOrbits_1
open com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem modulus_square_scale_bounds {w : FlatUltrafilterModel L} {c c' block_matrix_complexity_bound cH m : ℕ} {q₀ : Nat.Primes} (P : UltrafilterScaleData w c c' block_matrix_complexity_bound cH m q₀)
    (hc : 1 ≤ c) :
    1 ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ∧ 4 * ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ P.sc.T ∧
      ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ≤ P.sc.T ∧ Real.log (((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2) ≤ P.ℓ ∧
      ((q₀ : ℕ) : ℝ) ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 ∧ Real.exp (P.Lp * P.g.η) ≤ ((q₀ : ℕ) : ℝ) ∧
      (P.Lp : ℝ) * P.g.η ≤ P.ℓ ∧
      Real.exp (P.g.K * P.g.η) ≤ Real.exp (P.Lp * P.g.η) * Real.exp (P.Lp * P.g.η) ∧
      Real.exp (P.g.K * P.g.η) ≤ P.sc.T ∧ 4 * Real.log (m : ℝ) ≤ P.ℓ ∧ (m : ℝ) ≤ P.sc.T ∧
      (∀ n ≤ 2 * m, P.add_le_pow_add_succ n ≤ P.representation_mem_of_pair) ∧ 1 ≤ P.representation_mem_of_pair ∧
      (Fintype.card w.D : ℝ) * Real.log (P.representation_mem_of_pair : ℝ) ≤ P.sc.T ∧ 0 < P.N₀ ∧ P.N₀ ≤ P.representation_mem_of_pair ∧
      Real.log (P.N₀ : ℝ) ≤ m * P.ℓ ^ 2 ∧ P.g.η * m ≤ 1 ∧ (P.g.K : ℝ) * P.g.η ≤ 2 * P.ℓ ∧
      (Fintype.card w.D : ℝ) * (m * P.ℓ ^ 2) ≤ m * P.ℓ ^ 3 ∧ Real.log ((q₀ : ℕ) : ℝ) ≤ 2 * P.ℓ ∧
      0 ≤ w.extension_set_of_finset ∧ 16 * (4 * (c : ℝ)) * (4 + 2 * Real.log m) / m ≤ 200 * c * P.ℓ / m := by
  have par_101 : (2 : ℝ) ≤ m := P.two_le_level.trans P.ell_le_m
  have hm0 : (0 : ℝ) < m := by linarith only [par_101]
  have hη := P.g.inv_sq_pos
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have h_ne_zero_134 : (0 : ℝ) ≤ P.ℓ := by linarith [P.two_le_level]
  have h_loc_9470 : 0 < Fintype.card w.D := by
    rw [← Module.finrank_eq_card_basis w.b]; exact Module.finrank_pos
  set ℓ := P.ℓ with hℓ
  set T := P.sc.T with hT
  set vr := Real.exp (P.Lp * P.g.η) with h_loc_306
  set Z := ((q₀ : ℝ) * (m : ℝ) ^ 2) ^ 2 with int_109
  have adj_101 : 100 ≤ T := P.sc.hundred_le_thirtieth_power
  have hqm : (q₀ : ℝ) ≤ (q₀ : ℝ) * (m : ℝ) ^ 2 := le_mul_of_one_le_right (by linarith) (by nlinarith only [par_101])
  have h_loc_19606 : (q₀ : ℝ) ≤ Z := hqm.trans (le_self_pow₀ (by linarith) (by norm_num))
  have map_zeta_ratio : 1 ≤ Z := tangent_size_one_of_height_axioms.trans h_loc_19606
  have h_le_2025 : (4 * Z) ^ Fintype.card w.D ≤ T := P.modulus_bound_pow_card_le_time
  have h_le_3352 : 4 * Z ≤ T := (le_self_pow₀ (by linarith) h_loc_9470.ne').trans h_le_2025
  have hZT : Z ≤ T := by linarith only [h_le_3352, map_zeta_ratio]
  have h_loc_3903 : Real.log T ≤ ℓ := P.log_scale_le_2
  have h_loc_24871 : Real.log Z ≤ ℓ := (Real.log_le_log (by linarith) hZT).trans h_loc_3903
  have h_le_1148 : vr ≤ (q₀ : ℝ) := by
    have h := P.exp_eta_le_discounted_base
    have : (q₀ : ℝ) * (1 - 1 / T) ≤ q₀ := by
      have : 0 ≤ 1 / T := by positivity
      nlinarith only [this, tangent_size_one_of_height_axioms]
    linarith only [h, this]
  have h_loc_5586 : (P.Lp : ℝ) * P.g.η ≤ ℓ := by
    rw [← Real.log_exp ((P.Lp : ℝ) * P.g.η)]
    exact (Real.log_le_log (by positivity) (h_le_1148.trans (h_loc_19606.trans hZT))).trans h_loc_3903
  have h_le_6760 : Real.exp (P.g.K * P.g.η) ≤ vr * vr := by
    rw [h_loc_306, ← Real.exp_add]; apply Real.exp_le_exp.2
    have : (P.g.K : ℝ) ≤ 2 * P.Lp := by exact_mod_cast P.filtration_mono
    have := mul_le_mul_of_nonneg_right this hη.le
    linarith only [this]
  have h_loc_14315 : (q₀ : ℝ) * q₀ ≤ Z := by
    have : (q₀ : ℝ) * q₀ ≤ ((q₀ : ℝ) * (m : ℝ) ^ 2) * ((q₀ : ℝ) * (m : ℝ) ^ 2) :=
      mul_le_mul hqm hqm (by linarith) (by linarith)
    rw [int_109, sq]; exact this
  have h_le_363 : Real.exp (P.g.K * P.g.η) ≤ T := by
    have : vr * vr ≤ (q₀ : ℝ) * q₀ := mul_le_mul h_le_1148 h_le_1148 (by positivity) (by linarith)
    linarith only [h_le_6760, this, h_loc_14315, hZT]
  have h_loc_22389 : (m : ℝ) ^ 4 ≤ Z := by
    have e : (m : ℝ) ^ 2 ≤ (q₀ : ℝ) * (m : ℝ) ^ 2 := le_mul_of_one_le_left (by positivity) tangent_size_one_of_height_axioms
    have : (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 := by ring
    rw [this, int_109]; exact pow_le_pow_left₀ (by positivity) e 2
  have h_le_1907 : 4 * Real.log (m : ℝ) ≤ ℓ := by
    have := (Real.log_le_log (by positivity) h_loc_22389).trans h_loc_24871
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have h_le_4108 : (m : ℝ) ≤ T := by
    have : (m : ℝ) ≤ (m : ℝ) ^ 4 := le_self_pow₀ (by linarith) (by norm_num)
    linarith only [this, h_loc_22389, hZT]
  have h_loc_10214 : ∀ n ≤ 2 * m, P.add_le_pow_add_succ n ≤ P.representation_mem_of_pair := by
    intro n hn
    rw [P.eq_mul_factor, P.factor_eq_prime_prod, P.factor_eq_prime_prod]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (P.eqv_mono n hn)))
  have h_loc_24258 : 1 ≤ P.representation_mem_of_pair := by rw [P.eq_mul_factor]; exact P.sequence_pos _
  have h_loc_2951 : (Fintype.card w.D : ℝ) * Real.log (P.representation_mem_of_pair : ℝ) ≤ T :=
    (mul_le_mul_of_nonneg_left P.mul_log_base_le (by positivity)).trans P.card_mul_quadratic_weight_le_time
  have h_lt_289 : 0 < P.N₀ := by rw [P.modulus_eq_prod]; exact Finset.prod_pos fun Q _ => Q.2.pos
  have hN1 : (1 : ℝ) ≤ P.N₀ := by exact_mod_cast h_lt_289
  have h_le_2867 : P.N₀ ≤ P.representation_mem_of_pair := by
    have h := P.sequence_pos (2 * m)
    rw [P.eq_mul_factor, P.factor_eq_prime_prod]; rw [P.factor_eq_prime_prod] at h
    exact Nat.le_of_dvd h ⟨w.m0 * 2 ^ P.e (2 * m) * P.v₁, by ring⟩
  have h_ne_zero_180 : Real.log (P.N₀ : ℝ) ≤ m * ℓ ^ 2 :=
    (Real.log_le_log (by linarith only [hN1]) (by exact_mod_cast h_le_2867)).trans P.mul_log_base_le
  have h_mem_1331 : P.g.η * m ≤ 1 := by
    have := mul_le_mul_of_nonneg_right P.eta_le_inv hm0.le
    rwa [inv_mul_cancel₀ hm0.ne'] at this
  have h_loc_12435 : (P.g.K : ℝ) * P.g.η ≤ 2 * ℓ := by
    have h : (P.g.K : ℝ) ≤ 2 * P.Lp := by exact_mod_cast P.filtration_mono
    have := mul_le_mul_of_nonneg_right h hη.le
    linarith only [this, h_loc_5586]
  have h_le_1494 : (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ m * ℓ ^ 3 := by
    have hdl : (Fintype.card w.D : ℝ) ≤ ℓ := w.radial_contraction.finite_conjugates_of_integral_tuple.trans P.extension_set_le
    calc (Fintype.card w.D : ℝ) * (m * ℓ ^ 2) ≤ ℓ * (m * ℓ ^ 2) :=
          mul_le_mul_of_nonneg_right hdl (by positivity)
      _ = m * ℓ ^ 3 := by ring
  have hlq : Real.log ((q₀ : ℕ) : ℝ) ≤ 2 * ℓ := by
    have := (Real.log_le_log (by linarith only [tangent_size_one_of_height_axioms]) P.modulus_le_two_mul_pow).trans h_loc_3903
    linarith only [this, h_ne_zero_134]
  have h_loc_15926 : 0 ≤ w.extension_set_of_finset := by have := w.radial_contraction.hundred; linarith only [this]
  have hY : 16 * (4 * (c : ℝ)) * (4 + 2 * Real.log m) / m ≤ 200 * c * ℓ / m := by
    apply div_le_div_of_nonneg_right _ hm0.le
    have h : 4 + 2 * Real.log m ≤ 3 * ℓ := by linarith only [h_le_1907, P.two_le_level]
    have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 64 * c)
    nlinarith only [this, hc1, h_ne_zero_134]
  exact ⟨map_zeta_ratio, h_le_3352, hZT, h_loc_24871, h_loc_19606, h_le_1148, h_loc_5586, h_le_6760, h_le_363, h_le_1907, h_le_4108, h_loc_10214, h_loc_24258, h_loc_2951, h_lt_289, h_le_2867, h_ne_zero_180,
    h_mem_1331, h_loc_12435, h_le_1494, hlq, h_loc_15926, hY⟩

theorem flat_model_growth_bounds {w : FlatUltrafilterModel L} {c c' block_matrix_complexity_bound cH m : ℕ} {q₀ : Nat.Primes} (P : UltrafilterScaleData w c c' block_matrix_complexity_bound cH m q₀)
    (hc : 1 ≤ c) :
    (∀ n ≤ 2 * m, P.representation_mem_of_pair = P.add_le_pow_add_succ n * 2 ^ (P.e (2 * m) - P.e n)) ∧
      (∀ n ≤ 2 * m, Real.log (P.add_le_pow_add_succ n : ℝ) ≤ Real.log (P.N₀ : ℝ) +
        ((n : ℝ) + 1) * Real.log ((q₀ : ℕ) : ℝ) / (Fintype.card w.D : ℝ) + (2 * (block_matrix_complexity_bound : ℝ) + 3) * P.ℓ) ∧
      (∀ n ≤ 2 * m, 0 ≤ Real.log (P.add_le_pow_add_succ n : ℝ) ∧ Real.log (P.add_le_pow_add_succ n : ℝ) ≤ Real.log (P.representation_mem_of_pair : ℝ)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_loc_10214, -, -, h_lt_289, -⟩ := modulus_square_scale_bounds P hc
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ⟨Real.log_nonneg (by exact_mod_cast P.sequence_pos n),
    Real.log_le_log (by exact_mod_cast P.sequence_pos n) (by exact_mod_cast h_loc_10214 n hn)⟩⟩
  · rw [P.eq_mul_factor, P.factor_eq_prime_prod, P.factor_eq_prime_prod]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le (P.eqv_mono _ hn)
    rw [ht, Nat.add_sub_cancel_left, pow_add]; ring
  · have hN1 : (1 : ℝ) ≤ P.N₀ := by exact_mod_cast h_lt_289
    have h := P.sequence_pos n
    rw [P.factor_eq_prime_prod] at h
    have h_loc_24250 : 0 < w.m0 := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    have h_ne_zero_1212 : 0 < P.v₁ := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
    have h_lt_1247 : 0 < (w.m0 : ℝ) * 2 ^ P.e n * P.v₁ :=
      mul_pos (mul_pos (by exact_mod_cast h_loc_24250) (by positivity)) (by exact_mod_cast h_ne_zero_1212)
    rw [P.factor_eq_prime_prod]; push_cast
    rw [show (w.m0 : ℝ) * P.N₀ * 2 ^ P.e n * P.v₁ = P.N₀ * (w.m0 * 2 ^ P.e n * P.v₁) by ring,
      Real.log_mul (ne_of_gt (by linarith only [hN1])) h_lt_1247.ne']
    have := P.small_degree_bound _ hn
    linarith only [this]

end com_125.Field.Quantitative_1.GaloisOrbits_1
