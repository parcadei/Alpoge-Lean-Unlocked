module

public import P.ExistsRationalIntertwinerOfWeightVanis_M91245

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (TupleClosureAxioms valuation_bound_of_canonical_data eventually_mul_pow_le_scale eventually_le_scale exists_smaller_range_sequence aeval_bind_of_aeval_eq)
export _root_.Ari_102.PrimeLocalAnalysis (eventually_le_scale_parameter)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Sc
export _root_.Ari_102.PrimeLocalAnalysis.Sc (t inu_100)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Sc
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter
open scoped NNReal
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis

theorem coe_weight_eq {s : Sc} (h : 0 ≤ s.lam) (c : ℕ) : (s.exists_rational_intertwiner_of_weight_vanishing c : ℝ) = s.inu_100 c :=
  Real.coe_toNNReal _ (pow_nonneg (inv_nonneg.2 h) c)

theorem inverse_scale_add_mul_pow {s : Sc} (h : 0 < s.lam) (a b : ℕ) :
    s.inu_100 (a + b) * s.lam ^ b = s.inu_100 a := by
  rw [Sc.inu_100, Sc.inu_100, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ h.ne', one_pow, mul_one]

theorem twisted_pairing_le {s : Sc} (h : 0 ≤ s.lam) (ht : 1 ≤ s.t) :
    (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam : ℝ) ≤ 2 * s.lam := by
  have e : s.weight_pairing_of_twisted_conjugacy ≤ 1 := pow_le_one₀ (inv_nonneg.2 (by unfold Sc.t at ht; linarith))
    (inv_le_one_of_one_le₀ ht)
  rw [nonnegative_scale_3, Real.coe_toNNReal', specialize_at_vanishing_parameter]
  exact max_le (by nlinarith) (by linarith)

theorem eventually_scale_cutoff_bounds {C₀ : ℕ} (h₀ : 10 ≤ C₀) :
    ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ r : ℕ, (r : ℝ) * s.exists_rational_intertwiner_of_weight_vanishing 16 ≤ s.lam ^ 4 →
      (r : ℝ) ≤ s.lam ^ 20 ∧ Real.log (2 * (s.scale_cutoff_1 C₀ + 1) * (2 * r)) ≤ s.lam ∧
      80 * (r : ℝ) ^ 3 ≤ s.scale_cutoff_1 C₀ + 1 ∧
      ∀ p : TupleClosureAxioms C₀ s.J, 16 * s.lam ^ 52 ≤ (p.1 : ℕ) ∧
        4 * (p.1 : ℕ) ≤ s.scale_cutoff_1 C₀ + 1 := by
  filter_upwards [eventually_le_scale_parameter 1, eventually_le_scale 8, exists_smaller_range_sequence 60, eventually_mul_pow_le_scale 80 60, eventually_mul_pow_le_scale 16 52,
    aeval_bind_of_aeval_eq (3 * C₀ + 2) 1] with s hl blo_104 hA h80 h_lt_382 exh_100 r hr
  have lp : 0 < s.lam := one_pos.trans_le hl
  have e : s.inu_100 16 * s.lam ^ 16 = 1 := inverse_scale_add_mul_pow lp 0 16
  rw [coe_weight_eq lp.le] at hr
  have h_loc_12291 : (r : ℝ) ≤ s.lam ^ 20 := by
    have := mul_le_mul_of_nonneg_right hr (pow_nonneg lp.le 16)
    rwa [mul_assoc, e, mul_one, ← pow_add] at this
  have h_le_3850 : s.lam ^ 20 ≤ s.J := (pow_le_pow_right₀ hl (by norm_num)).trans hA.2.2
  have weight_valuation_condition_2 : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have continuous_derivative_bound_3 : s.J ^ C₀ * 8 ≤ s.J ^ (3 * C₀) := by
    rw [show 3 * C₀ = C₀ + 2 * C₀ by ring, pow_add]
    exact mul_le_mul_of_nonneg_left (blo_104.trans (le_self_pow₀ (by linarith) (by omega)))
      (by positivity)
  have S1 : (s.scale_cutoff_1 C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
  have paired_coordinate_locus_1 : s.J ^ (3 * C₀) < s.scale_cutoff_1 C₀ + 1 := Nat.lt_floor_add_one _
  refine ⟨h_loc_12291, ?_, ?_, fun p => ⟨by linarith [p.2.1], ?_⟩⟩
  · rcases r.eq_zero_or_pos with rfl | exists_finite_level_representatives
    · simpa using lp.le
    have x : 2 * ((s.scale_cutoff_1 C₀ : ℝ) + 1) * (2 * r) ≤ s.J ^ (3 * C₀ + 2) := by
      have first_variable_not_mem_ideal : 0 ≤ s.J ^ (3 * C₀) := by positivity
      rw [pow_add, pow_two]
      calc _ ≤ 2 * (2 * s.J ^ (3 * C₀)) * (2 * s.J) := by gcongr <;> linarith
        _ ≤ _ := by
          nlinarith [mul_nonneg (mul_nonneg first_variable_not_mem_ideal (by linarith : (0 : ℝ) ≤ s.J)) (sub_nonneg.2 blo_104)]
    refine (Real.log_le_log (by positivity) x).trans ?_
    rw [Real.log_pow]; push_cast; simpa [Sc.t] using exh_100
  · nlinarith [pow_le_pow_left₀ r.cast_nonneg h_loc_12291 3]
  · refine Nat.le_succ_of_le (Nat.le_floor ?_)
    push_cast; linarith [p.2.2]

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep
