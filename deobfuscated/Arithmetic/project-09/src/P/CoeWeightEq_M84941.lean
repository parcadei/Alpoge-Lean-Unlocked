module

public import P.ExistsRationalIntertwinerOfWeightVanis_M45816

@[expose] public section

open Filter
open scoped NNReal
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep

theorem coe_weight_eq {s : Sc} (h : 0 ≤ s.lam) (c : ℕ) : (s.exists_rational_intertwiner_of_weight_vanishing c : ℝ) = s.inu_100 c :=
  Real.coe_toNNReal _ (by unfold Sc.inu_100; positivity)

theorem inverse_scale_add_mul_pow {s : Sc} (h : 0 < s.lam) (a b : ℕ) : s.inu_100 (a + b) * s.lam ^ b = s.inu_100 a := by
  rw [Sc.inu_100, Sc.inu_100, pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ h.ne', one_pow, mul_one]

theorem twisted_pairing_le {s : Sc} (h : 0 ≤ s.lam) (ht : 1 ≤ s.t) : (nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam : ℝ) ≤ 2 * s.lam := by
  have η₁ : s.weight_pairing_of_twisted_conjugacy ≤ 1 := pow_le_one₀ (inv_nonneg.2 (zero_le_one.trans ht)) (inv_le_one_of_one_le₀ ht)
  rw [nonnegative_scale_3, Real.coe_toNNReal', max_le_iff, specialize_at_vanishing_parameter]
  exact ⟨by nlinarith, by positivity⟩

theorem eventually_scale_cutoff_bounds {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ r : ℕ, (r : ℝ) * s.exists_rational_intertwiner_of_weight_vanishing 16 ≤ s.lam ^ 4 →
    (r : ℝ) ≤ s.lam ^ 20 ∧ Real.log (2 * (s.scale_cutoff_1 C₀ + 1) * (2 * r)) ≤ s.lam ∧ 80 * (r : ℝ) ^ 3 ≤ s.scale_cutoff_1 C₀ + 1 ∧
      ∀ p : TupleClosureAxioms C₀ s.J, 16 * s.lam ^ 52 ≤ (p.1 : ℕ) ∧ 4 * (p.1 : ℕ) ≤ s.scale_cutoff_1 C₀ + 1 := by
  filter_upwards [eventually_le_scale_parameter 1, eventually_mul_pow_le_scale 80 60, eventually_mul_pow_le_scale 16 52, eventually_mul_pow_le_scale 8 20, eventually_le_scale 8, aeval_bind_of_aeval_eq (3 * C₀ + 1) 1]
    with s hl h₁ h₂ h₃ blo_104 exh_100 r hr
  have pos : 0 < s.lam := one_pos.trans_le hl
  have J₁ : 1 ≤ s.J := by linarith
  have count : (r : ℝ) ≤ s.lam ^ 20 := by
    have := mul_le_mul_of_nonneg_right hr (pow_nonneg pos.le 16)
    rwa [coe_weight_eq pos.le, mul_assoc, inverse_scale_add_mul_pow pos 0 16, Sc.inu_100, pow_zero, mul_one, ← pow_add] at this
  have low : s.J ^ (3 * C₀) ≤ s.scale_cutoff_1 C₀ + 1 := (Nat.lt_floor_add_one _).le
  have high : (s.scale_cutoff_1 C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
  have one : 1 ≤ s.J ^ (3 * C₀) := one_le_pow₀ J₁
  have self : ∀ k, k ≠ 0 → s.J ≤ s.J ^ k := fun k hk => le_self_pow₀ J₁ hk
  refine ⟨count, ?_, ?_, fun p => ⟨h₂.trans ((self C₀ (by omega)).trans p.2.1), ?_⟩⟩
  · have le : 2 * ((s.scale_cutoff_1 C₀ : ℝ) + 1) * (2 * r) ≤ s.J ^ (3 * C₀ + 1) :=
      calc 2 * ((s.scale_cutoff_1 C₀ : ℝ) + 1) * (2 * r) ≤ 2 * (2 * s.J ^ (3 * C₀)) * (2 * s.lam ^ 20) := by gcongr; linarith
        _ = s.J ^ (3 * C₀) * (8 * s.lam ^ 20) := by ring
        _ ≤ s.J ^ (3 * C₀) * s.J := by gcongr
        _ = s.J ^ (3 * C₀ + 1) := (pow_succ _ _).symm
    rcases r.eq_zero_or_pos with rfl | hr₀
    · simpa using pos.le
    refine (Real.log_le_log (by positivity) le).trans ?_
    rw [Real.log_pow]
    simpa [Sc.t] using exh_100
  · calc 80 * (r : ℝ) ^ 3 ≤ 80 * (s.lam ^ 20) ^ 3 := by gcongr
      _ = 80 * s.lam ^ 60 := by ring
      _ ≤ s.scale_cutoff_1 C₀ + 1 := h₁.trans ((self _ (by omega)).trans low)
  · have : 4 * ((p.1 : ℕ) : ℝ) ≤ s.scale_cutoff_1 C₀ + 1 :=
      calc 4 * ((p.1 : ℕ) : ℝ) ≤ 8 * s.J ^ C₀ := by linarith [p.2.2]
        _ ≤ s.J ^ (2 * C₀) * s.J ^ C₀ := by gcongr; exact blo_104.trans (self _ (by omega))
        _ = s.J ^ (3 * C₀) := by ring
        _ ≤ s.scale_cutoff_1 C₀ + 1 := low
    exact_mod_cast this

end Ari_102.PrimeLocalAnalysis.SiegelGeneratorStep
