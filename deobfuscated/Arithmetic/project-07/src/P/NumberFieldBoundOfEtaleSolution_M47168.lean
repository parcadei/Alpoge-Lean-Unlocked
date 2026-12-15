module
public import P.PrescribedLocalFactors_M01398
public import P.WeierstrassDegreeBound_M35681

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 NumberField Real Module

noncomputable def rounded_weierstrass_bound (A : ℕ → ℕ) (d D : ℕ) : ℕ :=
  max 20 ⌈weierstrass_bound_1 d D (1 + 1 / 100) (A d * (1 + log D))⌉₊

def number_field_weierstrass_hypothesis : Prop :=
  mod_prime_surjectivity_of_large_prime_1 → torsion_condition_of_mod_prime_surjectivity → ∀ A : ℕ → ℕ,
    (∀ d, EtaleSolution d (1 / 100) (A d)) →
    curve_bound_condition (rounded_weierstrass_bound A) ∧ uniform_level_bound_2 (rounded_weierstrass_bound A 1 1)

theorem number_field_bound_of_etale_solution {F : Type} [Field F] [NumberField F] {ε A : ℝ} (h : EtaleSolution (finrank ℚ F) ε A) :
    number_field_height_bound_with_two_constants F (1 + ε) (A * (1 + log |(discr F : ℝ)|)) :=
  fun x hx hx1 => h F rfl x hx hx1

theorem number_field_curve_reduction : number_field_weierstrass_hypothesis := by
  intro hU hF A hA
  have key : ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ), W.Δ ≠ 0 →
      weierstrass_curve_condition_1 W → p.Prime → rounded_weierstrass_bound A (finrank ℚ F) (discr F).natAbs < p →
      ¬ (p : ℤ) ∣ discr F → weierstrass_torsion_condition_1 W p := by
    intro F _ _ W p hΔ h_loc_15807 hp hB hD
    let σ : F →+* ℂ := (Classical.arbitrary (NumberField.InfinitePlace F)).embedding
    have h_le_6587 : 20 ≤ p := le_of_lt (lt_of_le_of_lt (le_max_left _ _) hB)
    have hD1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
      have : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero F)
      exact_mod_cast this
    have hcast : ((discr F).natAbs : ℝ) = |(discr F : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    refine hF F W p hΔ hp h_le_6587 hD
      (hU F (1 + 1 / 100) (A (finrank ℚ F) * (1 + log |(discr F : ℝ)|)) (by norm_num)
        (by norm_num) ?_ (number_field_bound_of_etale_solution (by exact_mod_cast hA (finrank ℚ F))) W σ p hΔ (h_loc_15807 σ) hp ?_)
    · have : 0 ≤ log |(discr F : ℝ)| := log_nonneg hD1
      positivity
    · have h1 := lt_of_le_of_lt (le_max_right _ _) hB
      rw [← hcast]
      exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast h1)
  refine ⟨fun F _ _ W p hΔ h_loc_15807 hp hB hD => key F W p hΔ h_loc_15807 hp hB hD, ?_⟩
  intro W p hΔ h_loc_15807 hp hB
  refine key ℚ W p hΔ h_loc_15807 hp ?_ ?_
  · simpa [Module.finrank_self, NumberField.discr_rat] using hB
  · rw [NumberField.discr_rat]
    exact fun h => hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)

end Corollaries_1
