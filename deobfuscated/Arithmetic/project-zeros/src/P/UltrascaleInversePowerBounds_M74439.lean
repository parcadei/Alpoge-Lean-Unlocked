module

public import P.GaloisApproximationFamily_M41934

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace com_125
open Ari_102

variable {w : FlatUltrafilterModel} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → ValuativeRankOneBounds g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.InvariantPairApproximation sc (q α) (S α).concatenate_intervals} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

theorem ultrascale_inverse_power_bounds (ST : GaloisApproximationFamily w sc g S hi q J P s cS) (hq : ∀ α, Real.log (q α) ≤ sc.T) :
    4 * (sc.T ^ 40)⁻¹ ≤ 1 / 4 ∧ 1 / (ST.h : ℝ) ≤ 4 * (sc.T ^ 40)⁻¹ ∧ 2 / (ST.h : ℝ) ≤ 4 * (sc.T ^ 40)⁻¹ ∧
      (∀ α, Real.log (Fintype.card (ZMod (ST.h * ST.D α))) ≤ ST.ultrascale.T) ∧
      ∀ α (d : ZMod (ST.h * ST.D α)), |(((-((P : ℤ) * (d.val : ℤ))) : ℤ) : ℝ)| ≤ 4 * (sc.T ^ 40)⁻¹ * q α := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : 1 ≤ sc.T := by linarith
  have h_loc_11711 : 0 < sc.T ^ 40 := pow_pos adj_101 40
  have hh : sc.T ^ 40 ≤ (ST.h : ℝ) := ST.scale_pow_le_2
  have hinv : (ST.h : ℝ)⁻¹ ≤ (sc.T ^ 40)⁻¹ := inv_anti₀ h_loc_11711 hh
  have h_loc_2861 : 0 ≤ (sc.T ^ 40)⁻¹ := inv_nonneg.mpr h_loc_11711.le
  have hP : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast P.prop.one_lt.le
  have h_loc_6554 : (sc.T ^ 40)⁻¹ * sc.T ^ 41 = sc.T := by
    rw [show sc.T ^ 41 = sc.T ^ 40 * sc.T by ring, ← mul_assoc, inv_mul_cancel₀ h_loc_11711.ne', one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h_lt_382 : (16 : ℝ) ≤ sc.T ^ 40 :=
      calc (16 : ℝ) ≤ sc.T := by linarith
        _ ≤ sc.T ^ 40 := le_self_pow₀ pol_110 (by norm_num)
    have : (sc.T ^ 40)⁻¹ ≤ (16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h_lt_382
    linarith
  · rw [one_div]; linarith
  · rw [div_eq_mul_inv]; linarith
  · intro α
    rw [ZMod.card, ST.doubled_scale_spec.2.2.2.2]
    have hpos : (0 : ℝ) < ((ST.h * ST.D α : ℕ) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (ST.h * ST.D α))
    have hle : ((ST.h * ST.D α : ℕ) : ℝ) ≤ (q α : ℝ) := by
      have h1 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ pol_110
      have h2 : (0 : ℝ) ≤ (ST.h : ℝ) * ST.D α := by positivity
      calc ((ST.h * ST.D α : ℕ) : ℝ) = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by push_cast; ring
        _ ≤ (P : ℝ) * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 := by gcongr
        _ = (P : ℝ) * ST.h * ST.D α * sc.T ^ 41 := by ring
        _ ≤ q α := ST.scale_mul_degree_le α
    have exh_100 : Real.log ((ST.h * ST.D α : ℕ) : ℝ) ≤ Real.log (q α) := Real.log_le_log hpos hle
    linarith [hq α]
  · intro α d
    have wed_100 : (d.val : ℝ) ≤ (ST.h : ℝ) * ST.D α := by
      have := (ZMod.val_lt d).le
      exact_mod_cast this
    have hX : (0 : ℝ) ≤ (P : ℝ) * ST.h * ST.D α := by positivity
    push_cast
    rw [abs_neg, abs_of_nonneg (by positivity)]
    calc (P : ℝ) * (d.val : ℝ) ≤ (P : ℝ) * ((ST.h : ℝ) * ST.D α) := by gcongr
      _ = (P : ℝ) * ST.h * ST.D α := by ring
      _ ≤ 4 * sc.T * ((P : ℝ) * ST.h * ST.D α) := by nlinarith
      _ = 4 * (sc.T ^ 40)⁻¹ * ((P : ℝ) * ST.h * ST.D α * sc.T ^ 41) := by
        rw [show 4 * (sc.T ^ 40)⁻¹ * ((P : ℝ) * ST.h * ST.D α * sc.T ^ 41) =
          4 * ((P : ℝ) * ST.h * ST.D α) * ((sc.T ^ 40)⁻¹ * sc.T ^ 41) by ring, h_loc_6554]
        ring
      _ ≤ 4 * (sc.T ^ 40)⁻¹ * q α := by gcongr; exact ST.scale_mul_degree_le α

end com_125
