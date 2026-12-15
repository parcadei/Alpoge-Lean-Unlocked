module
public import P.DistLeOfRareResidueError_M33057
public import P.IntegralZeroSetBounds_M47483
public import P.ExistsMaximalIdealOfValuation_M89781

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem filtration_level_lower_estimate (w : FlatUltrafilterModel L) {k : ℕ} (hk : 1 ≤ k) (E : w.IntegralUnimodularLifts k)
    (h₀ : E.uniform_polynomial_criterion (0, 1)) {u : w.W.M.F} {R : ℝ} {ρ : ℕ} (hρ : 1 ≤ ρ) (transform_polynomial_pair : w.type_a_weight_parity_condition u) (hu : filtration_level_condition u R)
    (hlo : ∀ v a, (u.represents_ultralimit_scalar_action (-(ρ : ℝ))).step a ≤ (E.z v).step a)
    (hhi : ∀ v a, (E.z v).step a ≤ (u.represents_ultralimit_scalar_action (ρ : ℝ)).step a) :
    w.height_1 (E.exi_113 (0, 1)) ≤ ∑ v, w.height_1 (E.z v) + w.extension_set_of_finset * ((k : ℝ) * ρ) ^ 2 * Real.log (2 * E.H) +
      w.extension_set_of_finset * k * (R + 4 * ρ) * Real.log (24 * k * ρ) := by
  classical
  have hlo_118 : 0 ≤ R := by
    by_contra hneg
    push_neg at hneg
    have h1 : u.step (-R) = ⊥ := hu.2 (-R) (by linarith)
    have denominator_mul_height_le_prod : (⊤ : w.W.M.Sub Unit) = ⊥ := hu.1.symm.trans h1
    have hm1 := w.W.mass
    simp only [Fin_101.paired_integrals_eq_diagonal, paired_integrals_eq_diagonal, denominator_mul_height_le_prod, CompleteValuedLattice.val_bot, Fin_101.bottom_weight_eq_zero] at hm1
    norm_num at hm1
  have h_le_5827 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have h_lt_505 : (0 : ℝ) < ρ := by linarith
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_loc_15926 : (0 : ℝ) ≤ w.extension_set_of_finset := by linarith [w.radial_contraction.hundred]
  set c : ℕ := ⌈R / ρ⌉₊ with hc
  have hcR : R ≤ (c : ℝ) * ρ := by
    have := Nat.le_ceil (R / ρ)
    rw [div_le_iff₀ h_lt_505] at this
    linarith
  have h_loc_5053 : (c : ℝ) * ρ < R + ρ := by
    have := Nat.ceil_lt_add_one (div_nonneg hlo_118 h_lt_505.le)
    have h2 : (c : ℝ) < R / ρ + 1 := this
    have h3 : (c : ℝ) * ρ < (R / ρ + 1) * ρ := mul_lt_mul_of_pos_right h2 h_lt_505
    rwa [add_mul, div_mul_cancel₀ R h_lt_505.ne', one_mul] at h3
  have hW : w.WeightedSublatticeFiltration E (fun _ => ρ) (fun j : ℤ => u.step ((j : ℝ) * ρ)) :=
    { anti := fun i j hij => u.anti (by
        have : (i : ℝ) ≤ j := by exact_mod_cast hij
        exact mul_le_mul_of_nonneg_right this h_lt_505.le)
      word := fun j => transform_polynomial_pair.2 _
      pos := fun _ => hρ
      le := fun v j => by
        have h := hlo v ((j : ℝ) * ρ)
        simp only [Mri_100.shift_step] at h
        have e : ((j + 1 : ℤ) : ℝ) * (ρ : ℝ) = (j : ℝ) * ρ - -(ρ : ℝ) := by push_cast; ring
        simpa only [e] using h
      ge := fun v j => by
        have h := hhi v ((j : ℝ) * ρ)
        simp only [Mri_100.shift_step] at h
        have e : ((j - 1 : ℤ) : ℝ) * (ρ : ℝ) = (j : ℝ) * ρ - (ρ : ℝ) := by push_cast; ring
        simpa only [e] using h }
  have hm : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) ((c + 1) * (fun _ : Fin k => ρ) v) := by
    intro v
    refine ⟨(E.int v).1, ?_, ?_⟩
    · apply top_unique
      have h := hlo v (-(((c + 1) * ρ : ℕ) : ℝ))
      simp only [Mri_100.shift_step] at h
      refine le_trans ?_ h
      rw [← hu.1]
      apply u.anti
      push_cast
      nlinarith
    · apply le_bot_iff.mp
      have h := hhi v ((((c + 1) * ρ : ℕ) : ℝ) + 1)
      simp only [Mri_100.shift_step] at h
      refine le_trans h (le_of_eq (hu.2 _ ?_))
      push_cast
      nlinarith
  have key := w.radial_contraction.theta_subobject E hk h₀ (fun _ => ρ) (fun j : ℤ => u.step ((j : ℝ) * ρ)) hW (c + 1) hm
  have hsum : ((∑ _v : Fin k, ρ : ℕ) : ℝ) = (k : ℝ) * ρ := by
    simp [Finset.sum_const, Finset.card_univ]
  simp only [hsum] at key
  refine key.trans ?_
  have hL : 0 ≤ Real.log (24 * k * ρ) := Real.log_nonneg (by nlinarith)
  have exh_100 : Real.log (24 * ((k : ℝ) * ρ)) = Real.log (24 * k * ρ) := by ring_nf
  rw [exh_100]
  have h_loc_3471 : ((c + 1 : ℕ) + 2 : ℝ) * ((k : ℝ) * ρ) ≤ (k : ℝ) * (R + 4 * ρ) := by
    push_cast
    nlinarith
  have h3 : w.extension_set_of_finset * (((c + 1 : ℕ) : ℝ) + 2) * ((k : ℝ) * ρ) * Real.log (24 * k * ρ) ≤
      w.extension_set_of_finset * k * (R + 4 * ρ) * Real.log (24 * k * ρ) := by
    calc w.extension_set_of_finset * (((c + 1 : ℕ) : ℝ) + 2) * ((k : ℝ) * ρ) * Real.log (24 * k * ρ)
        = w.extension_set_of_finset * (((((c + 1 : ℕ) : ℝ) + 2) * ((k : ℝ) * ρ)) * Real.log (24 * k * ρ)) := by ring
      _ ≤ w.extension_set_of_finset * (((k : ℝ) * (R + 4 * ρ)) * Real.log (24 * k * ρ)) := by gcongr
      _ = w.extension_set_of_finset * k * (R + 4 * ρ) * Real.log (24 * k * ρ) := by ring
  linarith

end com_125.Field.Quantitative_1
