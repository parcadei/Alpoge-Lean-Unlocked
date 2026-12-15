module

public import P.ResidueCellEstimate_M85243
public import P.CombineResidueFamilies_M10520
public import P.ExistsUniformWeightPowerBound_M38826
public import P.ExistsIterateCloseToConstant_M47972

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

def weight_pair_discrepancy (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  profile_comparison n a a + profile_comparison n b b - 2 * profile_comparison n a b

def residue_shift_2 (Q Q' : ℕ) (x : ZMod Q) (d : ZMod Q') : ZMod Q :=
  x + ((d.val : ℕ) : ZMod Q)

def modular_divisibility_data_condition_1 (sc : RationalUltrascale) : Prop :=
  (10 : ℝ) ^ 5000 ≤ sc.T ∧ sc.n * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) ∧ sc.e ≤ sc.T ^ (-20 : ℝ)

def neg_mul_error_bound (sc : RationalUltrascale) (k : ℕ) : ℝ := sc.T ^ (-((1 / 3 : ℝ) ^ k))

def rational_ultrascale_residue_scale (sc : RationalUltrascale) : ℝ := neg_mul_error_bound sc 3

structure ResidueMomentBounds {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (ζ : ResidueCellEstimate w sc q a) : Prop where
  norm_sq_eq_step_sum : ∀ X : characteristic_locus → ZMod q, siegel_uniformization_1 X → |isi_100 (ζ.Y X) ^ 2 - profile_comparison sc.n a a| ≤ 1 / sc.T
  of_siegel_uniformization : ∀ X : characteristic_locus → ZMod q, siegel_uniformization_1 X →
    |matrix_family_bilinear_form (ζ.Y X) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction X) - weight_family_integral sc.n a| ≤ 1 / sc.T
  approx : ∀ X : characteristic_locus → ZMod q, siegel_uniformization_1 X → w.WeightedFiberEstimate (ζ.Y X) sc.G sc.G (1 / sc.T)

def ultrascale_bound (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (a : ℕ → ℝ → ℝ≥0) (q' : ℕ) [NeZero q'] : Prop :=
  ∀ (Q : ℕ) [NeZero Q], (q' : ℝ) * sc.T ^ 4 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → ∀ J : w.InvariantPairApproximation sc Q a,
    ∀ (B : characteristic_locus → ZMod Q) (X : characteristic_locus → ZMod q'), siegel_uniformization_1 (fun o => (B o, X o)) →
      matrix_family_bilinear_form (J.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X))) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ≤ (sc.T ^ 3)⁻¹

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition
