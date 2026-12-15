import P.InvariantSiegelFamily_M88393
import P.EvalAppendRenameRight_M50171
import P.InvariantSiegelFamily_M50577
import P.CoprimeSumHypotheses_M25581

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
variable [w_arith.Pri_100.Ari_100]
open MetricCone
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (n C₀ : ℕ)
def _root_.w_arith.Pri_100.residue_measure_condition_2 (j a c : ℕ) : Prop :=
  ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) (V : characteristic_locus → ℤ), EncodingSizeBounds s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.hom_100 n C₀ (ex n j)) →
  ∃ y, IsRat d y ((w_arith.Pri_100.hom_200 s) + 1) (s.lam ^ c) ∧
      w_arith.Pri_100.CompatibleReductionLift 𝒮 ((w_arith.Pri_100.eval_append_rename_right s) a) ((w_arith.Pri_100.eval_append_rename_right s) a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
variable (n C₀)
variable {n C₀}
def _root_.w_arith.Pri_100.siegel_family_estimate {s : Sc} (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s)
    (x : ∀ p : TupleClosureAxioms C₀ s.J, (characteristic_locus → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, locus_weight_bound s.J z L → ∃ y, IsRat d y ((w_arith.Pri_100.hom_200 s) + 1) D ∧ w_arith.Pri_100.CompatibleReductionLift 𝒮 ε ε y x L
def _root_.w_arith.Pri_100.finsum_over_fiber_eq_base_add_ite (s : Sc) : ℝ :=
  (1 + 3 / √(w_arith.Pri_100.hom_200 s)) * lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam * det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)
variable (n C₀)
def _root_.w_arith.Pri_100.modular_measure_estimate (C₁ : ℝ) (j a c : ℕ) : Prop :=
  ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) (z : ℝ), 10 * s.FinitePlacePairing n C₀ ≤ z →
  z ≤ C₁ * s.J → w_arith.Pri_100.siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.G j) z ((w_arith.Pri_100.eval_append_rename_right s) a)
      ((w_arith.Pri_100.finsum_over_fiber_eq_base_add_ite s) * j * z + s.lam ^ c)
end Ari_102.PrimeLocalAnalysis
