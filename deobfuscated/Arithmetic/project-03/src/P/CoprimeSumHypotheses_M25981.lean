module
public import P.InvariantSiegelFamily_M88393
public import P.AffineRelationSystem_M06503
public import P.CoprimeSumHypotheses_M25581

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
variable [w_arith.ResidueBasisLifts.Ari_100]
open MetricCone
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (n C₀ : ℕ)
def _root_.w_arith.ResidueBasisLifts.residue_measure_condition_2 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) (V : characteristic_locus → ℤ), EncodingSizeBounds s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.hom_100 n C₀ (ex n j)) →
  ∃ y, IsRat d y (s.t + 1) (s.lam ^ c) ∧ CompatibleReductionLift 𝒮 (s.eval_append_rename_right a) (s.eval_append_rename_right a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
variable (n C₀)
def _root_.w_arith.ResidueBasisLifts.LieFactorIsomorphism (j a c : ℕ) : Prop := ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ 𝒮 : Inv_100 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ hol_101 (s.eval_append_rename_right a) fun p => ∃ yo, HomogeneousMonomialCircuit (𝒮 p).T j (s.eval_append_rename_right a * s.lam) yo ∧
    EquivariantAnalyticProjection (𝒮 p).T s j (s.eval_append_rename_right a * s.lam) (s.hom_100 n C₀ (ex n j)) yo ∧
    dist (A.map_105 p.1 y) ((𝒮 p).exi_102 (yo (exists_geometric_bound_of_generators (s.hom_100 n C₀ (ex n j + 1)) l))) ≤ s.eval_append_rename_right a * s.lam
def _root_.w_arith.ResidueBasisLifts.triple_place_condition (j a c : ℕ) : Prop := ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ 𝒮 : Inv_100 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ hol_101 (s.eval_append_rename_right a) fun p => ∃ yh, AdjointInvariantProjector (𝒮 p).T j (s.eval_append_rename_right a * s.lam) yh ∧
    ∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators (s.hom_100 n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.map_105 p.1 y) ((𝒮 p).exi_102 (yh E)) ≤ s.eval_append_rename_right a * s.lam
def _root_.w_arith.ResidueBasisLifts.CoprimeSumHypotheses (j a c : ℕ) : Prop := ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ 𝒮 : Inv_100 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    CompatibleReductionLift 𝒮 (s.eval_append_rename_right a) (s.eval_append_rename_right a * s.lam) y (fun p => (𝒮 p).T.q j) (exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators (s.hom_100 n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
variable (n C₀)
def _root_.w_arith.ResidueBasisLifts.modular_measure_estimate (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in w_arith.ResidueBasisLifts.valuation_bound_of_canonical_data, ∀ (𝒮 : Inv_100 A n C₀ s) (z : ℝ), 10 * s.FinitePlacePairing n C₀ ≤ z →
  z ≤ C₁ * s.J → siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.G j) z (s.eval_append_rename_right a) (s.finsum_over_fiber_eq_base_add_ite * j * z + s.lam ^ c)
end Ari_102.PrimeLocalAnalysis
