module

public import P.ExistsRelationWithNonzeroConstant_M30952
public import P.WittLevelRepresentationBound_M08541
public import P.WeightedFinsetEstimate_M50908

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (Box prime_power_residue_family_condition observable_family_close Sc exists_uniform_adjoint_residual_bound valuation_of_directional_difference)
export _root_.Ari_102.PrimeLocalAnalysis (exists_rescaled_parameter_bounds up)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Box
export _root_.Ari_102.PrimeLocalAnalysis.Box (X Y)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Box
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Sc
export _root_.Ari_102.PrimeLocalAnalysis.Sc (lam)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Sc
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone

namespace Sc
open _root_.Ari_102.PrimeLocalAnalysis.Sc
def hom_100 (s : Sc) (n C₀ k : ℕ) : ℕ := s.exists_valuation_adapted_coordinates n C₀ ^ k + 2
instance (s : Sc) (n C₀ k : ℕ) : NeZero (s.hom_100 n C₀ k) := ⟨Nat.succ_ne_zero _⟩
theorem two_le_homogeneous_vanishing_bound (s : Sc) (n C₀ k : ℕ) : 2 ≤ s.hom_100 n C₀ k := le_add_self
def height_one_prime_weight (s : Sc) : ℝ≥0 := s.lam.toNNReal
def lie_representation_of_adjoint_generation (s : Sc) (r : ℕ) : ℝ≥0 := (s.t ^ r).toNNReal
def exists_rational_intertwiner_of_weight_vanishing (s : Sc) (c : ℕ) : ℝ≥0 := (s.inu_100 c).toNNReal
def scale_cutoff_1 (s : Sc) (C₀ : ℕ) : ℕ := ⌊s.J ^ (3 * C₀)⌋₊
end Sc
def ex (n j : ℕ) : ℕ := 50 + 2 * (n - j)
def field_sample_point (K : Type) [Field K] {m : ℕ} (i : Fin (m + 1)) : K := (((i : ℕ) + 1 : ℕ) : K)
def Box.box_residue {q q' : ℕ} (B : Box q q') : characteristic_locus → ZMod q := prime_power_lift_condition_reindex (B.g 6) B.X

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ} {lam η : ℝ} (T : Tow_100 W n lam η)
variable {q : ℕ} [NeZero q]

structure HomogeneousMonomialCircuit (j : ℕ) (δ : ℝ) (yo : (characteristic_locus → ZMod q) → W.M.F) : Prop where
  eqv : Eqv yo
  exi_145 : ∀ X, siegel_uniformization_1 X → finite_group_approximation_condition δ (T.q j) X (fun x => (x.val : ZMod (p ^ n))) (yo X)
  up : observable_family_close δ yo fun X => nonnegative_scale_3 η lam • witt_lift_matrix_condition W X
def EquivariantAnalyticProjection (s : Sc) (j : ℕ) (δ : ℝ) (q' : ℕ) [NeZero q'] (yo : (characteristic_locus → ZMod q) → W.M.F) : Prop :=
  ∀ (X : characteristic_locus → ZMod q) (Y : characteristic_locus → ZMod q') (E : characteristic_locus → ZMod (p ^ n)), siegel_uniformization_1 (exi_114 X Y) →
    prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound Y) →
    dist (yo (valuation_of_directional_difference X fun ω => p * exists_uniform_adjoint_residual_bound Y ω) ⊞₂ nonnegative_scale_3 η lam • T.G j E) (yo X ⊞₂ nonnegative_scale_3 η lam • T.G j E) ≤ δ
structure DirectionalOscillationBound (j : ℕ) (δ m : ℝ) (yo : (characteristic_locus → ZMod q) → W.M.F) : Prop where
  one : ∀ (X : characteristic_locus → ZMod q) (V : characteristic_locus → ℤ), siegel_uniformization_1 X → Indep X V →
    (∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) →
    dist (yo (valuation_of_directional_difference X V)) (yo X) ≤ δ
  two : ∀ (X : characteristic_locus → ZMod q) (E : characteristic_locus → ZMod (p ^ n)), siegel_uniformization_1 (exi_114 X E) →
    dist (yo (valuation_of_directional_difference X fun ω => -(p * exists_uniform_adjoint_residual_bound E ω)) ⊞₂ nonnegative_scale_3 η lam • T.G j E) (yo X ⊞₂ nonnegative_scale_3 η lam • T.G j E) ≤ δ
structure AdjointInvariantProjector (j : ℕ) (δ : ℝ) (yh : (characteristic_locus → ZMod (p ^ n)) → W.M.F) : Prop where
  eqv : Eqv yh
  up : observable_family_close δ yh fun E => lam.toNNReal • witt_lift_matrix_condition W E
  low : observable_family_close δ (fun E => lam.toNNReal • T.G (j + 1) E) yh
  high : observable_family_close δ yh fun E => lam.toNNReal • T.f j E
def differential_coefficient_eval {q q' : ℕ} (θ : ℝ≥0) (B : Box q q') (z : W.M.F) : W.M.F :=
  mat_100 W θ (int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) (fun v => B.g (polynomial_bound_by_sixth_power v) • z) 6)

variable {T}
theorem HomogeneousMonomialCircuit.mono {j δ δ'} {yo : (characteristic_locus → ZMod q) → W.M.F} (h : HomogeneousMonomialCircuit T j δ yo) (hδ : δ ≤ δ') :
    HomogeneousMonomialCircuit T j δ' yo :=
  ⟨h.eqv, fun X hX E hE hI => (h.exi_145 X hX E hE hI).trans hδ,
    fun E E' hE => (h.up E E' hE).trans hδ⟩
theorem EquivariantAnalyticProjection.mono {s j δ δ' q'} [NeZero q'] {yo : (characteristic_locus → ZMod q) → W.M.F} (h : EquivariantAnalyticProjection T s j δ q' yo)
    (hδ : δ ≤ δ') : EquivariantAnalyticProjection T s j δ' q' yo :=
  fun X Y E hU hH => (h X Y E hU hH).trans hδ
theorem DirectionalOscillationBound.mono {j δ δ' m} {yo : (characteristic_locus → ZMod q) → W.M.F} (h : DirectionalOscillationBound T j δ m yo)
    (hδ : δ ≤ δ') : DirectionalOscillationBound T j δ' m yo :=
  ⟨fun X V hX hI hV => (h.one X V hX hI hV).trans hδ, fun X E hU => (h.two X E hU).trans hδ⟩
theorem AdjointInvariantProjector.mono {j δ δ'} {yh : (characteristic_locus → ZMod (p ^ n)) → W.M.F} (h : AdjointInvariantProjector T j δ yh) (hδ : δ ≤ δ') :
    AdjointInvariantProjector T j δ' yh :=
  ⟨h.eqv, fun E E' hE => (h.up E E' hE).trans hδ, fun E E' hE => (h.low E E' hE).trans hδ,
    fun E E' hE => (h.high E E' hE).trans hδ⟩
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
