module

public import P.InvariantSiegelFamily_M87922

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (locus_weight_bound filtration_level_condition IsRat hol_101)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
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

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (n C₀ : ℕ)

def residue_measure_condition_2 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in valuation_bound_of_canonical_data,
  ∀ (𝒮 : Inv_100 A n C₀ s) (V : characteristic_locus → ℤ), EncodingSizeBounds s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.hom_100 n C₀ (ex n j)) →
  ∃ y, IsRat d y (s.t + 1) (s.lam ^ c) ∧
    CompatibleReductionLift 𝒮 (s.eval_append_rename_right a) (s.eval_append_rename_right a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
abbrev modular_scale_family (s : Sc) (n C₀ j : ℕ) := Box (s.hom_100 n C₀ (ex n j + 1)) (s.hom_100 n C₀ (ex n j))
structure SupportedRationalLift {s : Sc} (𝒮 : Inv_100 A n C₀ s) {j : ℕ} (B : modular_scale_family s n C₀ j) (G : A.M.F)
    (ε D : ℝ) : Prop where
  rat : IsRat d G (s.t + 1) D
  lift : CompatibleReductionLift 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (exists_uniform_adjoint_residual_bound B.Y)
  off : ∃ I, supported_on_variables I G ∧ sum_sq_norm_inner_matrix_mul_vec_eq (s.hom_100 n C₀ (ex n j + 1)) B.prime_level ∉ I
structure RationalShadowApproximation {s : Sc} (𝒮 : Inv_100 A n C₀ s) {j : ℕ} (B : modular_scale_family s n C₀ j) (y : A.M.F)
    (R D ε : ℝ) : Prop where
  rat : IsRat d y R D
  dist_map_le : dist y (filtration_level_condition_bounded_filtration_map B.X y) ≤ s.inu_100 2
  shadow : hol_101 ε fun p => ∃ yo, HomogeneousMonomialCircuit (𝒮 p).T j (ε * s.lam) yo ∧ filtration_level_condition (yo B.X) R ∧
    dist (A.map_105 p.1 y) ((𝒮 p).exi_102 (yo B.X)) ≤ ε * s.lam
def TranslatedFrame {s : Sc} {j : ℕ} (B : modular_scale_family s n C₀ j) (y G : A.M.F) (ς e : ℝ) : Prop :=
  hol_101 ς fun p : TupleClosureAxioms C₀ s.J =>
    dist (B.g p.1 • (A.map_105 p.1 y ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • A.map_105 p.1 G))
      (A.map_105 p.1 y ⊞₂ nonnegative_scale_3 s.weight_pairing_of_twisted_conjugacy s.lam • A.map_105 p.1 G) ≤ e
variable (n C₀)
def LieFactorIsomorphism (j a c : ℕ) : Prop := ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ 𝒮 : Inv_100 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ hol_101 (s.eval_append_rename_right a) fun p =>
    ∃ yo, HomogeneousMonomialCircuit (𝒮 p).T j (s.eval_append_rename_right a * s.lam) yo ∧
    EquivariantAnalyticProjection (𝒮 p).T s j (s.eval_append_rename_right a * s.lam) (s.hom_100 n C₀ (ex n j)) yo ∧
    dist (A.map_105 p.1 y) ((𝒮 p).exi_102 (yo (exists_geometric_bound_of_generators (s.hom_100 n C₀ (ex n j + 1)) l))) ≤
      s.eval_append_rename_right a * s.lam
def triple_place_condition (j a c : ℕ) : Prop := ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ 𝒮 : Inv_100 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ hol_101 (s.eval_append_rename_right a) fun p =>
    ∃ yh, AdjointInvariantProjector (𝒮 p).T j (s.eval_append_rename_right a * s.lam) yh ∧
    ∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators (s.hom_100 n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.map_105 p.1 y) ((𝒮 p).exi_102 (yh E)) ≤ s.eval_append_rename_right a * s.lam
def CoprimeSumHypotheses (j a c : ℕ) : Prop := ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ 𝒮 : Inv_100 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    CompatibleReductionLift 𝒮 (s.eval_append_rename_right a) (s.eval_append_rename_right a * s.lam) y (fun p => (𝒮 p).T.q j)
      (exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators (s.hom_100 n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
def siegel_family_estimate {s : Sc} (𝒮 : Inv_100 A n C₀ s)
    (x : ∀ p : TupleClosureAxioms C₀ s.J, (characteristic_locus → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, locus_weight_bound s.J z L → ∃ y, IsRat d y (s.t + 1) D ∧ CompatibleReductionLift 𝒮 ε ε y x L
def Sc.finsum_over_fiber_eq_base_add_ite (s : Sc) : ℝ := (1 + 3 / √s.t) * lo s.weight_pairing_of_twisted_conjugacy s.lam * det_scaled_evaluations_eq_smul s.weight_pairing_of_twisted_conjugacy
variable (n C₀)
def modular_measure_estimate (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in valuation_bound_of_canonical_data,
  ∀ (𝒮 : Inv_100 A n C₀ s) (z : ℝ), 10 * s.FinitePlacePairing n C₀ ≤ z → z ≤ C₁ * s.J →
  siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.G j) z (s.eval_append_rename_right a) (s.finsum_over_fiber_eq_base_add_ite * j * z + s.lam ^ c)

end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
