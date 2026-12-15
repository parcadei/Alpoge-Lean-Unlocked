module

public import P.Core_M98024

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone

def filtration_level_condition {L : Type*} [CompleteValuedLattice L] (z : Mri_100 L) (R : ℝ) : Prop :=
  z.step (-R) = ⊤ ∧ ∀ a > R, z.step a = ⊥

def scale_radius_condition {L : Type*} [CompleteValuedLattice L] (z : Mri_100 L) (δ R : ℝ) : Prop :=
  (∀ a, z.step a = z.step (δ * ⌈a / δ⌉)) ∧ filtration_level_condition z R

variable {K : Type} [Field K] [Infinite K]

structure RankPreservingEvaluation (M : Fin_101.{0} K) (hM : M.paired_integrals_eq_diagonal = 1) where
  S : Type
  [rk : CompleteValuedLattice S]
  iterate_growth_le : paired_integrals_eq_diagonal S = 1
  ev : K → S →o M.Sub Unit
  eval_aeval_eq : ∀ s x, val (ev s x) = val x
  eval_spec_map_1 : ∀ s, ev s ⊤ = ⊤
  algebraic_relation_of_cofinite_specializations : BoundedLatticeHom (M.Sub Unit) S
  map_apply_1 : ∀ s U, ev s (algebraic_relation_of_cofinite_specializations U) = U
  dg : S → ℝ≥0∞
  coefficient_bound_eq_zero : ∀ U, dg (algebraic_relation_of_cofinite_specializations U) = 0
  bound_of_tendsto : ∀ (x : ℕ → S) (y : S) (c : ℝ≥0∞),
    Tendsto (fun i => Con_101.is_term_conditional_prod (x i) y) atTop (𝓝 0) →
    (∀ i, dg (x i) ≤ c) → dg y ≤ c
  drop : ∀ (x y : S) (T : Finset K),
    dg (x ⊔ y) + dg (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (ev s x ⊓ ev s y) - val (x ⊓ y)) ≤
      dg x + dg y
  push : ∀ φ : M.toint_102.Hom M.toint_102,
    (∀ (ι : Type) [Fintype ι] (A : M.Sub ι), Fin_101.eta_100 (M := M) (φ.app ι A) = Fin_101.eta_100 A) →
    ∃ ψ : BoundedLatticeHom S S, (∀ x, val (ψ x) = val x) ∧
      (∀ s x, ev s (ψ x) = φ.app Unit (ev s x)) ∧
      ∀ x, dg (ψ x) ≤ dg x
  hn : ∀ {k : ℕ} (D : weighted_atlas_transform.Data_1 M k), ∃ h : Mri_100 S,
    (∀ s a, ev s (h.step a) = ((D.h hM).exi_113 (s, 1)).step a) ∧
    ∫⁻ a, dg (h.step a) ≤ ENNReal.ofReal (D.h hM).coefficient_bound_of_algebraic_independence ∧
    ∀ (U : Fin k → M.Sub Unit) (c : Fin k → K), (∀ v, D.z v = Mri_100.algebraic_independent_of_adjoin_eq_top (U v)) →
      (∀ v, D.g v = weighted_atlas_transform.projective_point_matrix (c v : OnePoint K)) → ∀ x, dg x ≠ ∞ →
      ∑ v, val (U v ⊓ ev (c v) x) - (dg x).toReal ≤ matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top x) h
attribute [instance] RankPreservingEvaluation.rk

namespace RankPreservingEvaluation
variable {M : Fin_101.{0} K} {hM : M.paired_integrals_eq_diagonal = 1} (L : RankPreservingEvaluation M hM)
def eval_bind_1 (s : K) (ξ : Mri_100 L.S) : M.F := Mri_100.ultraproduct_order_hom_transfer (L.ev s) (L.eval_aeval_eq s) (L.eval_spec_map_1 s) ξ
def filtration_mass (ξ : Mri_100 L.S) : ℝ≥0∞ := ∫⁻ a, L.dg (ξ.step a)
theorem val_specialization_relation (U : M.Sub Unit) : val (L.algebraic_relation_of_cofinite_specializations U) = val U := by
  rw [← L.eval_aeval_eq 0, L.map_apply_1]
def eq_constant_of_derivations_eq_zero (x : M.F) : Mri_100 L.S :=
  Mri_100.ultraproduct_order_hom_transfer (⟨L.algebraic_relation_of_cofinite_specializations, OrderHomClass.mono L.algebraic_relation_of_cofinite_specializations⟩ : M.Sub Unit →o L.S) L.val_specialization_relation L.algebraic_relation_of_cofinite_specializations.map_top' x
variable {ι : Type} [Fintype ι]
def period_endomorphism_algebra (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : Mri_100 L.S) : ℝ :=
  (𝔼 i, dist (z i) (L.eval_bind_1 (ν i) ξ) ^ 2) / 2 + ϑ * (L.filtration_mass ξ).toReal
def weighted_filtration_value (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : Mri_100 L.S) : ℝ :=
  (𝔼 i, matrix_family_bilinear_form (z i) (L.eval_bind_1 (ν i) ξ)) - ϑ * (L.filtration_mass ξ).toReal
def weighted_filtration_condition (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : Mri_100 L.S) : Prop :=
  L.filtration_mass ξ ≠ ∞ ∧ ∀ ζ, L.filtration_mass ζ ≠ ∞ → L.period_endomorphism_algebra ν ϑ z ξ + dist ζ ξ ^ 2 / 2 ≤ L.period_endomorphism_algebra ν ϑ z ζ
end RankPreservingEvaluation

open Classical in
def IntegralZeroSetBounds {ι K : Type} [Fintype ι] (ν : ι → K) (π : ℝ) : Prop :=
  ∀ c, ((Finset.univ.filter fun i => ν i = c).card : ℝ) ≤ π * Fintype.card ι

end Ari_102.PrimeLocalAnalysis
