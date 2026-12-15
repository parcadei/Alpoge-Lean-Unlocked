module
public import P.IsTranscendenceBasisSumElim_M90161
public import P.BasisCoordinatesMod_M45971
public import P.ExistsMaximalIdealOfValuation_M25131

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

structure FlatUltrafilterModel (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] extends MaskedCoefficientBounds L where
  extension_set_of_finset : ℝ
  m0 : ℕ
  radial_contraction : EquivariantRadialContraction toMaskedCoefficientBounds extension_set_of_finset m0
  exists_int_of_linear_tests : pri_102
  core : ∀ P : Nat.Primes, Core (A.res P)
  digits : ∀ P : Nat.Primes, CommonMeasureFamily (p := (P : ℕ)) (core P).W'
  sys : ∀ P : Nat.Primes, 7 ≤ (P : ℕ) → Ari_102.Pri_101.DerivationEmbeddingInvariance (digits P)
  GermExpressionBound : Set Nat.Primes
  prime_power_window_2 : ∀ P ∈ GermExpressionBound, Num_100 L P
  ι : ∀ P : Nat.Primes, P ∈ GermExpressionBound → 𝓞 L →+* prime_field_alg_closure P
  prime_power_reduction : ∀ P : Nat.Primes, P ∈ GermExpressionBound → ∀ n : ℕ, 𝓞 L →+* ZMod ((P : ℕ) ^ n)
  prime_power_residue_data : ∀ (P : Nat.Primes) (hP : P ∈ GermExpressionBound) (n : ℕ) (a : 𝓞 L),
    (((prime_power_reduction P hP (n + 1) a).val : ℕ) : ZMod ((P : ℕ) ^ n)) = prime_power_reduction P hP n a
  residue_embedding_eq_cast_1 : ∀ (P : Nat.Primes) (hP : P ∈ GermExpressionBound) (a : 𝓞 L), ι P hP a = (((prime_power_reduction P hP 1 a).val : ℕ) : prime_field_alg_closure P)


namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

def exists_derivation_over_algebraic_extension : com_125.FlatUltrafilterModel := ⟨w.A, w.deg, w.exists_bihomogeneous_coordinates, w.exact, w.exists_int_of_linear_tests, w.core, w.digits, w.sys⟩

open Classical in
def pow_100 (P : Nat.Primes) (n : ℕ) : 𝓞 L →+ ZMod ((P : ℕ) ^ n) :=
  if hP : P ∈ w.GermExpressionBound then (w.prime_power_reduction P hP n).toAddMonoidHom else 0

open Classical in
def dist_le_of_rare_residue_error (P : Nat.Primes) (y : w.W.M.F) : (w.A.res P).M.F :=
  if hP : P ∈ w.GermExpressionBound then w.map_105 ⟨⟨P, w.ι P hP⟩, w.prime_power_window_2 P hP⟩ y else 0

def pair_of_node_eq_some (P : Nat.Primes) (hP : P ∈ w.GermExpressionBound) : PadicComplexValuation L := ⟨⟨P, w.ι P hP⟩, w.prime_power_window_2 P hP⟩

abbrev conjugate_integer_family (β : L ≃ₐ[ℚ] L) {q : ℕ} (X : characteristic_locus → mem_of_coordinate_extension w.D q) : characteristic_locus → 𝓞 L := fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X o)

abbrev galois_translate (β : L ≃ₐ[ℚ] L) {q : ℕ} (X : characteristic_locus → mem_of_coordinate_extension w.D q) (t : characteristic_locus → 𝓞 L) : characteristic_locus → mem_of_coordinate_extension w.D q :=
  fun o => translate_coordinates (w.is_transcendence_basis_sum_elim β) (X o) (t o)



def GeneratedFunctionAlgebra (ω : indexed_polynomial_family_parameter_condition) : Prop := ↑ω.S ⊆ w.GermExpressionBound

def prime_power_lift_condition_1 (P : Nat.Primes) (n : ℕ) [NeZero ((P : ℕ) ^ n)] (τ : ℝ) (E : characteristic_locus → ZMod ((P : ℕ) ^ n))
    (V : characteristic_locus → 𝓞 L) : Prop :=
  siegel_uniformization_1 E ∧ thi_100 (fun o => E o ≠ w.pow_100 P n (V o)) ≤ τ

def IndexedClassPresentation (ω : indexed_polynomial_family_parameter_condition) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (β : L ≃ₐ[ℚ] L) {q : ℕ}
    (X : characteristic_locus → mem_of_coordinate_extension w.D q) (x : w.W.M.F) (e τ ε : ℝ) : Prop :=
  ω.hol_101 ε fun P => ∀ E : characteristic_locus → ZMod ((P : ℕ) ^ n), w.prime_power_lift_condition_1 P n τ E (fun o => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim β) (X o)) →
    dist (w.dist_le_of_rare_residue_error P x) (w.exists_derivation_over_algebraic_extension.con_100 P n a E) ≤ e

structure EquivariantApproximation (ω : indexed_polynomial_family_parameter_condition) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] (n : ℕ)
    (a : ℕ → ℝ → ℝ≥0) (R B e τ ε : ℝ) where
  Y : (characteristic_locus → mem_of_coordinate_extension w.D q) → w.W.M.F
  eqv : Eqv Y
  preserved_under_nonneg_shift : ∀ X, siegel_uniformization_1 X → mem_polar_cone_1 (Y X)
  fix : ∀ X, siegel_uniformization_1 X → bou_100 X (Y X)
  approx : ∀ X, siegel_uniformization_1 X → w.WeightedFiberEstimate (Y X) R B e
  names : ∀ X, siegel_uniformization_1 X → w.IndexedClassPresentation ω n a β X (Y X) e τ ε

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
