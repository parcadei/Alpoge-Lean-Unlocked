module
public import P.ResidueCoordinates_M97464
public import P.FiniteBallBoundMono_M25350
public import P.ExistsIterateCloseToConstant_M47972

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def galois_interval_comparison {g : FiniteSetWithZeroAndFinset} {ν : Type} (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (x y : ν) (τ : L ≃ₐ[ℚ] L)
    (lo hi : ℝ) : Prop :=
  ∃ A B : (L ≃ₐ[ℚ] L) → ValuativeRankOneBounds g, (∀ τ', a (x, τ') = (A τ').concatenate_intervals) ∧ (∀ τ', a (y, τ') = (B τ').concatenate_intervals) ∧
    (∀ τ', τ' ≠ τ → B τ' = A τ') ∧ (∀ i, (A τ).φ i = 1) ∧ rank_one_interval_comparison (A τ) (B τ) lo hi

def valuation_extension_point (w : FlatUltrafilterModel L) (p : PadicComplexValuation L) {κ ν : Type} [Fintype κ] {Alg_100 : ν → ℕ} (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ))
    (pos : κ → ν) (s : κ → ℝ≥0) : (w.exists_alg_closed_valuation_extension p).T.toCommensurableSublatticeFamily.X :=
  (w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (exists_iterate_close_to_constant w.W (fun α => residue_coordinates p (X (pos α))) s)

def weighted_residue_coordinate (w : FlatUltrafilterModel L) (p : PadicComplexValuation L) {κ ν : Type} [Fintype κ] {Alg_100 : ν → ℕ} (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ))
    (pos : κ → ν) (t : κ → ℝ≥0) : (w.A.res p.1.P).M.F :=
  exists_iterate_close_to_constant (w.A.res p.1.P) (fun α => residue_coordinates p (X (pos α))) t

open Classical in
def extend_coordinate_family (w : FlatUltrafilterModel L) {κ ν : Type} {Alg_100 : ν → ℕ} (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (pos : κ → ν) {ω : ℕ}
    (W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω) : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ) :=
  fun γ => if h : ∃ α, pos α = γ then w.galois_translate 1 (X γ) (w.conjugate_integer_family 1 (W h.choose)) else X γ

end com_125.Field.Quantitative_1.subspace_bound_condition
