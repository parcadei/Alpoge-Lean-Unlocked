module
public import P.ValuativeScaleFamily_M41321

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

def indexed_coordinate_lift (w : FlatUltrafilterModel L) {sc : RationalUltrascale} {κ : Type} [Fintype κ] {q : κ → ℕ} [∀ α, NeZero (q α)]
    {a : κ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.scaled_measure_family sc (q α) (a α)) (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α))
    {Θ : κ → Type} (V : ∀ α, characteristic_locus → Θ α) (Adj_101 : w.W.M.F) (s : κ → PadicComplexValuation L → ℝ) (p : PadicComplexValuation L) : ℝ :=
  (w.exists_alg_closed_valuation_extension p).b ((w.joint_coordinate_element J X ⊞₂ Adj_101) ⊞₂ witt_lift_matrix_condition w.W (fun o α => V α o))
    ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (exists_iterate_close_to_constant w.W (fun α o => (p.1.ι (w.conjugate_integer_family 1 (X α) o), V α o)) (fun α => (s α p).toNNReal)))

def ultrascale_radius (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) {κ : Type} [Fintype κ] (iA : κ → ℕ) (Θ : κ → Type) [∀ α, Fintype (Θ α)]
    (s : κ → PadicComplexValuation L → ℝ) (p : PadicComplexValuation L) : ℝ :=
  ∑ α, (s α p * (Real.log (p.1.P : ℕ) + Real.log (Fintype.card (Θ α)) + 3 * g.η) +
    200 * sc.n * Real.log (g.β * sc.T) * g.β * Real.exp (iA α * g.η) / (p.1.P : ℕ)) + g.β / sc.T

def weighted_place_vector (w : FlatUltrafilterModel L) (p : PadicComplexValuation L) {κ : Type} [Fintype κ] {N : κ → ℕ} (Y : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (N α))
    (t : κ → ℝ≥0) : w.W.M.F :=
  exists_iterate_close_to_constant w.W (fun α o => p.1.ι (w.conjugate_integer_family 1 (Y α) o)) t

end com_125.Field.Quantitative_1.subspace_bound_condition
