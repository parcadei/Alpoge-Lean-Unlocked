import P.TrdegOfIndependentCoordinatePolynomial_M46731
import P.IndependentTriple_M91498
import P.ExistsBoundedMetricExtension_M54543
import P.PolynomialAtlasHypotheses_M38138

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.RationalUltrascale
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.E.SubmoduleLimitModel w_arith.E.BlockNormalForm

def cont_diff_at_complex_linear_apply {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → augmented_index_sum) : τ → augmented_index_sum :=
  fun β ω => φ (fun α => Z α ω) β
def incidence_update {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ) (v : σ → ℤ) :
    σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0
def FilteredValuationUnit {B σ : Type} (top bot : B → σ) : Prop := Function.Injective top ∧ ∀ β β', top β ≠ bot β'

end w_arith.E.RationalUltrascale
