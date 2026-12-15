module

public import P.ExistsBoundedLocalIdealExpansion_M19127
public import P.OnePointFactorNeZero_M86677

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace weighted_atlas_transform
variable {K : Type} [Field K] {M : Fin_101.{0} K}

abbrev Inv_100 (M : Fin_101.{0} K) := ∀ e : ℕ, M.Sub (Fin e)
def Inv_100.divisor_degree_bound (a : Inv_100 M) : Prop := ∀ α β e, (a e).map (linear_form_mul_matrix α β e) ≤ a (e + 1)
def Inv_100.IsSaturated_1 (a : Inv_100 M) : Prop := ∀ α β e, (α, β) ≠ 0 → (a (e + 1)).exi_108 (linear_form_mul_matrix α β e) = a e
def Inv_100.transform_siegel_family (a : Inv_100 M) : Inv_100 M := fun e =>
  ⨆ (m : ℕ) (l : Fin m → K × K) (_ : ∀ i, l i ≠ 0),
    (a (e + m)).exi_108 (rectangular_polynomial_matrix (∏ i, (C (l i).1 * X + C (l i).2)) e (e + m))
def exists_independent_subfamily_span_eq (K : Type) [Field K] (q r e : ℕ) : Matrix (Fin ((e + q - 1 - r) / q)) (Fin e) K :=
  fun j i => if (i : ℕ) = q * j + r then 1 else 0
def Inv_100.pull (q : ℕ) (a : Inv_100 M) : Inv_100 M := fun e => ⨅ r : Fin q, (a _).exi_108 (exists_independent_subfamily_span_eq K q r e)
end weighted_atlas_transform
end Ari_102
