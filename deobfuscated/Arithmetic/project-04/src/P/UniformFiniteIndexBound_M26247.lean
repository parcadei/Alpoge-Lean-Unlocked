import P.CompatibilityOfLocalConditions_M57935
import P.IsIntegralOfPrimeLocalTests_M53432
import P.ExistsUniformLatticeBound_M43201
import P.ExistsPolynomialLowerBound_M43784

set_option autoImplicit false
namespace UniformBounds_1.UniformPolynomialBounds
open MvPolynomial

theorem uniform_finite_index_bound_1 : UniformBounds_1.uniform_irreducible_cover_bound := by
  intro k _ _ _ N δ
  obtain ⟨B, hB⟩ := comp (k := k) (ι := Fin N) (evaluation_unit_subgroup.FiniteFieldIdeals.exists_uniform_lattice_bound_1 evaluation_unit_subgroup.MonomialSupport_1.exists_polynomial_lower_bound) δ
  refine ⟨B, ?_⟩
  rintro Z ⟨T, hT, e⟩
  obtain ⟨𝒵, h1, h2, h3⟩ := hB Z fun x hx => e.ge fun A hA => hx A (hT A hA) fun y hy => e.le hy A hA
  refine ⟨𝒵, h1, h2, fun W hW => ⟨⟨⟨{A | ∀ y ∈ W, eval y A = 0}, Set.Subset.antisymm (fun x hx => ⟨h2.le ⟨W, hW, hx⟩, fun A hA => hA x hx⟩)
    fun x hx => (h3 W hW).2 x fun A _ hA => hx.2 A hA⟩, (h3 W hW).1⟩, {A | A.totalDegree ≤ B ∧ ∀ y ∈ W, eval y A = 0}, fun A hA => hA.1,
    Set.Subset.antisymm (fun x hx A hA => hA.2 x hx) fun x hx => (h3 W hW).2 x fun A a b => hx A ⟨a, b⟩⟩⟩

end UniformBounds_1.UniformPolynomialBounds
