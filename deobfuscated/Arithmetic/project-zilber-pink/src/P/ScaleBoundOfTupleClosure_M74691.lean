import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ExistsUniqueAdicVariableLift_M61079

set_option autoImplicit false
namespace PolynomialMethods.ArithmeticPolynomial_4
open finite_scale_index finite_scale_index.RankedValueSpace PolynomialMethods.Y
theorem scale_bound_of_tuple_closure [LocalScaleSystem] {S : BoundedCoefficientFamily} {j k : ℕ} {X : Prop} {P : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime], RationalMatrixAlgebraConditions D C p → ℕ → Prop} {e : X = uniform_matrix_algebra_condition P}
    (o : X) (h : growth_subalgebra.prime_bound_condition_1 (growth_subalgebra.TupleClosureAxioms · j) X e) [Le 3 k] (a : j ≤ 16384 := by decide) : ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (g : LocalSubgroupData D C), Top.is_admissible_form D →
    determinant_product_equations ((WeightedIrreducibilityBounds D).eve_100 ((WeightedIrreducibilityBounds C).eve_100 ((WeightedIrreducibilityBounds g).eve_100 S))) k WeightedIrreducibilityBounds fun c => 0 < c ∧ ∀ (p : ℕ) [Fact p.Prime] (e : RationalMatrixAlgebraConditions D C p), e.toLocalSubgroupData = g → c < p → P e c :=
  fun D C g s => exi_101 1 ((e ▸ o) D C g s) fun R b t => (h D C g s R ⟨b, t.2.2.1.1, t.2.2.1.2.1, t.2.2.1.2.2.1⟩).imp fun _ h =>
    ⟨h.1.trans (AckermannBounds_1.special_linear_small_rank b a), h.2⟩
end PolynomialMethods.ArithmeticPolynomial_4
