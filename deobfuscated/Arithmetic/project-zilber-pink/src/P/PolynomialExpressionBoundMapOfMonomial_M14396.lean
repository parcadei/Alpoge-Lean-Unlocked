import P.AuxiliaryPolynomialBounds_M62117
import P.DefinableCoordinateBounds_M14176
import P.LocalCongruenceOfIntertwining_M77392

set_option autoImplicit false
namespace PolynomialMethods.AdjointGeneratingTriple.ArithmeticCoordinates_1
open PolynomialMethods.K Filter Topology

theorem iterate_bound_add (j k R : ℕ) : A j (A k R) = A (j + k) R := (Function.iterate_add_apply _ _ _ _).symm
theorem polynomial_expression_bound_map_of_monomials : intermediate_field_elimination_condition_1 := fun _ _ _ _ _ _ p0 p1 v ana_103 e =>
  ⟨fun h => (monotone_scale_operator_estimate p0 p1 v ana_103 e 0 (by rw [h, map_one, pow_zero])).mono fun _ u => by simpa using u,
    fun h => (monotone_scale_operator_estimate p0 p1 v ana_103 e 1 (by rw [h, pow_one])).mono fun _ u => by simpa using u⟩
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem valuation_of_isolated_point {σ : Type} [Fintype σ] {R : ℕ} {S : (σ → ℂ) → Prop} {x} (b : ContainsSpecialLinear_1 R) (l : Fintype.card σ ≤ R) (h : bounded_automorphy_condition R S) (s : S x)
    (i : ∀ᶠ y in 𝓝[≠] x, ¬ S y) : dependent_automorphy_entries ℂ (A 5 R) x := fun j => by
  have : ScaleDominates (det_102 b) (Fintype.card σ) 0 := ⟨l⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 b) h).siegel_lattice_integrality.comp
  have d : PointedDifferentialAlgebra (A 1 R) fun p : Unit × (σ → ℂ) => S p.2 ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ y, S y → (∀ i, ‖y i - p.2 i‖ ≤ ε) → y = p.2 := bounded_relation_estimate b
  have c : smooth_transition_chain_rule ℝ (σ → ℂ) ≤ A 1 R := bound_of_contains_special_linear b _
  have r : ArithmeticProjectorData ℝ (A 2 (A 1 R)) () x := ((box_parametrization_principle.number_field_valuation_condition_holds_8 Unit _ _ ((coordinate_row_pairing b).definable_vector_combination 1) (Nat.zero_le _) c _ d () () x ⟨s, intermediate_field_transfer_1.1 i⟩).2 (by simpa only [intermediate_field_transfer_1] using lie_102 S)).1
  rw [iterate_bound_add] at r
  have t : dependent_automorphy_entries ℝ (A 1 (A 3 R)) x := box_parametrization_principle.weighted_vanishing_transfer.2.1 Unit _ _ ((coordinate_row_pairing b).definable_vector_combination 3) (Nat.zero_le _) (c.trans ((coordinate_row_pairing b).up (i := 1) (j := 3))) _ _ (·.elim) r
  rw [iterate_bound_add] at t
  exact iterate_bound_add 1 4 R ▸ (box_parametrization_principle.weighted_vanishing_transfer.2.2 _ (x j.1) ((coordinate_row_pairing b).definable_vector_combination 4)).2 fun k => t (j.1, k)
theorem symplectic_similitude_product_transport : square_corner_polynomial_hypothesis := fun _ _ _ _ _ b l h s i j => AckermannBounds_1.is_dependent_over_set_mono_1 (valuation_of_isolated_point b l h s i j) ((coordinate_row_pairing b).up (i := 5) (j := 15))

end PolynomialMethods.AdjointGeneratingTriple.ArithmeticCoordinates_1
