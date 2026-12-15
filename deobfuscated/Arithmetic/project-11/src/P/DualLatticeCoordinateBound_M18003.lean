import P.NumberFieldPolynomialProperty_M65210
import P.MemPolynomialSpaceOfMem_M53202
import P.UniversalPolynomialCoeffZero_M28573
import P.EvalMonomialMemWeightFiltration_M73078

noncomputable section
namespace ExplicitBounds_1.FinitePolynomialData
open w_arith w_arith.ConstantTuple_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs)

private theorem lattice_list_membership {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ}
    [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N} (x₀ : BoundedLatticePairs (SevenIndexConstraint ι V)) (l : List (BoundedLatticePairs
        (SevenIndexConstraint ι V))) :
    q ∈ dual_lattice_submodule p dep N y (BoundedLatticePairs.fold_lattice_pairs x₀ l) ↔ q ∈ dual_lattice_submodule p dep N y x₀ ∧ ∀ w ∈ l, q ∈ dual_lattice_submodule p dep N y w := by
  induction l with
  | nil => exact ⟨fun h => ⟨h, fun _ hw => absurd hw List.not_mem_nil⟩, fun h => h.1⟩
  | cons a l ih =>
    show q ∈ dual_lattice_submodule p dep N y a ⊓ dual_lattice_submodule p dep N y (BoundedLatticePairs.fold_lattice_pairs x₀ l) ↔ _
    rw [Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto

variable [Pol_100]

private theorem dual_lattice_coordinate_bound {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]
    {n s k p : ℕ} [Fact p.Prime] {N : ℝ}
    {y : ArithmeticGrowth.FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k) → ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s → ℤ}
    (i : Fin s) :
    dual_lattice_submodule p (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s) N y (ArithmeticGrowth.coordinate_lattice_pairs κ n i) ≤
        dual_lattice_submodule p (ArithmeticGrowth.finite_ball_iteration_bound ι κ φ n s) N y (coordinate_lattice_pairs κ n i) := by
  intro q hq
  unfold ArithmeticGrowth.coordinate_lattice_pairs at hq
  unfold coordinate_lattice_pairs
  rw [lattice_list_membership] at hq ⊢
  refine ⟨hq.1, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact hq.2 _ (List.mem_map.2 ⟨bounded_complexity_index g, by simp, rfl⟩)

theorem polynomial_support_criterion : padic_atlas_monomial_condition := by
  intro h ι κ φ _ _ _ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation z ρ u p _ N
      y' hρ hy i B A ana_102 h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := ArithmeticGrowth.polynomial_support_criterion h ι κ φ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation
      z ρ u p N
      y' hρ hy i B A ana_102 h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (dual_lattice_coordinate_bound i) _ hA⟩

theorem polynomial_degree_criterion_1 : coordinate_lattice_finite_ball_condition := by
  intro h ι κ φ _ _ _ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation z ρ u p _ N
      y' hu hy i f gg E A ana_102 h₀ h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := ArithmeticGrowth.polynomial_degree_criterion_1 h ι κ φ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation z ρ u
      p N y'
      hu hy i f gg E A ana_102 h₀ h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (dual_lattice_coordinate_bound i) _ hA⟩

theorem polynomial_height_criterion_1 : polynomial_lift_condition_3 := by
  intro h ι κ φ _ _ _ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation z ρ u p _ N
      y' hy i C A bounded_automorphy_condition ana_102 h₀ h₁ h₂ h₃
  obtain ⟨S, hS, hm, hA⟩ :=
      ArithmeticGrowth.polynomial_height_criterion_1 h ι κ φ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation z ρ u p N
          y' hy i C A bounded_automorphy_condition ana_102
      h₀ h₁ h₂ h₃
  exact ⟨S, hS, hm, dual_lattice_coordinate_bound i hA⟩

end ExplicitBounds_1.FinitePolynomialData
