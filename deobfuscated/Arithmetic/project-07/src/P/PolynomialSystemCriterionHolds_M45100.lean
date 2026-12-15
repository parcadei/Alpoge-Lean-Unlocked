import P.CardCommonZerosLeOfNotDvd_M61888
import P.DepthLeExplicitBound_M70878

noncomputable section
namespace w_arith.ConstantTuple_1.PolynomialCoordinates_4
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open Ari_102.Pri_101 (BoundedLatticePairs)

theorem mem_lattice_list_span {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N} (x₀ : BoundedLatticePairs (SevenIndexConstraint ι V)) (l : List (BoundedLatticePairs (SevenIndexConstraint ι V))) :
    q ∈ dual_lattice_submodule p dep N y (BoundedLatticePairs.fold_lattice_pairs x₀ l) ↔ q ∈ dual_lattice_submodule p dep N y x₀ ∧ ∀ w ∈ l, q ∈ dual_lattice_submodule p dep N y w := by
  induction l with
  | nil => exact ⟨fun h => ⟨h, fun _ hw => absurd hw List.not_mem_nil⟩, fun h => h.1⟩
  | cons a l ih =>
    show q ∈ dual_lattice_submodule p dep N y a ⊓ dual_lattice_submodule p dep N y (BoundedLatticePairs.fold_lattice_pairs x₀ l) ↔ _
    rw [Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto

variable [Pol_100]

theorem summand_degree_bound {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k p : ℕ} [Fact p.Prime] {N : ℝ}
    {y : analytic_ideal_condition_1 ι s (derivation_pairing ι n s k) → CompatibleLevelOperators ι κ φ s → ℤ} (i : Fin s) :
    dual_lattice_submodule p (summand_degree ι κ φ n s) N y (ConstantTuple_1.map_111 κ n i) ≤ dual_lattice_submodule p (summand_degree ι κ φ n s) N y (map_111 κ n i) := by
  intro q hq
  unfold ConstantTuple_1.map_111 at hq
  unfold map_111
  rw [mem_lattice_list_span] at hq ⊢
  refine ⟨hq.1, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact hq.2 _ (List.mem_map.2 ⟨lift_exponent_index g, by simp, rfl⟩)

theorem polynomial_system_criterion_holds : witt_evaluation_of_elimination := by
  intro h ι κ φ _ _ _ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation z ρ u p _ N y' hρ hy i B A ana_102 h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := Sized_1.polynomial_system_criterion_holds h ι κ φ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation z ρ u p N y' hρ hy i B A ana_102 h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (summand_degree_bound i) _ hA⟩

theorem polynomial_elimination_bound_holds : lattice_compatibility_of_initial_term_power := by
  intro h ι κ φ _ _ _ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation z ρ u p _ N y' hu hy i f gg E A ana_102 h₀ h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := Sized_1.polynomial_elimination_bound_holds h ι κ φ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation z ρ u p N y' hu hy i f gg E A ana_102 h₀ h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (summand_degree_bound i) _ hA⟩

theorem polynomial_size_condition_holds : lattice_compatibility_of_monomial_remainder := by
  intro h ι κ φ _ _ _ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation z ρ u p _ N y' hy i C A bounded_automorphy_condition ana_102 h₀ h₁ h₂ h₃
  obtain ⟨S, hS, hm, hA⟩ := Sized_1.polynomial_size_condition_holds h ι κ φ n s k c1 c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation z ρ u p N y' hy i C A bounded_automorphy_condition ana_102 h₀ h₁ h₂ h₃
  exact ⟨S, hS, hm, summand_degree_bound i hA⟩

end w_arith.ConstantTuple_1.PolynomialCoordinates_4
