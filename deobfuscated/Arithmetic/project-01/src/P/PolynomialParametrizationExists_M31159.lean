import P.WeightFiltrationSubmoduleInclusion_M42997
import P.PrimeIndexConditionHolds_M60053

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField ConstantTuple_1
open Ari_102.Pri_101 (BoundedLatticePairs subspace_distance_3)

namespace has_polynomial_parametrization
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → witt_vector_ring p}

omit [Fintype ι] in
theorem constraint_le_dual_annihilator (x : BoundedLatticePairs (SevenIndexConstraint ι V)) :
    x.eval (constraint_submodule p dep N y) ≤ (dual_lattice_submodule_1 p dep N y x).dualAnnihilator := by
  induction x with
  | atom a =>
    cases a <;> exact le_rfl
  | sup x x' hx hx' =>
    show x.eval (constraint_submodule p dep N y) ⊔ x'.eval (constraint_submodule p dep N y) ≤
      (dual_lattice_submodule_1 p dep N y x ⊓ dual_lattice_submodule_1 p dep N y x').dualAnnihilator
    exact sup_le (hx.trans (Submodule.dualAnnihilator_anti inf_le_left))
      (hx'.trans (Submodule.dualAnnihilator_anti inf_le_right))
  | inf x x' hx hx' =>
    show x.eval (constraint_submodule p dep N y) ⊓ x'.eval (constraint_submodule p dep N y) ≤
      (dual_lattice_submodule_1 p dep N y x ⊔ dual_lattice_submodule_1 p dep N y x').dualAnnihilator
    rw [Submodule.dualAnnihilator_sup_eq]
    exact inf_le_inf hx hx'

theorem constraint_eval_bound (x : BoundedLatticePairs (SevenIndexConstraint ι V)) :
    (dual_lattice_submodule_1 p dep N y x).map (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).subtype ≤
      homogeneous_dehomogenization_bound p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N (x.eval (constraint_submodule p dep N y)) := by
  have h := dehomogenization_bound_antitone.1 (constraint_le_dual_annihilator (p := p) (dep := dep) (N := N) (y := y) x)
  refine le_trans ?_ h
  have e : (dual_lattice_submodule_1 p dep N y x).dualAnnihilator =
      exists_bounded_integral_polynomial p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N ((dual_lattice_submodule_1 p dep N y x).map (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).subtype) := by
    rw [exists_bounded_integral_polynomial, Submodule.comap_map_eq_of_injective (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).injective_subtype]
  rw [e, polynomial_submodule_eq_inf]
  exact le_inf le_rfl (Submodule.map_subtype_le _ _)

theorem local_coefficient_bound_2 (v : V) (θ : ℝ) :
    (BoundedLatticePairs.atom (SevenIndexConstraint.t v Finset.univ θ) : BoundedLatticePairs (SevenIndexConstraint ι V)).eval (constraint_submodule p dep N y) =
      exists_bounded_integral_polynomial p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N (weight_filtration_submodule dep (PrimeLocalAnalysis.padic_matrix_set_transform p) (y v) (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero Finset.univ) (θ * N)) :=
  rfl

end has_polynomial_parametrization

open has_polynomial_parametrization in
theorem polynomial_parametrization_exists : has_polynomial_parametrization := by
  intro ι V _ _ p _ dep N y v θ x' F hF _ hG
  have hb : ∀ Q ∈ weight_filtration p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (θ * N),
      F * Q ∈ homogeneous_dehomogenization_bound p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N (x'.eval (constraint_submodule p dep N y)) := by
    intro Q hQ
    obtain ⟨h, hA⟩ := hG Q hQ
    have hm := Submodule.mem_map_of_mem (f := (uniform_projective_property p dep (PrimeLocalAnalysis.padic_matrix_set_transform p) N).subtype) hA
    exact constraint_eval_bound x' hm
  have key := weight_filtration_finrank_le (N := N) (b := x'.eval (constraint_submodule p dep N y)) (θ := θ * N) hF hb
  rw [← local_coefficient_bound_2 (N := N) (y := y) v θ] at key
  rw [lattice_pair_comparison]
  exact div_le_div_of_nonneg_right key (Nat.cast_nonneg _)

end w_arith.AllDegreesForm_1.DifferentialHypotheses
