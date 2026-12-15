module

public import P.PolynomialExpressionBoundMapOfMonomial_M92575

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace Ari_102.Pri_101.PrimeResidueMatrices
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} (a b c : M.F)

theorem interpolant_zero : theta_triple_profile a b c (0 : padic_matrix_set_transform p) = a := ite_eq_left rfl
theorem interpolant_one : theta_triple_profile a b c (1 : padic_matrix_set_transform p) = b := by simp [theta_triple_profile]
theorem interpolant_infty : theta_triple_profile a b c ∞ = c := by simp [theta_triple_profile]
theorem forall_projective_residues {P : OnePoint (padic_matrix_set_transform p) → Prop} : (∀ v ∈ projective_residue_finset p, P v) ↔ P (0 : padic_matrix_set_transform p) ∧ P (1 : padic_matrix_set_transform p) ∧ P ∞ := by
  simp only [projective_residue_finset, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]

abbrev exists_closed_set_dimension_bound (s : OnePoint (padic_matrix_set_transform p)) : M.F := finite_point_modification p (projective_residue_finset p) (theta_triple_profile a b c) s

theorem interpolation_reflection (s : padic_matrix_set_transform p) : exists_closed_set_dimension_bound b a c (1 - s : padic_matrix_set_transform p) = exists_closed_set_dimension_bound a b c s := by
  classical
  let γ : GL (Fin 2) (padic_matrix_set_transform p) := Matrix.GeneralLinearGroup.mkOfDetNeZero !![-1, 1; 0, 1] (by simp)
  have fin : ∀ t : padic_matrix_set_transform p, γ • (t : OnePoint (padic_matrix_set_transform p)) = (1 - t : padic_matrix_set_transform p) := fun t => by
    simp [γ, OnePoint.smul_some_eq_ite, neg_add_eq_sub]
  have e₀ : γ • ((0 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = (1 : padic_matrix_set_transform p) := by rw [fin, sub_zero]
  have e₁ : γ • ((1 : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) = (0 : padic_matrix_set_transform p) := by rw [fin, sub_self]
  have e : γ • (∞ : OnePoint (padic_matrix_set_transform p)) = ∞ := by simp [γ, OnePoint.smul_infty_eq_ite]
  have nodes : (projective_residue_finset p).image (γ • ·) = projective_residue_finset p := by
    simp only [projective_residue_finset, Finset.image_insert, Finset.image_singleton, e₀, e₁, e]
    exact Finset.insert_comm ..
  rw [exists_closed_set_dimension_bound, exists_closed_set_dimension_bound, ← finite_point_modification_smul p _ (theta_triple_profile a b c) s γ, nodes, fin]
  refine finite_point_modification_congr p _ _ _ _ (forall_projective_residues.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 e₁.symm, interpolant_zero, interpolant_one]
  · rw [inv_smul_eq_iff.2 e₀.symm, interpolant_zero, interpolant_one]
  · rw [inv_smul_eq_iff.2 e.symm, interpolant_infty, interpolant_infty]

section indexed_configuration
variable {a b c} {N : Sig_100 M} (ha : N.weighted_witt_matrix_condition a) (hb : N.weighted_witt_matrix_condition b) (hc : N.weighted_witt_matrix_condition c) (s : OnePoint (padic_matrix_set_transform p))
include ha hb hc
private theorem theta_triple_weighted_condition : ∀ v ∈ projective_residue_finset p, N.weighted_witt_matrix_condition (theta_triple_profile a b c v) :=
  forall_projective_residues.2 ⟨by rwa [interpolant_zero], by rwa [interpolant_one], by rwa [interpolant_infty]⟩
theorem weighted_matrix_interpolation : N.weighted_witt_matrix_condition (exists_closed_set_dimension_bound a b c s) := weighted_condition_finite_modification p _ _ s N.adj_100 (theta_triple_weighted_condition ha hb hc)
theorem interpolation_add_up : exists_closed_set_dimension_bound a b (c ⊞₂ N.up) s = exists_closed_set_dimension_bound a b c s ⊞₂ N.up := by
  classical
  have keep := finite_modification_add_smul p _ _ s N.adj_100 (theta_triple_weighted_condition ha hb hc) fun v => if v = ∞ then 1 else 0
  rw [Finset.sum_ite_eq', ite_eq_left (by simp [projective_residue_finset]), one_smul] at keep
  refine (finite_point_modification_congr p _ _ _ _ (forall_projective_residues.2 ⟨?_, ?_, ?_⟩)).trans keep
  · rw [interpolant_zero, interpolant_zero, ite_eq_right (OnePoint.coe_ne_infty _), MetricCone.nnreal_zero_smul, box_zero_eq_top]
  · rw [interpolant_one, interpolant_one, ite_eq_right (OnePoint.coe_ne_infty _), MetricCone.nnreal_zero_smul, box_zero_eq_top]
  · rw [interpolant_infty, interpolant_infty, ite_eq_left rfl, one_smul]
end indexed_configuration

theorem interpolation_equivariant {m : ℕ} {κ : ℝ} (X : EquivariantPrimeFamily m M κ) (g : fib_100 p m) (s : OnePoint (padic_matrix_set_transform p)) :
    X.a g • exists_closed_set_dimension_bound a b c s = exists_closed_set_dimension_bound (X.a g • a) (X.a g • b) (X.a g • c) s := by
  refine (measure_hom_of_singleton_bounds p _ _ s (X.act.hom g) (X.act.eta_100 g Unit)).symm.trans
    (finite_point_modification_congr p _ _ _ _ (forall_projective_residues.2 ⟨?_, ?_, ?_⟩))
  · rw [interpolant_zero, interpolant_zero]; rfl
  · rw [interpolant_one, interpolant_one]; rfl
  · rw [interpolant_infty, interpolant_infty]; rfl

end Ari_102.Pri_101.PrimeResidueMatrices
