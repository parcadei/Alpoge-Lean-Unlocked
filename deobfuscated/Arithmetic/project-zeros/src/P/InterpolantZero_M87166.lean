module

public import P.PolynomialExpressionBoundMapOfMonomial_M92575

@[expose] public section

open scoped NNReal OnePoint
noncomputable section
namespace Ari_102.Pri_101.PrimeResidueMatrices
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} (a b c : M.F)

theorem interpolant_zero : theta_triple_profile a b c (0 : padic_matrix_set_transform p) = a := by
  simp [theta_triple_profile]
theorem interpolant_one : theta_triple_profile a b c (1 : padic_matrix_set_transform p) = b := by
  simp [theta_triple_profile]
theorem interpolant_infty : theta_triple_profile a b c ∞ = c := by
  simp [theta_triple_profile]
theorem forall_projective_residues {P : OnePoint (padic_matrix_set_transform p) → Prop} : (∀ v ∈ projective_residue_finset p, P v) ↔
    P (0 : padic_matrix_set_transform p) ∧ P (1 : padic_matrix_set_transform p) ∧ P ∞ := by
  simp [projective_residue_finset]

abbrev exists_closed_set_dimension_bound (s : OnePoint (padic_matrix_set_transform p)) : M.F := finite_point_modification p (projective_residue_finset p) (theta_triple_profile a b c) s

theorem interpolation_reflection (s : padic_matrix_set_transform p) : exists_closed_set_dimension_bound b a c (1 - s : padic_matrix_set_transform p) = exists_closed_set_dimension_bound a b c s := by
  classical
  let γ : GL (Fin 2) (padic_matrix_set_transform p) := .mkOfDetNeZero !![-1, 1; 0, 1] (by simp [Matrix.det_fin_two])
  have hγ : ∀ t : padic_matrix_set_transform p, γ • (t : OnePoint (padic_matrix_set_transform p)) = ((1 - t : padic_matrix_set_transform p) : OnePoint (padic_matrix_set_transform p)) :=
      fun t => by
    simp [γ, OnePoint.smul_some_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]
    ring_nf
  have hi : γ • (∞ : OnePoint (padic_matrix_set_transform p)) = ∞ := by
    simp [γ, OnePoint.smul_infty_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero]
  have hN : (projective_residue_finset p).image (γ • ·) = projective_residue_finset p := by
    simp [projective_residue_finset, hγ, hi, Finset.image_insert, Finset.insert_comm]
  unfold exists_closed_set_dimension_bound
  rw [← finite_point_modification_smul p (projective_residue_finset p) (theta_triple_profile a b c) s γ, hN, hγ]
  refine finite_point_modification_congr _ _ _ _ _ (forall_projective_residues.2 ⟨?_, ?_, ?_⟩)
  · rw [inv_smul_eq_iff.2 (by rw [hγ, sub_self]), interpolant_zero, interpolant_one]
  · rw [inv_smul_eq_iff.2 (by rw [hγ, sub_zero]), interpolant_zero, interpolant_one]
  · rw [inv_smul_eq_iff.2 hi.symm, interpolant_infty, interpolant_infty]

section indexed_configuration
variable {a b c} {N : Sig_100 M} (ha : N.weighted_witt_matrix_condition a) (hb : N.weighted_witt_matrix_condition b) (hc : N.weighted_witt_matrix_condition c)
  (s : OnePoint (padic_matrix_set_transform p))
include ha hb hc
private theorem theta_triple_weighted_condition : ∀ v ∈ projective_residue_finset p, N.weighted_witt_matrix_condition (theta_triple_profile a b c v) := by
  exact forall_projective_residues.2 ⟨by rwa [interpolant_zero], by rwa [interpolant_one], by rwa [interpolant_infty]⟩
theorem weighted_matrix_interpolation : N.weighted_witt_matrix_condition (exists_closed_set_dimension_bound a b c s) := by
  exact weighted_condition_finite_modification p _ _ s N.adj_100 (theta_triple_weighted_condition ha hb hc)
theorem interpolation_add_up : exists_closed_set_dimension_bound a b (c ⊞₂ N.up) s = exists_closed_set_dimension_bound a b c s ⊞₂ N.up := by
  classical
  have key := finite_modification_add_smul p (projective_residue_finset p) (theta_triple_profile a b c) s N.adj_100 (theta_triple_weighted_condition ha hb hc)
    fun v => if v = ∞ then 1 else 0
  rw [show ∑ v ∈ projective_residue_finset p, (if v = ∞ then 1 else 0 : ℝ≥0) = 1 by simp [projective_residue_finset], one_smul] at key
  rw [← key]
  exact finite_point_modification_congr _ _ _ _ _ (forall_projective_residues.2 ⟨by simp [interpolant_zero, MetricCone.nnreal_zero_smul],
    by simp [interpolant_one, MetricCone.nnreal_zero_smul], by simp [interpolant_infty]⟩)
end indexed_configuration

theorem interpolation_equivariant {m : ℕ} {κ : ℝ} (X : EquivariantPrimeFamily m M κ) (g : fib_100 p m) (s : OnePoint (padic_matrix_set_transform p)) :
    X.a g • exists_closed_set_dimension_bound a b c s = exists_closed_set_dimension_bound (X.a g • a) (X.a g • b) (X.a g • c) s := by
  refine (measure_hom_of_singleton_bounds p _ _ s (X.act.hom g) (X.act.eta_100 g Unit)).symm.trans
    (finite_point_modification_congr _ _ _ _ _ fun v _ => ?_)
  unfold theta_triple_profile
  split_ifs <;> rfl

end Ari_102.Pri_101.PrimeResidueMatrices
