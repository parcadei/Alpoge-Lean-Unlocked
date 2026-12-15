import P.HeightEstimateOfQuarticDuplication_M79423
import P.NormSqMulPowLeSumOfSquares_M35370
import P.MatrixBoundsOfEntrywiseApprox_M39406

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.B.FieldMatrixSubspaces.Q
open Matrix finite_scale_index finite_scale_index.L
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E Le)

variable {B j R : ℕ} {q : ℚ}
theorem height_axioms_inv (h : HeightAxioms B q) : HeightAxioms B q⁻¹ := by
  rcases eq_or_ne q 0 with rfl | z
  · rwa [_root_.inv_zero]
  exact ⟨by simpa [Rat.num_inv, Int.natAbs_mul, Int.natAbs_sign_of_ne_zero (Rat.num_ne_zero.2 z)] using h.2,
    by rw [Rat.den_inv_of_ne_zero z]; exact h.1⟩
theorem log_height_prod_le_1 {ι : Type} {f : ι → ℚ} (s : Finset ι) (h : ∀ i, HeightAxioms B (f i)) : HeightAxioms (B ^ s.card) (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨by simp, by simp⟩
  | cons a s ha ih => rw [Finset.prod_cons, Finset.card_cons, pow_succ']; exact height_axioms_mul (h a) ih
section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {M : Matrix κ κ ℚ} (g : ContainsSpecialLinear_1 R) (l : Fintype.card κ ≤ R) (h : rational_matrix_bound j R M)
include g l h
theorem det_mem_residue_subgroup : residue_subgroup (j + 5) R M.det := by
  rw [det_apply]
  refine residue_subgroup.pol_100 g (Fintype.card_perm (α := κ) ▸ (Le.measure_singleton_eq_zero l).norm_group_error_le) fun σ => ?_
  have : residue_subgroup (j + 2) R (∏ i, M (σ i) i) := ⟨_, log_height_prod_le_1 _ fun i => (h _ i).differential_elimination_bound g, Le.pow (fun _ => le_rfl) (.measure_singleton_eq_zero l)⟩
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact this.exi_106
theorem rational_matrix_bound_inv : rational_matrix_bound (j + 6) R M⁻¹ := by
  rw [inv_def, Ring.inverse_eq_inv']
  refine rational_matrix_bound.smul ((det_mem_residue_subgroup g l h).imp fun _ a => ⟨height_axioms_inv a.1, a.2⟩) fun x y => adjugate_apply M x y ▸ det_mem_residue_subgroup g l fun u v => ?_
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [residue_subgroup.tendsto_of_flat_valuation_transfer, residue_subgroup.computable_ite False residue_subgroup.tendsto_of_flat_valuation_transfer, h u v]
end
theorem polynomial_expression_bound_map_of_monomials : finite_scale_index.PolynomialMatrixIntegrals.matrix_submodule_condition_3 := fun a b _ _ R A g la lb h => by
  classical
  obtain ⟨κ, _, _, f, l, e⟩ := exists_column_submatrix_factorization A
  have m : ∀ j, rational_matrix_bound j R (A.submatrix id f) := fun j x y => .measure_singleton_eq_zero (h _ _) le_rfl
  have t : ∀ j, rational_matrix_bound j R (A.submatrix id f)ᵀ := fun j x y => m j y x
  exact ⟨_, e, fun x y => residue_subgroup.con_101 (k := 0) g (rational_matrix_bound.mul g (l.trans lb) (rational_matrix_bound.mul g (l.trans lb) (fun x y => rational_matrix_bound.tendsto_of_flat_valuation_transfer x (f y))
    (rational_matrix_bound_inv g (l.trans lb) (rational_matrix_bound.mul g la (t 0) (m 0)))) (t _) x y)⟩
end PolynomialMethods.B.FieldMatrixSubspaces.Q
