module
public import P.NumberFieldScalarExtension_M03944

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField Kronecker
namespace com_125.Field
open Ari_102

section h_arg_6051
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)

omit [DecidableEq D] in
theorem repr_automorphism_apply (σ : L ≃ₐ[ℚ] L) (x : L) (a : D) :
    b.repr (σ x) a = ∑ c, automorphism_matrix b σ a c * b.repr x c := by
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

omit [DecidableEq D] in
theorem basis_repr_mul (y z : L) (a : D) : b.repr (y * z) a = ∑ c, b.repr (y * b c) a * b.repr z c := by
  conv_lhs => rw [← b.sum_repr z]
  simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

omit [Fintype D] in
theorem automorphism_matrix_one : automorphism_matrix b (1 : L ≃ₐ[ℚ] L) = 1 := by
  ext a c
  simp [automorphism_matrix, Matrix.one_apply, Finsupp.single_apply, eq_comm]

omit [DecidableEq D] in
theorem automorphism_matrix_mul (σ τ : L ≃ₐ[ℚ] L) : automorphism_matrix b (σ * τ) = automorphism_matrix b σ * automorphism_matrix b τ := by
  ext a c
  rw [Matrix.mul_apply]
  exact repr_automorphism_apply b σ (τ (b c)) a

variable {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

omit [Fintype D] [Fintype κ] in
theorem kronecker_automorphism_one : (1 : Matrix κ κ ℚ) ⊗ₖ automorphism_matrix b (1 : L ≃ₐ[ℚ] L) = 1 := by
  rw [automorphism_matrix_one, Matrix.one_kronecker_one]

omit [DecidableEq D] in
theorem kronecker_automorphism_mul (σ τ : L ≃ₐ[ℚ] L) :
    (1 : Matrix κ κ ℚ) ⊗ₖ automorphism_matrix b (σ * τ) =
      ((1 : Matrix κ κ ℚ) ⊗ₖ automorphism_matrix b σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ automorphism_matrix b τ) := by
  rw [automorphism_matrix_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem kronecker_automorphism_mul_inverse (σ : L ≃ₐ[ℚ] L) :
    ((1 : Matrix κ κ ℚ) ⊗ₖ automorphism_matrix b σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ automorphism_matrix b σ⁻¹) = 1 := by
  rw [← kronecker_automorphism_mul, mul_inv_cancel, kronecker_automorphism_one]

theorem kronecker_inverse_mul_automorphism (σ : L ≃ₐ[ℚ] L) :
    ((1 : Matrix κ κ ℚ) ⊗ₖ automorphism_matrix b σ⁻¹) * ((1 : Matrix κ κ ℚ) ⊗ₖ automorphism_matrix b σ) = 1 := by
  rw [← kronecker_automorphism_mul, inv_mul_cancel, kronecker_automorphism_one]

omit [DecidableEq D] in
theorem frame_base_change_equivariant (σ : L ≃ₐ[ℚ] L) (t : Matrix κ' κ L) :
    ((1 : Matrix κ' κ' ℚ) ⊗ₖ automorphism_matrix b σ) * derivation_frame_base_change b t = derivation_frame_base_change b (t.map σ) * ((1 : Matrix κ κ ℚ) ⊗ₖ automorphism_matrix b σ) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [derivation_frame_base_change, Matrix.map_apply]
  rw [← repr_automorphism_apply, map_mul, basis_repr_mul]
  rfl

omit [Fintype κ] in
theorem map_inv_smul_one (σ : L ≃ₐ[ℚ] L) (a : L) :
    (((σ⁻¹ : L ≃ₐ[ℚ] L) a) • (1 : Matrix κ κ L)).map σ = a • (1 : Matrix κ κ L) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

end h_arg_6051

section branch_index_type
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)
  {κ : Type} [Fintype κ] [DecidableEq κ]

theorem descent_eq_inverse_automorphism_map {M : int_102.{0} ℚ} (σ : L ≃ₐ[ℚ] L) (X : M.Sub (κ × D)) :
    X.map ((1 : Matrix κ κ ℚ) ⊗ₖ automorphism_matrix b σ) = X.exi_108 ((1 : Matrix κ κ ℚ) ⊗ₖ automorphism_matrix b σ⁻¹) :=
  int_102.Sub.map_eq_comap_of_inverse_2 (kronecker_automorphism_mul_inverse b σ) (kronecker_inverse_mul_automorphism b σ) X

theorem rank_invariant_under_automorphism {M : Fin_101.{0} ℚ} (σ : L ≃ₐ[ℚ] L) (X : M.Sub (κ × D)) :
    Fin_101.eta_100 (X.map ((1 : Matrix κ κ ℚ) ⊗ₖ automorphism_matrix b σ)) = Fin_101.eta_100 X := by
  have h0 : (⊥ : M.Sub (κ × D)).exi_108 ((1 : Matrix κ κ ℚ) ⊗ₖ automorphism_matrix b σ) = ⊥ := by
    rw [← int_102.Sub.map_eq_comap_of_inverse_2 (kronecker_inverse_mul_automorphism b σ) (kronecker_automorphism_mul_inverse b σ), int_102.Sub.map_bot_1]
  rw [Fin_101.weight_eq_map_add_inf_ker ((1 : Matrix κ κ ℚ) ⊗ₖ automorphism_matrix b σ) X, h0, inf_bot_eq, Fin_101.bottom_weight_eq_zero, add_zero]

end branch_index_type

theorem NumberFieldScalarExtension.automorphism_subspace_transport {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    {b : Module.Basis D ℚ L} {A : DenseRationalPlaceSystem} (chart_linear_comp_eq_transition : NumberFieldScalarExtension L b A) (σ : L ≃ₐ[ℚ] L) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S : chart_linear_comp_eq_transition.W.M.Sub κ) :
    ∃ S', chart_linear_comp_eq_transition.e κ S' = (chart_linear_comp_eq_transition.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ automorphism_matrix b σ) := by
  refine chart_linear_comp_eq_transition.exists_preimage_of_test_bounds _ ?_
  intro a
  calc ((chart_linear_comp_eq_transition.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ automorphism_matrix b σ)).map (derivation_frame_base_change b (a • (1 : Matrix κ κ L)))
      = ((chart_linear_comp_eq_transition.e κ S).map (derivation_frame_base_change b (((σ⁻¹ : L ≃ₐ[ℚ] L) a) • (1 : Matrix κ κ L)))).map ((1 : Matrix κ κ ℚ) ⊗ₖ automorphism_matrix b σ) := by
        rw [int_102.Sub.ring_map_comp_compatible, int_102.Sub.ring_map_comp_compatible, frame_base_change_equivariant, map_inv_smul_one]
    _ ≤ (chart_linear_comp_eq_transition.e κ S).map ((1 : Matrix κ κ ℚ) ⊗ₖ automorphism_matrix b σ) := int_102.Sub.map_monomial_1 _ (chart_linear_comp_eq_transition.map_scalar_le_2 S _)

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ]

theorem descent_one (S : h.W.M.Sub κ) : h.exists_independent_descent 1 κ S = S :=
  h.e_inj κ (by rw [h.integer_ring_compatibility, kronecker_automorphism_one, int_102.Sub.map_one_1])

theorem descent_mul (σ τ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub κ) : h.exists_independent_descent (σ * τ) κ S = h.exists_independent_descent σ κ (h.exists_independent_descent τ κ S) :=
  h.e_inj κ (by simp only [h.integer_ring_compatibility, kronecker_automorphism_mul, int_102.Sub.ring_map_comp_compatible])

theorem descent_sup (σ : L ≃ₐ[ℚ] L) (S S' : h.W.M.Sub κ) : h.exists_independent_descent σ κ (S ⊔ S') = h.exists_independent_descent σ κ S ⊔ h.exists_independent_descent σ κ S' :=
  h.e_inj κ (by simp only [h.integer_ring_compatibility, map_sup, int_102.Sub.subspace_correspondence_map_sup])

theorem descent_inf (σ : L ≃ₐ[ℚ] L) (S S' : h.W.M.Sub κ) : h.exists_independent_descent σ κ (S ⊓ S') = h.exists_independent_descent σ κ S ⊓ h.exists_independent_descent σ κ S' :=
  h.e_inj κ (by simp only [h.integer_ring_compatibility, map_inf, descent_eq_inverse_automorphism_map, int_102.Sub.comap_inf_1])

theorem independent_descent_mono (σ : L ≃ₐ[ℚ] L) {S S' : h.W.M.Sub κ} (hS : S ≤ S') : h.exists_independent_descent σ κ S ≤ h.exists_independent_descent σ κ S' := by
  have hsup := h.descent_sup σ S S'
  rw [sup_eq_right.mpr hS] at hsup
  exact sup_eq_right.mp hsup.symm

theorem descent_preserves_finite_rank (σ : L ≃ₐ[ℚ] L) (S : h.W.M.Sub κ) : Fin_101.eta_100 (h.exists_independent_descent σ κ S) = Fin_101.eta_100 S := by
  have hD : (Fintype.card h.D : ℝ) ≠ 0 := by
    have := h.b.index_nonempty
    exact_mod_cast Fintype.card_ne_zero
  apply mul_left_cancel₀ hD
  rw [← h.rank_map_eq_card_mul, ← h.rank_map_eq_card_mul, h.integer_ring_compatibility, rank_invariant_under_automorphism]

theorem descent_commutes_with_action (σ : L ≃ₐ[ℚ] L) (g : configuration_permutation_subgroup prime_measure_index) (S : h.W.M.Sub κ) :
    h.exists_independent_descent σ κ ((h.W.act.hom g).app κ S) = (h.W.act.hom g).app κ (h.exists_independent_descent σ κ S) :=
  h.e_inj κ (by simp only [h.integer_ring_compatibility, h.eqv_mul_vec, int_102.Hom.map_polynomial_action])

end Ext

end com_125.Field
