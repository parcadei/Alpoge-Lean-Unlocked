module
public import P.ExistsBoundedCommonDenominator_M02991
public import P.ProdPowAddSingle_M46118
import all P.ProdPowAddSingle_M46118

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain AbcStatement_1
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

theorem Frame.residue_degree_independence_bound {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ} {F K : Type} [Field F] [NumberField F]
    [Field K] [Algebra F K] {J : ℝ} {η : Frame F K} {k m n D : ℕ} {u : Fin m → K} (hm : m ≤ G^[i] b)
    (hn : η.residue_degree_eq_finrank_of_surjective ≤ n) (hu : LinearIndependent F u) (noe_100 : ∀ a, η.local_value_condition D (η.triv k (u a)))
    (trace_bound_of_entry_bounds : ∀ γ : Fin m → ℕ, ∑ a, γ a ≤ n → ∀ j,
      (field_weight_filtration F J).size ((η.polynomial_of_adjoin_element (∏ a, η.triv k (u a) ^ γ a)).coeff j) ≤ G^[i] b) :
    ∃ (γ : Fin m → Fin m → ℕ) (I : Fin m → ℕ) (M : Matrix (Fin m) (Fin m) F), (∀ r, ∑ a, γ r a < n) ∧
      (∀ a r, (field_weight_filtration F J).size (M a r) ≤ G^[i + 5] b) ∧
      ∀ (x : Fin m → F) a, x a = ∑ r, M a r * η.frame_monomial_coefficient k u (γ r) (I r) (∑ e, x e • u e) := by
  have hreg : ∀ a, η.plane_parametrization_condition (η.triv k (u a)) := fun a => (noe_100 a).1
  let A : Matrix (Frame.arithmetic_parameter_space m n D) (Fin m) F :=
    Matrix.of fun p a => η.frame_monomial_coefficient k u p.1.1 p.1.2 (u a)
  have hind : LinearIndependent F A.col :=
    Frame.linear_independent_evaluation_matrix hn noe_100 hu fun a => Submodule.subset_span ⟨a, rfl⟩
  have hA : ∀ p a, (field_weight_filtration F J).size (A p a) ≤ G^[i] b := by
    intro p a
    have h := trace_bound_of_entry_bounds (p.1.1 + Pi.single a 1) (by simpa [Finset.sum_add_distrib] using p.2.1) p.1.2
    rwa [prod_pow_add_single] at h
  obtain ⟨I, M, h_mem_252, hM⟩ := exists_bounded_matrix_representation hG hm hind hA
  refine ⟨fun r => (I r).1.1, fun r => (I r).1.2, M, fun r => (I r).2.1, hM, fun x a => ?_⟩
  simp_rw [Frame.frame_coeff_sum_smul hreg hreg]
  have key : (M * A.submatrix I id).mulVec x = x := by rw [h_mem_252, Matrix.one_mulVec]
  conv_lhs => rw [← key]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply, id, Finset.sum_mul,
    Finset.mul_sum, A, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ => by ring

end w_arith.scalar_extension_condition_1
