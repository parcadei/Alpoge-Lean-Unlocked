module
public import P.FrameCoeffSumSmul_M70934
public import P.ExistsSubmatrixLeftInverse_M13977

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain AbcStatement_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

private theorem prod_pow_add_single {R : Type*} [CommMonoid R] {m : ℕ} (u : Fin m → R) (γ : Fin m → ℕ)
    (a : Fin m) : ∏ c, u c ^ ((γ + Pi.single a 1 : Fin m → ℕ) c) = u a * ∏ c, u c ^ γ c := by
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, mul_comm (∏ c, u c ^ γ c)]
  simp [Pi.single_apply, pow_ite]

theorem independent_family_local_value_bound (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (η : Frame F K) (k n D : ℕ) (b : Fin m → K)
      (H : ℝ), 0 ≤ H → η.residue_degree_eq_finrank_of_surjective ≤ n → LinearIndependent F b → (∀ a, η.local_value_condition D (η.triv k (b a))) →
      (∀ γ : Fin m → ℕ, ∑ a, γ a ≤ n → ∀ i, ht ((η.polynomial_of_adjoin_element (∏ a, η.triv k (b a) ^ γ a)).coeff i) ≤ H) →
      ∃ (γ : Fin m → Fin m → ℕ) (i : Fin m → ℕ) (M : Matrix (Fin m) (Fin m) F), (∀ r, ∑ a, γ r a < n) ∧
        (∀ a r, ht (M a r) ≤ C * (H + 1)) ∧
        ∀ (x : Fin m → F) a, x a = ∑ r, M a r * η.frame_monomial_coefficient k b (γ r) (i r) (∑ e, x e • b e) := by
  obtain ⟨C, hC, mem_of_coeff_mem⟩ := exists_minor_of_bounded_columns m
  refine ⟨C, hC, ?_⟩
  intro F K _ _ _ _ η k n D b H hH hn hb noe_100 h_loc_19600
  have hreg : ∀ a, η.plane_parametrization_condition (η.triv k (b a)) := fun a => (noe_100 a).1
  let A : Matrix (Frame.arithmetic_parameter_space m n D) (Fin m) F :=
    Matrix.of fun p a => η.frame_monomial_coefficient k b p.1.1 p.1.2 (b a)
  have hind : LinearIndependent F A.col :=
    Frame.linear_independent_evaluation_matrix hn noe_100 hb fun a => Submodule.subset_span ⟨a, rfl⟩
  have h_le_7142 : ∀ p a, ht (A p a) ≤ H := by
    intro p a
    have h := h_loc_19600 (p.1.1 + Pi.single a 1) (by simpa [Finset.sum_add_distrib] using p.2.1) p.1.2
    rwa [prod_pow_add_single] at h
  obtain ⟨I, M, h_mem_252, hM⟩ := mem_of_coeff_mem F (Frame.arithmetic_parameter_space m n D) A H hH hind h_le_7142
  refine ⟨fun r => (I r).1.1, fun r => (I r).1.2, M, fun r => (I r).2.1, hM, fun x a => ?_⟩
  simp_rw [Frame.frame_coeff_sum_smul hreg hreg]
  have key : (M * A.submatrix I id).mulVec x = x := by rw [h_mem_252, Matrix.one_mulVec]
  conv_lhs => rw [← key]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.submatrix_apply, id, Finset.sum_mul,
    Finset.mul_sum, A, Matrix.of_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun e _ => by ring

end w_arith.scalar_extension_condition_1
