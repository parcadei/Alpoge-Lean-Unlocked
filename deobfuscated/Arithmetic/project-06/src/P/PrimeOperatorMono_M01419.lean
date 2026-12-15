import P.ValuationPatchCover_M49207

open scoped ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module

variable {A : DenseRationalPlaceSystem} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : PrimeLocalModels A F}
namespace PrimeLocalModels

private theorem prime_operator_mono (B : PrimeLocalModels A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) {S S' : (B.pl ℓ).T.toint_102.Sub ι} (h : S ≤ S') : B.op ℓ t S ≤ B.op ℓ t S' := by
  have := B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left

private theorem operation_zero_eq_bot (B : PrimeLocalModels A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : (B.pl ℓ).T.toint_102.Sub ι) : B.op ℓ (0 : Matrix κ ι (𝓞 F)) S = ⊥ := by
  have h := B.matrix_identity_at_prime ℓ (0 : Matrix κ ι ℤ) S
  rw [int_102.Sub.map_zero_matrix] at h
  simpa [cast_int_matrix] using h

private theorem op_sum_le_sup (B : PrimeLocalModels A F) (ℓ : Nat.Primes) {ι κ α : Type} [Fintype ι] [Fintype κ]
    (s : Finset α) (f : α → Matrix κ ι (𝓞 F)) (S : (B.pl ℓ).T.toint_102.Sub ι) :
    B.op ℓ (∑ x ∈ s, f x) S ≤ s.sup fun x => B.op ℓ (f x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [operation_zero_eq_bot]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (B.op_add ℓ _ _ S).trans (sup_le_sup_left ih _)

omit [NumberField F] in
private theorem integer_matrix_scalar_factorization {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (k : κ) (i : ι) (a : 𝓞 F) :
    Matrix.single k i a = cast_int_matrix (𝓞 F) (reindex_matrix ℤ fun _ : Unit => k).transpose *
      ((Matrix.of fun _ _ : Unit => a) * cast_int_matrix (𝓞 F) (reindex_matrix ℤ fun _ : Unit => i)) := by
  ext k' i'
  by_cases hk : k' = k <;> by_cases hi : i' = i <;>
    simp [Matrix.mul_apply, reindex_matrix, cast_int_matrix, hk, hi, @eq_comm _ k k', @eq_comm _ i i']

theorem op_pow_le_of_patch_cover (B : PrimeLocalModels A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F))
    (n : B.X ℓ) (hn : B.ValuationPatchCover ℓ n) : B.op ℓ t (n.pt.1.pow ι) ≤ n.pt.1.pow κ := by
  classical
  rw [Matrix.matrix_eq_sum_single t]
  refine (op_sum_le_sup B ℓ _ _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (op_sum_le_sup B ℓ _ _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [integer_matrix_scalar_factorization, B.op_mul, B.op_mul, B.matrix_identity_at_prime, B.matrix_identity_at_prime]
  have height_bihomogeneous_le : (n.pt.1.pow ι).map (reindex_matrix ℤ fun _ : Unit => i) ≤ n.pt.1 := by
    simpa [int_102.Sub.pow_unit_1] using int_102.Sub.map_pow_le_pow_1 (reindex_matrix ℤ fun _ : Unit => i) n.pt.1
  have aev_102 := (prime_operator_mono B ℓ _ height_bihomogeneous_le).trans (hn (t k i))
  refine (int_102.Sub.map_monomial_1 _ aev_102).trans ?_
  simpa [int_102.Sub.pow_unit_1] using int_102.Sub.map_pow_le_pow_1 (reindex_matrix ℤ fun _ : Unit => k).transpose (n.pt.1.pow Unit)

end PrimeLocalModels

end w_arith.AllDegreesForm_1
