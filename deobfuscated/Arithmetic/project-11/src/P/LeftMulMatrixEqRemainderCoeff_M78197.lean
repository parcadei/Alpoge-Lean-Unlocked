import P.FgAdjoinAndIsTranscendenceBasis_M51297

noncomputable section
namespace ExplicitBounds_1.Curves_1
open Polynomial

variable {K : Type} [Field K]

private theorem polynomial_condition_const {a : ℕ} {b : ℤ} {c : K[X]} (h : c ≠ 0 → (c.natDegree : ℤ) ≤ b) :
    iterated_polynomial_condition_1 a b (C c) := by
  intro i hi
  rw [coeff_C] at hi ⊢
  split_ifs at hi ⊢ with h0
  · subst h0
    simpa using h hi
  · exact absurd rfl hi

private theorem polynomial_ideal_condition_prod {a : ℕ} {ι : Type*} (s : Finset ι) (b : ι → ℤ) (f : ι → K[X][X])
    (h : ∀ i ∈ s, iterated_polynomial_condition_1 a (b i) (f i)) : iterated_polynomial_condition_1 a (∑ i ∈ s, b i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using polynomial_condition_const (a := a) (b := 0) (c := (1 : K[X])) fun _ => by simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact (h j (s.mem_insert_self j)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem left_mul_matrix_eq_remainder_coeff {G : K[X][X]} (hG : G.Monic) (u : K[X][X])
    (i j : Fin (AdjoinRoot.powerBasis' hG).dim) :
    Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u) i j =
      ((u * X ^ (j : ℕ)) %ₘ G).coeff i := by
  rw [Algebra.leftMulMatrix_eq_repr_mul]
  simp only [PowerBasis.coe_basis, AdjoinRoot.powerBasis'_gen]
  rw [← AdjoinRoot.mk_X, ← map_pow, ← map_mul]
  rfl

private theorem adjoin_root_left_mul_matrix_eq {a N n : ℕ} {G u : K[X][X]} (hG : G.Monic)
    (hN : G.natDegree = N) (h_loc_2234 : iterated_polynomial_condition_1 a (a * N) G) (hu : iterated_polynomial_condition_1 a n u) :
    iterated_polynomial_condition_1 n (N * n : ℕ)
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly := by
  set M := Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u) with hM
  have hentry : ∀ i j : Fin _, M i j ≠ 0 →
      ((M i j).natDegree : ℤ) + a * (i : ℕ) ≤ n + a * (j : ℕ) := by
    intro i j h
    rw [hM, left_mul_matrix_eq_remainder_coeff] at h ⊢
    have hX : iterated_polynomial_condition_1 a (a * (j : ℕ) : ℕ) ((X : K[X][X]) ^ (j : ℕ)) := by
      simpa using iterated_polynomial_condition_1.abs_monomial_le_sup_pow (K := K) (a := a) 0 j
    simpa using ((iterated_polynomial_condition_1.height_mod_div_monic hG hN h_loc_2234 (hu.mul hX)).1 i h)
  have hchar : ∀ i j : Fin _,
      iterated_polynomial_condition_1 n (n + a * (j : ℕ) - a * (i : ℕ)) (M.charmatrix i j) := by
    intro i j
    by_cases hij : i = j
    · subst hij
      have hX : iterated_polynomial_condition_1 n n (X : K[X][X]) := by
        simpa using iterated_polynomial_condition_1.abs_monomial_le_sup_pow (K := K) (a := n) 0 1
      simpa using hX.fg_adjoin_and_is_transcendence_basis (polynomial_condition_const fun h => by linarith [hentry i i h])
    · simpa [hij] using (polynomial_condition_const fun h => by linarith [hentry i j h]).exi_106
  have hsum : ∀ σ : Equiv.Perm (Fin (AdjoinRoot.powerBasis' hG).dim),
      ∑ j : Fin _, ((n : ℤ) + a * (j : ℕ) - a * (σ j : ℕ)) = (N * n : ℕ) := by
    intro σ
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Equiv.sum_comp σ fun j => (a : ℤ) * (j : ℕ), add_sub_cancel_right, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, AdjoinRoot.powerBasis'_dim, hN, nsmul_eq_mul]
    push_cast
    ring
  change iterated_polynomial_condition_1 n _ M.charmatrix.det
  rw [Matrix.det_apply]
  refine Finset.sum_induction _ (iterated_polynomial_condition_1 n _) (fun _ _ => iterated_polynomial_condition_1.add) (iterated_polynomial_condition_1.exists_bounded_local_ideal_expansion _) ?_
  intro σ _
  have height_bound_prod := hsum σ ▸ polynomial_ideal_condition_prod _ _ _ fun j _ => hchar (σ j) j
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simpa [h] using height_bound_prod
  · simpa [h] using height_bound_prod.exi_106

theorem left_mul_matrix_entry_bound {K : Type} [Field K] {a N n : ℕ} {G u : K[X][X]}
    (hG : G.Monic) (hN : G.natDegree = N) (h_loc_2234 : iterated_polynomial_condition_1 a (a * N : ℕ) G)
    (hu : iterated_polynomial_condition_1 a (n : ℕ) u) {i : ℕ} (hi : i ≤ N) :
    ((Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly.coeff
      (N - i)).natDegree ≤ i * n := by
  have h := adjoin_root_left_mul_matrix_eq hG hN (by exact_mod_cast h_loc_2234) hu
  set P := (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G u)).charpoly
  by_cases h0 : P.coeff (N - i) = 0
  · simp [h0]
  · have e := h (N - i) h0
    push_cast [Nat.cast_sub hi] at e
    have key : ((P.coeff (N - i)).natDegree : ℤ) ≤ i * n := by linarith
    exact_mod_cast key

end ExplicitBounds_1.Curves_1
