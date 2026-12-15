module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M22201
public import P.ExistsDualCoordinateExpansion_M36926

@[expose] public section

open Finset Polynomial

namespace Ari_102.FinitePolynomialFamilies

variable {V : Type} {X : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]

noncomputable def transition_polynomial_entry {M N : Type} [DecidableEq N] [Zero N] (W : Finset V) (t : ∀ v, X v × M → N → ℚ[X]) (v : V)
    (a : X v × M) (b : X v × N) : ℚ[X] :=
  if v ∈ W then if b.1 = a.1 then t v a b.2 else 0 else if b = (a.1, 0) then 1 else 0

theorem sum_product_kernel_transform {M N : Type} [Fintype N] [DecidableEq N] [Zero N] {W : Finset V} {q : V} (hq : q ∈ W)
    (t : ∀ v, X v × M → N → ℚ[X]) (T : (∀ v, X v) → ℚ) (x : ∀ v, X v × M) :
    ∑ z : ∀ v, X v × N, (∏ v, transition_polynomial_entry W t v (x v) (z v)) * C (exists_bounded_integer_kernel_generators T (finite_product_integrality (A := N) W) z) =
      (∑ ρ : N, ∏ v ∈ W, t v (x v) ρ) * C (T fun v => (x v).1) := by
  rw [sum_mul]
  refine (Fintype.sum_of_injective (fun ρ v => ((x v).1, if v ∈ W then ρ else 0)) (fun ρ ρ' h => ?_) _ _
    (fun z hz => ?_) fun ρ => ?_).symm
  · simpa [hq] using congrFun h q
  · by_contra h0
    have h1 : ∀ v, transition_polynomial_entry W t v (x v) (z v) ≠ 0 := fun v => prod_ne_zero_iff.1 (left_ne_zero_of_mul h0) v (mem_univ v)
    have h2 : ∀ u ∈ W, ∀ v ∈ W, (z u).2 = (z v).2 := by
      by_contra h
      simp [exists_bounded_integer_kernel_generators, finite_product_integrality, h] at h0
    refine hz ⟨(z q).2, funext fun v => ?_⟩
    have h3 := h1 v
    by_cases wed_100 : v ∈ W
    · have h4 : (z v).1 = (x v).1 := by
        by_contra h
        simp [transition_polynomial_entry, wed_100, h] at h3
      simp only [wed_100, ite_true]
      exact Prod.ext h4.symm (h2 q hq v wed_100)
    · have h4 : z v = ((x v).1, 0) := by
        by_contra h
        simp [transition_polynomial_entry, wed_100, h] at h3
      simp only [wed_100, ite_false, h4]
  · have hu : finite_product_integrality (A := N) W (fun v => if v ∈ W then ρ else 0) = 1 :=
      ite_eq_left fun u hu v wed_100 => by simp only [hu, wed_100, ite_true]
    simp only [exists_bounded_integer_kernel_generators, hu, mul_one]
    congr 1
    rw [← prod_ite_mem_eq]
    refine prod_congr rfl fun v _ => ?_
    by_cases wed_100 : v ∈ W <;> simp [transition_polynomial_entry, wed_100]

noncomputable def exists_integral_matrix_of_real_roots {M : ℕ} (N D : ℕ) (q s₀ : V) (c : ∀ v, X v → Fin M) (v : V) (a : X v × Fin M) (ρ : Fin N) :
    ℚ[X] :=
  if v = q then C ((polynomial_growth_and_local_extension ρ).coeff (a.2 + D)) * Polynomial.X ^ (M - a.2) ^ 2
  else (if v = s₀ then C (prime_ideal_extension_step ρ ^ (c v a.1 : ℕ)) * Polynomial.X ^ (c v a.1 * (M + 2 * D + (M - c v a.1))) else 1) *
    (equivariant_prime_family_bound D s₀ v a.2).comp (C (prime_ideal_extension_step ρ) * Polynomial.X ^ (2 * (M - c v a.1)))

omit [Fintype V] [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
theorem product_insert_kernel {M : ℕ} (N D : ℕ) {S : Finset V} {q s₀ : V} (hq : q ∉ S) (hs : s₀ ∈ S) (c : ∀ v, X v → Fin M)
    (x : ∀ v, X v × Fin M) {τ : Fin M} (hτ : ∀ s ∈ S, c s (x s).1 = τ) (ρ : Fin N) :
    ∏ v ∈ insert q S, exists_integral_matrix_of_real_roots N D q s₀ c v (x v) ρ =
      C ((polynomial_growth_and_local_extension ρ).coeff ((x q).2 + D)) * Polynomial.X ^ (M - (x q).2) ^ 2 *
        (C (prime_ideal_extension_step ρ ^ (τ : ℕ)) * Polynomial.X ^ (τ * (M + 2 * D + (M - τ))) *
          (∏ s ∈ S, equivariant_prime_family_bound D s₀ s (x s).2).comp (C (prime_ideal_extension_step ρ) * Polynomial.X ^ (2 * (M - τ)))) := by
  rw [prod_insert hq, exists_integral_matrix_of_real_roots, ite_eq_left rfl, Polynomial.prod_comp]
  congr 1
  have h : ∀ s ∈ S, exists_integral_matrix_of_real_roots N D q s₀ c s (x s) ρ =
      (if s = s₀ then C (prime_ideal_extension_step ρ ^ (τ : ℕ)) * Polynomial.X ^ (τ * (M + 2 * D + (M - τ))) else 1) *
        (equivariant_prime_family_bound D s₀ s (x s).2).comp (C (prime_ideal_extension_step ρ) * Polynomial.X ^ (2 * (M - τ))) := fun s hs => by
    rw [exists_integral_matrix_of_real_roots, ite_eq_right (ne_of_mem_of_not_mem hs hq), hτ s hs]
  rw [prod_congr rfl h, prod_mul_distrib, prod_ite_eq', ite_eq_left hs]

omit [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)] in
theorem coefficient_bound_of_equal_coordinates {M : ℕ} {S : Finset V} {q s₀ : V} (hq : q ∉ S) (hs : s₀ ∈ S) (c : ∀ v, X v → Fin M)
    (x : ∀ v, X v × Fin M) (hc : ∀ u ∈ S, ∀ v ∈ S, c u (x u).1 = c v (x v).1) {D : ℕ}
    (hD : D = (S.erase s₀).card * M) {i : ℕ} (hi : i ≤ 2 * M * D + M ^ 2) :
    (∑ ρ : Fin (2 * S.card * M + 1), ∏ v ∈ insert q S, exists_integral_matrix_of_real_roots (2 * S.card * M + 1) D q s₀ c v (x v) ρ).coeff i =
      if i = 2 * M * D + M ^ 2 then
        if (∀ u ∈ S, c u (x u).1 = (x q).2) ∧ ∀ u ∈ S, ∀ v ∈ S, (x u).2 = (x v).2 then 1 else 0
      else 0 := by
  have exists_weighted_homogeneous_monic_relation : (c s₀ (x s₀).1 : ℕ) + (∏ s ∈ S, equivariant_prime_family_bound D s₀ s (x s).2).natDegree < 2 * S.card * M + 1 := by
    have h1 := nat_degree_prod_aux_le hs fun s => (x s).2
    have h2 := (c s₀ (x s₀).1).2
    rw [← hD] at h1
    rw [← card_erase_add_one hs, mul_assoc, add_mul, ← hD]
    omega
  simp only [product_insert_kernel _ D hq hs c x fun s h => hc s h s₀ hs]
  rw [lagrange_weighted_sum_identity (c s₀ (x s₀).1).2.le (x q).2.2.le _ exists_weighted_homogeneous_monic_relation hi]
  subst hD
  have hτ : (c s₀ (x s₀).1 : ℕ) = (x q).2 ↔ ∀ u ∈ S, c u (x u).1 = (x q).2 :=
    ⟨fun h u hu => (hc u hu s₀ hs).trans (Fin.ext h), fun h => congrArg Fin.val (h s₀ hs)⟩
  simp only [coeff_prod_aux_eq hs fun s => (x s).2, ite_and, hτ]
  split_ifs <;> rfl

end Ari_102.FinitePolynomialFamilies
