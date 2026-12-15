module
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.Matrix.Mul
public import Mathlib.RingTheory.MvPolynomial.Basic

@[expose] public section

noncomputable section

namespace Polynomial

variable {R : Type*} [CommRing R] {μ ι : Type*}

def indexed_coefficients (D : ℕ) (y : ι → R[X]) : ι × Fin D → R := fun p => (y p.1).coeff p.2

def polynomials_of_indexed_coefficients (D : ℕ) (z : ι × Fin D → R) : ι → R[X] := fun i => ∑ d : Fin D, monomial d (z (i, d))

def monomial_coeff_matrix (D E : ℕ) (c : Matrix μ ι R[X]) : Matrix (μ × Fin (D + E)) (ι × Fin D) R :=
  fun p q => if (q.2 : ℕ) ≤ p.2 then (c p.1 q.1).coeff (p.2 - q.2) else 0

theorem coeff_truncated_family (D : ℕ) (z : ι × Fin D → R) (i : ι) (s : ℕ) :
    (polynomials_of_indexed_coefficients D z i).coeff s = if h : s < D then z (i, ⟨s, h⟩) else 0 := by
  simp only [polynomials_of_indexed_coefficients, finsetSum_coeff, coeff_monomial]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨s, h⟩]
    · simp
    · intro b _ hb
      rw [ite_eq_right]
      intro hbs
      exact hb (Fin.ext hbs)
    · simp
  · refine Finset.sum_eq_zero fun b _ => ?_
    rw [ite_eq_right]
    intro hbs
    exact h (hbs ▸ b.2)

theorem indexed_coefficients_inverse (D : ℕ) (z : ι × Fin D → R) : indexed_coefficients D (polynomials_of_indexed_coefficients D z) = z := by
  funext p
  rw [indexed_coefficients, coeff_truncated_family, dite_eq_left p.2.2]

theorem degree_coefficient_polynomials_lt (D : ℕ) (z : ι × Fin D → R) (i : ι) : (polynomials_of_indexed_coefficients D z i).degree < D := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_truncated_family, dite_eq_right (by omega)]

theorem reconstruct_indexed_coefficients_1 {D : ℕ} {y : ι → R[X]} (hy : ∀ i, (y i).degree < D) :
    polynomials_of_indexed_coefficients D (indexed_coefficients D y) = y := by
  funext i
  ext s
  rw [coeff_truncated_family]
  split_ifs with h
  · rfl
  · exact (coeff_eq_zero_of_degree_lt ((hy i).trans_le (by exact_mod_cast not_lt.1 h))).symm

theorem coefficient_polynomials_add (D : ℕ) (z w : ι × Fin D → R) :
    polynomials_of_indexed_coefficients D (z + w) = polynomials_of_indexed_coefficients D z + polynomials_of_indexed_coefficients D w := by
  funext i
  ext s
  simp only [Pi.add_apply, coeff_add, coeff_truncated_family]
  split_ifs <;> simp

theorem coefficient_polynomials_smul (D : ℕ) (r : R) (z : ι × Fin D → R) :
    polynomials_of_indexed_coefficients D (r • z) = C r • polynomials_of_indexed_coefficients D z := by
  funext i
  ext s
  simp only [Pi.smul_apply, smul_eq_mul, coeff_C_mul, coeff_truncated_family]
  split_ifs <;> simp

theorem coefficient_polynomials_zero (D : ℕ) : polynomials_of_indexed_coefficients D (0 : ι × Fin D → R) = 0 := by
  funext i
  ext s
  simp [coeff_truncated_family]

private theorem coeff_mul_monomial_1 (p : R[X]) (d s : ℕ) (a : R) :
    (p * monomial d a).coeff s = if d ≤ s then p.coeff (s - d) * a else 0 := by
  rw [← C_mul_X_pow_eq_monomial, ← mul_assoc, coeff_mul_X_pow']
  split_ifs <;> simp [coeff_mul_C]

variable [Fintype ι]

open Matrix

theorem mul_vec_reconstruct_coefficients {D E : ℕ} {c : Matrix μ ι R[X]} (hc : ∀ m i, (c m i).natDegree ≤ E)
    (z : ι × Fin D → R) : c *ᵥ polynomials_of_indexed_coefficients D z = polynomials_of_indexed_coefficients (D + E) (monomial_coeff_matrix D E c *ᵥ z) := by
  funext m
  ext s
  have hL : ((c *ᵥ polynomials_of_indexed_coefficients D z) m).coeff s =
      ∑ i, ∑ d : Fin D, if (d : ℕ) ≤ s then (c m i).coeff (s - d) * z (i, d) else 0 := by
    simp only [mulVec, dotProduct, finsetSum_coeff, polynomials_of_indexed_coefficients, Finset.mul_sum,
      coeff_mul_monomial_1]
  rw [hL, coeff_truncated_family]
  split_ifs with h
  · simp only [mulVec, dotProduct, monomial_coeff_matrix, Fintype.sum_prod_type, ite_mul, zero_mul]
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun d _ => ?_
    split_ifs with hd
    · rw [coeff_eq_zero_of_natDegree_lt, zero_mul]
      have := hc m i
      have := d.2
      omega
    · rfl

theorem monomial_coeff_matrix_mul_vec {D E : ℕ} {c : Matrix μ ι R[X]} (hc : ∀ m i, (c m i).natDegree ≤ E)
    {y : ι → R[X]} (hy : ∀ i, (y i).degree < D) :
    monomial_coeff_matrix D E c *ᵥ indexed_coefficients D y = indexed_coefficients (D + E) (c *ᵥ y) := by
  have h := mul_vec_reconstruct_coefficients hc (indexed_coefficients D y)
  rw [reconstruct_indexed_coefficients_1 hy] at h
  rw [h, indexed_coefficients_inverse]

end Polynomial

namespace MvPolynomial

variable {k : Type*} [CommRing k] {n : ℕ}

theorem total_degree_fin_succ_coeff_le (f : MvPolynomial (Fin (n + 1)) k) (i : ℕ) :
    ((finSuccEquiv k n f).coeff i).totalDegree ≤ f.totalDegree := by
  by_cases hi : (finSuccEquiv k n f).coeff i = 0
  · rw [hi, totalDegree_zero]
    exact Nat.zero_le _
  · exact (Nat.le_add_right _ _).trans (totalDegree_coeff_finSuccEquiv_add_le f i hi)

theorem nat_degree_fin_succ_le_total_degree (f : MvPolynomial (Fin (n + 1)) k) :
    (finSuccEquiv k n f).natDegree ≤ f.totalDegree := by
  rw [natDegree_finSuccEquiv]
  exact degreeOf_le_totalDegree f 0

theorem total_degree_fin_succ_equiv_symm_le (p : Polynomial (MvPolynomial (Fin n) k)) (B : ℕ)
    (h : ∀ i, (p.coeff i).totalDegree ≤ B) : ((finSuccEquiv k n).symm p).totalDegree ≤ p.natDegree + B := by
  set f := (finSuccEquiv k n).symm p with hf
  have hp : finSuccEquiv k n f = p := by simp [hf]
  refine Finset.sup_le fun m hm => ?_
  have hm' : m.tail ∈ ((finSuccEquiv k n f).coeff (m 0)).support := by
    rw [mem_support_coeff_finSuccEquiv, Finsupp.cons_tail]
    exact hm
  rw [hp] at hm'
  have h0 : m 0 ≤ p.natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero fun h0 => ?_
    rw [h0] at hm'
    simp at hm'
  have h1 : (m.tail.sum fun _ e => e) ≤ B := (le_totalDegree hm').trans (h _)
  have h2 : (m.sum fun _ e => e) = m 0 + m.tail.sum fun _ e => e := by
    conv_lhs => rw [← Finsupp.cons_tail m]
    rw [Finsupp.sum_cons]
  omega

end MvPolynomial
