module

public import P.SymmetricPowerOneEqOne_M27815

@[expose] public section

noncomputable section
namespace com_125
namespace PolynomialLinearAlgebra
open Polynomial

section Ring
variable {R : Type} [CommRing R]

theorem coeff_zero_pair_mul (p : R × R) (Q : R[X]) : (polynomial_of_pair p * Q).coeff 0 = p.2 * Q.coeff 0 := by
  simp [polynomial_of_pair, add_mul, mul_assoc]

theorem linear_mul_coeff_succ (p : R × R) (Q : R[X]) (r : ℕ) :
    (polynomial_of_pair p * Q).coeff (r + 1) = p.1 * Q.coeff r + p.2 * Q.coeff (r + 1) := by
  simp [polynomial_of_pair, add_mul, mul_assoc, coeff_C_mul, coeff_X_mul]

theorem nat_degree_linear_pow_le (p : R × R) (j : ℕ) : (polynomial_of_pair p ^ j).natDegree ≤ j :=
  natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left j (nat_degree_polynomial_of_pair_le_one p))

theorem nat_degree_prod_linear_pow_le {ι : Type} (S : Finset ι) (q : ι → R × R) (f : ι → ℕ) :
    (∏ u ∈ S, polynomial_of_pair (q u) ^ f u).natDegree ≤ ∑ u ∈ S, f u :=
  (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun _ _ => nat_degree_linear_pow_le _ _)

theorem reflect_polynomial_of_pair (p : R × R) : reflect 1 (polynomial_of_pair p) = polynomial_of_pair (p.2, p.1) := by
  have h1 : reflect 1 (C p.1 * X) = C p.1 := by
    simp
  simp only [polynomial_of_pair, reflect_add, h1, reflect_C]
  ring

theorem reflect_pair_pow (p : R × R) (j : ℕ) : reflect j (polynomial_of_pair p ^ j) = polynomial_of_pair (p.2, p.1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, reflect_mul _ _ (nat_degree_linear_pow_le p j) (nat_degree_polynomial_of_pair_le_one p), ih, reflect_polynomial_of_pair,
      pow_succ]

theorem swap_prod_polynomial_of_pair {ι : Type} [DecidableEq ι] (S : Finset ι) (q : ι → R × R) (f : ι → ℕ) :
    reflect (∑ u ∈ S, f u) (∏ u ∈ S, polynomial_of_pair (q u) ^ f u) = ∏ u ∈ S, polynomial_of_pair ((q u).2, (q u).1) ^ f u := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
      reflect_mul _ _ (nat_degree_linear_pow_le _ _) (nat_degree_prod_linear_pow_le S q f), ih, reflect_pair_pow]

end Ring

section Int

theorem abs_coeff_pair_mul_le {p : ℤ × ℤ} {H B : ℤ} (h1 : |p.1| ≤ H) (h2 : |p.2| ≤ H) {Q : ℤ[X]}
    (hQ : ∀ r, |Q.coeff r| ≤ B) (r : ℕ) : |(polynomial_of_pair p * Q).coeff r| ≤ 2 * H * B := by
  have hB : 0 ≤ B := (abs_nonneg _).trans (hQ 0)
  have hH : 0 ≤ H := (abs_nonneg _).trans h1
  rcases r with _ | r
  · rw [coeff_zero_pair_mul, abs_mul]
    nlinarith [abs_nonneg p.2, abs_nonneg (Q.coeff 0), hQ 0]
  · rw [linear_mul_coeff_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [abs_nonneg p.1, abs_nonneg p.2, abs_nonneg (Q.coeff r), abs_nonneg (Q.coeff (r + 1)), hQ r,
      hQ (r + 1)]

theorem abs_coeff_pair_pow_mul_le {p : ℤ × ℤ} {H B : ℤ} (h1 : |p.1| ≤ H) (h2 : |p.2| ≤ H) {Q : ℤ[X]}
    (hQ : ∀ r, |Q.coeff r| ≤ B) (j : ℕ) (r : ℕ) : |(polynomial_of_pair p ^ j * Q).coeff r| ≤ (2 * H) ^ j * B := by
  induction j generalizing r with
  | zero => simpa using hQ r
  | succ j ih =>
    rw [pow_succ, mul_comm (polynomial_of_pair p ^ j) (polynomial_of_pair p), mul_assoc, pow_succ]
    have := abs_coeff_pair_mul_le h1 h2 ih r
    linarith

theorem abs_coeff_prod_linear_pow_le {ι : Type} [DecidableEq ι] (S : Finset ι) (q : ι → ℤ × ℤ) (f : ι → ℕ)
    {H B : ℤ} (h1 : ∀ u, |(q u).1| ≤ H) (h2 : ∀ u, |(q u).2| ≤ H) {Q : ℤ[X]} (hQ : ∀ r, |Q.coeff r| ≤ B) (r : ℕ) :
    |((∏ u ∈ S, polynomial_of_pair (q u) ^ f u) * Q).coeff r| ≤ (2 * H) ^ (∑ u ∈ S, f u) * B := by
  induction S using Finset.induction_on generalizing r with
  | empty => simpa using hQ r
  | insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_assoc, pow_add, mul_assoc]
    exact abs_coeff_pair_pow_mul_le (h1 a) (h2 a) ih (f a) r

end Int

section Field
variable {K : Type} [Field K]

theorem is_coprime_polynomial_of_pair_of_mul_ne_mul {p q : K × K} (h : p.1 * q.2 ≠ p.2 * q.1) : IsCoprime (polynomial_of_pair p) (polynomial_of_pair q) := by
  have hd : p.2 * q.1 - p.1 * q.2 ≠ 0 := fun h' => h (by linear_combination -h')
  refine ⟨C (q.1 / (p.2 * q.1 - p.1 * q.2)), C (-p.1 / (p.2 * q.1 - p.1 * q.2)), ?_⟩
  have e1 : q.1 / (p.2 * q.1 - p.1 * q.2) * p.1 + -p.1 / (p.2 * q.1 - p.1 * q.2) * q.1 = 0 := by
    field_simp; ring
  have e2 : q.1 / (p.2 * q.1 - p.1 * q.2) * p.2 + -p.1 / (p.2 * q.1 - p.1 * q.2) * q.2 = 1 := by
    rw [show q.1 / (p.2 * q.1 - p.1 * q.2) * p.2 + -p.1 / (p.2 * q.1 - p.1 * q.2) * q.2 =
      (p.2 * q.1 - p.1 * q.2) / (p.2 * q.1 - p.1 * q.2) by ring, div_self hd]
  calc C (q.1 / (p.2 * q.1 - p.1 * q.2)) * polynomial_of_pair p + C (-p.1 / (p.2 * q.1 - p.1 * q.2)) * polynomial_of_pair q
      = C (q.1 / (p.2 * q.1 - p.1 * q.2) * p.1 + -p.1 / (p.2 * q.1 - p.1 * q.2) * q.1) * X +
        C (q.1 / (p.2 * q.1 - p.1 * q.2) * p.2 + -p.1 / (p.2 * q.1 - p.1 * q.2) * q.2) := by
        simp only [polynomial_of_pair, C_add, C_mul]; ring
    _ = 1 := by rw [e1, e2]; simp

theorem polynomial_of_pair_not_dvd_const {p : K × K} (hp : p.1 ≠ 0) {c : K} (hc : c ≠ 0) : ¬ polynomial_of_pair p ∣ C c := by
  intro h
  have := natDegree_le_of_dvd h (C_ne_zero.2 hc)
  rw [natDegree_C, polynomial_of_pair, natDegree_linear hp] at this
  exact absurd this (by norm_num)


theorem coprime_kernel_relation {k : ℕ} (m m' : Fin k → K × K) (s c : Fin k → ℕ) (hm : ∀ v, (m v).1 ≠ 0)
    (hmm' : ∀ v, IsCoprime (polynomial_of_pair (m v)) (polynomial_of_pair (m' v)))
    (hmm : Pairwise fun v u => IsCoprime (polynomial_of_pair (m v)) (polynomial_of_pair (m u))) (P : K[X]) (d : (Σ v, Fin (s v)) → K)
    (h : (∏ w, polynomial_of_pair (m w) ^ s w) * P + ∑ p : (Σ v, Fin (s v)), C (d p) * (polynomial_of_pair (m p.1) ^ (p.2 : ℕ) *
      polynomial_of_pair (m' p.1) ^ (c p.1 - p.2) * ∏ u ∈ Finset.univ.erase p.1, polynomial_of_pair (m u) ^ (3 * s u)) = 0) :
    d = 0 := by
  suffices key : ∀ v (i : ℕ) (hi : i < s v), d ⟨v, ⟨i, hi⟩⟩ = 0 by
    funext p
    exact key p.1 p.2 p.2.2
  intro v i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi
  have hlo_200 : polynomial_of_pair (m v) ≠ 0 := by
    intro h0
    have := congrArg (coeff · 1) h0
    simp [polynomial_of_pair] at this
    exact hm v this
  have hD : polynomial_of_pair (m v) ^ (i + 1) ∣ (∏ w, polynomial_of_pair (m w) ^ s w) * P :=
    dvd_mul_of_dvd_left ((pow_dvd_pow _ hi).trans
      (Finset.dvd_prod_of_mem (fun w => polynomial_of_pair (m w) ^ s w) (Finset.mem_univ v))) P
  have hR : ∀ p ∈ Finset.univ.erase (⟨v, ⟨i, hi⟩⟩ : Σ v, Fin (s v)), polynomial_of_pair (m v) ^ (i + 1) ∣
      C (d p) * (polynomial_of_pair (m p.1) ^ (p.2 : ℕ) * polynomial_of_pair (m' p.1) ^ (c p.1 - p.2) *
        ∏ u ∈ Finset.univ.erase p.1, polynomial_of_pair (m u) ^ (3 * s u)) := by
    rintro ⟨u, ⟨j, hj⟩⟩ hp
    have eva_108 := Finset.ne_of_mem_erase hp
    by_cases hu : u = v
    · subst hu
      have hji : j ≠ i := fun e => eva_108 (by subst e; rfl)
      rcases lt_or_gt_of_ne hji with hlt | hgt
      · rw [ih j hlt hj]
        simp
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ hgt) _) _) _
    · have wed_100 : v ∈ Finset.univ.erase u := Finset.mem_erase.2 ⟨fun e => hu e.symm, Finset.mem_univ v⟩
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by omega : i + 1 ≤ 3 * s v)).trans
        (Finset.dvd_prod_of_mem (fun u' => polynomial_of_pair (m u') ^ (3 * s u')) wed_100)) _) _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨v, ⟨i, hi⟩⟩ : Σ v, Fin (s v)))] at h
  have h0 : polynomial_of_pair (m v) ^ (i + 1) ∣ polynomial_of_pair (m v) ^ i * (C (d ⟨v, ⟨i, hi⟩⟩) * (polynomial_of_pair (m' v) ^ (c v - i) *
      ∏ u ∈ Finset.univ.erase v, polynomial_of_pair (m u) ^ (3 * s u))) := by
    have e : polynomial_of_pair (m v) ^ i * (C (d ⟨v, ⟨i, hi⟩⟩) * (polynomial_of_pair (m' v) ^ (c v - i) *
        ∏ u ∈ Finset.univ.erase v, polynomial_of_pair (m u) ^ (3 * s u))) = -((∏ w, polynomial_of_pair (m w) ^ s w) * P +
        ∑ p ∈ Finset.univ.erase (⟨v, ⟨i, hi⟩⟩ : Σ v, Fin (s v)), C (d p) * (polynomial_of_pair (m p.1) ^ (p.2 : ℕ) *
          polynomial_of_pair (m' p.1) ^ (c p.1 - p.2) * ∏ u ∈ Finset.univ.erase p.1, polynomial_of_pair (m u) ^ (3 * s u))) := by
      linear_combination h
    rw [e]
    exact (dvd_neg).2 (dvd_add hD (Finset.dvd_sum hR))
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero i hlo_200)] at h0
  have hcop : IsCoprime (polynomial_of_pair (m v)) (polynomial_of_pair (m' v) ^ (c v - i) *
      ∏ u ∈ Finset.univ.erase v, polynomial_of_pair (m u) ^ (3 * s u)) :=
    ((hmm' v).pow_right).mul_right (IsCoprime.prod_right fun u hu =>
      (hmm (Finset.ne_of_mem_erase hu).symm).pow_right)
  by_contra hd
  exact polynomial_of_pair_not_dvd_const (hm v) hd (hcop.dvd_of_dvd_mul_right h0)

end Field

end PolynomialLinearAlgebra

end com_125
