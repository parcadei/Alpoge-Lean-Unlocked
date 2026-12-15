module
public import Mathlib

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1

abbrev prime_poly_ring (p : ℕ) (R : Type*) : Type _ := TruncatedWittVector p 2 R

def compare_local_sections (p : ℕ) {R : Type*} [CommRing R] (a b : R) : R :=
  -∑ i ∈ Finset.Ioo 0 p, a ^ i * b ^ (p - i) * ((p.choose i / p : ℕ) : R)

section Carry
variable {p : ℕ} {R S : Type*} [CommRing R] [CommRing S]

theorem prime_mul_add_correction [Fact p.Prime] (a b : R) : (p : R) * compare_local_sections p a b = a ^ p + b ^ p - (a + b) ^ p := by
  rw [add_pow_prime_eq' (Fact.out : p.Prime) a b, compare_local_sections]
  ring

theorem map_compare_local_sections (f : R →+* S) (a b : R) : f (compare_local_sections p a b) = compare_local_sections p (f a) (f b) := by
  simp [compare_local_sections, map_sum]

theorem compare_local_sections_comm_1 (a b : R) : compare_local_sections p a b = compare_local_sections p b a := by
  unfold compare_local_sections
  congr 1
  refine Finset.sum_nbij' (fun i => p - i) (fun i => p - i) ?_ ?_ ?_ ?_ ?_ <;>
    intro i hi <;> simp only [Finset.mem_Ioo] at hi ⊢
  · omega
  · omega
  · omega
  · omega
  · rw [Nat.sub_sub_self hi.2.le, Nat.choose_symm hi.2.le]
    ring

@[simp] theorem compare_local_sections_zero_left (a : R) : compare_local_sections p 0 a = 0 := by
  rw [compare_local_sections, Finset.sum_eq_zero, neg_zero]
  intro i hi
  rw [Finset.mem_Ioo] at hi
  rw [zero_pow hi.1.ne', zero_mul, zero_mul]

@[simp] theorem compare_local_sections_zero (a : R) : compare_local_sections p a 0 = 0 := by
  rw [compare_local_sections, Finset.sum_eq_zero, neg_zero]
  intro i hi
  rw [Finset.mem_Ioo] at hi
  rw [zero_pow (Nat.sub_pos_of_lt hi.2).ne', mul_zero, zero_mul]

end Carry

namespace prime_poly_ring
variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

def twist_by_torsion (a b : R) : prime_poly_ring p R := TruncatedWittVector.mk p ![a, b]

def trunc : WittVector p R →+* prime_poly_ring p R := WittVector.truncate 2

def prime_polynomial_eval : prime_poly_ring p R →+* R where
  toFun u := u.coeff 0
  map_one' := by
    show (1 : prime_poly_ring p R).coeff 0 = 1
    rw [← map_one (WittVector.truncate (p := p) (R := R) 2), WittVector.coeff_truncate]
    simp
  map_mul' u v := by
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p 2 R u
    obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 2 R v
    show (WittVector.truncate 2 x * WittVector.truncate 2 y).coeff 0 = _
    rw [← map_mul, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate]
    simpa using WittVector.mul_coeff_zero x y
  map_zero' := TruncatedWittVector.coeff_zero p 2 R 0
  map_add' u v := by
    obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p 2 R u
    obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p 2 R v
    show (WittVector.truncate 2 x + WittVector.truncate 2 y).coeff 0 = _
    rw [← map_add, WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.coeff_truncate]
    simpa using WittVector.add_coeff_zero x y

def residue_polynomial_value (u : prime_poly_ring p R) : R := u.coeff 1

def prime_poly_const (a : R) : prime_poly_ring p R := twist_by_torsion 0 a

def witt_weight_bound_teichmuller (a : R) : prime_poly_ring p R := twist_by_torsion a 0

private theorem prime_eval_eq_coeff_zero (u : prime_poly_ring p R) : prime_polynomial_eval u = u.coeff 0 := rfl

@[simp] theorem prime_polynomial_eval_pair (a b : R) : prime_polynomial_eval (twist_by_torsion a b : prime_poly_ring p R) = a := by
  rw [prime_eval_eq_coeff_zero, twist_by_torsion, TruncatedWittVector.coeff_mk]
  rfl

omit [Fact p.Prime] [CommRing R] in
@[simp] theorem residue_polynomial_value_pair (a b : R) : residue_polynomial_value (twist_by_torsion a b : prime_poly_ring p R) = b := by
  rw [residue_polynomial_value, twist_by_torsion, TruncatedWittVector.coeff_mk]
  rfl

@[simp] theorem prime_eval_const (a : R) : prime_polynomial_eval (prime_poly_const a : prime_poly_ring p R) = 0 := prime_polynomial_eval_pair _ _

omit [Fact p.Prime] in
@[simp] theorem residue_value_const (a : R) : residue_polynomial_value (prime_poly_const a : prime_poly_ring p R) = a := residue_polynomial_value_pair _ _

@[simp] theorem prime_eval_teichmuller (a : R) : prime_polynomial_eval (witt_weight_bound_teichmuller a : prime_poly_ring p R) = a := prime_polynomial_eval_pair _ _

omit [Fact p.Prime] in
@[simp] theorem residue_teichmuller_eq_zero (a : R) : residue_polynomial_value (witt_weight_bound_teichmuller a : prime_poly_ring p R) = 0 := residue_polynomial_value_pair _ _

@[simp] theorem prime_eval_trunc (w : WittVector p R) : prime_polynomial_eval (trunc w) = w.coeff 0 := by
  rw [prime_eval_eq_coeff_zero, trunc, WittVector.coeff_truncate]
  rfl

@[simp] theorem residue_eval_trunc (w : WittVector p R) : residue_polynomial_value (trunc w) = w.coeff 1 := by
  rw [residue_polynomial_value, trunc, WittVector.coeff_truncate]
  rfl

theorem prime_residue_joint_injective {u v : prime_poly_ring p R} (h₀ : prime_polynomial_eval u = prime_polynomial_eval v) (h₁ : residue_polynomial_value u = residue_polynomial_value v) : u = v := by
  rw [prime_eval_eq_coeff_zero, prime_eval_eq_coeff_zero] at h₀
  ext i
  fin_cases i
  exacts [h₀, h₁]

@[simp] theorem residue_value_zero : residue_polynomial_value (0 : prime_poly_ring p R) = 0 :=
  TruncatedWittVector.coeff_zero p 2 R 1

@[simp] theorem residue_polynomial_value_one : residue_polynomial_value (1 : prime_poly_ring p R) = 0 := by
  rw [← map_one (trunc (p := p) (R := R)), residue_eval_trunc]
  exact WittVector.one_coeff_eq_of_pos (p := p) (R := R) 1 one_pos

private theorem ghost_component_one_1 {A : Type*} [CommRing A] (w : WittVector p A) :
    WittVector.ghostComponent 1 w = p * w.coeff 1 + w.coeff 0 ^ p := by
  simp [WittVector.ghostComponent_apply, wittPolynomial_one]

private theorem witt_add_coeff_one_1 {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    (x y : WittVector p A) : (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + compare_local_sections p (x.coeff 0) (y.coeff 0) := by
  have hp : (p : A) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ hp
  have h := map_add (WittVector.ghostComponent 1) x y
  rw [ghost_component_one_1, ghost_component_one_1, ghost_component_one_1, WittVector.add_coeff_zero] at h
  rw [mul_add, prime_mul_add_correction]
  linear_combination h

private theorem witt_mul_coeff_one_1 {A : Type*} [CommRing A] [IsDomain A] [CharZero A]
    (x y : WittVector p A) : (x * y).coeff 1 =
      x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * (x.coeff 1 * y.coeff 1) := by
  have hp : (p : A) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  apply mul_left_cancel₀ hp
  have h := map_mul (WittVector.ghostComponent 1) x y
  rw [ghost_component_one_1, ghost_component_one_1, ghost_component_one_1, WittVector.mul_coeff_zero] at h
  linear_combination h

private theorem exists_universal_witt_pair (x y : WittVector p R) :
    ∃ (f : MvPolynomial (Fin 2 × ℕ) ℤ →+* R) (x' y' : WittVector p (MvPolynomial (Fin 2 × ℕ) ℤ)),
      WittVector.map f x' = x ∧ WittVector.map f y' = y := by
  refine ⟨MvPolynomial.eval₂Hom (Int.castRingHom R) fun q => (![x, y] q.1).coeff q.2,
    WittVector.mk p fun n => MvPolynomial.X (0, n), WittVector.mk p fun n => MvPolynomial.X (1, n), ?_, ?_⟩ <;>
  · ext n
    simp [WittVector.map_coeff]

private theorem witt_vector_add_coeff_one (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 + compare_local_sections p (x.coeff 0) (y.coeff 0) := by
  obtain ⟨f, x, y, rfl, rfl⟩ := exists_universal_witt_pair x y
  rw [← map_add (WittVector.map f) x y, WittVector.map_coeff, witt_add_coeff_one_1]
  simp only [WittVector.map_coeff, map_add, map_compare_local_sections]

private theorem witt_vector_mul_coeff_one (x y : WittVector p R) : (x * y).coeff 1 =
    x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 + p * (x.coeff 1 * y.coeff 1) := by
  obtain ⟨f, x, y, rfl, rfl⟩ := exists_universal_witt_pair x y
  rw [← map_mul (WittVector.map f) x y, WittVector.map_coeff, witt_mul_coeff_one_1]
  simp only [WittVector.map_coeff, map_add, map_mul, map_pow, map_natCast]

theorem residue_value_add_correction (u v : prime_poly_ring p R) :
    residue_polynomial_value (u + v) = residue_polynomial_value u + residue_polynomial_value v + compare_local_sections p (prime_polynomial_eval u) (prime_polynomial_eval v) := by
  obtain ⟨x, rfl⟩ : ∃ x, trunc x = u := WittVector.truncate_surjective p 2 R u
  obtain ⟨y, rfl⟩ : ∃ y, trunc y = v := WittVector.truncate_surjective p 2 R v
  rw [← map_add]
  simp only [residue_eval_trunc, prime_eval_trunc, witt_vector_add_coeff_one]

theorem residue_eval_mul (u v : prime_poly_ring p R) : residue_polynomial_value (u * v) =
    prime_polynomial_eval u ^ p * residue_polynomial_value v + prime_polynomial_eval v ^ p * residue_polynomial_value u + p * (residue_polynomial_value u * residue_polynomial_value v) := by
  obtain ⟨x, rfl⟩ : ∃ x, trunc x = u := WittVector.truncate_surjective p 2 R u
  obtain ⟨y, rfl⟩ : ∃ y, trunc y = v := WittVector.truncate_surjective p 2 R v
  rw [← map_mul]
  simp only [residue_eval_trunc, prime_eval_trunc, witt_vector_mul_coeff_one]

theorem residue_value_mul_1 [CharP R p] (u v : prime_poly_ring p R) :
    residue_polynomial_value (u * v) = prime_polynomial_eval u ^ p * residue_polynomial_value v + prime_polynomial_eval v ^ p * residue_polynomial_value u := by
  simp [residue_eval_mul]

end prime_poly_ring
end w_arith.scalar_extension_condition_1
