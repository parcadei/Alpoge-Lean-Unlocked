module
public import P.LiftMatrixTupleSubspace_M93082
public import P.NatDegreeLinearPowLe_M32063

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125.Field.ArithmeticMeasures.GaloisPolynomials
open Ari_102 Polynomial
open com_125.PolynomialLinearAlgebra (coeff_zero_pair_mul linear_mul_coeff_succ nat_degree_linear_pow_le nat_degree_prod_linear_pow_le)

section Vec
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L}

def polynomial_vector_tuple (e : ℕ) (Q : L[X]) (y : h.W.M.W) : Fin e → h.W.M.W := fun r => Q.coeff r • y

theorem linear_form_polynomial_tuple (p : L × L) {Q : L[X]} {e : ℕ} (hQ : Q.natDegree < e) (y : h.W.M.W) :
    polynomial_vector_tuple (e + 1) (polynomial_of_pair p * Q) y = arithmeticAction_1 h.W.M.W (weighted_atlas_transform.linear_form_mul_matrix p.1 p.2 e) (polynomial_vector_tuple e Q y) := by
  funext ⟨r, hr⟩
  rw [bidiagonal_mul_vec_apply]
  rcases r with _ | r
  · have he : 0 < e := by omega
    simp [polynomial_vector_tuple, mul_smul, polynomial_of_pair, he]
  · by_cases hr1 : r + 1 < e
    · simp [polynomial_vector_tuple, linear_mul_coeff_succ, add_smul, mul_smul, hr1]
    · simp [polynomial_vector_tuple, linear_mul_coeff_succ, mul_smul, hr1,
        coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < r + 1)]

theorem polynomial_vector_tuple_one (y : h.W.M.W) : polynomial_vector_tuple 1 (1 : L[X]) y = fun _ => y := by
  funext r
  fin_cases r
  simp [polynomial_vector_tuple]

variable {k : ℕ} (E : h.IntegralUnimodularLifts k) (w : Fin k)

theorem polynomial_tuple_mem_congr {e₁ e₂ : ℕ} (hee : e₁ = e₂) {Q : L[X]} {y : h.W.M.W} {b : ℤ} :
    polynomial_vector_tuple e₁ Q y ∈ (unimodular_coordinate_submodule E w b e₁).1 ↔ polynomial_vector_tuple e₂ Q y ∈ (unimodular_coordinate_submodule E w b e₂).1 := by
  subst hee
  rfl

theorem unit_tuple_mem_coordinate_submodule {y : h.W.M.W} {a : ℤ} (hy : (fun _ : Unit => y) ∈ ((E.z w).step (a : ℝ)).1) :
    polynomial_vector_tuple 1 (1 : L[X]) y ∈ (unimodular_coordinate_submodule E w a 1).1 := by
  rw [polynomial_vector_tuple_one, unimodular_coordinate_submodule, symmetric_power_one_eq_one, int_102.Sub.map_one_1, weighted_atlas_transform.mem_coordinate_product_iff]
  intro j
  fin_cases j
  simpa using hy

theorem polynomial_tuple_mul_pair_mem {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : polynomial_vector_tuple e Q y ∈ (unimodular_coordinate_submodule E w b e).1) (p : L × L) :
    polynomial_vector_tuple (e + 1) (polynomial_of_pair p * Q) y ∈ (unimodular_coordinate_submodule E w b (e + 1)).1 := by
  rw [linear_form_polynomial_tuple p hQ]
  exact int_102.Sub.le_iff_pointwise.1 (map_unimodular_submodule_le_succ E w b e p.1 p.2) (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨_, hx, rfl⟩)

theorem polynomial_tuple_mem_succ_of_mul {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : polynomial_vector_tuple e Q y ∈ (unimodular_coordinate_submodule E w b e).1) :
    polynomial_vector_tuple (e + 1) (polynomial_of_pair (E.g w 0 0, E.g w 0 1) * Q) y ∈ (unimodular_coordinate_submodule E w (b + 1) (e + 1)).1 := by
  rw [linear_form_polynomial_tuple _ hQ]
  rw [← comap_unimodular_submodule_succ E w b e] at hx
  exact int_102.Sub.mem_matrix_preimage_iff.1 hx

theorem linear_pow_mul_tuple_mem {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : polynomial_vector_tuple e Q y ∈ (unimodular_coordinate_submodule E w b e).1) (p : L × L) (j : ℕ) :
    polynomial_vector_tuple (e + j) (polynomial_of_pair p ^ j * Q) y ∈ (unimodular_coordinate_submodule E w b (e + j)).1 := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have hd : (polynomial_of_pair p ^ j * Q).natDegree < e + j :=
      (natDegree_mul_le.trans (Nat.add_le_add (nat_degree_linear_pow_le p j) le_rfl)).trans_lt (by omega)
    rw [pow_succ, mul_comm (polynomial_of_pair p ^ j) (polynomial_of_pair p), mul_assoc, ← Nat.add_assoc]
    exact polynomial_tuple_mul_pair_mem E w hd ih p

theorem pair_pow_mul_mem_coordinate_submodule {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : polynomial_vector_tuple e Q y ∈ (unimodular_coordinate_submodule E w b e).1) (j : ℕ) :
    polynomial_vector_tuple (e + j) (polynomial_of_pair (E.g w 0 0, E.g w 0 1) ^ j * Q) y ∈ (unimodular_coordinate_submodule E w (b + j) (e + j)).1 := by
  induction j with
  | zero => simpa using hx
  | succ j ih =>
    have hd : (polynomial_of_pair (E.g w 0 0, E.g w 0 1) ^ j * Q).natDegree < e + j :=
      (natDegree_mul_le.trans (Nat.add_le_add (nat_degree_linear_pow_le _ j) le_rfl)).trans_lt (by omega)
    rw [pow_succ, mul_comm (polynomial_of_pair _ ^ j) (polynomial_of_pair _), mul_assoc, ← Nat.add_assoc]
    have := polynomial_tuple_mem_succ_of_mul E w hd ih
    push_cast
    rwa [← add_assoc]

theorem tuple_mul_prod_pair_pow {e : ℕ} {Q : L[X]} (hQ : Q.natDegree < e) {y : h.W.M.W} {b : ℤ}
    (hx : polynomial_vector_tuple e Q y ∈ (unimodular_coordinate_submodule E w b e).1) (S : Finset (Fin k)) (q : Fin k → L × L) (f : Fin k → ℕ) :
    polynomial_vector_tuple (e + ∑ u ∈ S, f u) ((∏ u ∈ S, polynomial_of_pair (q u) ^ f u) * Q) y ∈ (unimodular_coordinate_submodule E w b (e + ∑ u ∈ S, f u)).1 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, one_mul]
    exact (polynomial_tuple_mem_congr E w (by simp)).2 hx
  | insert a S ha ih =>
    have hd : ((∏ u ∈ S, polynomial_of_pair (q u) ^ f u) * Q).natDegree < e + ∑ u ∈ S, f u :=
      (natDegree_mul_le.trans (Nat.add_le_add (nat_degree_prod_linear_pow_le S q f) le_rfl)).trans_lt (by omega)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_assoc]
    exact (polynomial_tuple_mem_congr E w (by omega)).1 (linear_pow_mul_tuple_mem E w hd ih (q a) (f a))

end Vec

end com_125.Field.ArithmeticMeasures.GaloisPolynomials
