module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M22201
public import P.PrimeIdealExtensionStep_M44361

@[expose] public section

open Finset Polynomial

namespace Ari_102.FinitePolynomialFamilies

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

noncomputable def polynomial_kernel_transform (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : ℚ[X] :=
  ∑ z : ∀ v, Y v, (∏ v, A v (x v) (z v)) * C (T z)

noncomputable def finrank_adjoin_le_card_of_galois_labels (A : ∀ v, X v → Y v → ℚ[X]) : ℕ :=
  ∑ v, univ.sup fun p : X v × Y v => (A v p.1 p.2).natDegree

theorem nat_degree_le_adjoin_bound (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    (polynomial_kernel_transform A T x).natDegree ≤ finrank_adjoin_le_card_of_galois_labels A := by
  refine natDegree_sum_le_of_forall_le _ _ fun z _ => (natDegree_mul_C_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans (sum_le_sum fun v _ => ?_)
  exact le_sup (f := fun p : X v × Y v => (A v p.1 p.2).natDegree) (mem_univ (x v, z v))

omit [∀ v, Fintype (X v)] in
theorem eval_poly_sum (A : ∀ v, X v → Y v → ℚ[X]) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) (t : ℚ) :
    (polynomial_kernel_transform A T x).eval t = map_sum_bilinear_columns (fun v a b => (A v a b).eval t) T x := by
  simp only [polynomial_kernel_transform, map_sum_bilinear_columns, eval_finsetSum, eval_mul, eval_prod, eval_C]

theorem coeff_prod_eq_prod_first_coeff {n e : ℕ} (p : Fin n → ℚ[X]) (hp : ∀ i, ∀ d < e, (p i).coeff d = 0) :
    (∏ i, p i).coeff (e * n) = ∏ i, (p i).coeff e := by
  choose r hr using fun i => X_pow_dvd_iff.2 (hp i)
  have h0 : ∀ i, (p i).coeff e = (r i).coeff 0 := fun i => by
    rw [hr i, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  simp only [h0]
  simp only [hr, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← pow_mul]
  rw [coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_prod]

omit [∀ v, Fintype (X v)] in
theorem bilinear_column_sum_scale_one (o : V) (c : ℚ) (B : ∀ v, X v → Y v → ℚ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) :
    map_sum_bilinear_columns (fun v a b => (if v = o then c else 1) * B v a b) T x = c * map_sum_bilinear_columns B T x := by
  simp only [map_sum_bilinear_columns, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, mul_sum, mul_assoc]

theorem bilinear_column_leading_coeff {A : ∀ v, X v → Y v → ℚ[X]} {e : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : polynomial_kernel_relation A e S T) (n : ℕ) (x : ∀ v, Fin n → X v) :
    exists_uniform_valuation_bound_of_is_algebraic n S x = ∑ j : Fin (finrank_adjoin_le_card_of_galois_labels A * n + 1), (polynomial_growth_and_local_extension j).coeff (e * n) *
      map_sum_bilinear_columns (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, (A v (a i) (b i)).eval (prime_ideal_extension_step j)) (exists_uniform_valuation_bound_of_is_algebraic n T) x := by
  have hei_109 : ∀ i : Fin n, ∀ d < e, (polynomial_kernel_transform A T fun v => x v i).coeff d = 0 := fun i d hd =>
    (h _ d hd.le).trans (ite_eq_right hd.ne)
  have htop : ∀ i : Fin n, (polynomial_kernel_transform A T fun v => x v i).coeff e = S fun v => x v i := fun i =>
    (h _ e le_rfl).trans (ite_eq_left rfl)
  have exists_weighted_homogeneous_monic_relation : (∏ i : Fin n, polynomial_kernel_transform A T fun v => x v i).natDegree < finrank_adjoin_le_card_of_galois_labels A * n + 1 := by
    refine Nat.lt_succ_of_le ((natDegree_prod_le _ _).trans ?_)
    refine (sum_le_sum fun i _ => nat_degree_le_adjoin_bound A T _).trans ?_
    simp [mul_comm]
  have hcoeff := coefficient_interpolation_formula _ exists_weighted_homogeneous_monic_relation (e * n)
  rw [coeff_prod_eq_prod_first_coeff _ hei_109] at hcoeff
  simp only [htop, eval_prod, eval_poly_sum] at hcoeff
  refine hcoeff.trans (sum_congr rfl fun j _ => ?_)
  rw [tensor_power_eq_family_comparison, ← bilinear_columns_pi (X := fun _ : Fin n => X) (Y := fun _ : Fin n => Y)
    (fun _ v a b => (A v a b).eval (prime_ideal_extension_step j))]
  rfl

end Ari_102.FinitePolynomialFamilies
