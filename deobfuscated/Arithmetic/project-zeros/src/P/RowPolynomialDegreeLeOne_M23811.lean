module
public import P.PolynomialTransformDegreeBound_M51897
public import P.OnePointFactorNeZero_M86677
public import P.ExistsMarkedCurveFamily_M13905

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PolynomialMatrixGroup
open Ari_102 Ari_102.weighted_atlas_transform ExtendedRiemannHypothesis_1.ring_lift_compatible

variable {K : Type} [Field K]

def submatrix_linear_map (D : ℕ) (a b : K[X]) : K[X] →ₗ[K] K[X] where
  toFun p := ∑ i ∈ Finset.range (D + 1), C (p.coeff i) * a ^ i * b ^ (D - i)
  map_add' p q := by simp only [coeff_add, C_add, add_mul, Finset.sum_add_distrib]
  map_smul' c p := by
    simp only [smul_eq_C_mul, coeff_C_mul, C_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem submatrix_linear_map_eq_sum (D : ℕ) (a b p : K[X]) :
    submatrix_linear_map D a b p = ∑ i ∈ Finset.range (D + 1), C (p.coeff i) * a ^ i * b ^ (D - i) := rfl

theorem eq_sum_range_of_nat_degree_lt {p : K[X]} {N : ℕ} (h : p.natDegree < N) :
    p = ∑ i ∈ Finset.range N, p.coeff i • (X : K[X]) ^ i := by
  conv_lhs => rw [p.as_sum_range' N h]
  simp only [← smul_X_eq_monomial]

theorem submatrix_linear_map_monomial {D k : ℕ} (a b : K[X]) (hk : k ≤ D) :
    submatrix_linear_map D a b (X ^ k) = a ^ k * b ^ (D - k) := by
  rw [submatrix_linear_map_eq_sum, Finset.sum_eq_single k]
  · simp
  · intro i _ hi
    simp [coeff_X_pow, hi]
  · intro hk'
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) hk'

theorem submatrix_linear_map_mul {D D' : ℕ} (a b : K[X]) {p q : K[X]} (hp : p.natDegree ≤ D)
    (hq : q.natDegree ≤ D') : submatrix_linear_map (D + D') a b (p * q) = submatrix_linear_map D a b p * submatrix_linear_map D' a b q := by
  have hL : ∀ i ∈ Finset.range (D + 1), ∀ j ∈ Finset.range (D' + 1),
      submatrix_linear_map (D + D') a b ((p.coeff i • X ^ i) * (q.coeff j • X ^ j)) =
        submatrix_linear_map D a b (p.coeff i • X ^ i) * submatrix_linear_map D' a b (q.coeff j • X ^ j) := by
    intro i hi j hj
    rw [Finset.mem_range] at hi hj
    rw [smul_mul_smul_comm, ← pow_add, map_smul, map_smul, map_smul, submatrix_linear_map_monomial _ _ (by omega),
      submatrix_linear_map_monomial _ _ (by omega), submatrix_linear_map_monomial _ _ (by omega), smul_mul_smul_comm]
    congr 1
    rw [show D + D' - (i + j) = (D - i) + (D' - j) by omega, pow_add, pow_add]
    ring
  rw [eq_sum_range_of_nat_degree_lt (N := D + 1) (p := p) (by omega), eq_sum_range_of_nat_degree_lt (N := D' + 1) (p := q) (by omega),
    Finset.sum_mul_sum]
  simp only [map_sum]
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => hL i hi j hj

theorem nat_degree_submatrix_linear_map_le {D k : ℕ} {a b : K[X]} (ha : a.natDegree ≤ k) (hb : b.natDegree ≤ k)
    (p : K[X]) : (submatrix_linear_map D a b p).natDegree ≤ k * D := by
  rw [submatrix_linear_map_eq_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  rw [Finset.mem_range] at hi
  calc (C (p.coeff i) * a ^ i * b ^ (D - i)).natDegree
      ≤ (C (p.coeff i) * a ^ i).natDegree + (b ^ (D - i)).natDegree := natDegree_mul_le
    _ ≤ (a ^ i).natDegree + (b ^ (D - i)).natDegree := by
        gcongr
        exact natDegree_C_mul_le _ _
    _ ≤ i * a.natDegree + (D - i) * b.natDegree := by
        gcongr <;> exact natDegree_pow_le
    _ ≤ i * k + (D - i) * k := by gcongr
    _ = k * D := by rw [← add_mul, Nat.add_sub_cancel' (by omega), mul_comm]

theorem submatrix_pow {k : ℕ} (a b : K[X]) {P : K[X]} (hP : P.natDegree ≤ k) (i : ℕ) :
    submatrix_linear_map (k * i) a b (P ^ i) = submatrix_linear_map k a b P ^ i := by
  induction i with
  | zero => simp [submatrix_linear_map_eq_sum]
  | succ i ih =>
    rw [pow_succ, pow_succ, Nat.mul_succ, submatrix_linear_map_mul a b (natDegree_pow_le.trans (by rw [mul_comm]; gcongr)) hP, ih]

theorem submatrix_linear_map_comp {D k : ℕ} (a b : K[X]) {P Q p : K[X]} (hP : P.natDegree ≤ k) (hQ : Q.natDegree ≤ k) :
    submatrix_linear_map (k * D) a b (submatrix_linear_map D P Q p) = submatrix_linear_map D (submatrix_linear_map k a b P) (submatrix_linear_map k a b Q) p := by
  rw [submatrix_linear_map_eq_sum D P Q, submatrix_linear_map_eq_sum D (submatrix_linear_map k a b P), map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [mul_assoc, C_mul', map_smul, show k * D = k * i + k * (D - i) by rw [← mul_add]; congr 1; omega,
    submatrix_linear_map_mul a b (natDegree_pow_le.trans (by rw [mul_comm]; gcongr))
      (natDegree_pow_le.trans (by rw [mul_comm]; gcongr)), submatrix_pow a b hP, submatrix_pow a b hQ, mul_assoc, C_mul']


theorem row_polynomial_degree_le_one (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) : (matrix_row_polynomial g i).natDegree ≤ 1 :=
  natDegree_linear_le

theorem submatrix_linear_map_row (a b : K[X]) (g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    submatrix_linear_map 1 a b (matrix_row_polynomial g i) = C (g i 0) * a + C (g i 1) * b := by
  simp [submatrix_linear_map_eq_sum, Finset.sum_range_succ, matrix_row_polynomial]
  ring

theorem row_polynomial_mul (g' g : Matrix (Fin 2) (Fin 2) K) (i : Fin 2) :
    matrix_row_polynomial (g' * g) i = C (g' i 0) * matrix_row_polynomial g 0 + C (g' i 1) * matrix_row_polynomial g 1 := by
  simp only [matrix_row_polynomial, Matrix.mul_apply, Fin.sum_univ_two, C_add, C_mul]
  ring

theorem polynomial_transform_identity {D : ℕ} {u : K[X]} (hu : u.natDegree ≤ D) : submatrix_linear_map D X 1 u = u := by
  rw [submatrix_linear_map_eq_sum]
  conv_rhs => rw [u.as_sum_range' (D + 1) (by omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [one_pow, mul_one, C_mul_X_pow_eq_monomial]

theorem submatrix_action_inverse (g : GL (Fin 2) K) {D : ℕ} {u : K[X]} (hu : u.natDegree ≤ D) :
    submatrix_linear_map D (matrix_row_polynomial (g : Matrix (Fin 2) (Fin 2) K) 0) (matrix_row_polynomial (g : Matrix (Fin 2) (Fin 2) K) 1)
      (submatrix_linear_map D (matrix_row_polynomial ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
        (matrix_row_polynomial ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1) u) = u := by
  have h := submatrix_linear_map_comp (k := 1) (D := D) (matrix_row_polynomial (g : Matrix (Fin 2) (Fin 2) K) 0)
    (matrix_row_polynomial (g : Matrix (Fin 2) (Fin 2) K) 1) (p := u)
    (row_polynomial_degree_le_one ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 0)
    (row_polynomial_degree_le_one ((g⁻¹ : GL (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1)
  rw [one_mul] at h
  rw [h, submatrix_linear_map_row, submatrix_linear_map_row, ← row_polynomial_mul, ← row_polynomial_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h0 : matrix_row_polynomial (1 : Matrix (Fin 2) (Fin 2) K) 0 = X := by simp [matrix_row_polynomial]
  have h1 : matrix_row_polynomial (1 : Matrix (Fin 2) (Fin 2) K) 1 = 1 := by simp [matrix_row_polynomial]
  rw [h0, h1, polynomial_transform_identity hu]

theorem symmetric_power_entry_eq_coeff (g : GL (Fin 2) K) {q : K[X]} {m : ℕ} (h : MatrixPolynomials.LinearFactorProduct q m) :
    MatrixPolynomials.LinearFactorProduct
      (submatrix_linear_map m (matrix_row_polynomial (g : Matrix (Fin 2) (Fin 2) K) 0) (matrix_row_polynomial (g : Matrix (Fin 2) (Fin 2) K) 1) q) m := by
  induction h with
  | one =>
    have : submatrix_linear_map 0 (matrix_row_polynomial (g : Matrix (Fin 2) (Fin 2) K) 0) (matrix_row_polynomial (g : Matrix (Fin 2) (Fin 2) K) 1) 1 = 1 := by
      simp [submatrix_linear_map_eq_sum]
    rw [this]
    exact MatrixPolynomials.LinearFactorProduct.one
  | @cons α β hαβ q m hq ih =>
    have e1 : submatrix_linear_map (m + 1) (matrix_row_polynomial (g : Matrix (Fin 2) (Fin 2) K) 0) (matrix_row_polynomial (g : Matrix (Fin 2) (Fin 2) K) 1)
        ((C α * X + C β) * q) =
        submatrix_linear_map 1 (matrix_row_polynomial (g : Matrix (Fin 2) (Fin 2) K) 0) (matrix_row_polynomial (g : Matrix (Fin 2) (Fin 2) K) 1) (C α * X + C β) *
          submatrix_linear_map m (matrix_row_polynomial (g : Matrix (Fin 2) (Fin 2) K) 0) (matrix_row_polynomial (g : Matrix (Fin 2) (Fin 2) K) 1) q := by
      rw [show m + 1 = 1 + m by omega]
      exact submatrix_linear_map_mul _ _ natDegree_linear_le hq.minpoly_nat_degree_le_of_size
    have e2 : submatrix_linear_map 1 (matrix_row_polynomial (g : Matrix (Fin 2) (Fin 2) K) 0) (matrix_row_polynomial (g : Matrix (Fin 2) (Fin 2) K) 1) (C α * X + C β) =
        C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) := by
      simp [submatrix_linear_map_eq_sum, Finset.sum_range_succ, matrix_row_polynomial]
      ring
    rw [e1, e2]
    refine MatrixPolynomials.LinearFactorProduct.cons ?_ ih
    intro h0
    apply hαβ
    have h3 : submatrix_linear_map 1 (matrix_row_polynomial (g : Matrix (Fin 2) (Fin 2) K) 0) (matrix_row_polynomial (g : Matrix (Fin 2) (Fin 2) K) 1) (C α * X + C β) = 0 := by
      rw [e2]
      simp only [Prod.mk_eq_zero] at h0
      rw [h0.1, h0.2]
      simp
    have h4 := submatrix_action_inverse g⁻¹ (D := 1) (u := C α * X + C β) natDegree_linear_le
    rw [inv_inv, h3, map_zero] at h4
    have ha := congrArg (fun p => Polynomial.coeff p 1) h4
    have hb := congrArg (fun p => Polynomial.coeff p 0) h4
    simp at ha hb
    simp [ha.symm, hb.symm]

def polynomial_coeff_matrix {ι : Type} (f : ι → K[X]) (n : ℕ) : Matrix (Fin n) ι K := fun i j => (f j).coeff i

theorem coefficient_matrix_mul_eq_of_monomial_images {n n' : ℕ} {ι : Type} (f : Fin n → K[X]) (T : K[X] →ₗ[K] K[X])
    (hf : ∀ k : Fin n, f k = T (X ^ (k : ℕ))) (h : ι → K[X]) (hh : ∀ j, (h j).natDegree < n) :
    polynomial_coeff_matrix f n' * polynomial_coeff_matrix h n = polynomial_coeff_matrix (fun j => T (h j)) n' := by
  ext r j
  simp only [polynomial_coeff_matrix, Matrix.mul_apply]
  conv_rhs => rw [eq_sum_range_of_nat_degree_lt (hh j), map_sum, finsetSum_coeff]
  rw [← Fin.sum_univ_eq_sum_range (fun k => (T ((h j).coeff k • X ^ k)).coeff r) n]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, coeff_smul, smul_eq_mul, hf, mul_comm]

theorem row_substitution_matrix (g : Matrix (Fin 2) (Fin 2) K) (e : ℕ) :
    symmetric_power_matrix g e = polynomial_coeff_matrix (fun j : Fin e => submatrix_linear_map (e - 1) (matrix_row_polynomial g 0) (matrix_row_polynomial g 1) (X ^ (j : ℕ))) e := by
  ext i j
  simp only [symmetric_power_matrix, polynomial_coeff_matrix]
  rw [submatrix_linear_map_monomial _ _ (by have := j.isLt; omega)]

theorem polynomial_coeff_matrix_eq (q : K[X]) (e e' : ℕ) :
    rectangular_polynomial_matrix q e e' = polynomial_coeff_matrix (fun j : Fin e => LinearMap.mulLeft K q (X ^ (j : ℕ))) e' := rfl

theorem polynomial_substitution_matrix_1 (F G : K[X]) (δ n : ℕ) :
    polynomial_pair_matrix_1 F G δ n = polynomial_coeff_matrix (fun i : Fin n => submatrix_linear_map (n - 1) G F (X ^ (i : ℕ))) (δ * (n - 1) + 1) := by
  ext k i
  simp only [polynomial_pair_matrix_1, polynomial_coeff_matrix]
  rw [submatrix_linear_map_monomial _ _ (by have := i.isLt; omega)]

theorem row_substitution_eq_sum (g : Matrix (Fin 2) (Fin 2) K) {u : K[X]} {m e : ℕ}
    (hu : u.natDegree + m ≤ e) :
    symmetric_power_matrix g e * rectangular_polynomial_matrix u m e = rectangular_polynomial_matrix (submatrix_linear_map (e - m) (matrix_row_polynomial g 0) (matrix_row_polynomial g 1) u) m e * symmetric_power_matrix g m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext _ j
    exact j.elim0
  rw [row_substitution_matrix, row_substitution_matrix, polynomial_coeff_matrix_eq, polynomial_coeff_matrix_eq,
    coefficient_matrix_mul_eq_of_monomial_images _ (submatrix_linear_map (e - 1) (matrix_row_polynomial g 0) (matrix_row_polynomial g 1)) (fun _ => rfl),
    coefficient_matrix_mul_eq_of_monomial_images _ (LinearMap.mulLeft K _) (fun _ => rfl)]
  · congr 1
    funext j
    have hj := j.isLt
    rw [LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, show e - 1 = (e - m) + (m - 1) by omega,
      submatrix_linear_map_mul _ _ (by omega) (by rw [natDegree_X_pow]; omega)]
  · intro j
    have hj := j.isLt
    have := nat_degree_submatrix_linear_map_le (D := m - 1) (row_polynomial_degree_le_one g 0) (row_polynomial_degree_le_one g 1) (X ^ (j : ℕ))
    omega
  · intro j
    have hj := j.isLt
    rw [LinearMap.mulLeft_apply]
    have := natDegree_mul_le (p := u) (q := (X : K[X]) ^ (j : ℕ))
    rw [natDegree_X_pow] at this
    omega

theorem polynomial_transform_comp (g : Matrix (Fin 2) (Fin 2) K) {F G : K[X]} {δ : ℕ}
    (hF : F.natDegree ≤ δ) (hG : G.natDegree ≤ δ) (n : ℕ) :
    symmetric_power_matrix g (δ * (n - 1) + 1) * polynomial_pair_matrix_1 F G δ n =
      polynomial_pair_matrix_1 (submatrix_linear_map δ (matrix_row_polynomial g 0) (matrix_row_polynomial g 1) F) (submatrix_linear_map δ (matrix_row_polynomial g 0) (matrix_row_polynomial g 1) G) δ n := by
  rw [row_substitution_matrix, polynomial_substitution_matrix_1, polynomial_substitution_matrix_1, coefficient_matrix_mul_eq_of_monomial_images _ _ (fun _ => rfl)]
  · congr 1
    funext i
    rw [Nat.add_sub_cancel, submatrix_linear_map_comp _ _ hG hF]
  · intro i
    have := nat_degree_submatrix_linear_map_le (D := n - 1) hG hF (X ^ (i : ℕ))
    omega

theorem linear_fractional_transform_coeff (γ : Matrix (Fin 2) (Fin 2) K) (F G : K[X]) (δ n : ℕ) :
    polynomial_pair_matrix_1 F G δ n * symmetric_power_matrix γ n =
      polynomial_pair_matrix_1 (C (γ 1 0) * G + C (γ 1 1) * F) (C (γ 0 0) * G + C (γ 0 1) * F) δ n := by
  rw [polynomial_substitution_matrix_1, polynomial_substitution_matrix_1, row_substitution_matrix, coefficient_matrix_mul_eq_of_monomial_images _ _ (fun _ => rfl)]
  · congr 1
    funext j
    have h := submatrix_linear_map_comp (k := 1) (D := n - 1) G F (p := X ^ (j : ℕ)) (row_polynomial_degree_le_one γ 0)
      (row_polynomial_degree_le_one γ 1)
    rw [one_mul] at h
    rw [h, submatrix_linear_map_row, submatrix_linear_map_row]
  · intro j
    have hj := j.isLt
    have := nat_degree_submatrix_linear_map_le (D := n - 1) (row_polynomial_degree_le_one γ 0) (row_polynomial_degree_le_one γ 1) (X ^ (j : ℕ))
    omega

theorem symmetric_power_mul_polynomial (α β : GL (Fin 2) K) {F G : K[X]} {δ : ℕ} (hF : F.natDegree ≤ δ)
    (hG : G.natDegree ≤ δ) {n e : ℕ} {u : K[X]} (hu : u.natDegree + (δ * (n - 1) + 1) ≤ e) :
    symmetric_power_matrix (β : Matrix (Fin 2) (Fin 2) K) e * (rectangular_polynomial_matrix u (δ * (n - 1) + 1) e * polynomial_pair_matrix_1 F G δ n) =
      rectangular_polynomial_matrix (submatrix_linear_map (e - (δ * (n - 1) + 1)) (matrix_row_polynomial (β : Matrix (Fin 2) (Fin 2) K) 0)
          (matrix_row_polynomial (β : Matrix (Fin 2) (Fin 2) K) 1) u) (δ * (n - 1) + 1) e *
        (polynomial_pair_matrix_1
            (C ((α⁻¹ : GL (Fin 2) K) 1 0) * submatrix_linear_map δ (matrix_row_polynomial (β : Matrix (Fin 2) (Fin 2) K) 0)
                (matrix_row_polynomial (β : Matrix (Fin 2) (Fin 2) K) 1) G +
              C ((α⁻¹ : GL (Fin 2) K) 1 1) * submatrix_linear_map δ (matrix_row_polynomial (β : Matrix (Fin 2) (Fin 2) K) 0)
                (matrix_row_polynomial (β : Matrix (Fin 2) (Fin 2) K) 1) F)
            (C ((α⁻¹ : GL (Fin 2) K) 0 0) * submatrix_linear_map δ (matrix_row_polynomial (β : Matrix (Fin 2) (Fin 2) K) 0)
                (matrix_row_polynomial (β : Matrix (Fin 2) (Fin 2) K) 1) G +
              C ((α⁻¹ : GL (Fin 2) K) 0 1) * submatrix_linear_map δ (matrix_row_polynomial (β : Matrix (Fin 2) (Fin 2) K) 0)
                (matrix_row_polynomial (β : Matrix (Fin 2) (Fin 2) K) 1) F) δ n *
          symmetric_power_matrix (α : Matrix (Fin 2) (Fin 2) K) n) := by
  rw [← Matrix.mul_assoc, row_substitution_eq_sum _ hu, Matrix.mul_assoc, polynomial_transform_comp _ hF hG,
    ← linear_fractional_transform_coeff, Matrix.mul_assoc, ← symmetric_power_matrix_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    symmetric_power_matrix_one, Matrix.mul_one]

end ExtendedRiemannHypothesis_1.PolynomialMatrixGroup
