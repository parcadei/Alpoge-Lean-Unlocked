import P.NormKroneckerEqMul_M89961
import P.IsWeightedHomogeneousRename_M18250

noncomputable section
namespace w_arith.IntegralPoints_1
open Polynomial
open D (block_matrix_data block_matrix_eval block_derivation DifferentialHeightData aeval_section_eq_inv_smul)

namespace scalar_tower_polynomial_relation_condition

variable {K : Type} [Field K]

theorem block_matrix_weighted_homogeneous {ω : Fin 3 → ℕ} {p : ℕ} {h : MvPolynomial (Fin 3) K} {e : ℤ}
    (hh : h.IsWeightedHomogeneous (fun j => (ω j : ℤ)) e) :
    (block_matrix_eval K h).IsWeightedHomogeneous (fun v => (norm_kronecker_eq_mul ω p v : ℤ)) e :=
  D.is_weighted_homogeneous_rename (f := fun j : Fin 3 => (j, (0 : Fin 2))) (by
    convert hh using 2 with j
    simp [norm_kronecker_eq_mul])

theorem support_degree_le_product {a N : ℕ} {G : K[X][X]} (hG : DifferentialHeightData a (a * N) G) {i j : ℕ}
    (hj : j ∈ (G.coeff i).support) : j + a * i ≤ a * N := by
  have hc : G.coeff i ≠ 0 := by
    intro h
    simp [h] at hj
  have h1 := hG i hc
  have h2 := Polynomial.le_natDegree_of_mem_supp j hj
  have h3 : (G.coeff i).natDegree + a * i ≤ a * N := by exact_mod_cast h1
  omega

theorem weighted_homogeneous_ternary_lift_1 {a N : ℕ} {G : K[X][X]} (hG : DifferentialHeightData a (a * N) G) :
    (ternary_polynomial_lift a N G).IsWeightedHomogeneous (exponent_triple a N) (2 * N * (a * N)) := by
  rw [ternary_polynomial_lift, Polynomial.sum_def]
  refine D.weighted_homogeneous_sum_2 _ _ fun i _ => ?_
  rw [Polynomial.sum_def]
  refine D.weighted_homogeneous_sum_2 _ _ fun j hj => ?_
  have hle := support_degree_le_product hG hj
  have h := (((MvPolynomial.isWeightedHomogeneous_C (exponent_triple a N) ((G.coeff i).coeff j)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (exponent_triple a N) 0).pow j)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (exponent_triple a N) 1).pow i)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (exponent_triple a N) 2).pow (2 * N * (a * N - a * i - j)))
  convert h using 1
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
  have hs : a * N - a * i - j = r := by omega
  rw [hs, hr]
  simp only [exponent_triple, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, zero_add, mul_one]
  ring

theorem coefficient_product_eq_indicator_mul (m a i j e : ℕ) {x y w k : K} (hw : w ≠ 0) (h : j + a * i ≤ e) :
    k * x ^ j * y ^ i * w ^ (m * (e - a * i - j)) = w ^ (m * e) * (k * (x / w ^ m) ^ j * (y / w ^ (m * a)) ^ i) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show j + a * i + r - a * i - j = r by omega, div_pow, div_pow, ← pow_mul, ← pow_mul]
  field_simp
  ring

theorem eval_ternary_polynomial_lift {a N : ℕ} {G : K[X][X]} (hG : DifferentialHeightData a (a * N) G) (ξ : Fin 3 → K) (hw : ξ 2 ≠ 0) :
    MvPolynomial.eval ξ (ternary_polynomial_lift a N G) =
      ξ 2 ^ (2 * N * (a * N)) * aeval_section_eq_inv_smul G (ξ 0 / ξ 2 ^ (2 * N)) (ξ 1 / ξ 2 ^ (2 * N * a)) := by
  rw [aeval_section_eq_inv_smul, Polynomial.eval_eq_sum (p := G), Polynomial.sum_def G, Polynomial.eval_finset_sum, ternary_polynomial_lift,
    Polynomial.sum_def G, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.sum_def (G.coeff i), map_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_eq_sum (p := G.coeff i), Polynomial.sum_def (G.coeff i), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [coefficient_product_eq_indicator_mul (2 * N) a i j (a * N) hw (support_degree_le_product hG hj)]

theorem pderiv_middle_ternary_monomial (k : K) (i j E : ℕ) :
    MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.C k * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i *
      MvPolynomial.X 2 ^ E : MvPolynomial (Fin 3) K) =
      MvPolynomial.C k * MvPolynomial.X 0 ^ j * ((i : MvPolynomial (Fin 3) K) * MvPolynomial.X 1 ^ (i - 1)) *
        MvPolynomial.X 2 ^ E := by
  simp [Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_X, Pi.single_apply]
  ring

theorem weighted_monomial_derivative_scaling (m a N i j : ℕ) {x y w k : K} (hw : w ≠ 0) (h : j + a * i ≤ a * N) :
    k * x ^ j * ((i : K) * y ^ (i - 1)) * w ^ (m * (a * N - a * i - j)) =
      w ^ (m * (a * (N - 1))) * (k * (x / w ^ m) ^ j * (i : K) * (y / w ^ (m * a)) ^ (i - 1)) := by
  rcases i with _ | i
  · simp
  have hle : j + a * i ≤ a * (N - 1) := by
    rw [Nat.mul_sub_one]
    rw [Nat.mul_succ] at h
    omega
  have hx : a * N - a * (i + 1) - j = a * (N - 1) - a * i - j := by
    rw [Nat.mul_sub_one, Nat.mul_succ]
    rw [Nat.mul_succ] at h
    omega
  rw [hx, Nat.add_sub_cancel]
  have := coefficient_product_eq_indicator_mul m a i j (a * (N - 1)) (k := k * (i + 1 : ℕ)) (x := x) (y := y) hw hle
  push_cast at this ⊢
  linear_combination this

theorem eval_pderiv_ternary_polynomial_lift {a N : ℕ} {G : K[X][X]} (hG : DifferentialHeightData a (a * N) G) (ξ : Fin 3 → K) (hw : ξ 2 ≠ 0) :
    MvPolynomial.eval ξ (MvPolynomial.pderiv 1 (ternary_polynomial_lift a N G)) =
      ξ 2 ^ (2 * N * (a * (N - 1))) * aeval_section_eq_inv_smul (derivative G) (ξ 0 / ξ 2 ^ (2 * N)) (ξ 1 / ξ 2 ^ (2 * N * a)) := by
  rw [aeval_section_eq_inv_smul, Polynomial.derivative_apply, Polynomial.sum_def G, Polynomial.eval_finset_sum, Polynomial.eval_finset_sum,
    ternary_polynomial_lift, Polynomial.sum_def G, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.sum_def (G.coeff i), map_sum, map_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_natCast]
  rw [Polynomial.eval_eq_sum (p := G.coeff i), Polynomial.sum_def (G.coeff i), Finset.sum_mul, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [pderiv_middle_ternary_monomial]
  simp only [map_mul, map_pow, map_natCast, MvPolynomial.eval_C, MvPolynomial.eval_X]
  exact weighted_monomial_derivative_scaling (2 * N) a N i j hw (support_degree_le_product hG hj)

theorem eval_block_matrix_1 (ξ : Fin 3 × Fin 2 → K) (f : MvPolynomial (Fin 3) K) :
    MvPolynomial.eval ξ (block_matrix_eval K f) = MvPolynomial.eval (fun j => ξ (j, 0)) f := by
  rw [D.block_matrix_eval, MvPolynomial.eval_rename]
  rfl

end scalar_tower_polynomial_relation_condition

open scalar_tower_polynomial_relation_condition in
theorem ternary_polynomial_relation : scalar_tower_polynomial_relation_condition := by
  intro p _ K _ _ a N G b Δ C0 hA hC
  have hN : 1 ≤ N := by have := hA.N2; omega
  have hf := (D.weighted_homogeneous_int_cast_iff_1 _ _ _).2 (weighted_homogeneous_ternary_lift_1 hA.witt_polynomial_component)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [singleton_height_bound_iff]
    exact D.block_derivation_of_partial_identity p _ C0 hC.bounded_relation_complexity_of_projection
  · rw [D.block_eval_pderiv, ← D.weighted_homogeneous_int_cast_iff_1]
    have h := block_matrix_weighted_homogeneous (p := p) (D.is_weighted_homogeneous_pderiv hf 1)
    convert h using 1
    simp only [exponent_triple, Matrix.cons_val_one, Matrix.head_cons]
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  · rw [← D.weighted_homogeneous_int_cast_iff_1]
    exact block_matrix_weighted_homogeneous hf
  · rw [singleton_height_bound_iff, ← D.weighted_homogeneous_int_cast_iff_1]
    refine MvPolynomial.IsWeightedHomogeneous.add (D.weighted_homogeneous_sum_2 _ _ fun j _ => ?_) ?_
    · have h := (block_matrix_weighted_homogeneous (p := p) ((D.is_weighted_homogeneous_pderiv hf j).pow p)).mul
        (MvPolynomial.isWeightedHomogeneous_X K (fun v => (norm_kronecker_eq_mul (exponent_triple a N) p v : ℤ)) (j, 1))
      convert h using 1
      simp [norm_kronecker_eq_mul, smul_eq_mul]
      ring
    · exact block_matrix_weighted_homogeneous ((D.weighted_homogeneous_int_cast_iff_1 _ _ _).2 hC.hom)
  · intro ξ h0 hw hΔ
    have hw' : (fun j => ξ (j, 0)) 2 ≠ 0 := hw
    rw [eval_block_matrix_1, eval_ternary_polynomial_lift hA.witt_polynomial_component _ hw'] at h0
    have hat : aeval_section_eq_inv_smul G (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) = 0 :=
      (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hw)
    refine ⟨hat, ?_⟩
    rw [D.block_eval_pderiv, eval_block_matrix_1, eval_pderiv_ternary_polynomial_lift hA.witt_polynomial_component _ hw']
    refine mul_ne_zero (pow_ne_zero _ hw) ?_
    obtain ⟨q, hq⟩ := hA.hb
    have hE := congrArg (fun u : K[X][X] => aeval_section_eq_inv_smul u (ξ (0, 0) / ξ (2, 0) ^ (2 * N))
      (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a))) hq
    simp only [aeval_section_eq_inv_smul, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hE hat ⊢
    rw [hat, zero_mul] at hE
    intro h
    rw [h, mul_zero, sub_zero] at hE
    exact hΔ hE

end w_arith.IntegralPoints_1
