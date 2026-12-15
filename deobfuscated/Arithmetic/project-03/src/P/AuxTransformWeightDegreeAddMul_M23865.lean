module
public import P.DyadicScaleBounds_M53251

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime]

theorem coeff_sum_monomial_partial_derivative (f : auxiliary_coefficient_polynomial p) (n : ℕ) :
    (f.sum fun j q => Polynomial.monomial j (pderiv 0 q)).coeff n = pderiv 0 (f.coeff n) := by
  rw [Polynomial.sum_def, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff, ne_eq, ite_not]
  split_ifs with h <;> first | rfl | simp [h] | simp_all

theorem auxiliary_transform_coeff (b : ℕ) (f : auxiliary_coefficient_polynomial p) (n : ℕ) :
    (auxiliary_polynomial_transform_3 p b f).coeff n = pderiv 0 (f.coeff n) -
      C (b : preserves_product_and_polynomial p) * X 1 ^ p * X 0 ^ (p - 1) * (f.coeff (n + 1) * ((n : local_pair_relation p) + 1)) := by
  rw [auxiliary_polynomial_transform_3, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_derivative, coeff_sum_monomial_partial_derivative]

theorem aux_transform_add (b : ℕ) (f g : auxiliary_coefficient_polynomial p) : auxiliary_polynomial_transform_3 p b (f + g) = auxiliary_polynomial_transform_3 p b f + auxiliary_polynomial_transform_3 p b g := by
  refine Polynomial.ext fun n => ?_
  simp only [auxiliary_transform_coeff, Polynomial.coeff_add, map_add]
  ring

theorem aux_transform_mul (b : ℕ) (f g : auxiliary_coefficient_polynomial p) : auxiliary_polynomial_transform_3 p b (f * g) = auxiliary_polynomial_transform_3 p b f * g + f * auxiliary_polynomial_transform_3 p b g := by
  have hD : ((f * g).sum fun j q => Polynomial.monomial j (pderiv 0 q)) =
      (f.sum fun j q => Polynomial.monomial j (pderiv 0 q)) * g +
        f * (g.sum fun j q => Polynomial.monomial j (pderiv 0 q)) := by
    refine Polynomial.ext fun n => ?_
    simp only [Polynomial.coeff_add, Polynomial.coeff_mul, coeff_sum_monomial_partial_derivative, map_sum, Derivation.leibniz,
      smul_eq_mul, Finset.sum_add_distrib]
    refine (add_comm _ _).trans ?_
    congr 1
    exact Finset.sum_congr rfl fun x _ => by ring
  simp only [auxiliary_polynomial_transform_3]
  rw [hD, Polynomial.derivative_mul]
  ring

theorem nat_degree_aux_transform_le (b : ℕ) (f : auxiliary_coefficient_polynomial p) : (auxiliary_polynomial_transform_3 p b f).natDegree ≤ f.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro N hN
  rw [auxiliary_transform_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hN,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : f.natDegree < N + 1)]
  simp

end

theorem weighted_homogeneous_pderiv_2 {R : Type*} [CommRing R] {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) :
    (pderiv i φ).IsWeightedHomogeneous w (n - w i) := by
  intro m hm
  rw [coeff_pderiv] at hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

theorem pderiv_eq_zero_of_weight_lt {R : Type*} [CommRing R] {w : Fin 2 → ℕ} {n : ℕ}
    {φ : MvPolynomial (Fin 2) R} (h : φ.IsWeightedHomogeneous w n) (i : Fin 2) (hn : n < w i) :
    pderiv i φ = 0 := by
  ext m
  rw [coeff_pderiv, MvPolynomial.coeff_zero]
  by_contra hm
  have h2 := h (left_ne_zero_of_mul hm)
  rw [map_add, Finsupp.weight_single, one_smul] at h2
  omega

section
variable {p : ℕ} [Fact p.Prime]

theorem aux_transform_weight_bound {a b E : ℕ} {f : auxiliary_coefficient_polynomial p} (hf : auxiliary_degree_condition p a b E f) : auxiliary_degree_condition p a b (E - a) (auxiliary_polynomial_transform_3 p b f) := by
  have hp := (Fact.out : p.Prime).pos
  have hw0 : w_arith.Roth_1.wt a b 0 = a := rfl
  intro j
  obtain ⟨h1, h2⟩ := hf j
  obtain ⟨h3, h4⟩ := hf (j + 1)
  have hsplit : p * (a + b) * (j + 1) = p * (a + b) * j + p * a + p * b := by ring
  have hpa : a ≤ p * a := Nat.le_mul_of_pos_left a hp
  rw [auxiliary_transform_coeff]
  constructor
  · have hd : (pderiv 0 (f.coeff j)).IsWeightedHomogeneous (w_arith.Roth_1.wt a b) (E - a - p * (a + b) * j) := by
      have := weighted_homogeneous_pderiv_2 h1 0
      rwa [hw0, Nat.sub_right_comm] at this
    by_cases hE : p * (a + b) * (j + 1) ≤ E
    · have hB : (C (b : preserves_product_and_polynomial p) * X 1 ^ p * X 0 ^ (p - 1) : local_pair_relation p).IsWeightedHomogeneous (w_arith.Roth_1.wt a b)
          (p * b + (p - 1) * a) := by
        have := ((isWeightedHomogeneous_C (w_arith.Roth_1.wt a b) (b : preserves_product_and_polynomial p)).mul
          ((isWeightedHomogeneous_X (preserves_product_and_polynomial p) (w_arith.Roth_1.wt a b) 1).pow p)).mul
          ((isWeightedHomogeneous_X (preserves_product_and_polynomial p) (w_arith.Roth_1.wt a b) 0).pow (p - 1))
        simpa [w_arith.Roth_1.wt, smul_eq_mul] using this
      have hn : ((j : local_pair_relation p) + 1) = C ((j : preserves_product_and_polynomial p) + 1) := by simp
      have hc : (f.coeff (j + 1) * ((j : local_pair_relation p) + 1)).IsWeightedHomogeneous (w_arith.Roth_1.wt a b)
          (E - p * (a + b) * (j + 1)) := by
        rw [hn]
        simpa using h3.mul (isWeightedHomogeneous_C (w_arith.Roth_1.wt a b) ((j : preserves_product_and_polynomial p) + 1))
      have height_bound_prod := hB.mul hc
      have hwt : p * b + (p - 1) * a + (E - p * (a + b) * (j + 1)) = E - a - p * (a + b) * j := by
        obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
        have e1 : (q + 1) * (a + b) * (j + 1) = (q + 1) * (a + b) * j + (q + 1) * b + (q + 1 - 1) * a + a := by
          simp only [Nat.add_sub_cancel]; ring
        omega
      rw [hwt] at height_bound_prod
      exact (mem_weightedHomogeneousSubmodule _ _ _ _).1
        (Submodule.sub_mem _ ((mem_weightedHomogeneousSubmodule _ _ _ _).2 hd)
          ((mem_weightedHomogeneousSubmodule _ _ _ _).2 height_bound_prod))
    · rw [h4 (by omega), zero_mul, mul_zero, sub_zero]
      exact hd
  · intro hlt
    have coordinate_height_bound_one : f.coeff (j + 1) = 0 := h4 (by omega)
    have h_loc_8439 : pderiv 0 (f.coeff j) = 0 := by
      by_cases hE : E < p * (a + b) * j
      · rw [h2 hE, map_zero]
      · exact pderiv_eq_zero_of_weight_lt h1 0 (by rw [hw0]; omega)
    rw [h_loc_8439, coordinate_height_bound_one]
    simp

end

theorem aux_transform_weight_degree_add_mul : polynomial_elimination_hypothesis_3 := fun _ _ _ b _ f g =>
  ⟨aux_transform_weight_bound, nat_degree_aux_transform_le b f, aux_transform_mul b f g, aux_transform_add b f g⟩

end w_arith.Roth_1.NaturalScalarFamilyCondition
