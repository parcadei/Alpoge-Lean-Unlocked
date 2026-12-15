module
public import P.PolynomialFamilyTransform_M80980

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {R S : Type} [CommRing R] [CommRing S]

private theorem polynomial_family_transform_add (u v : R[X][Y]) : polynomial_family_transform (u + v) = polynomial_family_transform u + polynomial_family_transform v := by
  simp only [polynomial_family_transform, map_add]

private theorem polynomial_family_transform_monomial (n : ℕ) (a : R[X]) : polynomial_family_transform (monomial n a) = monomial n (derivative a) := by
  rw [polynomial_family_transform, Bivariate.swap_monomial, derivative_mul, derivative_C, mul_zero, add_zero, derivative_map,
    map_mul, Bivariate.swap_map_C, Bivariate.swap_C, Polynomial.map_pow, map_X, C_mul_X_pow_eq_monomial]

theorem polynomial_family_transform_coeff (u : R[X][Y]) (j : ℕ) : (polynomial_family_transform u).coeff j = derivative (u.coeff j) := by
  induction u using Polynomial.induction_on' with
  | add p q hp hq => rw [polynomial_family_transform_add, coeff_add, hp, hq, coeff_add, derivative_add]
  | monomial n a =>
    rw [polynomial_family_transform_monomial, coeff_monomial, coeff_monomial]
    by_cases h : n = j <;> simp [h]

theorem coefficient_derivation_add_1 (u v : R[X][Y]) : polynomial_family_transform (u + v) = polynomial_family_transform u + polynomial_family_transform v :=
  polynomial_family_transform_add u v

theorem polynomial_family_transform_sub (u v : R[X][Y]) : polynomial_family_transform (u - v) = polynomial_family_transform u - polynomial_family_transform v := by
  ext1 j; simp [polynomial_family_transform_coeff]

theorem coefficient_derivation_mul_1 (u v : R[X][Y]) : polynomial_family_transform (u * v) = polynomial_family_transform u * v + u * polynomial_family_transform v := by
  simp only [polynomial_family_transform, map_mul, derivative_mul, map_add, Bivariate.swap_swap_apply]

theorem coefficient_derivation_const (q : R[X]) : polynomial_family_transform (C q : R[X][Y]) = C (derivative q) := by
  ext1 j; rw [polynomial_family_transform_coeff, coeff_C, coeff_C]; split_ifs <;> simp

theorem polynomial_family_transform_y : polynomial_family_transform (Y : R[X][Y]) = 0 := by
  ext1 j; rw [polynomial_family_transform_coeff, coeff_X, coeff_zero]; split_ifs <;> simp

theorem transform_map_2 (f : R →+* S) (u : R[X][Y]) :
    polynomial_family_transform (u.map (mapRingHom f)) = (polynomial_family_transform u).map (mapRingHom f) := by
  ext1 j
  rw [coeff_map, polynomial_family_transform_coeff, polynomial_family_transform_coeff, coeff_map]
  exact derivative_map _ _

theorem scalar_extension_combine_add (G u v : R[X][Y]) : scalar_extension_combine G (u + v) = scalar_extension_combine G u + scalar_extension_combine G v := by
  simp only [scalar_extension_combine, coefficient_derivation_add_1, derivative_add]; ring

theorem jacobian_sub (G u v : R[X][Y]) : scalar_extension_combine G (u - v) = scalar_extension_combine G u - scalar_extension_combine G v := by
  simp only [scalar_extension_combine, polynomial_family_transform_sub, derivative_sub]; ring

theorem jacobian_mul (G u v : R[X][Y]) : scalar_extension_combine G (u * v) = scalar_extension_combine G u * v + u * scalar_extension_combine G v := by
  simp only [scalar_extension_combine, coefficient_derivation_mul_1, derivative_mul]; ring

theorem jacobian_self (G : R[X][Y]) : scalar_extension_combine G G = 0 := by
  simp only [scalar_extension_combine]; ring

theorem jacobian_const (G : R[X][Y]) (q : R[X]) : scalar_extension_combine G (C q) = derivative G * C (derivative q) := by
  simp [scalar_extension_combine, coefficient_derivation_const]

theorem scalar_extension_combine_map (f : R →+* S) (G u : R[X][Y]) :
    scalar_extension_combine (G.map (mapRingHom f)) (u.map (mapRingHom f)) = (scalar_extension_combine G u).map (mapRingHom f) := by
  simp only [scalar_extension_combine, Polynomial.map_sub, Polynomial.map_mul, derivative_map, transform_map_2]

theorem scalar_extension_ternary_map (f : R →+* S) (G d a : R[X][Y]) :
    scalar_extension_ternary (G.map (mapRingHom f)) (d.map (mapRingHom f)) (a.map (mapRingHom f)) =
      (scalar_extension_ternary G d a).map (mapRingHom f) := by
  simp only [scalar_extension_ternary, scalar_extension_combine_map, Polynomial.map_sub, Polynomial.map_mul]

private theorem polynomial_family_transform_smul (c : R) (u : R[X][Y]) : polynomial_family_transform (c • u) = c • polynomial_family_transform u := by
  ext1 j; simp [polynomial_family_transform_coeff]

private theorem scalar_extension_combine_smul (G : R[X][Y]) (c : R) (u : R[X][Y]) :
    scalar_extension_combine G (c • u) = c • scalar_extension_combine G u := by
  simp only [scalar_extension_combine, polynomial_family_transform_smul, derivative_smul, smul_sub, mul_smul_comm]

private theorem scalar_extension_combine_sum_smul {α : Type} (s : Finset α) (G : R[X][Y]) (c : α → R) (v : α → R[X][Y]) :
    scalar_extension_combine G (∑ a ∈ s, c a • v a) = ∑ a ∈ s, c a • scalar_extension_combine G (v a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [scalar_extension_combine, polynomial_family_transform, map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, scalar_extension_combine_add, scalar_extension_combine_smul, ih]

theorem scalar_extension_sum_smul {α : Type} (s : Finset α) (G d : R[X][Y]) (c : α → R) (v : α → R[X][Y]) :
    scalar_extension_ternary G d (∑ a ∈ s, c a • v a) = ∑ a ∈ s, c a • scalar_extension_ternary G d (v a) := by
  rw [scalar_extension_ternary, scalar_extension_combine_sum_smul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [scalar_extension_ternary, smul_sub, mul_smul_comm, smul_mul_assoc]

private def ProjectiveKobayashiChain [Algebra R S] (d : Derivation R S S) (x y : S) (u : R[X][Y]) : Prop :=
  d (aevalAeval x y u) = aevalAeval x y (polynomial_family_transform u) * d x + aevalAeval x y (derivative u) * d y

theorem derivation_bivariate_aeval [Algebra R S] (d : Derivation R S S) (x y : S) (u : R[X][Y]) :
    d (aevalAeval x y u) = aevalAeval x y (polynomial_family_transform u) * d x + aevalAeval x y (derivative u) * d y := by
  have hmul : ∀ p q : R[X][Y], ProjectiveKobayashiChain d x y p → ProjectiveKobayashiChain d x y q → ProjectiveKobayashiChain d x y (p * q) := by
    intro p q hp hq
    simp only [ProjectiveKobayashiChain] at hp hq ⊢
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hq, coefficient_derivation_mul_1, derivative_mul]
    simp only [map_add, map_mul]
    ring
  have log_height_add_le_of_finrank_le : ∀ p q : R[X][Y], ProjectiveKobayashiChain d x y p → ProjectiveKobayashiChain d x y q → ProjectiveKobayashiChain d x y (p + q) := by
    intro p q hp hq
    simp only [ProjectiveKobayashiChain] at hp hq ⊢
    rw [map_add, map_add, hp, hq, coefficient_derivation_add_1, derivative_add]
    simp only [map_add]
    ring
  have h_loc_12429 : ∀ r : R, ProjectiveKobayashiChain d x y (C (C r)) := by
    intro r
    simp [ProjectiveKobayashiChain, coefficient_derivation_const]
  have hX : ProjectiveKobayashiChain d x y (C X) := by
    simp [ProjectiveKobayashiChain, coefficient_derivation_const]
  have hY : ProjectiveKobayashiChain d x y Y := by
    simp [ProjectiveKobayashiChain, polynomial_family_transform_y]
  have hC : ∀ a : R[X], ProjectiveKobayashiChain d x y (C a) := by
    intro a
    induction a using Polynomial.induction_on with
    | C r => exact h_loc_12429 r
    | add p q hp hq => rw [C_add]; exact log_height_add_le_of_finrank_le _ _ hp hq
    | monomial n r h => rw [pow_succ, ← mul_assoc, C_mul]; exact hmul _ _ h hX
  have : ProjectiveKobayashiChain d x y u := by
    induction u using Polynomial.induction_on with
    | C a => exact hC a
    | add p q hp hq => exact log_height_add_le_of_finrank_le _ _ hp hq
    | monomial n a h => rw [pow_succ, ← mul_assoc]; exact hmul _ _ h hY
  exact this

theorem implicit_polynomial_derivative_identity [Algebra R S] (d : Derivation R S S) {x y : S} {G : R[X][Y]}
    (hG : aevalAeval x y G = 0) (u : R[X][Y]) :
    aevalAeval x y (scalar_extension_combine G u) * d x = aevalAeval x y (derivative G) * d (aevalAeval x y u) := by
  have hu := derivation_bivariate_aeval d x y u
  have h := derivation_bivariate_aeval d x y G
  rw [hG, map_zero] at h
  simp only [scalar_extension_combine, map_sub, map_mul]
  linear_combination (-aevalAeval x y (derivative G)) * hu + aevalAeval x y (derivative u) * h

end w_arith.scalar_extension_condition_1
