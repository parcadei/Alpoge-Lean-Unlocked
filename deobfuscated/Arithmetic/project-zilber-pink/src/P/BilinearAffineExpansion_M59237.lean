import Mathlib
import P.ScaleDominates_M63191

set_option autoImplicit false

namespace finite_scale_index.IntegralValuations
open scoped Matrix

theorem transpose_mul_mul_entry {n : ℕ} (κ A A' : transform_compatible n ℤ) (j l : Fin n) :
    (Aᵀ * κ * A') j l = (fun i => A i j) ⬝ᵥ (κ *ᵥ fun i => A' i l) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem dot_mul_vec_comm_of_symmetric_1 {n : ℕ} (κ : transform_compatible n ℤ) (hκ : κᵀ = κ) (v w : complex_coordinate_condition n ℤ) :
    v ⬝ᵥ (κ *ᵥ w) = w ⬝ᵥ (κ *ᵥ v) := by
  have h : ∀ i j, κ i j = κ j i := fun i j => by rw [← Matrix.transpose_apply κ j i, hκ]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h]; ring

theorem bilinear_affine_expansion {n : ℕ} (κ : transform_compatible n ℤ) (hκ : κᵀ = κ) (X c c' : complex_coordinate_condition n ℤ) (s s' P : ℤ) :
    (s • X + P • c) ⬝ᵥ (κ *ᵥ (s' • X + P • c')) =
      s * s' * (X ⬝ᵥ (κ *ᵥ X)) + P * (s * (X ⬝ᵥ (κ *ᵥ c')) + s' * (X ⬝ᵥ (κ *ᵥ c))) +
        P ^ 2 * (c ⬝ᵥ (κ *ᵥ c')) := by
  have h := dot_mul_vec_comm_of_symmetric_1 κ hκ c X
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  linear_combination P * s' * h

theorem column_eq_smul_add_prime_smul {n p : ℕ} [NeZero p] (A : transform_compatible n ℤ) (x u : complex_coordinate_condition n (ZMod p))
    (h : A.map Int.cast = Matrix.vecMulVec x u) (j : Fin n) :
    ∃ c : complex_coordinate_condition n ℤ, (fun i => A i j) = ((u j).val : ℤ) • (fun i => ((x i).val : ℤ)) + (p : ℤ) • c := by
  have hd : ∀ i, (p : ℤ) ∣ A i j - ((u j).val : ℤ) * ((x i).val : ℤ) := by
    intro i
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    have h1 := congrFun (congrFun h i) j
    simp only [Matrix.map_apply, Matrix.vecMulVec_apply] at h1
    have e1 : ((((u j).val : ℕ) : ℤ) : ZMod p) = u j := by simp
    have e2 : ((((x i).val : ℕ) : ℤ) : ZMod p) = x i := by simp
    rw [Int.cast_sub, Int.cast_mul, e1, e2, h1, mul_comm, sub_self]
  choose c hc using hd
  refine ⟨c, funext fun i => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [hc i]

theorem dvd_of_sq_dvd_linear_combination {p : ℤ} (hp : p ≠ 0) {a b : ℤ} (h : p ^ 2 ∣ p * a + p ^ 2 * b) : p ∣ a := by
  have h2 : p ^ 2 ∣ p * a := by
    have := dvd_sub h (dvd_mul_right (p ^ 2) b)
    rwa [add_sub_cancel_right] at this
  rw [pow_two] at h2
  exact (mul_dvd_mul_iff_left hp).mp h2

theorem two_ne_zero_zmod_of_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')

theorem congruence_of_nonzero_residues {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (q u0 inverse_matrix_relations h_arg_13356 general_position_polynomial_transform h_loc_9946 h_arg_14327 v0 fixed_subfield h_arg_4047 eigenvalue_valuation_eq_of_integral_left_mul BoundedLieFiltration h_arg_2350 C : ℤ)
    (hu0 : ((u0 : ℤ) : ZMod p) ≠ 0) (height_cons_one_le_sum : ((v0 : ℤ) : ZMod p) ≠ 0)
    (h_loc_19828 : (p : ℤ) ^ 2 ∣ u0 * u0 * q + p * (u0 * inverse_matrix_relations + u0 * inverse_matrix_relations) + p ^ 2 * h_arg_13356)
    (hj0 : (p : ℤ) ^ 2 ∣ general_position_polynomial_transform * u0 * q + p * (general_position_polynomial_transform * inverse_matrix_relations + u0 * h_loc_9946) + p ^ 2 * h_arg_14327)
    (h_loc_16123 : (p : ℤ) ^ 2 ∣ v0 * v0 * q + p * (v0 * fixed_subfield + v0 * fixed_subfield) + p ^ 2 * h_arg_4047)
    (h_le_8110 : (p : ℤ) ^ 2 ∣ eigenvalue_valuation_eq_of_integral_left_mul * v0 * q + p * (eigenvalue_valuation_eq_of_integral_left_mul * fixed_subfield + v0 * BoundedLieFiltration) + p ^ 2 * h_arg_2350) :
    (p : ℤ) ^ 2 ∣ general_position_polynomial_transform * eigenvalue_valuation_eq_of_integral_left_mul * q + p * (general_position_polynomial_transform * BoundedLieFiltration + eigenvalue_valuation_eq_of_integral_left_mul * h_loc_9946) + p ^ 2 * C := by
  have h2 := two_ne_zero_zmod_of_odd hp2
  have hP : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero : ∀ a : ℤ, (p : ℤ) ∣ a → ((a : ℤ) : ZMod p) = 0 :=
    fun a h => (CharP.intCast_eq_zero_iff (ZMod p) p a).mpr h
  have hq : (p : ℤ) ∣ q := by
    have h1 : (p : ℤ) ∣ u0 * u0 * q := by
      have h3 := (dvd_pow_self (p : ℤ) two_ne_zero).trans h_loc_19828
      have h4 : (p : ℤ) ∣ p * (u0 * inverse_matrix_relations + u0 * inverse_matrix_relations) + p ^ 2 * h_arg_13356 :=
        dvd_add (dvd_mul_right _ _) ((dvd_pow_self (p : ℤ) two_ne_zero).trans (dvd_mul_right _ _))
      have h5 := dvd_sub h3 h4
      rwa [show u0 * u0 * q + p * (u0 * inverse_matrix_relations + u0 * inverse_matrix_relations) + p ^ 2 * h_arg_13356 -
        (p * (u0 * inverse_matrix_relations + u0 * inverse_matrix_relations) + p ^ 2 * h_arg_13356) = u0 * u0 * q by ring] at h5
    have abv_100 := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero _ h1
    push_cast at abv_100
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    exact (mul_eq_zero.mp abv_100).resolve_left (mul_ne_zero hu0 hu0)
  obtain ⟨q', rfl⟩ := hq
  have pair_eq_code_of_equality := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero _ (dvd_of_sq_dvd_linear_combination hP (a := u0 * u0 * q' + (u0 * inverse_matrix_relations + u0 * inverse_matrix_relations)) (b := h_arg_13356)
    (by convert h_loc_19828 using 1; ring))
  have fj := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero _ (dvd_of_sq_dvd_linear_combination hP (a := general_position_polynomial_transform * u0 * q' + (general_position_polynomial_transform * inverse_matrix_relations + u0 * h_loc_9946)) (b := h_arg_14327)
    (by convert hj0 using 1; ring))
  have symmetric_shear_conjugation := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero _ (dvd_of_sq_dvd_linear_combination hP (a := v0 * v0 * q' + (v0 * fixed_subfield + v0 * fixed_subfield)) (b := h_arg_4047)
    (by convert h_loc_16123 using 1; ring))
  have admissible_polynomial_family_estimate := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero _ (dvd_of_sq_dvd_linear_combination hP (a := eigenvalue_valuation_eq_of_integral_left_mul * v0 * q' + (eigenvalue_valuation_eq_of_integral_left_mul * fixed_subfield + v0 * BoundedLieFiltration)) (b := h_arg_2350)
    (by convert h_le_8110 using 1; ring))
  push_cast at pair_eq_code_of_equality fj symmetric_shear_conjugation admissible_polynomial_family_estimate
  have a0 : 2 * (inverse_matrix_relations : ZMod p) + u0 * q' = 0 := by
    have h7 : (u0 : ZMod p) * (2 * inverse_matrix_relations + u0 * q') = 0 := by linear_combination pair_eq_code_of_equality
    exact (mul_eq_zero.mp h7).resolve_left hu0
  have eval_tensor_polynomial : 2 * (h_loc_9946 : ZMod p) + general_position_polynomial_transform * q' = 0 := by
    have h7 : (u0 : ZMod p) * (2 * h_loc_9946 + general_position_polynomial_transform * q') = 0 := by
      linear_combination 2 * fj - (general_position_polynomial_transform : ZMod p) * a0
    exact (mul_eq_zero.mp h7).resolve_left hu0
  have exi_122 : 2 * (fixed_subfield : ZMod p) + v0 * q' = 0 := by
    have h7 : (v0 : ZMod p) * (2 * fixed_subfield + v0 * q') = 0 := by linear_combination symmetric_shear_conjugation
    exact (mul_eq_zero.mp h7).resolve_left height_cons_one_le_sum
  have block_diagonal_adjoint : 2 * (BoundedLieFiltration : ZMod p) + eigenvalue_valuation_eq_of_integral_left_mul * q' = 0 := by
    have h7 : (v0 : ZMod p) * (2 * BoundedLieFiltration + eigenvalue_valuation_eq_of_integral_left_mul * q') = 0 := by
      linear_combination 2 * admissible_polynomial_family_estimate - (eigenvalue_valuation_eq_of_integral_left_mul : ZMod p) * exi_122
    exact (mul_eq_zero.mp h7).resolve_left height_cons_one_le_sum
  have hG : (p : ℤ) ∣ general_position_polynomial_transform * eigenvalue_valuation_eq_of_integral_left_mul * q' + (general_position_polynomial_transform * BoundedLieFiltration + eigenvalue_valuation_eq_of_integral_left_mul * h_loc_9946) := by
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    push_cast
    have h7 : (2 : ZMod p) * (general_position_polynomial_transform * eigenvalue_valuation_eq_of_integral_left_mul * q' + (general_position_polynomial_transform * BoundedLieFiltration + eigenvalue_valuation_eq_of_integral_left_mul * h_loc_9946)) = 0 := by
      linear_combination (general_position_polynomial_transform : ZMod p) * block_diagonal_adjoint + (eigenvalue_valuation_eq_of_integral_left_mul : ZMod p) * eval_tensor_polynomial
    exact (mul_eq_zero.mp h7).resolve_left h2
  obtain ⟨t, ht⟩ := hG
  exact ⟨t + C, by linear_combination (p : ℤ) * ht⟩

theorem valuation_subfield_condition_holds_1 : conjugate_period_lattice_of_rank_one_tests := by
  intro n p κ B B' x hp hp2 hκ hA
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hB, u, hu, h_ne_zero_1238⟩ := hA B (Set.mem_insert _ _)
  obtain ⟨hB', u', hu', h_loc_10701⟩ := hA B' (Set.mem_insert_of_mem _ rfl)
  choose c hc using column_eq_smul_add_prime_smul B x u h_ne_zero_1238
  choose c' hc' using column_eq_smul_add_prime_smul B' x u' h_loc_10701
  have exists_uniform_residue_bound : ∀ A A' : transform_compatible n ℤ, ConjugatePeriodLattice (p ^ 2) (Aᵀ * κ * A') 0 → ∀ j l,
      (p : ℤ) ^ 2 ∣ (fun i => A i j) ⬝ᵥ (κ *ᵥ fun i => A' i l) := by
    intro A A' h j l
    have h1 := h j l
    rw [sub_zero, transpose_mul_mul_entry] at h1
    exact_mod_cast h1
  obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ : ∃ j, u j ≠ 0 := by
    by_contra h; push_neg at h; exact hu (funext h)
  obtain ⟨analytic_at_of_local_condition, hlo_200⟩ : ∃ l, u' l ≠ 0 := by
    by_contra h; push_neg at h; exact hu' (funext h)
  have commuting_span_involution_bound : ∀ a : ZMod p, ((((a.val : ℕ) : ℤ)) : ZMod p) = a := fun a => by simp
  have hu0 : ((((u eventually_eq_of_equal_invariants).val : ℤ)) : ZMod p) ≠ 0 := by rw [commuting_span_involution_bound]; exact hj0
  have height_cons_one_le_sum : ((((u' analytic_at_of_local_condition).val : ℤ)) : ZMod p) ≠ 0 := by rw [commuting_span_involution_bound]; exact hlo_200
  intro j l
  have h_loc_19828 := exists_uniform_residue_bound B B hB eventually_eq_of_equal_invariants eventually_eq_of_equal_invariants
  rw [hc eventually_eq_of_equal_invariants, bilinear_affine_expansion κ hκ] at h_loc_19828
  have h_loc_21538 := exists_uniform_residue_bound B B hB j eventually_eq_of_equal_invariants
  rw [hc j, hc eventually_eq_of_equal_invariants, bilinear_affine_expansion κ hκ] at h_loc_21538
  have h_loc_16123 := exists_uniform_residue_bound B' B' hB' analytic_at_of_local_condition analytic_at_of_local_condition
  rw [hc' analytic_at_of_local_condition, bilinear_affine_expansion κ hκ] at h_loc_16123
  have h_le_8110 := exists_uniform_residue_bound B' B' hB' l analytic_at_of_local_condition
  rw [hc' l, hc' analytic_at_of_local_condition, bilinear_affine_expansion κ hκ] at h_le_8110
  rw [sub_zero, transpose_mul_mul_entry, hc j, hc' l, bilinear_affine_expansion κ hκ]
  push_cast
  exact congruence_of_nonzero_residues hp2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu0 height_cons_one_le_sum h_loc_19828 h_loc_21538 h_loc_16123 h_le_8110

end finite_scale_index.IntegralValuations
