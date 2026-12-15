module

public import P.DiagonalBound_M89310
import P.DedekindPolynomialEstimate_M98660

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

open Polynomial w_arith.V.EffectiveForm_1

private noncomputable def auxiliary_integer_polynomial (J : ℕ) : ℤ[X] := ∏ i ∈ Finset.range J, (X - C (i : ℤ))

private theorem map_aux_polynomial_rat (J : ℕ) :
    (auxiliary_integer_polynomial J).map (Int.castRingHom ℚ) = rational_auxiliary_polynomial_1 J := by
  simp [auxiliary_integer_polynomial, rational_auxiliary_polynomial_1, Polynomial.map_prod]

private theorem nat_degree_aux_polynomial (J : ℕ) : (auxiliary_integer_polynomial J).natDegree = J := by
  rw [auxiliary_integer_polynomial, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_range]

private theorem abs_coeff_mul_x_le {p : ℤ[X]} {B : ℤ} (hB : 0 ≤ B) (h : ∀ k, |p.coeff k| ≤ B)
    (k : ℕ) : |(p * X).coeff k| ≤ B := by
  cases k with
  | zero => simpa using hB
  | succ k => simpa using h k

private theorem abs_coeff_aux_polynomial_le (J k : ℕ) :
    |(auxiliary_integer_polynomial J).coeff k| ≤ (((J + 1) ^ J : ℕ) : ℤ) := by
  induction J generalizing k with
  | zero => simp [auxiliary_integer_polynomial, coeff_one]; split_ifs <;> simp
  | succ J ih =>
    rw [auxiliary_integer_polynomial, Finset.prod_range_succ, ← auxiliary_integer_polynomial, mul_sub, coeff_sub, mul_comm _ (C _),
      coeff_C_mul]
    have hX := abs_coeff_mul_x_le (by positivity) ih k
    calc |(auxiliary_integer_polynomial J * X).coeff k - (J : ℤ) * (auxiliary_integer_polynomial J).coeff k|
        ≤ (((J + 1) ^ J : ℕ) : ℤ) + J * (((J + 1) ^ J : ℕ) : ℤ) := by
          refine (abs_sub _ _).trans (add_le_add hX ?_)
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left (ih k) (Nat.cast_nonneg _)
      _ = (((J + 1) ^ (J + 1) : ℕ) : ℤ) := by push_cast; ring
      _ ≤ (((J + 1 + 1) ^ (J + 1) : ℕ) : ℤ) := by
          exact_mod_cast Nat.pow_le_pow_left (Nat.le_succ _) _

private theorem aux_polynomial_bounded {g J : ℕ} (blo_104 : J ≤ g) :
    genus_polynomial_condition_1 (max g ((g + 1) ^ g)) (auxiliary_integer_polynomial J) := by
  refine ⟨(nat_degree_aux_polynomial J).le.trans (blo_104.trans (le_max_left _ _)), fun k => ?_⟩
  refine (abs_coeff_aux_polynomial_le J k).trans ?_
  have : (J + 1) ^ J ≤ (g + 1) ^ g :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) blo_104)
  exact_mod_cast this.trans (le_max_right _ _)

theorem number_field_aux_polynomial_spec : number_field_polynomial_bound_condition := by
  intro G G' hL hS g d J hd blo_104 F _ _ hF x hx
  have h_loc_21843 := hL.1
  have hg₁ : max g ((g + 1) ^ g) ≤ G^[1] g := by
    rw [Function.iterate_one]
    refine max_le (h_loc_21843.le_iterate_of_growth 1 g) (le_trans ?_ (h_loc_21843.2 g))
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hG : (G (max g ((g + 1) ^ g)) : ℝ) ≤ G' g := by
    exact_mod_cast hL.le (h_loc_21843.apply_le_iterate_succ hg₁) (by norm_num)
  have is_unit_of_matrix_base_change := map_aux_polynomial_rat J
  have h := hS _ d (auxiliary_integer_polynomial J) (hd.trans (le_max_left _ _)) (aux_polynomial_bounded blo_104)
    (is_unit_of_matrix_base_change ▸ (dedekind_polynomial_estimate J).1) F hF x (by rwa [is_unit_of_matrix_base_change])
  rw [is_unit_of_matrix_base_change] at h
  have hε : 1 / ((max g ((g + 1) ^ g) : ℕ) + 1 : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (max g ((g + 1) ^ g))])
      (by positivity)
  have hx0 := ht_nonneg_of_number_field x
  dsimp only at h ⊢
  nlinarith [mul_le_mul_of_nonneg_right hε hx0]

end Corollaries_1.NumberFieldPolynomials_4
