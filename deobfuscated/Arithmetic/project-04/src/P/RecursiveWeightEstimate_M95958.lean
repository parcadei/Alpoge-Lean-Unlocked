import P.TwoLeRationalHeightBound_M69172
import P.ExistsScaledPeriodPair_M58944
import P.PrimeComplexSubring_M07643

namespace w_arith.siegel_family_valued_extension_condition.analytic_function_measure_condition

open Corollaries_1 Polynomial WeierstrassCurve

theorem legendre_change_of_variables {K : Type} [Field K] {W : WeierstrassCurve K} (hW : weierstrass_curve_condition_1 W)
    {l : AlgebraicClosure K} {v : VariableChange (AlgebraicClosure K)}
    (wed_100 : v • W.baseChange (AlgebraicClosure K) = ⟨0, -(1 + l), 0, l, 0⟩) (ι : AlgebraicClosure K →+* ℂ)
    (L : PeriodPair)
    (hL : (X + C (-(1 + ι l) / 3)) ^ 3 - C (L.g₂ / 4) * (X + C (-(1 + ι l) / 3)) - C (L.g₃ / 4) =
      X * (X - 1) * (X - C (ι l)))
    (β : ℂ) (hβ : ∀ z ∈ L.lattice, β * z ∈ L.lattice) : ∃ n : ℤ, β = n := by
  have e0 := congrArg (eval ((1 + ι l) / 3)) hL
  have e1 := congrArg (eval (1 + (1 + ι l) / 3)) hL
  simp only [eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_one] at e0 e1
  have hu : ι (v.u : AlgebraicClosure K) ≠ 0 := (map_ne_zero ι).2 v.u.ne_zero
  have h4 := congrArg (fun E => ι E.c₄) wed_100
  have abv_100 := congrArg (fun E => ι E.c₆) wed_100
  simp only [variableChange_c₄, variableChange_c₆, baseChange, map_c₄, map_c₆, Units.val_inv_eq_inv_val,
    map_mul, map_pow, map_inv₀] at h4 abv_100
  have scaled_product_le_scaled_sq : ι (c₄ (⟨0, -(1 + l), 0, l, 0⟩ : WeierstrassCurve (AlgebraicClosure K))) = 12 * L.g₂ := by
    simp only [c₄, b₂, b₄, map_sub, map_mul, map_pow, map_add, map_neg, map_one, map_zero, map_ofNat]
    linear_combination 48 * (e1 - e0)
  have card_orthogonal_set_le : ι (c₆ (⟨0, -(1 + l), 0, l, 0⟩ : WeierstrassCurve (AlgebraicClosure K))) = 216 * L.g₃ := by
    simp only [c₆, b₂, b₄, b₆, map_sub, map_mul, map_pow, map_add, map_neg, map_one, map_zero, map_ofNat]
    linear_combination 864 * e0
  obtain ⟨L', hmem, g2, lift_compatibility_of_intertwining, -⟩ := exists_scaled_period_pair L hu
  refine hW (ι.comp (algebraMap K _)) L' ⟨?_, ?_⟩ β fun z hz => (hmem _).2 ?_
  · rw [g2, map_c₄, RingHom.comp_apply, eq_div_iff (by norm_num), mul_assoc, mul_comm L.g₂, ← scaled_product_le_scaled_sq, ← h4]
    field_simp
  · rw [lift_compatibility_of_intertwining, map_c₆, RingHom.comp_apply, eq_div_iff (by norm_num), mul_assoc, mul_comm L.g₃, ← card_orthogonal_set_le, ← abv_100]
    field_simp
  · rw [mul_left_comm]
    exact hβ _ ((hmem z).1 hz)

def modular_degree_bound (m : ℕ) : ℕ := 2 ^ 2 ^ (5000 * 2 ^ (6 * m) + 186)

theorem recursive_weight_estimate_1 {A K c k e : ℕ} (hK : K ≤ A ^ 2) (hc : 6 * c ^ 2 ≤ A) (hA : 360 ≤ A)
    (he : 720 * k + 1801 ≤ e) : 6 * c ^ 2 * (360 * K ^ (k + 2)) ^ 360 ≤ A ^ e :=
  calc 6 * c ^ 2 * (360 * K ^ (k + 2)) ^ 360 ≤ A * (A * (A ^ 2) ^ (k + 2)) ^ 360 :=
        Nat.mul_le_mul hc (Nat.pow_le_pow_left (Nat.mul_le_mul hA (Nat.pow_le_pow_left hK _)) _)
    _ = A ^ (720 * k + 1801) := by
        rw [← pow_mul, ← pow_succ', ← pow_mul, ← pow_succ']
        congr 1
        omega
    _ ≤ A ^ e := Nat.pow_le_pow_right (by omega) he

theorem explicit_estimate_le_modular_degree_bound {d m : ℕ} (hd : d ≤ m) :
    6 * (10 ^ 1800) ^ 2 * (360 * residue_matrix_condition_6.is_admissible_complex_vector (rational_height_bound_2 (6 * m)) 1 d ^ (residue_matrix_condition_6.shifted_commutator_sandwich_eq_zero + 2)) ^ 360 ≤ modular_degree_bound m := by
  have hm : 6 * m < 2 ^ (6 * m) := Nat.lt_two_pow_self
  have h_le_3817 : 2 ^ 2 ^ 14 ≤ rational_height_bound_2 (6 * m) :=
    Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
  have exists_mvpolynomial_of_bivariate : 1024 * (6 * d) ^ 5 ≤ rational_height_bound_2 (6 * m) :=
    calc 1024 * (6 * d) ^ 5 ≤ 2 ^ 10 * (2 ^ (6 * m)) ^ 5 :=
          Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 5)
      _ = 2 ^ (10 + 6 * m * 5) := by rw [← pow_mul, ← pow_add]
      _ ≤ rational_height_bound_2 (6 * m) := Nat.pow_le_pow_right two_pos
          (le_trans (by omega) (Nat.lt_two_pow_self (n := 5000 * 2 ^ (6 * m))).le)
  have hK : residue_matrix_condition_6.is_admissible_complex_vector (rational_height_bound_2 (6 * m)) 1 d ≤ rational_height_bound_2 (6 * m) ^ 2 := by
    refine Nat.ceil_le.2 ?_
    have : 1024 * rational_height_bound_2 (6 * m) * (6 * d) ^ (1 + 4) ≤ rational_height_bound_2 (6 * m) ^ 2 := by
      rw [mul_right_comm, sq]
      exact Nat.mul_le_mul_right _ exists_mvpolynomial_of_bivariate
    exact_mod_cast this
  have hc : modular_degree_bound m = rational_height_bound_2 (6 * m) ^ 2 ^ 186 := by
    unfold modular_degree_bound rational_height_bound_2
    rw [pow_add 2 _ 186, pow_mul]
  rw [hc]
  exact recursive_weight_estimate_1 hK (le_trans (by decide +kernel) h_le_3817) (le_trans (by decide +kernel) h_le_3817)
    (by decide +kernel)

end w_arith.siegel_family_valued_extension_condition.analytic_function_measure_condition
