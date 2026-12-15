import Mathlib
import P.EvalEqZeroOfAevalEqZeroOfIndep_M81519

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.V.PrimePolynomial_4

open Polynomial residue_matrix_condition_6

noncomputable section

variable {characteristic_locus : Type} [Field characteristic_locus]

local notation "φ" => algebraMap characteristic_locus[X] (RatFunc characteristic_locus)

theorem rat_func_transform_div (p q : characteristic_locus[X]) (hq : q ≠ 0) :
    rat_func_transform (φ p / φ q) = φ (derivative p * q - p * derivative q) / φ q ^ 2 := by
  set z : RatFunc characteristic_locus := φ p / φ q with hz
  have hq' : φ q ≠ 0 := (map_ne_zero_iff _ (RatFunc.algebraMap_injective characteristic_locus)).mpr hq
  have hd' : φ z.denom ≠ 0 :=
    (map_ne_zero_iff _ (RatFunc.algebraMap_injective characteristic_locus)).mpr z.denom_ne_zero
  have h : z.num * q = p * z.denom := by
    apply RatFunc.algebraMap_injective characteristic_locus
    have e := z.num_div_denom
    rw [hz, div_eq_div_iff hd' hq'] at e
    simpa only [map_mul] using e
  have h' := congrArg derivative h
  simp only [derivative_mul] at h'
  unfold rat_func_transform
  rw [div_eq_div_iff (pow_ne_zero 2 hd') (pow_ne_zero 2 hq'), ← map_pow, ← map_pow, ← map_mul,
    ← map_mul]
  congr 1
  linear_combination (z.denom * q) * h' -
    (derivative z.denom * q + derivative q * z.denom) * h

theorem characteristic_value_ne_zero (l : characteristic_locus) : f l ≠ 0 := by
  unfold f
  refine mul_ne_zero (mul_ne_zero X_ne_zero ?_) (X_sub_C_ne_zero l)
  simpa using X_sub_C_ne_zero (1 : characteristic_locus)

end

end residue_matrix_condition_6.V.PrimePolynomial_4

namespace residue_matrix_condition_6.V

open Polynomial residue_matrix_condition_6 residue_matrix_condition_6.V.PrimePolynomial_4

theorem rational_field_condition_2 : weierstrass_condition_6 := by
  intro characteristic_locus _ _ l ξ
  obtain ⟨n, d, hd, rfl⟩ : ∃ n d : characteristic_locus[X], d ≠ 0 ∧
      ξ = algebraMap characteristic_locus[X] (RatFunc characteristic_locus) n / algebraMap characteristic_locus[X] (RatFunc characteristic_locus) d :=
    ⟨ξ.num, ξ.denom, ξ.denom_ne_zero, ξ.num_div_denom.symm⟩
  have inj := RatFunc.algebraMap_injective characteristic_locus
  have hd' : algebraMap characteristic_locus[X] (RatFunc characteristic_locus) d ≠ 0 := (map_ne_zero_iff _ inj).mpr hd
  have hf' : algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (f l) ≠ 0 := (map_ne_zero_iff _ inj).mpr (characteristic_value_ne_zero l)
  have hq : algebraMap characteristic_locus[X] (RatFunc characteristic_locus) n / algebraMap characteristic_locus[X] (RatFunc characteristic_locus) d /
      algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (f l) =
      algebraMap characteristic_locus[X] (RatFunc characteristic_locus) n / algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (d * f l) := by
    rw [map_mul, div_div]
  unfold transform_nested_polynomial M
  rw [hq, rat_func_transform_div _ _ hd, rat_func_transform_div _ _ (mul_ne_zero hd (characteristic_value_ne_zero l))]
  simp only [map_mul, map_sub, map_add, derivative_mul]
  field_simp
  ring

end residue_matrix_condition_6.V

namespace residue_matrix_condition_6.V.PrimePolynomial_4

open Polynomial residue_matrix_condition_6

noncomputable section

variable {characteristic_locus : Type} [Field characteristic_locus]

theorem squarefree_of_ne_zero_ne_one (l : characteristic_locus) (hlo_200 : l ≠ 0) (level_ne_one : l ≠ 1) : Squarefree (f l) := by
  have hf : f l = (X - C 0) * (X - C 1) * (X - C l) := by simp [f]
  rw [hf]
  refine Separable.squarefree ?_
  refine (separable_X_sub_C.mul separable_X_sub_C ?_).mul separable_X_sub_C ?_
  · exact isCoprime_X_sub_C_of_isUnit_sub (by simp)
  · refine IsCoprime.mul_left ?_ ?_
    · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hlo_200.symm).isUnit
    · exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr level_ne_one.symm).isUnit

theorem denominator_constraint_of_derivative_identity [CharZero characteristic_locus] (l : characteristic_locus) (hlo_200 : l ≠ 0) (level_ne_one : l ≠ 1) (A B γ : characteristic_locus[X])
    (hB : B.Monic) (hAB : IsCoprime A B)
    (I : derivative (f l) * A * B + 2 * f l * (derivative A * B - A * derivative B) =
      γ * B ^ 2) : B = 1 := by
  by_contra eva_108
  have h_ne_zero_1238 : ¬ IsUnit B := fun h => eva_108 (hB.isUnit_iff.mp h)
  obtain ⟨q, hq, h_loc_18040⟩ := WfDvdMonoid.exists_irreducible_factor h_ne_zero_1238 hB.ne_zero
  have hqp : Prime q := hq.prime
  obtain ⟨vector_submodule_of_matrix, h_loc_24475, h_loc_24258⟩ :=
    (FiniteMultiplicity.of_not_isUnit hq.not_isUnit hB.ne_zero).exists_eq_pow_mul_and_not_dvd
  have hk : multiplicity q B ≠ 0 := by
    intro h0
    rw [h0, pow_zero, one_mul] at h_loc_24475
    exact h_loc_24258 (h_loc_24475 ▸ h_loc_18040)
  obtain ⟨j, hj⟩ : ∃ j, multiplicity q B = j + 1 := ⟨multiplicity q B - 1, by omega⟩
  rw [hj] at h_loc_24475
  have h_loc_15222 : derivative B =
      C ((j : characteristic_locus) + 1) * q ^ j * derivative q * vector_submodule_of_matrix + q ^ (j + 1) * derivative vector_submodule_of_matrix := by
    rw [h_loc_24475, derivative_mul, derivative_pow_succ]
  have h_ne_zero_254 : q ^ j ≠ 0 := pow_ne_zero _ hq.ne_zero
  have n746359 : ¬ q ∣ A := fun h => hq.not_isUnit (hAB.isUnit_of_dvd' h h_loc_18040)
  have inv_padic_norm_eq_prime_pow : ¬ q ∣ derivative q := fun h => hq.not_isUnit (hq.separable.isUnit_of_dvd' dvd_rfl h)
  have quadratic_terms_le_exp_bound : ∀ c : characteristic_locus, c ≠ 0 → ¬ q ∣ C c := fun c hc h =>
    hq.not_isUnit (isUnit_of_dvd_unit h (isUnit_C.mpr hc.isUnit))
  have sublattice_degree_inequalities := I
  rw [h_loc_15222, h_loc_24475] at sublattice_degree_inequalities
  have s1 : q ∣ f l := by
    have key : q ^ j * (2 * f l * A * C ((j : characteristic_locus) + 1) * derivative q * vector_submodule_of_matrix) =
        q ^ j * (q * (derivative (f l) * A * vector_submodule_of_matrix + 2 * f l * derivative A * vector_submodule_of_matrix -
          γ * q ^ (j + 1) * vector_submodule_of_matrix ^ 2 - 2 * f l * A * derivative vector_submodule_of_matrix)) := by
      linear_combination (-1 : characteristic_locus[X]) * sublattice_degree_inequalities
    have h := mul_left_cancel₀ h_ne_zero_254 key
    have hd : q ∣ 2 * f l * A * C ((j : characteristic_locus) + 1) * derivative q * vector_submodule_of_matrix := ⟨_, h⟩
    rcases hqp.dvd_or_dvd hd with h1 | h1
    · rcases hqp.dvd_or_dvd h1 with h2 | h2
      · rcases hqp.dvd_or_dvd h2 with h3 | h3
        · rcases hqp.dvd_or_dvd h3 with h4 | h4
          · rcases hqp.dvd_or_dvd h4 with h5 | h5
            · exact (quadratic_terms_le_exp_bound 2 two_ne_zero (by rw [show (C 2 : characteristic_locus[X]) = 2 from map_ofNat C 2]; exact h5)).elim
            · exact h5
          · exact absurd h4 n746359
        · exact absurd h3 (quadratic_terms_le_exp_bound _ (by exact_mod_cast Nat.succ_ne_zero j))
      · exact absurd h2 inv_padic_norm_eq_prime_pow
    · exact absurd h1 h_loc_24258
  obtain ⟨f1, hf1⟩ := s1
  have exists_orthogonal_parity_idempotent : ¬ q ∣ f1 := by
    rintro ⟨g, hg⟩
    exact hq.not_isUnit (squarefree_of_ne_zero_ne_one l hlo_200 level_ne_one q ⟨g, by rw [hf1, hg]; ring⟩)
  rw [hf1, derivative_mul] at sublattice_degree_inequalities
  have grading_compatibility_of_conjugation : q ^ (j + 1) * (A * vector_submodule_of_matrix * f1 * derivative q * (2 * C ((j : characteristic_locus) + 1) - 1)) =
      q ^ (j + 1) * (q * (derivative f1 * A * vector_submodule_of_matrix + 2 * f1 * derivative A * vector_submodule_of_matrix -
        2 * f1 * A * derivative vector_submodule_of_matrix - γ * q ^ j * vector_submodule_of_matrix ^ 2)) := by
    linear_combination (-1 : characteristic_locus[X]) * sublattice_degree_inequalities
  have h := mul_left_cancel₀ (pow_ne_zero (j + 1) hq.ne_zero) grading_compatibility_of_conjugation
  have hd : q ∣ A * vector_submodule_of_matrix * f1 * derivative q * (2 * C ((j : characteristic_locus) + 1) - 1) := ⟨_, h⟩
  have hc : (2 * C ((j : characteristic_locus) + 1) - 1 : characteristic_locus[X]) = C (((2 * j + 1 : ℕ) : characteristic_locus)) := by
    have e1 : (((2 * j + 1 : ℕ) : characteristic_locus)) = 2 * ((j : characteristic_locus) + 1) - 1 := by push_cast; ring
    rw [e1]
    simp only [map_sub, map_mul, map_one, map_ofNat]
  rw [hc] at hd
  rcases hqp.dvd_or_dvd hd with h1 | h1
  · rcases hqp.dvd_or_dvd h1 with h2 | h2
    · rcases hqp.dvd_or_dvd h2 with h3 | h3
      · rcases hqp.dvd_or_dvd h3 with h4 | h4
        · exact n746359 h4
        · exact h_loc_24258 h4
      · exact exists_orthogonal_parity_idempotent h3
    · exact inv_padic_norm_eq_prime_pow h2
  · exact quadratic_terms_le_exp_bound _ (by exact_mod_cast (by omega : 2 * j + 1 ≠ 0)) h1

theorem eq_zero_of_linear_derivative_identity [CharZero characteristic_locus] (l : characteristic_locus) (A : characteristic_locus[X]) (α β : characteristic_locus)
    (E : derivative (f l) * A + 2 * f l * derivative A = C α + C β * X) : A = 0 := by
  by_contra hA
  set m := A.natDegree with hm
  have hc : A.coeff m ≠ 0 := by simpa [hm] using hA
  have hf : f l = X ^ 3 - C (1 + l) * X ^ 2 + C l * X := by
    simp only [f, map_add, map_one]
    ring
  have hf' : derivative (f l) = 3 * X ^ 2 - 2 * (1 + C l) * X + C l := by
    simp only [f, derivative_mul, derivative_X, derivative_sub, derivative_one, derivative_C]
    ring
  have E2 : C 3 * (A * X ^ 2) - C (2 * (1 + l)) * (A * X) + C l * A +
      C 2 * ((derivative A * X) * X ^ 2) - C (2 * (1 + l)) * ((derivative A * X) * X) +
      C (2 * l) * (derivative A * X) = C α + C β * X := by
    rw [← E, hf', hf]
    simp only [map_mul, map_add, map_one, map_ofNat]
    ring
  have hD : ∀ n, (derivative A * X).coeff n = A.coeff n * n := by
    intro n
    cases n with
    | zero => simp
    | succ n =>
      rw [coeff_mul_X, coeff_derivative]
      push_cast
      ring
  have e := congrArg (fun p => coeff p (m + 2)) E2
  simp only [coeff_add, coeff_sub, coeff_C_mul] at e
  rw [coeff_mul_X_pow, coeff_mul_X_pow, show m + 2 = (m + 1) + 1 by omega, coeff_mul_X,
    coeff_mul_X, hD, hD, hD] at e
  have map_zeta_ratio_inv_action : A.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have determinant_product_equations_of_fintype : A.coeff (m + 1 + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have unit_equation_ratio_height_le : (C α).coeff (m + 1 + 1) = 0 := by rw [coeff_C, if_neg (by omega)]
  have four_tuple_coordinates : (X : characteristic_locus[X]).coeff (m + 1 + 1) = 0 := by rw [coeff_X, if_neg (by omega)]
  rw [map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates] at e
  have eva_108 : ((2 * m + 3 : ℕ) : characteristic_locus) ≠ 0 := by exact_mod_cast (by omega : 2 * m + 3 ≠ 0)
  apply eva_108
  have : A.coeff m * ((2 * m + 3 : ℕ) : characteristic_locus) = 0 := by
    push_cast
    linear_combination e
  exact (mul_eq_zero.mp this).resolve_left hc

end

end residue_matrix_condition_6.V.PrimePolynomial_4

namespace residue_matrix_condition_6.V

open Polynomial residue_matrix_condition_6 residue_matrix_condition_6.V.PrimePolynomial_4

theorem rational_field_estimate : weierstrass_arithmetic_condition_20 := by
  intro characteristic_locus _ _ l hlo_200 level_ne_one z α β hz
  obtain ⟨A, B, weight_le, hcop, rfl⟩ : ∃ A B : characteristic_locus[X], B.Monic ∧ IsCoprime A B ∧
      z = algebraMap characteristic_locus[X] (RatFunc characteristic_locus) A / algebraMap characteristic_locus[X] (RatFunc characteristic_locus) B :=
    ⟨z.num, z.denom, z.monic_denom, z.isCoprime_num_denom, z.num_div_denom.symm⟩
  have inj := RatFunc.algebraMap_injective characteristic_locus
  have hB0 := weight_le.ne_zero
  have hB' : algebraMap characteristic_locus[X] (RatFunc characteristic_locus) B ≠ 0 := (map_ne_zero_iff _ inj).mpr hB0
  have I : derivative (f l) * A * B + 2 * f l * (derivative A * B - A * derivative B) =
      (C α + C β * X) * B ^ 2 := by
    apply inj
    unfold M at hz
    rw [rat_func_transform_div _ _ hB0] at hz
    calc _ = algebraMap characteristic_locus[X] (RatFunc characteristic_locus) B ^ 2 *
          (algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (derivative (f l)) *
            (algebraMap characteristic_locus[X] (RatFunc characteristic_locus) A / algebraMap characteristic_locus[X] (RatFunc characteristic_locus) B) +
          2 * algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (f l) *
            (algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (derivative A * B - A * derivative B) /
              algebraMap characteristic_locus[X] (RatFunc characteristic_locus) B ^ 2)) := by
          simp only [map_mul, map_sub, map_add, map_ofNat]
          field_simp
      _ = _ := by
          rw [hz]
          simp only [map_mul, map_add, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
            RatFunc.algebraMap_eq_C]
          ring
  have hB1 := denominator_constraint_of_derivative_identity l hlo_200 level_ne_one A B _ weight_le hcop I
  subst hB1
  have E : derivative (f l) * A + 2 * f l * derivative A = C α + C β * X := by
    simpa using I
  have hA := eq_zero_of_linear_derivative_identity l A α β E
  subst hA
  have hγ : C α + C β * X = 0 := by simpa using E.symm
  have ha : α = 0 := by simpa using congrArg (fun p => coeff p 0) hγ
  have hb : β = 0 := by simpa using congrArg (fun p => coeff p 1) hγ
  exact ⟨by simp, ha, hb⟩

end residue_matrix_condition_6.V
