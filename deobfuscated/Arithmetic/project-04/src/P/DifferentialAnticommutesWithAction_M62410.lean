import Mathlib
import P.EvalEqZeroOfAevalEqZeroOfIndep_M81519
import P.ModularRingConditionHolds_M22680

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.V.RationalCoefficients

open Polynomial

noncomputable section

variable {characteristic_locus : Type} [Field characteristic_locus]

theorem exists_additive_extension_of_derivation (R A B : Type) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra A B] [IsScalarTower R A B] (M : Submonoid A) [IsLocalization M B]
    (D : Derivation R A A) :
    ∃ φ : B →+ B, (∀ a : A, φ (algebraMap A B a) = algebraMap A B (D a)) ∧
      ∀ x y : B, φ (x * y) = x * φ y + y * φ x := by
  obtain ⟨D', hD', -⟩ := residue_matrix_condition_6.G.modular_ring_condition_holds R A B M D
  exact ⟨D'.toLinearMap.toAddMonoidHom, hD', fun x y => by simp⟩

theorem exists_rat_func_derivation_extension (D : Derivation ℤ characteristic_locus[X] characteristic_locus[X]) :
    ∃ φ : RatFunc characteristic_locus →+ RatFunc characteristic_locus,
      (∀ a : characteristic_locus[X], φ (algebraMap characteristic_locus[X] (RatFunc characteristic_locus) a) = algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (D a)) ∧
      ∀ x y : RatFunc characteristic_locus, φ (x * y) = x * φ y + y * φ x :=
  @exists_additive_extension_of_derivation ℤ characteristic_locus[X] (RatFunc characteristic_locus) _ _ _ _ (Ring.toIntAlgebra _) _ _ (nonZeroDivisors characteristic_locus[X]) _ D

def invariant_pairing_constraint (φ : RatFunc characteristic_locus →+ RatFunc characteristic_locus) (h : ∀ a b, φ (a * b) = a * φ b + b * φ a) :
    Derivation ℤ (RatFunc characteristic_locus) (RatFunc characteristic_locus) where
  toFun := φ
  map_add' := φ.map_add
  map_smul' n z := by
    rw [RingHom.id_apply, Algebra.smul_def, eq_intCast, ← zsmul_eq_mul]
    exact map_zsmul φ n z
  map_one_eq_zero' := by
    have h1 := h 1 1
    simp only [mul_one, one_mul] at h1
    change φ 1 = 0
    linear_combination -h1
  leibniz' a b := by
    change φ (a * b) = a * φ b + b * φ a
    exact h a b

def has_deriv_at_linear_exp_action : Derivation ℤ (RatFunc characteristic_locus) (RatFunc characteristic_locus) :=
  invariant_pairing_constraint (exists_rat_func_derivation_extension ((derivative' (R := characteristic_locus)).restrictScalars ℤ)).choose
    (exists_rat_func_derivation_extension ((derivative' (R := characteristic_locus)).restrictScalars ℤ)).choose_spec.2

theorem ratfunc_derivative_polynomial (p : characteristic_locus[X]) :
    has_deriv_at_linear_exp_action (algebraMap characteristic_locus[X] (RatFunc characteristic_locus) p) = algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (derivative p) :=
  (exists_rat_func_derivation_extension ((derivative' (R := characteristic_locus)).restrictScalars ℤ)).choose_spec.1 p

def bounded_bilinear_relation_complexity (δ : Derivation ℤ characteristic_locus characteristic_locus) : Derivation ℤ characteristic_locus[X] characteristic_locus[X] :=
  @Differential.mapCoeffs characteristic_locus _ ⟨δ⟩

theorem coeff_polynomial_derivation (δ : Derivation ℤ characteristic_locus characteristic_locus) (p : characteristic_locus[X]) (i : ℕ) :
    (bounded_bilinear_relation_complexity δ p).coeff i = δ (p.coeff i) :=
  @Differential.coeff_mapCoeffs characteristic_locus _ ⟨δ⟩ p i

def differential_anticommutes_with_action (δ : Derivation ℤ characteristic_locus characteristic_locus) : Derivation ℤ (RatFunc characteristic_locus) (RatFunc characteristic_locus) :=
  invariant_pairing_constraint (exists_rat_func_derivation_extension (bounded_bilinear_relation_complexity δ)).choose (exists_rat_func_derivation_extension (bounded_bilinear_relation_complexity δ)).choose_spec.2

theorem rat_func_derivation_polynomial (δ : Derivation ℤ characteristic_locus characteristic_locus) (p : characteristic_locus[X]) :
    differential_anticommutes_with_action δ (algebraMap characteristic_locus[X] (RatFunc characteristic_locus) p) = algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (bounded_bilinear_relation_complexity δ p) :=
  (exists_rat_func_derivation_extension (bounded_bilinear_relation_complexity δ)).choose_spec.1 p

theorem algebra_map_constant (c : characteristic_locus) :
    algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (Polynomial.C c) = algebraMap characteristic_locus (RatFunc characteristic_locus) c := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem rat_func_derivative_variable : has_deriv_at_linear_exp_action (RatFunc.X : RatFunc characteristic_locus) = 1 := by
  rw [← RatFunc.algebraMap_X, ratfunc_derivative_polynomial, derivative_X, map_one]

theorem rational_derivative_constant (c : characteristic_locus) : has_deriv_at_linear_exp_action (algebraMap characteristic_locus (RatFunc characteristic_locus) c) = 0 := by
  rw [← algebra_map_constant, ratfunc_derivative_polynomial, derivative_C, map_zero]

theorem rat_func_aux_derivative_variable (δ : Derivation ℤ characteristic_locus characteristic_locus) : differential_anticommutes_with_action δ (RatFunc.X : RatFunc characteristic_locus) = 0 := by
  have h : bounded_bilinear_relation_complexity δ (X : characteristic_locus[X]) = 0 := by
    ext i; rw [coeff_polynomial_derivation, coeff_X]; split_ifs <;> simp
  rw [← RatFunc.algebraMap_X, rat_func_derivation_polynomial, h, map_zero]

theorem extended_derivation_constant_1 (δ : Derivation ℤ characteristic_locus characteristic_locus) (c : characteristic_locus) :
    differential_anticommutes_with_action δ (algebraMap characteristic_locus (RatFunc characteristic_locus) c) = algebraMap characteristic_locus (RatFunc characteristic_locus) (δ c) := by
  have h : bounded_bilinear_relation_complexity δ (Polynomial.C c) = Polynomial.C (δ c) := by
    ext i; rw [coeff_polynomial_derivation, coeff_C, coeff_C]; split_ifs <;> simp
  rw [← algebra_map_constant, rat_func_derivation_polynomial, h, algebra_map_constant]

theorem derivation_eval_eq_eval_derivative (δ : Derivation ℤ characteristic_locus characteristic_locus) (p : characteristic_locus[X]) :
    derivative (bounded_bilinear_relation_complexity δ p) = bounded_bilinear_relation_complexity δ (derivative p) := by
  ext i
  rw [coeff_derivative, coeff_polynomial_derivation, coeff_polynomial_derivation, coeff_derivative, Derivation.leibniz]
  have h : δ ((i : characteristic_locus) + 1) = 0 := by
    rw [← Nat.cast_succ]; exact δ.map_natCast _
  rw [h, smul_zero, zero_add, smul_eq_mul, mul_comm]

theorem commute_local_parameter_pow (δ : Derivation ℤ characteristic_locus characteristic_locus) (z : RatFunc characteristic_locus) : has_deriv_at_linear_exp_action (differential_anticommutes_with_action δ z) = differential_anticommutes_with_action δ (has_deriv_at_linear_exp_action z) := by
  have hC : ∀ a b : RatFunc characteristic_locus, has_deriv_at_linear_exp_action (differential_anticommutes_with_action δ (a * b)) - differential_anticommutes_with_action δ (has_deriv_at_linear_exp_action (a * b)) =
      a * (has_deriv_at_linear_exp_action (differential_anticommutes_with_action δ b) - differential_anticommutes_with_action δ (has_deriv_at_linear_exp_action b)) + b * (has_deriv_at_linear_exp_action (differential_anticommutes_with_action δ a) - differential_anticommutes_with_action δ (has_deriv_at_linear_exp_action a)) := by
    intro a b
    simp only [Derivation.leibniz, smul_eq_mul, map_add]
    ring
  have hP : ∀ p : characteristic_locus[X], has_deriv_at_linear_exp_action (differential_anticommutes_with_action δ (algebraMap characteristic_locus[X] (RatFunc characteristic_locus) p)) -
      differential_anticommutes_with_action δ (has_deriv_at_linear_exp_action (algebraMap characteristic_locus[X] (RatFunc characteristic_locus) p)) = 0 := by
    intro p
    rw [rat_func_derivation_polynomial, ratfunc_derivative_polynomial, ratfunc_derivative_polynomial, rat_func_derivation_polynomial, derivation_eval_eq_eval_derivative, sub_self]
  have hd : algebraMap characteristic_locus[X] (RatFunc characteristic_locus) z.denom ≠ 0 := RatFunc.algebraMap_ne_zero z.denom_ne_zero
  have hz : algebraMap characteristic_locus[X] (RatFunc characteristic_locus) z.num = z * algebraMap characteristic_locus[X] (RatFunc characteristic_locus) z.denom :=
    (div_eq_iff hd).mp (RatFunc.num_div_denom z)
  have h := hC z (algebraMap characteristic_locus[X] (RatFunc characteristic_locus) z.denom)
  rw [← hz, hP, hP, mul_zero, zero_add] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left hd)

theorem rat_func_transform_eq_derivative (z : RatFunc characteristic_locus) : residue_matrix_condition_6.rat_func_transform z = has_deriv_at_linear_exp_action z := by
  have hd : algebraMap characteristic_locus[X] (RatFunc characteristic_locus) z.denom ≠ 0 := RatFunc.algebraMap_ne_zero z.denom_ne_zero
  have hz : algebraMap characteristic_locus[X] (RatFunc characteristic_locus) z.num = z * algebraMap characteristic_locus[X] (RatFunc characteristic_locus) z.denom :=
    (div_eq_iff hd).mp (RatFunc.num_div_denom z)
  have h := congrArg has_deriv_at_linear_exp_action hz
  rw [Derivation.leibniz, ratfunc_derivative_polynomial, ratfunc_derivative_polynomial, smul_eq_mul, smul_eq_mul] at h
  rw [residue_matrix_condition_6.rat_func_transform, map_sub, map_mul, map_mul, div_eq_iff (pow_ne_zero 2 hd)]
  linear_combination (algebraMap characteristic_locus[X] (RatFunc characteristic_locus) z.denom) * h -
    (algebraMap characteristic_locus[X] (RatFunc characteristic_locus) (derivative z.denom)) * hz

theorem exists_constant_of_derivative_zero [CharZero characteristic_locus] (z : RatFunc characteristic_locus) (hz : has_deriv_at_linear_exp_action z = 0) :
    ∃ c : characteristic_locus, z = algebraMap characteristic_locus (RatFunc characteristic_locus) c := by
  by_cases h_loc_8439 : z = 0
  · exact ⟨0, by rw [h_loc_8439, map_zero]⟩
  have h_loc_13973 : z.num ≠ 0 := fun h => h_loc_8439 (RatFunc.num_eq_zero_iff.mp h)
  rw [← rat_func_transform_eq_derivative, residue_matrix_condition_6.rat_func_transform, div_eq_zero_iff] at hz
  have h1 : derivative z.num * z.denom - z.num * derivative z.denom = 0 := by
    rcases hz with h | h
    · exact (map_eq_zero_iff _ (RatFunc.algebraMap_injective characteristic_locus)).mp h
    · exact absurd (pow_eq_zero_iff two_ne_zero |>.mp h)
        (RatFunc.algebraMap_ne_zero z.denom_ne_zero)
  have h_ne_zero_1059 : derivative z.num = 0 := by
    by_contra eva_108
    have hdvd : z.num ∣ derivative z.num :=
      (RatFunc.isCoprime_num_denom z).dvd_of_dvd_mul_right ⟨derivative z.denom, sub_eq_zero.mp h1⟩
    have hle := natDegree_le_of_dvd hdvd eva_108
    have exists_weighted_homogeneous_monic_relation : z.num.natDegree ≠ 0 := fun h0 => eva_108 (by rw [eq_C_of_natDegree_eq_zero h0]; simp)
    exact absurd (natDegree_derivative_lt exists_weighted_homogeneous_monic_relation) (not_lt.mpr hle)
  have h_loc_15074 : derivative z.denom = 0 := by
    rw [h_ne_zero_1059, zero_mul, zero_sub, neg_eq_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left h_loc_13973
  obtain ⟨a, ha⟩ : ∃ a, z.num = Polynomial.C a := ⟨_, eq_C_of_derivative_eq_zero h_ne_zero_1059⟩
  obtain ⟨b, hb⟩ : ∃ b, z.denom = Polynomial.C b := ⟨_, eq_C_of_derivative_eq_zero h_loc_15074⟩
  refine ⟨a / b, ?_⟩
  rw [← RatFunc.num_div_denom z, ha, hb, algebra_map_constant, algebra_map_constant, map_div₀]

end

end residue_matrix_condition_6.V.RationalCoefficients
