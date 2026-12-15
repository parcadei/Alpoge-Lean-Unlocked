module
public import P.ExistsChartForParameterFiber_M91011

@[expose] public section

noncomputable section

namespace w_arith.V.AffineRatioCover.ArithmeticHeights
open Polynomial

theorem algebra_map_ratfunc_constant (a : ℚ) :
    algebraMap ℚ[X] (RatFunc ℚ) (C a) = algebraMap ℚ (RatFunc ℚ) a := by
  rw [IsScalarTower.algebraMap_apply ℚ ℚ[X] (RatFunc ℚ), Polynomial.algebraMap_eq]

theorem algebra_map_rat_func_ne_zero {p : ℚ[X]} (hp : p ≠ 0) : algebraMap ℚ[X] (RatFunc ℚ) p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mpr hp

theorem rat_func_var_sub_one_ne_zero : (RatFunc.X : RatFunc ℚ) - 1 ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), ← map_sub]
  exact algebra_map_rat_func_ne_zero (by simpa using X_sub_C_ne_zero (1 : ℚ))

def rational_function_of_polynomials (p q : ℚ[X]) : RatFunc ℚ :=
  (algebraMap ℚ[X] (RatFunc ℚ) (derivative p) * algebraMap ℚ[X] (RatFunc ℚ) q -
    algebraMap ℚ[X] (RatFunc ℚ) p * algebraMap ℚ[X] (RatFunc ℚ) (derivative q)) /
    algebraMap ℚ[X] (RatFunc ℚ) q ^ 2

def rational_function_transform (f : RatFunc ℚ) : RatFunc ℚ := rational_function_of_polynomials f.num f.denom

theorem quotient_deriv_congr {p q p₁ q₁ : ℚ[X]} (hq : q ≠ 0) (hq₁ : q₁ ≠ 0) (h : p * q₁ = p₁ * q) :
    rational_function_of_polynomials p q = rational_function_of_polynomials p₁ q₁ := by
  have e2 : derivative p * q₁ + p * derivative q₁ = derivative p₁ * q + p₁ * derivative q := by
    have := congrArg derivative h
    rwa [derivative_mul, derivative_mul] at this
  have decode_assignment := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) h
  have E2 := congrArg (algebraMap ℚ[X] (RatFunc ℚ)) e2
  simp only [map_mul, map_add] at decode_assignment E2
  unfold rational_function_of_polynomials
  rw [div_eq_div_iff (pow_ne_zero _ (algebra_map_rat_func_ne_zero hq)) (pow_ne_zero _ (algebra_map_rat_func_ne_zero hq₁))]
  linear_combination (algebraMap ℚ[X] (RatFunc ℚ) q * algebraMap ℚ[X] (RatFunc ℚ) q₁) * E2 -
    (algebraMap ℚ[X] (RatFunc ℚ) (derivative q₁) * algebraMap ℚ[X] (RatFunc ℚ) q +
      algebraMap ℚ[X] (RatFunc ℚ) (derivative q) * algebraMap ℚ[X] (RatFunc ℚ) q₁) * decode_assignment

theorem rational_function_apply_div (p : ℚ[X]) {q : ℚ[X]} (hq : q ≠ 0) :
    rational_function_transform (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q) = rational_function_of_polynomials p q := by
  apply quotient_deriv_congr (RatFunc.denom_ne_zero _) hq
  apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
  have h1 := RatFunc.num_div_denom (algebraMap ℚ[X] (RatFunc ℚ) p / algebraMap ℚ[X] (RatFunc ℚ) q)
  rw [div_eq_div_iff (algebra_map_rat_func_ne_zero (RatFunc.denom_ne_zero _)) (algebra_map_rat_func_ne_zero hq)] at h1
  rw [map_mul, map_mul]
  exact h1

theorem rat_func_eq_num_denom (f : RatFunc ℚ) :
    rational_function_transform f = rational_function_of_polynomials f.num f.denom := rfl

theorem quotient_deriv_add (a b c e : ℚ[X]) (hb : b ≠ 0) (he : e ≠ 0) :
    rational_function_of_polynomials (a * e + b * c) (b * e) = rational_function_of_polynomials a b + rational_function_of_polynomials c e := by
  have hb' := algebra_map_rat_func_ne_zero hb
  have lie_bracket_eq_zero_of_ne := algebra_map_rat_func_ne_zero he
  unfold rational_function_of_polynomials
  simp only [map_mul, map_add, derivative_mul, derivative_add]
  field_simp
  ring

theorem quotient_deriv_mul (a b c e : ℚ[X]) (hb : b ≠ 0) (he : e ≠ 0) :
    rational_function_of_polynomials (a * c) (b * e) =
      algebraMap ℚ[X] (RatFunc ℚ) a / algebraMap ℚ[X] (RatFunc ℚ) b * rational_function_of_polynomials c e +
        algebraMap ℚ[X] (RatFunc ℚ) c / algebraMap ℚ[X] (RatFunc ℚ) e * rational_function_of_polynomials a b := by
  have hb' := algebra_map_rat_func_ne_zero hb
  have lie_bracket_eq_zero_of_ne := algebra_map_rat_func_ne_zero he
  unfold rational_function_of_polynomials
  simp only [map_mul, map_add, derivative_mul]
  field_simp
  ring

theorem rat_func_deriv_add (f g : RatFunc ℚ) : rational_function_transform (f + g) = rational_function_transform f + rational_function_transform g := by
  have hf := RatFunc.num_div_denom f
  have hg := RatFunc.num_div_denom g
  have hb := algebra_map_rat_func_ne_zero (RatFunc.denom_ne_zero f)
  have he := algebra_map_rat_func_ne_zero (RatFunc.denom_ne_zero g)
  have hsum : f + g = algebraMap ℚ[X] (RatFunc ℚ) (f.num * g.denom + f.denom * g.num) /
      algebraMap ℚ[X] (RatFunc ℚ) (f.denom * g.denom) := by
    conv_lhs => rw [← hf, ← hg]
    rw [div_add_div _ _ hb he, map_add, map_mul, map_mul, map_mul]
  rw [hsum, rational_function_apply_div _ (mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)),
    quotient_deriv_add _ _ _ _ (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)]
  rfl

theorem rat_func_deriv_mul (f g : RatFunc ℚ) :
    rational_function_transform (f * g) = f * rational_function_transform g + g * rational_function_transform f := by
  have hf := RatFunc.num_div_denom f
  have hg := RatFunc.num_div_denom g
  have height_bound_prod : f * g = algebraMap ℚ[X] (RatFunc ℚ) (f.num * g.num) /
      algebraMap ℚ[X] (RatFunc ℚ) (f.denom * g.denom) := by
    conv_lhs => rw [← hf, ← hg]
    rw [div_mul_div_comm, map_mul, map_mul]
  rw [height_bound_prod, rational_function_apply_div _ (mul_ne_zero (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g)),
    quotient_deriv_mul _ _ _ _ (RatFunc.denom_ne_zero f) (RatFunc.denom_ne_zero g), hf, hg]
  rfl

theorem rat_func_deriv_const (r : ℚ) : rational_function_transform (algebraMap ℚ (RatFunc ℚ) r) = 0 := by
  have h : algebraMap ℚ (RatFunc ℚ) r = algebraMap ℚ[X] (RatFunc ℚ) (C r) / algebraMap ℚ[X] (RatFunc ℚ) 1 := by
    rw [map_one, div_one, algebra_map_ratfunc_constant]
  rw [h, rational_function_apply_div _ one_ne_zero]
  simp [rational_function_of_polynomials]

def rat_func_derivation : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ) :=
  Derivation.mk'
    { toFun := rational_function_transform
      map_add' := rat_func_deriv_add
      map_smul' := fun r f => by
        rw [Algebra.smul_def, rat_func_deriv_mul, rat_func_deriv_const, mul_zero, add_zero,
          RingHom.id_apply, Algebra.smul_def] }
    (fun f g => by
      show rational_function_transform (f * g) = f • rational_function_transform g + g • rational_function_transform f
      rw [rat_func_deriv_mul, smul_eq_mul, smul_eq_mul])

theorem rat_func_derivation_apply (f : RatFunc ℚ) : rat_func_derivation f = rational_function_transform f := rfl

theorem rat_func_derivation_x : rat_func_derivation RatFunc.X = 1 := by
  have h : (RatFunc.X : RatFunc ℚ) = algebraMap ℚ[X] (RatFunc ℚ) X / algebraMap ℚ[X] (RatFunc ℚ) 1 := by
    rw [map_one, div_one, RatFunc.algebraMap_X]
  rw [rat_func_derivation_apply, h, rational_function_apply_div _ one_ne_zero]
  simp [rational_function_of_polynomials]

theorem derivation_vanishes_on_base_field (D : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) (hD : D RatFunc.X = 0)
    (p : ℚ[X]) : D (algebraMap ℚ[X] (RatFunc ℚ) p) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_X, algebra_map_ratfunc_constant,
      Derivation.leibniz, Derivation.leibniz_pow, hD, Derivation.map_algebraMap]
    simp

theorem derivation_constraint_of_etale (D : Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) (hD : D RatFunc.X = 0)
    (f : RatFunc ℚ) : D f = 0 := by
  have hb := algebra_map_rat_func_ne_zero (RatFunc.denom_ne_zero f)
  have h1 := (div_eq_iff hb).mp (RatFunc.num_div_denom f)
  have h2 := congrArg D h1
  rw [Derivation.leibniz, derivation_vanishes_on_base_field D hD, derivation_vanishes_on_base_field D hD,
    smul_zero, zero_add, smul_eq_mul] at h2
  exact (mul_eq_zero.mp h2.symm).resolve_left hb

theorem derivation_ne_zero_of_separating_element : rat_func_derivation ≠ 0 := by
  intro h
  have := rat_func_derivation_x
  rw [h, Derivation.zero_apply] at this
  exact zero_ne_one this

def rat_func_derivation_basis : Module.Basis (Fin 1) (RatFunc ℚ) (Derivation ℚ (RatFunc ℚ) (RatFunc ℚ)) :=
  Module.Basis.mk (v := fun _ => rat_func_derivation) (linearIndependent_unique_iff.mpr derivation_ne_zero_of_separating_element) (by
    intro D _
    have hD : D = D RatFunc.X • rat_func_derivation := by
      have h := derivation_constraint_of_etale (D - D RatFunc.X • rat_func_derivation) (by
        rw [Derivation.sub_apply, Derivation.smul_apply, rat_func_derivation_x, smul_eq_mul, mul_one, sub_self])
      ext f
      have hf := h f
      rw [Derivation.sub_apply, sub_eq_zero] at hf
      exact hf
    rw [hD]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))

theorem rat_mod_eq_rat_func_derivation (i : Fin 1) : rat_func_derivation_basis i = rat_func_derivation := by
  simp [rat_func_derivation_basis]

end w_arith.V.AffineRatioCover.ArithmeticHeights
