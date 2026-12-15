import Mathlib
import P.SmoothHomogeneousPresentation_M77948

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.M.IntegralGenerators_1

open Polynomial

noncomputable section

section Field

variable {exists_integral_lift_of_integer K : Type} [Field exists_integral_lift_of_integer] [Field K] [Algebra exists_integral_lift_of_integer K]

theorem transcendental_of_derivation_ne_zero [CharZero exists_integral_lift_of_integer] (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) (l : K) (hdl : exists_continuous_polynomial_divided_difference l ≠ 0) :
    Transcendental exists_integral_lift_of_integer l := by
  intro halg
  have hint : IsIntegral exists_integral_lift_of_integer l := halg.isIntegral
  have hsep : (minpoly exists_integral_lift_of_integer l).Separable := (minpoly.irreducible hint).separable
  have h1 := exists_continuous_polynomial_divided_difference.map_aeval (minpoly exists_integral_lift_of_integer l) l
  rw [minpoly.aeval, map_zero, smul_eq_mul] at h1
  exact hdl ((mul_eq_zero.mp h1.symm).resolve_left
    (hsep.aeval_derivative_ne_zero (minpoly.aeval exists_integral_lift_of_integer l)))

open IntermediateField.algebraAdjoinAdjoin in
theorem algebraic_over_adjoin_singleton (s l : K)
    (hfin : Module.Finite (IntermediateField.adjoin exists_integral_lift_of_integer {s}) K) (hl : Transcendental exists_integral_lift_of_integer l)
    (r : K) : IsAlgebraic (Algebra.adjoin exists_integral_lift_of_integer {l}) r := by
  have h1 : Algebra.IsAlgebraic (Algebra.adjoin exists_integral_lift_of_integer {s}) K := by
    have : Algebra.IsAlgebraic (IntermediateField.adjoin exists_integral_lift_of_integer {s}) K :=
      Algebra.IsAlgebraic.of_finite _ _
    exact Algebra.IsAlgebraic.trans (Algebra.adjoin exists_integral_lift_of_integer {s}) (IntermediateField.adjoin exists_integral_lift_of_integer {s}) K
  have h2 : Algebra.trdeg exists_integral_lift_of_integer K ≤ 1 := by
    have := Algebra.IsAlgebraic.trdeg_le_cardinalMk exists_integral_lift_of_integer ({s} : Set K)
    simpa using this
  have h3 : ¬ AlgebraicIndependent exists_integral_lift_of_integer (fun o : Option Unit => o.elim r (fun _ => l)) := by
    intro hx
    have h4 := hx.cardinalMk_le_trdeg
    have h5 : Cardinal.mk (Option Unit) = 2 := by simp
    rw [h5] at h4
    have := h4.trans h2
    norm_num at this
  rw [AlgebraicIndependent.option_iff] at h3
  have h4 : AlgebraicIndependent exists_integral_lift_of_integer (fun _ : Unit => l) := algebraicIndependent_unique_type_iff.mpr hl
  have h5 : ¬ Transcendental (Algebra.adjoin exists_integral_lift_of_integer (Set.range fun _ : Unit => l)) r :=
    fun h => h3 ⟨h4, h⟩
  rw [Set.range_const] at h5
  exact not_not.mp h5


def ev (l r : K) (G : (exists_integral_lift_of_integer[X])[X]) : K := G.eval₂ (aeval l : exists_integral_lift_of_integer[X] →ₐ[exists_integral_lift_of_integer] K).toRingHom r

def transform_bivariate (G : (exists_integral_lift_of_integer[X])[X]) : (exists_integral_lift_of_integer[X])[X] :=
  ∑ i ∈ Finset.range (G.natDegree + 1), monomial i (derivative (G.coeff i))

omit [Field K] [Algebra exists_integral_lift_of_integer K] in
theorem coeff_transform_bivariate (G : (exists_integral_lift_of_integer[X])[X]) (i : ℕ) : (transform_bivariate G).coeff i = derivative (G.coeff i) := by
  simp only [transform_bivariate, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi
    simp only [Finset.mem_range, not_lt] at hi
    rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp

theorem ev_const (l r : K) (c : exists_integral_lift_of_integer[X]) : ev l r (C c) = aeval l c := by simp [ev]

theorem ev_variable (l r : K) : ev l r (X : (exists_integral_lift_of_integer[X])[X]) = r := by simp [ev]

theorem ev_add (l r : K) (G H : (exists_integral_lift_of_integer[X])[X]) : ev l r (G + H) = ev l r G + ev l r H := by
  simp [ev]

theorem ev_mul_congr (l r : K) (G H : (exists_integral_lift_of_integer[X])[X]) : ev l r (G * H) = ev l r G * ev l r H := by
  simp [ev, eval₂_mul]

theorem eval_aeval_sum_option (l r : K) (G H : (exists_integral_lift_of_integer[X])[X]) : ev l r (G - H) = ev l r G - ev l r H := by
  simp [ev, eval₂_sub]

theorem eval_var_sq (l r : K) : ev l r ((X : (exists_integral_lift_of_integer[X])[X]) ^ 2) = r ^ 2 := by simp [ev]

theorem witt_lift_coeff_indicator (l r : K) (n : ℕ) (c : exists_integral_lift_of_integer[X]) : ev l r (monomial n c) = aeval l c * r ^ n := by
  simp [ev]

theorem derivation_bivariate_eval (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) (l r : K) (G : (exists_integral_lift_of_integer[X])[X]) :
    exists_continuous_polynomial_divided_difference (ev l r G) = ev l r (transform_bivariate G) * exists_continuous_polynomial_divided_difference l + ev l r (derivative G) * exists_continuous_polynomial_divided_difference r := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    have : transform_bivariate (p + q) = transform_bivariate p + transform_bivariate q := by ext i; simp [coeff_transform_bivariate]
    rw [ev_add, map_add, hp, hq, this, derivative_add, ev_add, ev_add]; ring
  | monomial n c =>
    have : transform_bivariate (monomial n c) = monomial n (derivative c) := by
      ext i; simp only [coeff_transform_bivariate, coeff_monomial]; split_ifs <;> simp
    rw [this, derivative_monomial, witt_lift_coeff_indicator, witt_lift_coeff_indicator, witt_lift_coeff_indicator, Derivation.leibniz,
      Derivation.leibniz_pow, exists_continuous_polynomial_divided_difference.map_aeval]
    simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

def transform_nested_polynomial (G : (exists_integral_lift_of_integer[X])[X]) : (exists_integral_lift_of_integer[X])[X] :=
  C (2 * X * (X - 1)) * transform_bivariate G - (C (X ^ 2 - X) + X ^ 2) * derivative G

theorem derivation_relation_of_eval_eq_zero [CharZero exists_integral_lift_of_integer] (exists_continuous_polynomial_divided_difference : Derivation exists_integral_lift_of_integer K K) (l r : K) (hdl : exists_continuous_polynomial_divided_difference l ≠ 0)
    (h_loc_19846 : 2 * l * (l - 1) * exists_continuous_polynomial_divided_difference r + exists_continuous_polynomial_divided_difference l * (l ^ 2 - l + r ^ 2) = 0) (G : (exists_integral_lift_of_integer[X])[X])
    (hG : ev l r G = 0) : ev l r (transform_nested_polynomial G) = 0 := by
  have hE := derivation_bivariate_eval exists_continuous_polynomial_divided_difference l r G
  rw [hG, map_zero] at hE
  have h1 : ev l r (transform_nested_polynomial G) = 2 * l * (l - 1) * ev l r (transform_bivariate G)
      - (l ^ 2 - l + r ^ 2) * ev l r (derivative G) := by
    rw [transform_nested_polynomial, eval_aeval_sum_option, ev_mul_congr, ev_mul_congr, ev_add, ev_const, ev_const, eval_var_sq]
    simp only [map_mul, map_sub, map_pow, aeval_X, map_ofNat, map_one]
  have h2 : exists_continuous_polynomial_divided_difference l * ev l r (transform_nested_polynomial G) = 0 := by
    rw [h1]; linear_combination (-(2 * l * (l - 1))) * hE - ev l r (derivative G) * h_loc_19846
  exact (mul_eq_zero.mp h2).resolve_left hdl

theorem exists_relation_of_general_position (l r : K) (hl : Transcendental exists_integral_lift_of_integer l) (hr : IsAlgebraic (Algebra.adjoin exists_integral_lift_of_integer {l}) r) :
    ∃ G : (exists_integral_lift_of_integer[X])[X], G ≠ 0 ∧ ev l r G = 0 := by
  have hinj : Function.Injective (aeval l : exists_integral_lift_of_integer[X] →ₐ[exists_integral_lift_of_integer] K) := transcendental_iff_injective.mp hl
  let e := AlgEquiv.ofInjective (aeval l : exists_integral_lift_of_integer[X] →ₐ[exists_integral_lift_of_integer] K) hinj
  have heq : Algebra.adjoin exists_integral_lift_of_integer {l} = (aeval l : exists_integral_lift_of_integer[X] →ₐ[exists_integral_lift_of_integer] K).range :=
    Algebra.adjoin_singleton_eq_range_aeval exists_integral_lift_of_integer l
  let ψ : Algebra.adjoin exists_integral_lift_of_integer {l} →+* exists_integral_lift_of_integer[X] :=
    (e.symm.toRingHom).comp (Subalgebra.equivOfEq _ _ heq).toRingHom
  have key : ∀ c, aeval l (ψ c) = (c : K) := by
    intro c
    have h := congrArg Subtype.val (e.apply_symm_apply (Subalgebra.equivOfEq _ _ heq c))
    simp only [e, AlgEquiv.ofInjective_apply] at h
    simpa [ψ] using h
  have hψ : Function.Injective ψ := by
    intro x y hxy
    have := congrArg (aeval l) hxy
    rw [key, key] at this
    exact Subtype.ext this
  obtain ⟨p, hp0, hp⟩ := hr
  refine ⟨p.map ψ, (Polynomial.map_ne_zero_iff hψ).mpr hp0, ?_⟩
  rw [ev, eval₂_map]
  have : ((aeval l : exists_integral_lift_of_integer[X] →ₐ[exists_integral_lift_of_integer] K).toRingHom).comp ψ = algebraMap (Algebra.adjoin exists_integral_lift_of_integer {l}) K := by
    ext c; simp [key]
  rw [this, ← aeval_def, hp]

end Field

section Poly

variable {exists_integral_lift_of_integer : Type} [Field exists_integral_lift_of_integer]

theorem pow_dvd_of_mem_sup_span (G : (exists_integral_lift_of_integer[X])[X]) (hprim : ∀ c : exists_integral_lift_of_integer[X], C c ∣ G → IsUnit c) (g : exists_integral_lift_of_integer[X]) :
    g ≠ 0 → ∀ h : exists_integral_lift_of_integer[X], C g ∣ C h * G → g ∣ h := by
  refine UniqueFactorizationMonoid.induction_on_prime g ?_ ?_ ?_
  · intro h0; exact absurd rfl h0
  · intro x hx _ h _; exact hx.dvd
  · intro a p ha hp ih _ h hd
    have h_loc_3522 : C p ∣ C h * G := dvd_trans ⟨C a, by rw [C_mul]⟩ hd
    have h_lt_457 : Prime (C p) := Polynomial.prime_C_iff.mpr hp
    rcases h_lt_457.dvd_or_dvd h_loc_3522 with h1 | h1
    · obtain ⟨h₁, rfl⟩ : p ∣ h := by simpa using (Polynomial.C_dvd_iff_dvd_coeff _ _).mp h1 0
      have : C a ∣ C h₁ * G := by
        rw [C_mul, C_mul, mul_assoc] at hd
        exact (mul_dvd_mul_iff_left (by simpa using hp.ne_zero)).mp hd
      exact mul_dvd_mul_left p (ih ha h₁ this)
    · exact absurd (hprim p h1) hp.not_isUnit

theorem derivative_shift_pow_mul_shift (e : ℕ) :
    derivative ((X + C (1 : exists_integral_lift_of_integer)) ^ e) * (X + C 1) = C (e : exists_integral_lift_of_integer) * (X + C 1) ^ e := by
  cases e with
  | zero => simp
  | succ e => rw [derivative_X_add_C_pow]; simp [pow_succ]; ring

theorem no_solution_polynomial_differential_equation (A : exists_integral_lift_of_integer[X]) (hA : A ≠ 0) (c₁ c₂ : exists_integral_lift_of_integer)
    (h : (X + C 1) ^ 2 * derivative A = (C c₁ + C c₂ * X) * A) (hc : c₁ - c₂ ≠ 0) : False := by
  obtain ⟨q, hq, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd A hA (-1)
  have hX : (X - C (-1) : exists_integral_lift_of_integer[X]) = X + C 1 := by simp [sub_eq_add_neg]
  rw [hX] at hq hnd
  set e := rootMultiplicity (-1) A
  have tangent_size_one_of_height_axioms : q.eval (-1) ≠ 0 := by
    intro h0; apply hnd
    have := (dvd_iff_isRoot (p := q) (a := -1)).mpr h0
    simpa [sub_eq_add_neg] using this
  have eva_108 : ((X + C 1 : exists_integral_lift_of_integer[X]) ^ e) ≠ 0 := pow_ne_zero _ (X_add_C_ne_zero 1)
  have key : (X + C 1) ^ e * ((X + C 1) * (C (e : exists_integral_lift_of_integer) * q + (X + C 1) * derivative q)) =
      (X + C 1) ^ e * ((C c₁ + C c₂ * X) * q) := by
    have h2 : (X + C 1) ^ 2 * derivative A =
        (X + C 1) ^ e * ((X + C 1) * (C (e : exists_integral_lift_of_integer) * q + (X + C 1) * derivative q)) := by
      rw [hq, derivative_mul]
      linear_combination (X + C 1) * q * derivative_shift_pow_mul_shift (exists_integral_lift_of_integer := exists_integral_lift_of_integer) e
    rw [← h2, h, hq]; ring
  have mul_106 := congrArg (eval (-1)) (mul_left_cancel₀ eva_108 key)
  simp at mul_106
  rcases mul_106 with mul_106 | mul_106
  · exact hc (by linear_combination mul_106)
  · exact tangent_size_one_of_height_axioms mul_106

end Poly

end

end residue_matrix_condition_6.M.IntegralGenerators_1
