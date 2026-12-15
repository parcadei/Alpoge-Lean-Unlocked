module
public import P.IntermediateFieldBoundCondition_M41089
public import P.FgAdjoinAndIsTranscendenceBasis_M43232

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
open NumberField Module Polynomial w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1

namespace NumberFieldPolynomial_1

section h_arg_5897
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem coeff_derivative_const (p : F[X]) : polynomial_bound_of_degree_le (C p) = C (derivative p) := by
  ext1 i; rw [coeff_eq_derivative_of_coeff, coeff_C, coeff_C]; split_ifs <;> simp

theorem coeff_derivative_monomial_1 (n : ℕ) (a : F[X]) : polynomial_bound_of_degree_le (monomial n a) = monomial n (derivative a) := by
  ext1 i; rw [coeff_eq_derivative_of_coeff, coeff_monomial, coeff_monomial]; split_ifs <;> simp

def auxiliary_polynomial_transform_2 (B R : F[X]) (E : F[X][X]) (m : ℕ) (A : F[X][X]) : F[X][X] :=
  polynomial_bound_of_degree_le A * (C B * C R) + derivative A * (E * C B) -
    A * (((m : F[X][X]) + 1) * (C (derivative B) * C R) + (m : F[X][X]) * (C B * C (derivative R)))

def iterate_polynomial_step (B R : F[X]) (E A : F[X][X]) : ℕ → F[X][X]
  | 0 => A
  | m + 1 => auxiliary_polynomial_transform_2 B R E m (iterate_polynomial_step B R E A m)

variable {t y : K} {D : Derivation F K K}

theorem derivation_aeval_option (hD : D t = 1) (p : F[X]) : D (aeval t p) = aeval t (derivative p) := by
  rw [Derivation.map_aeval, hD, smul_eq_mul, mul_one]

theorem eval_derivative_chain_rule (hD : D t = 1) (A : F[X][X]) :
    D (A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) = (polynomial_bound_of_degree_le A).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y +
      (derivative A).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y * D y := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add, map_add, hp, hq, polynomial_transform_add, derivative_add, eval₂_add, eval₂_add]; ring
  | monomial n a =>
    rw [coeff_derivative_monomial_1, derivative_monomial, eval₂_monomial, eval₂_monomial, eval₂_monomial,
      Derivation.leibniz, Derivation.leibniz_pow]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, smul_eq_mul, map_mul, map_natCast,
      derivation_aeval_option hD, nsmul_eq_mul]
    ring

theorem derivative_power_product (B R : F[X]) (m : ℕ) :
    B * R * derivative (B ^ (m + 1) * R ^ m) =
      (((m : F[X]) + 1) * (derivative B * R) + m * (B * derivative R)) * (B ^ (m + 1) * R ^ m) := by
  rcases m with _ | m
  · simp; ring
  · simp only [derivative_mul, derivative_pow, C_eq_natCast, Nat.add_sub_cancel]; push_cast; ring

theorem eval_power_product (hD : D t = 1) {B R : F[X]} {E A : F[X][X]} {f : K}
    (hR : aeval t R * D y = E.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y)
    (hf : aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y) (m : ℕ) :
    aeval t (B ^ (m + 1) * R ^ m) * D^[m] f = (iterate_polynomial_step B R E A m).eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
  induction m with
  | zero => simpa [iterate_polynomial_step] using hf
  | succ m ih =>
    have h2 := congrArg D ih
    rw [Derivation.leibniz, eval_derivative_chain_rule hD, derivation_aeval_option hD, smul_eq_mul, smul_eq_mul] at h2
    have h4 := congrArg (aeval t) (derivative_power_product B R m)
    simp only [map_mul, map_add, map_natCast, map_one] at h4
    rw [Function.iterate_succ_apply', iterate_polynomial_step, auxiliary_polynomial_transform_2]
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_C, eval₂_natCast, eval₂_one, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at h2 ih hR ⊢
    simp only [map_mul, map_pow] at h2 ih h4 ⊢
    linear_combination (aeval t B * aeval t R) * h2 + (aeval t B * eval₂ ((aeval t : F[X] →ₐ[F] K) : F[X] →+* K) y (derivative (iterate_polynomial_step B R E A m))) * hR -
      (D^[m] f) * h4 - (((m : K) + 1) * (aeval t (derivative B) * aeval t R) + m * (aeval t B * aeval t (derivative R))) * ih
end h_arg_5897

section Step
variable {F : Type} [Field F] {ι κ : Type} [Fintype ι] [Fintype κ]


theorem monic_plane_model_lift_succ {B R : F[X]} {E A : F[X][X]} {s d N m : ℕ} {x : ι → F} {z : κ → F}
    (hB : auxiliary_iterated_polynomial_condition z 1 (C B)) (hR : auxiliary_iterated_polynomial_condition z 1 (C R)) (hE : auxiliary_iterated_polynomial_condition z 1 E)
    (h_le_1636 : DegreeLe_1 (C B) s) (hypersurface_presentation_inr : DegreeLe_1 (C R) s) (deriv_adjoint_exponential : DegreeLe_1 E s)
    (hA : auxiliary_iterated_polynomial_condition x N A) (dA : DegreeLe_1 A d) :
    DegreeLe_1 (auxiliary_polynomial_transform_2 B R E m A) (d + (s + s)) ∧
    auxiliary_iterated_polynomial_condition (fun p : ι × (κ × κ) => x p.1 * (z p.2.1 * z p.2.2)) ((2 * m + 3) * (d + (s + s) + 1) ^ 5 * N)
      (auxiliary_polynomial_transform_2 B R E m A) := by
  set L := d + (s + s) + 1 with hL
  have h_loc_12722 : DegreeLe_1 (C (derivative B)) s := by rw [← coeff_derivative_const]; exact degree_le_coeff_derivative h_le_1636
  have h_loc_24853 : DegreeLe_1 (C (derivative R)) s := by rw [← coeff_derivative_const]; exact degree_le_coeff_derivative hypersurface_presentation_inr
  have hB' : auxiliary_iterated_polynomial_condition z (s * 1) (C (derivative B)) := by rw [← coeff_derivative_const]; exact hB.polynomial_bound_of_degree_le h_le_1636
  have hR' : auxiliary_iterated_polynomial_condition z (s * 1) (C (derivative R)) := by rw [← coeff_derivative_const]; exact hR.polynomial_bound_of_degree_le hypersurface_presentation_inr
  have matrix_directional_derivative : DegreeLe_1 (((m : F[X][X]) + 1) * (C (derivative B) * C R) + (m : F[X][X]) * (C B * C (derivative R)))
      (0 + (s + s)) := by
    rw [show ((m : F[X][X]) + 1) = ((m + 1 : ℕ) : F[X][X]) by push_cast; ring]
    exact degree_le_add (degree_le_mul (degree_le_zero_nat_cast _) (degree_le_mul h_loc_12722 hypersurface_presentation_inr))
      (degree_le_mul (degree_le_zero_nat_cast _) (degree_le_mul h_le_1636 h_loc_24853))
  refine ⟨?_, ?_⟩
  · unfold auxiliary_polynomial_transform_2
    refine degree_le_sub (degree_le_add (degree_le_mul (degree_le_coeff_derivative dA) (degree_le_mul h_le_1636 hypersurface_presentation_inr))
      (degree_le_mul (coeff_coeff_derivative dA) (degree_le_mul deriv_adjoint_exponential h_le_1636))) (degree_le_mono (degree_le_mul dA matrix_directional_derivative) (by omega))
  · have t1 := (hA.polynomial_bound_of_degree_le dA).mul (hB.mul hR h_le_1636 hypersurface_presentation_inr) (degree_le_coeff_derivative dA) (degree_le_mul h_le_1636 hypersurface_presentation_inr)
    have t2 := (hA.derivative_coeff_bound dA).mul (hE.mul hB deriv_adjoint_exponential h_le_1636) (coeff_coeff_derivative dA) (degree_le_mul deriv_adjoint_exponential h_le_1636)
    have hM : auxiliary_iterated_polynomial_condition (fun p : κ × κ => z p.1 * z p.2) ((2 * m + 1) * L ^ 3)
        (((m : F[X][X]) + 1) * (C (derivative B) * C R) + (m : F[X][X]) * (C B * C (derivative R))) := by
      rw [show ((m : F[X][X]) + 1) = ((m + 1 : ℕ) : F[X][X]) by push_cast; ring]
      refine (((hB'.mul hR h_loc_12722 hypersurface_presentation_inr).local_data_add_nsmul (m + 1)).add ((hB.mul hR' h_le_1636 h_loc_24853).local_data_add_nsmul m)).mono ?_
      calc (m + 1) * ((s + s + 1) * ((s + s + 1) * (s * 1 * 1))) + m * ((s + s + 1) * ((s + s + 1) * (1 * (s * 1))))
          ≤ (m + 1) * (L * (L * L)) + m * (L * (L * L)) := by gcongr <;> omega
        _ = (2 * m + 1) * L ^ 3 := by ring
    have matrix_submodule_bound_combined := hA.mul hM dA matrix_directional_derivative
    unfold auxiliary_polynomial_transform_2
    refine ((t1.add t2).fg_adjoin_and_is_transcendence_basis matrix_submodule_bound_combined).mono ?_
    calc (d + (s + s) + 1) * ((d + (s + s) + 1) * (d * N * ((s + s + 1) * ((s + s + 1) * (1 * 1))))) +
          (d + (s + s) + 1) * ((d + (s + s) + 1) * (d * N * ((s + s + 1) * ((s + s + 1) * (1 * 1))))) +
          (d + (0 + (s + s)) + 1) * ((d + (0 + (s + s)) + 1) * (N * ((2 * m + 1) * L ^ 3)))
        ≤ L * (L * (L * N * (L * (L * 1)))) + L * (L * (L * N * (L * (L * 1)))) +
          L * (L * (N * ((2 * m + 1) * L ^ 3))) := by gcongr <;> omega
      _ = (2 * m + 3) * L ^ 5 * N := by ring
end Step

section Iterate
variable {F : Type} [Field F] [NumberField F]
open Height

def recursive_fifth_power_product (g s : ℕ) : ℕ → ℕ
  | 0 => 1
  | m + 1 => (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 * recursive_fifth_power_product g s m

omit [NumberField F] in
theorem auxiliary_polynomial_degree_estimate_1 {ι κ : Type} [Fintype ι] [Fintype κ] {B R : F[X]} {s d N m : ℕ} {x : ι → F} {z : κ → F}
    (hB : auxiliary_iterated_polynomial_condition z 1 (C B)) (hR : auxiliary_iterated_polynomial_condition z 1 (C R)) (h_le_1636 : DegreeLe_1 (C B) s) (hypersurface_presentation_inr : DegreeLe_1 (C R) s)
    (hQ : auxiliary_iterated_polynomial_condition x N (C (B ^ (m + 1) * R ^ m))) (theta_relation_value : DegreeLe_1 (C (B ^ (m + 1) * R ^ m)) d) :
    DegreeLe_1 (C (B ^ (m + 1 + 1) * R ^ (m + 1))) (d + (s + s)) ∧
    auxiliary_iterated_polynomial_condition (fun p : ι × (κ × κ) => x p.1 * (z p.2.1 * z p.2.2)) ((2 * m + 3) * (d + (s + s) + 1) ^ 5 * N)
      (C (B ^ (m + 1 + 1) * R ^ (m + 1))) := by
  have e : C (B ^ (m + 1 + 1) * R ^ (m + 1)) = C (B ^ (m + 1) * R ^ m) * (C B * C R) := by
    rw [← map_mul, ← map_mul]; ring_nf
  rw [e]
  refine ⟨degree_le_mul theta_relation_value (degree_le_mul h_le_1636 hypersurface_presentation_inr), (hQ.mul (hB.mul hR h_le_1636 hypersurface_presentation_inr) theta_relation_value (degree_le_mul h_le_1636 hypersurface_presentation_inr)).mono ?_⟩
  set L := d + (s + s) + 1 with hL
  have coefficient_norm_4 : 1 ≤ L := by omega
  calc L * (L * (N * ((s + s + 1) * ((s + s + 1) * (1 * 1))))) ≤ L * (L * (N * (L * (L * (1 * 1))))) := by
        gcongr <;> omega
    _ = L ^ 4 * N := by ring
    _ ≤ L ^ 5 * N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right coefficient_norm_4 (by norm_num))
    _ ≤ (2 * m + 3) * L ^ 5 * N := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (by omega)

theorem auxiliary_polynomial_degree_estimate {ι₀ κ : Type} [Fintype ι₀] [Fintype κ] {B R : F[X]} {E A : F[X][X]} {g s : ℕ}
    {x₀ : ι₀ → F} {z : κ → F} (hB : auxiliary_iterated_polynomial_condition z 1 (C B)) (hR : auxiliary_iterated_polynomial_condition z 1 (C R)) (hE : auxiliary_iterated_polynomial_condition z 1 E)
    (h_le_1636 : DegreeLe_1 (C B) s) (hypersurface_presentation_inr : DegreeLe_1 (C R) s) (deriv_adjoint_exponential : DegreeLe_1 E s) (hA : auxiliary_iterated_polynomial_condition x₀ 1 A) (dA : DegreeLe_1 A g)
    (hB₀ : auxiliary_iterated_polynomial_condition x₀ 1 (C B)) (h_arg_14258 : DegreeLe_1 (C B) g) (hx₀ : ∃ k, x₀ k = 1) (hz : ∃ k, z k = 1) (m : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → F),
      Fintype.card ι = Fintype.card ι₀ * (Fintype.card κ * Fintype.card κ) ^ m ∧
      logHeight x = logHeight x₀ + m * (2 * logHeight z) ∧ (∃ k, x k = 1) ∧
      DegreeLe_1 (iterate_polynomial_step B R E A m) (g + m * (s + s)) ∧ auxiliary_iterated_polynomial_condition x (recursive_fifth_power_product g s m) (iterate_polynomial_step B R E A m) ∧
      DegreeLe_1 (C (B ^ (m + 1) * R ^ m)) (g + m * (s + s)) ∧
      auxiliary_iterated_polynomial_condition x (recursive_fifth_power_product g s m) (C (B ^ (m + 1) * R ^ m)) := by
  induction m with
  | zero => exact ⟨ι₀, inferInstance, x₀, by simp, by simp, hx₀, by simpa [iterate_polynomial_step] using dA,
      by simpa [iterate_polynomial_step, recursive_fifth_power_product] using hA, by simpa using h_arg_14258, by simpa [recursive_fifth_power_product] using hB₀⟩
  | succ m ih =>
    obtain ⟨ι, _, x, hcard, hh, ⟨k, hk⟩, h_arg_5245, h_measurable_7, theta_relation_value, hQ⟩ := ih
    obtain ⟨exists_unimodular_congr_lower_bound_of_diag, h_loc_22265⟩ := hz
    have st := monic_plane_model_lift_succ (m := m) hB hR hE h_le_1636 hypersurface_presentation_inr deriv_adjoint_exponential h_measurable_7 h_arg_5245
    have sq := auxiliary_polynomial_degree_estimate_1 hB hR h_le_1636 hypersurface_presentation_inr hQ theta_relation_value
    refine ⟨ι × (κ × κ), inferInstance, fun p => x p.1 * (z p.2.1 * z p.2.2), ?_, ?_,
      ⟨(k, (exists_unimodular_congr_lower_bound_of_diag, exists_unimodular_congr_lower_bound_of_diag)), by simp [hk, h_loc_22265]⟩, ?_, ?_, ?_, ?_⟩
    · rw [Fintype.card_prod, Fintype.card_prod, hcard, pow_succ]; ring
    · have hx0 : x ≠ 0 := fun h => by simp [h] at hk
      have h_loc_8439 : z ≠ 0 := fun h => by simp [h] at h_loc_22265
      have hw0 : (fun q : κ × κ => z q.1 * z q.2) ≠ 0 := fun h => by
        have := congrFun h (exists_unimodular_congr_lower_bound_of_diag, exists_unimodular_congr_lower_bound_of_diag); simp [h_loc_22265] at this
      rw [logHeight_fun_mul_eq hx0 hw0, logHeight_fun_mul_eq h_loc_8439 h_loc_8439, hh]; push_cast; ring
    · rw [show g + (m + 1) * (s + s) = g + m * (s + s) + (s + s) by ring]; exact st.1
    · simpa [iterate_polynomial_step, recursive_fifth_power_product, show g + m * (s + s) + (s + s) + 1 = g + m * (s + s) + (s + s) + 1 from rfl,
        mul_assoc] using st.2
    · rw [show g + (m + 1) * (s + s) = g + m * (s + s) + (s + s) by ring]; exact sq.1
    · simpa [recursive_fifth_power_product, mul_assoc] using sq.2
end Iterate
theorem polynomial_growth_bound_6 (g s : ℕ) (m : ℕ) : recursive_fifth_power_product g s m ≤ (3 * (m + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m := by
  induction m with
  | zero => simp [recursive_fifth_power_product]
  | succ m ih =>
    simp only [recursive_fifth_power_product]
    have hf : (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 ≤ 3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5 := by
      calc (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 ≤ (3 * (m + 2)) * ((m + 2) * (g + 2 * s + 1)) ^ 5 := by
            gcongr
            · omega
            · nlinarith
        _ = 3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5 := by ring
    have hm : (3 * (m + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m ≤ (3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m := by
      gcongr; omega
    calc (2 * m + 3) * (g + m * (s + s) + (s + s) + 1) ^ 5 * recursive_fifth_power_product g s m
        ≤ (3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5) * (3 * (m + 1 + 1) ^ 6 * (g + 2 * s + 1) ^ 5) ^ m :=
          Nat.mul_le_mul hf (ih.trans hm)
      _ = _ := by ring

theorem polynomial_bound_induction (g s : ℕ) : ∀ m, 1 ≤ recursive_fifth_power_product g s m
  | 0 => le_rfl
  | m + 1 => by
    simp only [recursive_fifth_power_product]; have := polynomial_bound_induction g s m
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)

end NumberFieldPolynomial_1

open NumberFieldPolynomial_1

def recursive_degree_bound_2 (g c : ℕ) : ℕ := 100 * (g + c + 1) ^ 5

private lemma ht_zero_1 {F : Type} [Field F] [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private lemma constant_coeff_height_bound {F : Type} [Field F] [NumberField F] (p : F[X]) {b : ℝ} (h0 : 0 ≤ b)
    (hp : ∀ j, ht (p.coeff j) ≤ b) (i j : ℕ) : ht (((C p).coeff i).coeff j) ≤ b := by
  rcases eq_or_ne i 0 with rfl | hi
  · rw [coeff_C_zero]; exact hp j
  · rw [coeff_C_of_ne_zero hi]; simpa [ht_zero_1] using h0

private lemma finite_conjugates_of_integral_tuple (g c m : ℕ) : g + m * ((g + c) + (g + c)) ≤ recursive_degree_bound_2 g c * (m + 1) := by
  unfold recursive_degree_bound_2
  have h : g + c + 1 ≤ (g + c + 1) ^ 5 := Nat.le_self_pow (by norm_num) _
  nlinarith [Nat.mul_le_mul_right (m + 1) h]

private lemma period_shift_bound {BasePointFreeForms H L m c1 c2 curve_point_vanishing_of_fiber_hypotheses : ℝ} (hS1 : 1 ≤ BasePointFreeForms) (hH : 0 ≤ H) (h_lt_325 : 0 ≤ L) (hm0 : 0 ≤ m)
    (h1 : c1 ≤ 3 * BasePointFreeForms ^ 2 + m * (16 * BasePointFreeForms ^ 4)) (h2 : c2 ≤ m * (3 + 6 * L + 15 * BasePointFreeForms))
    (h3 : curve_point_vanishing_of_fiber_hypotheses ≤ 2 * BasePointFreeForms ^ 2 * H + m * (6 * BasePointFreeForms ^ 3 * (1 + H))) :
    c1 + c2 + curve_point_vanishing_of_fiber_hypotheses ≤ 100 * BasePointFreeForms ^ 5 * (m + 1) * (1 + H + L) := by
  have p2 : BasePointFreeForms ^ 2 ≤ BasePointFreeForms ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have projection_eq_of_bracket_eq_zero : BasePointFreeForms ^ 3 ≤ BasePointFreeForms ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have transpose_mul_form_eq_form_mul : BasePointFreeForms ^ 4 ≤ BasePointFreeForms ^ 5 := pow_le_pow_right₀ hS1 (by norm_num)
  have p1 : BasePointFreeForms ≤ BasePointFreeForms ^ 5 := by simpa using pow_le_pow_right₀ hS1 (by norm_num : 1 ≤ 5)
  have p0 : 1 ≤ BasePointFreeForms ^ 5 := one_le_pow₀ hS1
  have bracket_quadratic_form_le : m * BasePointFreeForms ^ 4 ≤ m * BasePointFreeForms ^ 5 := mul_le_mul_of_nonneg_left transpose_mul_form_eq_form_mul hm0
  have definable_formula_exists_arrays : m * BasePointFreeForms ≤ m * BasePointFreeForms ^ 5 := mul_le_mul_of_nonneg_left p1 hm0
  have eva_104 : m * BasePointFreeForms ^ 3 ≤ m * BasePointFreeForms ^ 5 := mul_le_mul_of_nonneg_left projection_eq_of_bracket_eq_zero hm0
  have definable_exists_finite_coefficient_data : m * 1 ≤ m * BasePointFreeForms ^ 5 := mul_le_mul_of_nonneg_left p0 hm0
  have normal_level_polynomial_bound : (m * L) * 1 ≤ (m * L) * BasePointFreeForms ^ 5 := mul_le_mul_of_nonneg_left p0 (mul_nonneg hm0 h_lt_325)
  have definable_determinant_product_equations : BasePointFreeForms ^ 2 * H ≤ BasePointFreeForms ^ 5 * H := mul_le_mul_of_nonneg_right p2 hH
  have h_loc_15742 : (m * H) * BasePointFreeForms ^ 3 ≤ (m * H) * BasePointFreeForms ^ 5 := mul_le_mul_of_nonneg_left projection_eq_of_bracket_eq_zero (mul_nonneg hm0 hH)
  have r1 : 0 ≤ BasePointFreeForms ^ 5 * L := by positivity
  have r2 : 0 ≤ m * H * BasePointFreeForms ^ 5 := by positivity
  have add_le_mul_add_div : 0 ≤ BasePointFreeForms ^ 5 * H := by positivity
  have mul_pow_add_sq_le : 0 ≤ m * BasePointFreeForms ^ 5 := by positivity
  have polynomial_comparison : 0 ≤ m * L * BasePointFreeForms ^ 5 := by positivity
  have diff_integral_of_matrix_bounds : 0 ≤ BasePointFreeForms ^ 5 := by positivity
  linarith

theorem submodule_model_iterate_derivation {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y f : K}
    {D : Derivation F K K} (hD : D t = 1) {g c : ℕ} {H : ℝ} (hH : 0 ≤ H) (hf : SubmoduleLimitModel F t y g H f)
    (hy : SubmoduleLimitModel F t y c (c * (1 + H)) (D y)) (m : ℕ) :
    SubmoduleLimitModel F t y (recursive_degree_bound_2 g c * (m + 1)) (recursive_degree_bound_2 g c * (m + 1) * (1 + H + Real.log (m + 1))) (D^[m] f) := by
  classical
  obtain ⟨A, B, hB0, dA, h_le_1636, h_loc_8034, h_ne_zero_85, hfe⟩ := hf
  obtain ⟨E, R, hlo_118, deriv_adjoint_exponential, hypersurface_presentation_inr, h_loc_13119, hRh, h_loc_11337⟩ := hy
  set s := g + c with hs
  have h_loc_24804 : DegreeLe_1 (C B) g := degree_le_const h_le_1636
  have h_loc_9010 : ∀ k, DegreeLe_1 (![A, C B] k) g := by intro k; fin_cases k <;> simpa
  have h_diff_64 : ∀ k, DegreeLe_1 (![E, C B, C R] k) s := by
    intro k; fin_cases k
    · exact degree_le_mono deriv_adjoint_exponential (by omega)
    · exact degree_le_mono h_loc_24804 (by omega)
    · exact degree_le_mono (degree_le_const hypersurface_presentation_inr) (by omega)
  have hA := auxiliary_polynomial_condition_of_degree_le ![A, C B] h_loc_9010 0
  have hB₀ := auxiliary_polynomial_condition_of_degree_le ![A, C B] h_loc_9010 1
  have hE := auxiliary_polynomial_condition_of_degree_le ![E, C B, C R] h_diff_64 0
  have hB := auxiliary_polynomial_condition_of_degree_le ![E, C B, C R] h_diff_64 1
  have hR := auxiliary_polynomial_condition_of_degree_le ![E, C B, C R] h_diff_64 2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at hA hB₀ hE hB hR
  obtain ⟨ι, _, x, hcard, hh, ⟨k, hk⟩, h_arg_5245, h_measurable_7, theta_relation_value, hQ⟩ := auxiliary_polynomial_degree_estimate hB hR hE (h_diff_64 1) (h_diff_64 2) (h_diff_64 0) hA dA
    hB₀ h_loc_24804 ⟨none, rfl⟩ ⟨none, rfl⟩ m
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  set BasePointFreeForms : ℝ := (s : ℝ) + 1 with h_loc_15499
  have hS1 : 1 ≤ BasePointFreeForms := by simp [h_loc_15499]
  set L := Real.log ((m : ℝ) + 1) with h_loc_21268
  have h_lt_325 : 0 ≤ L := Real.log_nonneg (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hg : (g : ℝ) + 1 ≤ BasePointFreeForms := by simp [h_loc_15499, hs]
  have hc : (c : ℝ) + 1 ≤ BasePointFreeForms := by simp [h_loc_15499, hs]
  have hc1 : Real.log (Fintype.card ι) ≤ 3 * BasePointFreeForms ^ 2 + m * (16 * BasePointFreeForms ^ 4) := by
    rw [hcard]
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
    push_cast
    have h1 : (0 : ℝ) < 2 * ((g + 1) * (g + 1)) + 1 := by positivity
    have h2 : (0 : ℝ) < (3 * ((s + 1) * (s + 1)) + 1) * (3 * ((s + 1) * (s + 1)) + 1) := by positivity
    rw [Real.log_mul h1.ne' (pow_pos h2 m).ne', Real.log_pow]
    have e1 := Real.log_le_self h1.le
    have e2 := Real.log_le_self h2.le
    have spe_100 : 2 * (((g : ℝ) + 1) * (g + 1)) + 1 ≤ 3 * BasePointFreeForms ^ 2 := by nlinarith
    have finite_prime_condition_of_max_valuation_diff : (3 * (((s : ℝ) + 1) * (s + 1)) + 1) * (3 * ((s + 1) * (s + 1)) + 1) ≤ 16 * BasePointFreeForms ^ 4 := by
      rw [← h_loc_15499]; nlinarith [pow_le_pow_left₀ zero_le_one hS1 2]
    nlinarith
  have nor_101 : Real.log (recursive_fifth_power_product g s m) ≤ m * (3 + 6 * L + 15 * BasePointFreeForms) := by
    have hb := polynomial_growth_bound_6 g s m
    have hb1 := polynomial_bound_induction g s m
    have hpos : (0 : ℝ) < 3 * ((m : ℝ) + 1) ^ 6 * ((g : ℝ) + 2 * s + 1) ^ 5 := by positivity
    calc Real.log (recursive_fifth_power_product g s m) ≤ Real.log ((3 * ((m : ℝ) + 1) ^ 6 * ((g : ℝ) + 2 * s + 1) ^ 5) ^ m) := by
          apply Real.log_le_log (by exact_mod_cast hb1)
          exact_mod_cast hb
      _ = m * (Real.log 3 + 6 * L + 5 * Real.log ((g : ℝ) + 2 * s + 1)) := by
          rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
            Real.log_pow, Real.log_pow]; push_cast; ring
      _ ≤ m * (3 + 6 * L + 15 * BasePointFreeForms) := by
          have e1 : Real.log 3 ≤ 3 := (Real.log_le_self (by norm_num)).trans le_rfl
          have e2 := Real.log_le_self (by positivity : (0 : ℝ) ≤ (g : ℝ) + 2 * s + 1)
          have spe_100 : (g : ℝ) + 2 * s + 1 ≤ 3 * BasePointFreeForms := by simp [h_loc_15499, hs]; nlinarith
          have : Real.log 3 + 6 * L + 5 * Real.log ((g : ℝ) + 2 * s + 1) ≤ 3 + 6 * L + 15 * BasePointFreeForms := by linarith
          exact mul_le_mul_of_nonneg_left this hm0
  have hlo_122 : ∀ k i j, ht (((![E, C B, C R] k).coeff i).coeff j) ≤ (c + 1) * (1 + H) := by
    intro k i j
    have h_mem_1800 : (c : ℝ) * (1 + H) ≤ (c + 1) * (1 + H) := by nlinarith
    have h_le_7456 : H ≤ (c + 1) * (1 + H) := by nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
    have h0 : (0 : ℝ) ≤ (c + 1) * (1 + H) := by positivity
    fin_cases k
    · exact (h_loc_13119 i j).trans h_mem_1800
    · exact constant_coeff_height_bound B h0 (fun j => (h_ne_zero_85 j).trans h_le_7456) i j
    · exact constant_coeff_height_bound R h0 (fun j => (hRh j).trans h_mem_1800) i j
  have hx0 : ∀ k i j, ht (((![A, C B] k).coeff i).coeff j) ≤ H := by
    intro k i j
    fin_cases k
    · exact h_loc_8034 i j
    · exact constant_coeff_height_bound B hH h_ne_zero_85 i j
  have hc3 : Height.logHeight x / finrank ℚ F ≤ 2 * BasePointFreeForms ^ 2 * H + m * (6 * BasePointFreeForms ^ 3 * (1 + H)) := by
    have a1 := normalized_coeff_height_bound ![A, C B] g hx0
    have a2 := normalized_coeff_height_bound ![E, C B, C R] s hlo_122
    rw [hh, add_div, mul_div_assoc, mul_div_assoc]
    push_cast at a1 a2
    have evr_100 : 2 * ((g : ℝ) + 1) ^ 2 * H ≤ 2 * BasePointFreeForms ^ 2 * H := by gcongr
    have blm_100 : 2 * (3 * ((s : ℝ) + 1) ^ 2 * ((c + 1) * (1 + H))) ≤ 6 * BasePointFreeForms ^ 3 * (1 + H) := by
      rw [← h_loc_15499]
      have : BasePointFreeForms ^ 2 * ((c + 1) * (1 + H)) ≤ BasePointFreeForms ^ 2 * (BasePointFreeForms * (1 + H)) := by gcongr
      nlinarith
    have def_100 : 2 * (Height.logHeight (coeff_with_one ![E, C B, C R] s) / finrank ℚ F) ≤ 6 * BasePointFreeForms ^ 3 * (1 + H) := by linarith
    have par_102 := mul_le_mul_of_nonneg_left def_100 hm0
    linarith
  have hbound : ∀ u, auxiliary_value_condition x (recursive_fifth_power_product g s m) u →
      ht u ≤ (recursive_degree_bound_2 g c : ℝ) * ((m : ℝ) + 1) * (1 + H + L) := by
    intro u hu
    refine (height_linear_form_le (polynomial_bound_induction g s m) hk hu).trans ?_
    have hP : (recursive_degree_bound_2 g c : ℝ) = 100 * BasePointFreeForms ^ 5 := by simp [recursive_degree_bound_2, h_loc_15499, hs]
    rw [hP]
    exact period_shift_bound hS1 hH h_lt_325 hm0 hc1 nor_101 hc3
  refine ⟨iterate_polynomial_step B R E A m, B ^ (m + 1) * R ^ m, mul_ne_zero (pow_ne_zero _ hB0) (pow_ne_zero _ hlo_118), ?_, ?_,
    fun i j => ?_, fun j => ?_, eval_power_product hD h_loc_11337 hfe m⟩
  · exact degree_le_mono h_arg_5245 (finite_conjugates_of_integral_tuple g c m)
  · have := theta_relation_value.2 0
    rw [coeff_C_zero] at this
    exact this.trans (finite_conjugates_of_integral_tuple g c m)
  · exact hbound _ (h_measurable_7 i j)
  · have := hQ 0 j
    rw [coeff_C_zero] at this
    exact hbound _ this

end Corollaries_1.Curves_1
