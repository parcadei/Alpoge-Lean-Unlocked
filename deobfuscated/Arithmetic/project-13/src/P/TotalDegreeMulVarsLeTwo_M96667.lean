import P.LogResidueNormAndArithmeticBounds_M47644
import P.ExpBoundOfScaleSeparation_M08771

open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
open Ari_102 MvPolynomial NumberField w_arith.translated_modular_norm
open w_arith.ridout_form_condition.auxiliary_coefficient_bound_1 (modular_size_mul_le norm_neg_2 translated_modular_norm_one lie_hom_map_zero height_pow_le_mul)
open Ari_102.Pri_101.PrimeSupport_2 (ex)

namespace witt_lift_degree_and_coeff_bounds

section Degree
variable {R : Type} [CommRing R]

abbrev constraint_pair (r : ℕ) : Fin 2 → polynomial_parameter_space_1 r := ![.inl 0, .inl 1]

theorem homogeneous_prod_var_pow (r : ℕ) (e : Fin (r ^ 2 + 1) → ℕ) :
    (∏ j, X (.inr j) ^ e j : MvPolynomial (polynomial_parameter_space_1 r) R).IsHomogeneous (∑ j, e j) :=
  IsHomogeneous.prod _ _ _ fun _ _ => isHomogeneous_X_pow _ _

theorem total_degree_mul_vars_le_two {σ : Type} (x y : σ) :
    (X x * X y : MvPolynomial σ R).totalDegree ≤ 2 :=
  ((isHomogeneous_X R x).mul (isHomogeneous_X R y)).totalDegree_le

theorem witt_lift_total_degree_le {q r K : ℕ} (hr : 2 ≤ r) {G : MvPolynomial (Fin 2) R}
    (hG : G.IsHomogeneous q)
    (s₀ n₀ M : R) (i : Fin 5) : (witt_lift_of_bivariate_polynomial r K G s₀ n₀ M i).totalDegree ≤ q + r ^ 4 + K + 1 := by
  have hF : (rename (constraint_pair r) G).totalDegree ≤ q :=
      (totalDegree_rename_le _ G).trans hG.totalDegree_le
  have hS := ridout_form_condition.relation_coeff_weight_filtration.weighted_log_sum_le_log hr
  have hS' : ∑ j, (ex r j - 1) ≤ r ^ 4 :=
    (Finset.sum_le_sum fun j _ => Nat.sub_le (ex r j) 1).trans hS
  have h_loc_20398 : r + 1 ≤ r ^ 4 + 1 := by
    have : r ≤ r ^ 4 := Nat.le_self_pow (by norm_num) r
    omega
  have h2 : 2 ≤ r ^ 4 := le_trans hr (Nat.le_self_pow (by norm_num) r)
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [witt_lift_of_bivariate_polynomial, Matrix.cons_val_zero]
    have hC : (C (s₀ ^ r) * rename (constraint_pair r) G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
    have hB : (X (.inl 2) ^ r * X (.inl 3) : MvPolynomial (polynomial_parameter_space_1 r) R).totalDegree ≤ r + 1 :=
      ((isHomogeneous_X_pow _ r).mul (isHomogeneous_X R _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (hC.trans (by omega)) (by omega))
  · simp only [witt_lift_of_bivariate_polynomial, Matrix.cons_val_one]
    have hC : (C n₀ * rename (constraint_pair r) G).totalDegree ≤ q :=
      (totalDegree_mul _ _).trans (by rw [totalDegree_C]; omega)
    have hP : ((∏ j, X (.inr j) ^ ex r j) * X (.inl 6) :
        MvPolynomial (polynomial_parameter_space_1 r) R).totalDegree ≤
        ∑ j, ex r j + 1 :=
      ((homogeneous_prod_var_pow r _).mul (isHomogeneous_X R _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (hC.trans (by omega)) (by omega))
  · simp only [witt_lift_of_bivariate_polynomial, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (total_degree_mul_vars_le_two _ _).trans (by omega)
    · exact (total_degree_mul_vars_le_two _ _).trans (by omega)
  · simp only [witt_lift_of_bivariate_polynomial, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    have hL : (X (.inl 7) : MvPolynomial (polynomial_parameter_space_1 r) R).totalDegree ≤ 1 :=
      (isHomogeneous_X R _).totalDegree_le
    have hP : (X (.inl 0) ^ K * ∏ j, X (.inr j) ^ (ex r j - 1) :
        MvPolynomial (polynomial_parameter_space_1 r) R).totalDegree ≤
        K + ∑ j, (ex r j - 1) :=
      ((isHomogeneous_X_pow _ K).mul (homogeneous_prod_var_pow r _)).totalDegree_le
    exact (totalDegree_sub _ _).trans (max_le (by omega) (by omega))
  · simp only [witt_lift_of_bivariate_polynomial, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    refine (totalDegree_sub_C_le _ _).trans ((totalDegree_add _ _).trans (max_le ?_ ?_))
    · exact (total_degree_mul_vars_le_two _ _).trans (by omega)
    · exact (total_degree_mul_vars_le_two _ _).trans (by omega)

end Degree

section filtration_extension_condition
variable {R : Type} [CommRing R] {r : ℕ}

theorem constraint_pair_injective : Function.Injective (constraint_pair r) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem rename_coeff_zero_or_original (G : MvPolynomial (Fin 2) R) (c : polynomial_parameter_space_1 r →₀ ℕ) :
    (rename (constraint_pair r) G).coeff c = 0 ∨ ∃ u, (rename (constraint_pair r) G).coeff c =
        G.coeff u := by
  by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain (constraint_pair r) = c
  · obtain ⟨u, rfl⟩ := h
    exact Or.inr ⟨u, coeff_rename_mapDomain _ constraint_pair_injective G u⟩
  · exact Or.inl (coeff_rename_eq_zero _ G c fun u hu => absurd ⟨u, hu⟩ h)

theorem rename_coeff_zero_outside_range (G : MvPolynomial (Fin 2) R) (c : polynomial_parameter_space_1 r →₀ ℕ)
    (x : polynomial_parameter_space_1 r)
    (hx : x ∉ Set.range (constraint_pair r)) (hc : c x ≠ 0) :
        (rename (constraint_pair r) G).coeff c = 0 := by
  refine coeff_rename_eq_zero _ G c fun u hu => ?_
  subst hu
  exact absurd (Finsupp.mapDomain_of_notMem_range u x hx) hc

theorem not_mem_constraint_range {k : Fin 10} (h0 : k ≠ 0) (h1 : k ≠ 1) :
    (.inl k : polynomial_parameter_space_1 r) ∉ Set.range (constraint_pair r) := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp_all

theorem variable_eq_monomial {σ : Type} (x : σ) : (X x : MvPolynomial σ R) =
    monomial (Finsupp.single x 1) 1 := rfl

theorem prod_var_pow_eq_monomial {σ ι : Type} (s : Finset ι) (f : ι → σ) (e : ι → ℕ) :
    ∏ j ∈ s, (X (f j) ^ e j : MvPolynomial σ R) =
        monomial (∑ j ∈ s, Finsupp.single (f j) (e j)) 1 := by
  rw [monomial_sum_one]
  simp only [X_pow_eq_monomial]

end filtration_extension_condition

section Coeff
variable {F : Type} [Field F] [NumberField F] {r : ℕ}

theorem constraint_outside_range_obstruction (G : MvPolynomial (Fin 2) (𝓞 F)) {o : ℝ} (ho : 0 ≤ o)
    (hG : ∀ c, lie_hom_of_commutator (G.coeff c) ≤ o) (α : 𝓞 F) (m : polynomial_parameter_space_1 r →₀ ℕ) (x : polynomial_parameter_space_1 r)
    (hx : x ∉ Set.range (constraint_pair r)) (hm : m x ≠ 0) (c : polynomial_parameter_space_1 r →₀ ℕ) :
    lie_hom_of_commutator ((C α * rename (constraint_pair r) G - monomial m 1).coeff c) ≤ lie_hom_of_commutator α + o := by
  rw [coeff_sub, coeff_C_mul, coeff_monomial]
  split_ifs with h
  · subst h
    rw [rename_coeff_zero_outside_range G m x hx hm, mul_zero, zero_sub, norm_neg_2, translated_modular_norm_one]
    linarith [integer_invariant_nonneg α]
  · rw [sub_zero]
    refine (modular_size_mul_le _ _).trans (add_le_add le_rfl ?_)
    rcases rename_coeff_zero_or_original G c with h | ⟨u, h⟩
    · rw [h, lie_hom_map_zero]
      exact ho
    · rw [h]
      exact hG u

theorem binomial_coeff_height_nonpos (m₁ m₂ c : polynomial_parameter_space_1 r →₀ ℕ) :
    lie_hom_of_commutator ((monomial m₁ 1 - monomial m₂ 1 : MvPolynomial (polynomial_parameter_space_1 r) (𝓞 F)).coeff c) ≤ 0 := by
  rw [coeff_sub, coeff_monomial, coeff_monomial]
  split_ifs <;> simp [translated_modular_norm_one, lie_hom_map_zero, norm_neg_2]

theorem polynomial_coeff_height_le {m₁ m₂ : polynomial_parameter_space_1 r →₀ ℕ} (h₁₂ : m₁ ≠ m₂) (h₁ : m₁ ≠ 0)
    (h₂ : m₂ ≠ 0)
    (k : 𝓞 F) (c : polynomial_parameter_space_1 r →₀ ℕ) :
    lie_hom_of_commutator ((monomial m₁ 1 + monomial m₂ 1 - C k : MvPolynomial (polynomial_parameter_space_1 r) (𝓞 F)).coeff c) ≤
             lie_hom_of_commutator k := by
  have hk := integer_invariant_nonneg k
  have log_height_add_le_of_finrank_le (p p' : MvPolynomial (polynomial_parameter_space_1 r) (𝓞 F)) : (p + p').coeff c =
      p.coeff c + p'.coeff c := by simp
  rw [coeff_sub, log_height_add_le_of_finrank_le, coeff_monomial, coeff_monomial, coeff_C]
  split_ifs <;> subst_vars <;> simp_all [translated_modular_norm_one, lie_hom_map_zero, norm_neg_2]

theorem coeff_height_sub_const {x y z w : polynomial_parameter_space_1 r} (hz : x ≠ z) (hw : x ≠ w) (k : 𝓞 F)
    (c : polynomial_parameter_space_1 r →₀ ℕ) :
    lie_hom_of_commutator ((X x * X y + X z * X w - C k : MvPolynomial (polynomial_parameter_space_1 r) (𝓞 F)).coeff c) ≤ lie_hom_of_commutator k := by
  simp only [variable_eq_monomial, monomial_mul_monomial, one_mul]
  refine polynomial_coeff_height_le (fun h => ?_) (fun h => ?_) (fun h => ?_) k c
  · have := congrArg (· x) h
    simp [Finsupp.single_apply, hz, hw] at this
  · have := congrArg (· x) h
    simp [Finsupp.single_apply] at this
  · have := congrArg (· z) h
    simp [Finsupp.single_apply] at this

end Coeff

end witt_lift_degree_and_coeff_bounds

open witt_lift_degree_and_coeff_bounds in
theorem cone_polynomial_height_bound : witt_lift_degree_and_coeff_bounds := by
  intro F _ _ q r K G s₀ n₀ M o hr hG ho hG' hs hn hM i
  refine ⟨witt_lift_total_degree_le hr hG s₀ n₀ M i, fun c => ?_⟩
  have hs1 : lie_hom_of_commutator s₀ ≤ o := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [integer_invariant_nonneg s₀]
  have hsr : lie_hom_of_commutator (s₀ ^ r) ≤ o := (height_pow_le_mul s₀ r).trans hs
  match i with
  | 0 => ?_
  | 1 => ?_
  | 2 => ?_
  | 3 => ?_
  | 4 => ?_
  · simp only [witt_lift_of_bivariate_polynomial, Matrix.cons_val_zero]
    rw [← pow_one (X (Sum.inl 3 : polynomial_parameter_space_1 r)), X_pow_eq_monomial, X_pow_eq_monomial,
        monomial_mul_monomial, one_mul]
    refine (constraint_outside_range_obstruction G ho hG' _ _ (Sum.inl 3)
        (not_mem_constraint_range (by decide) (by decide)) ?_ c).trans ?_
    · simp
    · linarith
  · simp only [witt_lift_of_bivariate_polynomial, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [prod_var_pow_eq_monomial, ← pow_one (X (Sum.inl 6 : polynomial_parameter_space_1 r)), X_pow_eq_monomial,
      monomial_mul_monomial, one_mul]
    refine (constraint_outside_range_obstruction G ho hG' _ _ (Sum.inl 6)
        (not_mem_constraint_range (by decide) (by decide)) ?_ c).trans ?_
    · rw [Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    · linarith
  · simp only [witt_lift_of_bivariate_polynomial, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    refine (coeff_height_sub_const (by simp) (by simp) s₀ c).trans ?_
    linarith
  · simp only [witt_lift_of_bivariate_polynomial, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
    rw [prod_var_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul,
        variable_eq_monomial]
    exact (binomial_coeff_height_nonpos _ _ c).trans (by linarith)
  · simp only [witt_lift_of_bivariate_polynomial, Matrix.cons_val_four, Matrix.tail_cons, Matrix.head_cons]
    refine (coeff_height_sub_const (by simp) (by simp) M c).trans ?_
    linarith

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart
