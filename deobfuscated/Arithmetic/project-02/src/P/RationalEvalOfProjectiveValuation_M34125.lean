import P.NumberFieldHeightBoundCondition_M45419
import P.EvalEqNestedEval_M41531

noncomputable section

open MvPolynomial

namespace w_arith.Hyperbolic_1.PolynomialExtension_2

open w_arith.Hyperbolic_1

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem exists_common_denominator_in_algebra_adjoin (A : Subalgebra k K) (hA : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x * b = a)
    {E : Type} [Finite E] (x : E → K) : ∃ h ∈ A, h ≠ 0 ∧ ∀ e, h * x e ∈ A := by
  classical
  have := Fintype.ofFinite E
  choose a ha b hb analytic_polynomial_condition_of_special_linear hab using hA
  refine ⟨∏ e, b (x e), Subalgebra.prod_mem _ fun e _ => hb _,
    Finset.prod_ne_zero_iff.2 fun e _ => analytic_polynomial_condition_of_special_linear _,
    fun e => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e), mul_comm (b (x e)), mul_assoc,
    mul_comm _ (x e), hab]
  exact Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun e _ => hb _) (ha _)

def eval_nested_into_subalgebra (R : Subalgebra k K) {ξ : Fin n → K} {t : K} (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R) :
    Polynomial (MvPolynomial (Fin n) k) →+* R :=
  Polynomial.eval₂RingHom (aeval fun i => (⟨ξ i, hξ i⟩ : R) :
    MvPolynomial (Fin n) k →ₐ[k] R).toRingHom ⟨t, ht⟩

theorem nested_evaluation_coercion (R : Subalgebra k K) {ξ : Fin n → K} {t : K} (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) : (eval_nested_into_subalgebra R hξ ht S : K) = eval_section_at_point ξ t S := by
  have : R.val.toRingHom.comp (eval_nested_into_subalgebra R hξ ht) = point_value_alg_hom ξ t := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [eval_nested_into_subalgebra, point_value_alg_hom, RingHom.comp_apply,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact MvPolynomial.comp_aeval_apply (fun i => (⟨ξ i, hξ i⟩ : R)) R.val a
    · simp [eval_nested_into_subalgebra, point_value_alg_hom]
  rw [← polynomial_eval_eq_metric_eval, ← this]
  rfl

theorem rational_eval_of_projective_valuation [Algebra k ℂ] {ξ : Fin n → K} {t : K}
    {Δ : MvPolynomial (Fin n) k} {Z : SeparatingFormFamily n}
    (int_109 : invariant_specialization_condition ξ t Δ Z) {h : MvPolynomial (Fin n) k} (hh : h ≠ 0) : aeval ξ h ≠ 0 := by
  obtain ⟨-, ⟨P, hP, -, hdvd⟩, -⟩ := int_109
  intro h0
  have height_ratio_le : P ∣ Polynomial.C h := (hdvd _).1 (by rw [eval_const_1, h0])
  have exists_weighted_homogeneous_monic_relation : 0 < P.natDegree := by
    have := Z.degree_pos
    rw [hP, complexify_polynomial] at this
    exact this.trans_le (Polynomial.natDegree_map_le)
  have := Polynomial.natDegree_le_of_dvd height_ratio_le (Polynomial.C_ne_zero.2 hh)
  rw [Polynomial.natDegree_C] at this
  omega

theorem cone_condition_of_prime_windows [Algebra k ℂ] {ξ : Fin n → K} {t : K}
    {Δ : MvPolynomial (Fin n) k} {Z : SeparatingFormFamily n}
    (int_109 : invariant_specialization_condition ξ t Δ Z) (R : Subalgebra k K) (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R)
    (hΔ : (aeval ξ Δ)⁻¹ ∈ R)
    (w : R →ₐ[k] ℂ) : ∃ p ∈ Z.homogeneous_system_of_integral_extension, ∀ S, eval_at_generic_point p S = w (eval_nested_into_subalgebra R hξ ht S) := by
  set p : Space_1 n × ℂ := (fun i => w ⟨ξ i, hξ i⟩, w ⟨t, ht⟩)
  have hpS : ∀ S, eval_at_generic_point p S = w (eval_nested_into_subalgebra R hξ ht S) := by
    intro S
    have : (eval_at_generic_point p : Polynomial (MvPolynomial (Fin n) k) →+* ℂ) =
        w.toRingHom.comp (eval_nested_into_subalgebra R hξ ht) := by
      apply Polynomial.ringHom_ext
      · intro a
        simp only [eval_at_generic_point, eval_nested_into_subalgebra, p, RingHom.comp_apply,
          Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
        exact (MvPolynomial.comp_aeval_apply (fun i => (⟨ξ i, hξ i⟩ : R)) w a).symm
      · simp [eval_at_generic_point, eval_nested_into_subalgebra, p]
    rw [this]
    rfl
  have h_ne_zero_829 : aeval ξ Δ ≠ 0 := rational_eval_of_projective_valuation int_109 (fun h0 => Z.period_discriminant_ne_zero (by rw [int_109.1, h0, map_zero]))
  refine ⟨p, ⟨?_, ?_⟩, hpS⟩
  · obtain ⟨-, ⟨P, hP, -, hdvd⟩, -⟩ := int_109
    rw [hP, ← eval_eq_nested_eval_1, hpS]
    have : eval_nested_into_subalgebra R hξ ht P = 0 := Subtype.ext (by rw [nested_evaluation_coercion]; exact (hdvd P).2 dvd_rfl)
    rw [this, map_zero]
  · rw [← int_109.eval_constant_at_point, hpS]
    intro h0
    have h1 : eval_nested_into_subalgebra R hξ ht (Polynomial.C Δ) * ⟨(aeval ξ Δ)⁻¹, hΔ⟩ = 1 :=
      Subtype.ext (by simp [nested_evaluation_coercion, eval_const_1, mul_inv_cancel₀ h_ne_zero_829])
    have := congrArg w h1
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this

theorem exists_fraction_of_generators_or_inverses_mem [Algebra k ℂ] {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : SeparatingFormFamily n}
    (int_109 : invariant_specialization_condition ξ t Δ Z) (A : Subalgebra k K) (hξ : ∀ i, ξ i ∈ A ∨ (ξ i)⁻¹ ∈ A)
    (ht : t ∈ A ∨ t⁻¹ ∈ A) :
    ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x * b = a := by
  set E := IntermediateField.adjoin k (A : Set K)
  have hmem : ∀ y : K, y ∈ A ∨ y⁻¹ ∈ A → y ∈ E := by
    rintro y (hy | hy)
    · exact IntermediateField.subset_adjoin _ _ hy
    · simpa using E.inv_mem (IntermediateField.subset_adjoin _ _ hy)
  have h_mem_2080 : ∀ i, ξ i ∈ E.toSubalgebra := fun i => hmem _ (hξ i)
  have h_mem_58 : t ∈ E.toSubalgebra := hmem _ ht
  intro x
  have hxE : x ∈ E := by
    obtain ⟨S, h, hh, hx⟩ := int_109.2.2 x
    have h0 := rational_eval_of_projective_valuation int_109 hh
    have hx' : x = eval_section_at_point ξ t S / aeval ξ h := by rw [← hx, mul_div_cancel_right₀ _ h0]
    rw [hx']
    refine E.div_mem ?_ ?_
    · have := (eval_nested_into_subalgebra E.toSubalgebra h_mem_2080 h_mem_58 S).2
      rwa [nested_evaluation_coercion] at this
    · have := (eval_nested_into_subalgebra E.toSubalgebra h_mem_2080 h_mem_58 (Polynomial.C h)).2
      rwa [nested_evaluation_coercion, eval_const_1] at this
  rw [IntermediateField.mem_adjoin_iff_div] at hxE
  obtain ⟨r, hr, s, hs, rfl⟩ := hxE
  rw [Algebra.adjoin_eq] at hr hs
  by_cases hs0 : s = 0
  · exact ⟨0, A.zero_mem, 1, A.one_mem, one_ne_zero, by simp [hs0]⟩
  · exact ⟨r, hr, s, hs, hs0, div_mul_cancel₀ r hs0⟩

theorem norm_sq_lower_bound_near {ι κ : Type} [Fintype ι] [Fintype κ] (c y : ι → ℂ) (B : ℝ)
    (hy : ∑ a, c a * y a ≠ 0) :
    ∃ ε > (0 : ℝ), ∀ (x : ι → ℂ) (x' : κ → ℂ), (∀ a, ‖x a - y a‖ < ε) → (∀ j, ‖x' j‖ < ε) →
      B * exists_bounded_radical_certificate x' < ‖∑ a, c a * x a‖ ^ 2 := by
  set D := ‖∑ a, c a * y a‖ with hD
  have hD0 : 0 < D := norm_pos_iff.2 hy
  set C := ∑ a, ‖c a‖ with hC
  have analytic_geometry : 0 ≤ C := Finset.sum_nonneg fun a _ => norm_nonneg _
  set M := |B| * (Fintype.card κ : ℝ) with hM
  have first_period_eq : 0 ≤ M := by positivity
  set ε := min 1 (min (D / (2 * (C + 1))) (D ^ 2 / (8 * (M + 1)))) with hε
  have hε0 : 0 < ε := by positivity
  have congruent_one_pow : ε ≤ 1 := min_le_left _ _
  have hε2 : ε ≤ D / (2 * (C + 1)) := (min_le_right _ _).trans (min_le_left _ _)
  have h_le_1798 : ε ≤ D ^ 2 / (8 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨ε, hε0, fun x x' hx hx' => ?_⟩
  have h1 : ‖∑ a, c a * x a - ∑ a, c a * y a‖ ≤ C * ε := by
    rw [← Finset.sum_sub_distrib, hC, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left (hx a).le (norm_nonneg _)
  have hCe : C * ε ≤ D / 2 := by
    have : (C + 1) * ε ≤ D / 2 := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 2 * (C + 1))] at hε2
      nlinarith
    nlinarith
  have h2 : D / 2 ≤ ‖∑ a, c a * x a‖ := by
    have := norm_sub_norm_le (∑ a, c a * y a) (∑ a, c a * x a)
    rw [norm_sub_rev] at this
    linarith
  have h3 : exists_bounded_radical_certificate x' ≤ Fintype.card κ * ε ^ 2 := by
    unfold exists_bounded_radical_certificate
    calc ∑ j, ‖x' j‖ ^ 2 ≤ ∑ _j : κ, ε ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hx' j).le 2
      _ = Fintype.card κ * ε ^ 2 := by simp
  have form_nonneg_of_mem : 0 ≤ exists_bounded_radical_certificate x' := Finset.sum_nonneg fun j _ => by positivity
  have h4 : B * exists_bounded_radical_certificate x' ≤ M * ε ^ 2 := by
    calc B * exists_bounded_radical_certificate x' ≤ |B| * exists_bounded_radical_certificate x' := mul_le_mul_of_nonneg_right (le_abs_self B) form_nonneg_of_mem
      _ ≤ |B| * (Fintype.card κ * ε ^ 2) := mul_le_mul_of_nonneg_left h3 (abs_nonneg B)
      _ = M * ε ^ 2 := by ring
  have h5 : M * ε ^ 2 ≤ D ^ 2 / 8 := by
    have : (M + 1) * ε ≤ D ^ 2 / 8 := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 8 * (M + 1))] at h_le_1798
      nlinarith
    have : ε ^ 2 ≤ ε := by nlinarith
    nlinarith
  have abv_100 : (D / 2) ^ 2 ≤ ‖∑ a, c a * x a‖ ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  nlinarith

end w_arith.Hyperbolic_1.PolynomialExtension_2
