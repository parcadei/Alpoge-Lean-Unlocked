import P.CoreData_M05127
import P.ConjugatePolynomialSizeNonneg_M16112
import P.TrdegOfIndependentCoordinatePolynomial_M58712
import P.VanishingOfMonomialRelations_M68233

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.IntegralFieldExtensions_4
open MvPolynomial
theorem polynomial_bound_twice_add_five (e : ℕ) : PolynomialMethods.number_field_polynomial_bound.C.translation_domain e (2 * e + 5) := by
  intro R _ _ V x δ 𝔇 d hR m φ κ Y C₀ hφ h_loc_9833 hY
  obtain ⟨-, -, -, has_deriv_at_radial_eval, hh, -, -⟩ := hR
  have hxi : ∀ i, δ i (x i) = aeval x 𝔇 := fun i => (has_deriv_at_radial_eval i).2.1
  have hxl : ∀ i l, l ≠ i → δ i (x l) = 0 := fun i l h => (has_deriv_at_radial_eval i).2.2 l h
  have hG : ∀ i a, ∃ P : Fin m → MvPolynomial (Fin (e + 1)) ℂ, δ i (φ a) = eval_polynomial_family x φ P ∧
      (∀ b, complex_polynomial_complexity_bound (P b) (κ b) (κ a + d)) ∧ ∀ b, coefficients_in_subring quadratic_form_smul_sub (P b) :=
    fun i a => exists_bounded_polynomial_family_2 x φ κ quadratic_form_smul_sub (κ a + d) _ ((hφ a).2 i)
  choose Q hQ h_loc_6632 hQs using hG
  have hQi : ∀ i a b μ, IsIntegral ℚ ((Q i a b).coeff μ) := fun i a b μ => hQs i a b μ
  choose M first_period_eq hM using fun i a b => exists_uniform_conjugate_size_bound (Q i a b) (hQi i a b)
  let L : ℝ := ∑ i, ∑ a, ∑ b, M i a b
  have h_lt_325 : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => first_period_eq i a b
  have hL : ∀ τ i a, ∑ b, conjugate_polynomial_size τ (Q i a b) ≤ L := fun τ i a =>
    (Finset.sum_le_sum fun b _ => hM i a b τ).trans
      ((Finset.single_le_sum (f := fun a' => ∑ b, M i a' b)
        (fun a' _ => Finset.sum_nonneg fun b _ => first_period_eq i a' b) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun i' => ∑ a', ∑ b, M i' a' b)
          (fun i' _ => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b _ => first_period_eq i' a' b) (Finset.mem_univ i)))
  have h_loc_21102 : complex_polynomial_complexity_bound 𝔇 0 (d + 1) := complexity_of_homogeneous 𝔇 (d + 1) hh
  have h_loc_24874 : (0 : ℝ) ≤ (𝔇.support.card : ℝ) := Nat.cast_nonneg _
  have hA : ∀ τ : ℂ ≃+* ℂ, conjugate_polynomial_size τ 𝔇 ≤ (𝔇.support.card : ℝ) * Real.exp Y := fun τ => by
    unfold conjugate_polynomial_size
    calc ∑ μ ∈ 𝔇.support, ‖τ (𝔇.coeff μ)‖ ≤ ∑ μ ∈ 𝔇.support, Real.exp Y :=
          Finset.sum_le_sum fun μ _ => (h_loc_9833 μ).2 τ
      _ = (𝔇.support.card : ℝ) * Real.exp Y := by rw [Finset.sum_const, nsmul_eq_mul]
  have h_loc_13737 : (𝔇.support.card : ℝ) ≤ (d + 2 : ℝ) ^ (e + 1) := by
    have h1 := support_card_le_of_complexity 𝔇 (d + 1) h_loc_21102
    rw [Fintype.card_fin] at h1
    have h2 : (𝔇.support.card : ℝ) ≤ ((d + 1 + 1) ^ (e + 1) : ℕ) := by exact_mod_cast h1
    refine h2.trans (le_of_eq ?_); push_cast; ring
  let Sf : Finset ℂ := 𝔇.support.image (fun μ => 𝔇.coeff μ) ∪ Finset.univ.biUnion
    (fun t : Fin (e + 1) × Fin m × Fin m => (Q t.1 t.2.1 t.2.2).support.image (fun μ => (Q t.1 t.2.1 t.2.2).coeff μ))
  have h_finite_53 : ∀ z ∈ Sf, IsIntegral ℚ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact (h_loc_9833 μ).1.tower_top
    · obtain ⟨t, _, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact hQi _ _ _ μ
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Sf : Set ℂ)
  have hfin : FiniteDimensional ℚ K := by
    have : Finite (Sf : Set ℂ) := Sf.finite_toSet.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun z hz => h_finite_53 z hz
  let local_section_transform_1 : Subring ℂ := K.toSubalgebra.toSubring
  have h_loc_22692 : coefficients_in_subring local_section_transform_1 𝔇 := fun μ => by
    by_cases hμ : μ ∈ 𝔇.support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hμ))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem local_section_transform_1
  have h_le_4909 : ∀ i a b, coefficients_in_subring local_section_transform_1 (Q i a b) := fun i a b μ => by
    by_cases hμ : μ ∈ (Q i a b).support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(i, a, b), Finset.mem_univ _, Finset.mem_image_of_mem (fun μ => (Q i a b).coeff μ) hμ⟩))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem local_section_transform_1
  refine ⟨C₀ + L, K, hfin, ?_⟩
  intro k g hg l
  obtain ⟨a, μ, hμ, rfl⟩ := hg
  let P₀ : Fin m → MvPolynomial (Fin (e + 1)) ℂ := Pi.single a (monomial μ 1)
  have h_loc_5497 : eval_polynomial_family x φ P₀ = aeval x (monomial μ (1 : ℂ)) * φ a := by
    unfold eval_polynomial_family
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb])
      (fun h => absurd (Finset.mem_univ a) h)]
    simp [P₀]
  have h0 : ∀ b, complex_polynomial_complexity_bound (P₀ b) (κ b) k := by
    intro b
    by_cases hb : b = a
    · subst hb
      intro ν hν
      simp only [P₀, Pi.single_eq_same] at hν
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)]
      exact hμ
    · simp only [P₀, Pi.single_eq_of_ne hb]; exact polynomial_complexity_zero _ _
  have h_loc_19071 : ∀ b, coefficients_in_subring local_section_transform_1 (P₀ b) := by
    intro b ν
    by_cases hb : b = a
    · subst hb
      simp only [P₀, Pi.single_eq_same, coeff_monomial]
      split_ifs
      · exact one_mem local_section_transform_1
      · exact zero_mem local_section_transform_1
    · simp only [P₀, Pi.single_eq_of_ne hb, MvPolynomial.coeff_zero]; exact zero_mem local_section_transform_1
  have h_le_1960 := derivation_eval_formula x δ 𝔇 φ Q hxi hxl hQ P₀ l
  rw [h_loc_5497] at h_le_1960
  have h_monic_45 := iterated_polynomial_degree_bound 𝔇 Q κ d h_loc_21102 h_loc_6632 k P₀ h0 l
  refine ⟨?_, ?_⟩
  · rw [← h_le_1960]
    exact plane_curve_data_of_coefficients x φ κ local_section_transform_1 K (fun c hc => hc) _ _ h_monic_45 (iterated_derivative_coefficients local_section_transform_1 𝔇 Q h_loc_22692 h_le_4909 P₀ h_loc_19071 l)
  · intro τ χ hχ
    have hr0 : conjugate_polynomial_height τ P₀ ≤ 1 := by
      unfold conjugate_polynomial_height
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb, conjugate_size_zero])
        (fun h => absurd (Finset.mem_univ a) h)]
      simp only [P₀, Pi.single_eq_same]
      exact (conjugate_size_monomial_le τ μ 1).trans (by simp)
    have exists_strip_exp_power := iterated_derivative_size_bound τ 𝔇 Q κ d ((𝔇.support.card : ℝ) * Real.exp Y) L h_loc_21102 h_loc_6632 (hA τ) (hL τ) h_lt_325 k P₀ h0 l
    have hb := plane_curve_evaluation_bound x φ κ τ χ hχ C₀ (fun b => (hφ b).1 τ χ hχ) _ _ h_monic_45
    have h_ne_zero_1056 : (0 : ℝ) ≤ (2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1 :=
      add_nonneg (mul_nonneg (by positivity) (mul_nonneg h_loc_24874 (Real.exp_pos _).le)) zero_le_one
    have hF : 0 < commutator_invariant_under_normalizer l := Finset.prod_pos fun i _ => Nat.factorial_pos _
    have h_le_5527 : (l.length.factorial : ℝ) ≤ (e + 1 : ℝ) ^ l.length * (commutator_invariant_under_normalizer l : ℕ) := by
      have := factorial_length_le_pow_mul_factorials l
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hT : (1 : ℝ) ≤ Y ^ (2 * e + 5) :=
      one_le_pow₀ (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
    have hq := exp_product_le_exp_pow e d Y _ hY h_loc_24874 h_loc_13737
    have twisted_real_part_cosine_bound := pow_div_le_exp l.length k (commutator_invariant_under_normalizer l) e _ L (Y ^ (2 * e + 5)) hF h_le_5527 h_ne_zero_1056 h_lt_325 hT hq
    have hc : ‖τ (((1 : ℕ) : ℂ) ^ (2 * l.length) / (commutator_invariant_under_normalizer l : ℂ))‖ = 1 / (commutator_invariant_under_normalizer l : ℝ) := by
      rw [map_div₀, map_pow, map_natCast, map_natCast]; simp
    unfold frobenius_descent_of_stable
    rw [Algebra.smul_def, map_mul, hχ, ← h_le_1960, norm_mul, hc]
    have hB0 : 0 ≤ ‖χ ∘ x‖ ^ (k + l.length * d) := by positivity
    calc 1 / (commutator_invariant_under_normalizer l : ℝ) * ‖χ (eval_polynomial_family x φ (iterated_polynomial_transform_1 𝔇 Q P₀ l))‖
        ≤ 1 / (commutator_invariant_under_normalizer l : ℝ) * (Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length * 1) * ‖χ ∘ x‖ ^ (k + l.length * d)) := by
          refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (exists_strip_exp_power.trans ?_) (Real.exp_pos _).le) hB0
          exact mul_le_mul_of_nonneg_left hr0 (by positivity)
      _ = Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length / commutator_invariant_under_normalizer l) * ‖χ ∘ x‖ ^ (k + l.length * d) := by ring
      _ ≤ Real.exp C₀ * Real.exp (L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left twisted_real_part_cosine_bound (Real.exp_pos _).le) hB0
      _ = Real.exp (C₀ + L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) := by
          rw [← Real.exp_add]; congr 2; ring
end finite_scale_index.IntegralFieldExtensions_4
namespace finite_scale_index.IntegralFieldExtensions_4.A
open Polynomial IntermediateField Module
attribute [local instance] MvPolynomial.algebraMvPolynomial
set_option maxSynthPendingDepth 3
theorem polynomial_bound_add_three (fin : complex_family_condition) (integral_of_homogeneous_factorization : bounded_frobenius_descent_parameter) {e c : ℕ} (analytic_at_orbit_coordinates : PolynomialMethods.number_field_polynomial_bound.C.translation_domain e c) : PolynomialMethods.number_field_polynomial_bound.C.arithmetic_translation_condition e (c + 3) := by
  obtain ⟨⟨_, fin⟩, _, integral_of_homogeneous_factorization⟩ := And.intro (fin e) (integral_of_homogeneous_factorization e)
  intro R _ _ V x δ 𝔇 d h Δ ν Y cl hz le
  obtain ⟨f1, m, φ, κ, f2, map_ring_bifiltration_exp_mul_exp⟩ := fin R V x δ 𝔇 d h ν cl.1
  choose C₀ hC using fun a => exists_conjugate_integral_order h (f2 a).1 (iterate_le_iterate_of_le analytic_action_le_quadratic (f2 a).2)
  have analytic_at_of_local_condition := Real.log_natCast_nonneg ν
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have h_ne_zero_33 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  obtain ⟨C₁, b⟩ := (Set.finite_range C₀).bddAbove
  obtain ⟨C, K, shifted_commutator_sandwich_eq_zero, mul_106⟩ := analytic_at_orbit_coordinates R V x δ 𝔇 d h m φ κ Y C₁ (fun a => ⟨fun τ χ t => (hC a τ χ t).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 (b ⟨a, rfl⟩)) (by positivity)), fun i => map_ring_bifiltration_exp_mul_exp _ _ ((h.aev_100 i).1 _ _ (f2 a).1)
      (f1 i _ (iterate_le_iterate_of_le analytic_action_le_quadratic (f2 a).2))⟩) hz (by linarith)
  obtain ⟨n, n0, n1, power_growth_estimate_of_le_pow⟩ := integral_of_homogeneous_factorization R V x δ 𝔇 d h Δ ν m φ κ cl f2
  refine ⟨m, φ, κ, n, C, K, ⟨n0, shifted_commutator_sandwich_eq_zero, fun a => (f2 a).2⟩, fun k => ⟨fun r a i => AddSubmonoid.closure_mono
    (by exact fun _ ⟨c, _, u⟩ => ⟨c, trivial, u⟩) (map_ring_bifiltration_exp_mul_exp k r a i), fun g hg => ⟨⟨relation_mem_of_generators h (fun a => (f2 a).1) hg, fun l =>
      ⟨power_growth_estimate_of_le_pow k g hg l, fun τ χ t => ?_⟩⟩, fun l => (mul_106 k g hg l).1⟩⟩⟩
  have y2 : 2 ≤ Y := by linarith
  have mixed_anticommutator_eq_scaled_delta : 1 ≤ Y ^ c := one_le_pow₀ (by linarith)
  have ln : Real.log n ≤ Y ^ 2 / 4 := (Real.log_le_log (Nat.cast_pos.2 n0) (Nat.cast_le.2 n1)).trans (by
    rw [Nat.cast_pow, Real.log_pow]; nlinarith [sq_nonneg (Δ - Real.log ν)])
  have h_le_4472 : Y ^ c + Y ^ 2 / 2 ≤ Y ^ (c + 3) := by
    rw [pow_add]; nlinarith [mul_le_mul_of_nonneg_left (show 1 + Y ^ 2 / 2 ≤ Y ^ 3 by nlinarith) (zero_le_one.trans mixed_anticommutator_eq_scaled_delta), sq_nonneg Y]
  rw [show frobenius_descent_of_stable x δ 𝔇 n l g = (n : R) ^ (2 * l.length) * frobenius_descent_of_stable x δ 𝔇 1 l g by
    rw [frobenius_descent_of_stable, frobenius_descent_of_stable, ← map_natCast (algebraMap ℂ R), ← map_pow, ← Algebra.smul_def, smul_smul, Nat.cast_one, one_pow, mul_one_div],
    map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast, ← Real.exp_log (Nat.cast_pos.2 n0), ← Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_left ((mul_106 k g hg l).2 τ χ t) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left ln l.length.cast_nonneg, mul_le_mul_of_nonneg_left h_le_4472 l.length.cast_nonneg,
    mul_le_mul_of_nonneg_left h_le_4472 k.cast_nonneg, mul_nonneg k.cast_nonneg (sq_nonneg Y)]
end finite_scale_index.IntegralFieldExtensions_4.A
namespace finite_scale_index.IntegralFieldExtensions_4.A
open MvPolynomial Module
set_option maxSynthPendingDepth 3
theorem exists_bounded_integral_interfield_data {valuation_filtration_piece : ℕ} (definable_vector_combination : PolynomialMethods.ContainsSpecialLinear_1 valuation_filtration_piece) {S : DerivationEmbeddingInvariance} (cn : analytic_on_complex_ball.smooth_continuity_condition_2) (matrix_reduction_of_auxiliary_bounds : holds_after_finite_extension.differential_continuity_condition_36) (h_arg_3898 : multivariate_polynomial_degree_condition_1) (exists_uniform_witnesses : differential_valuation_polynomial_condition S) {n : ℕ} (_ : n ≤ valuation_filtration_piece) :
    ∃ c ≤ PolynomialMethods.A 9 valuation_filtration_piece, PolynomialMethods.number_field_polynomial_bound.C.bounded_translation_set S n c := by
  obtain ⟨c, eval_eq_zero_of_aeval_eq_zero_of_indep, hc⟩ := PolynomialMethods.NumberFieldPolynomials_5.exists_power_dominating_polynomial (.X * 3 ^ n ^ 2 * .X ^ n * (n + 2) ^ (n + 1))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, Polynomial.aeval_X] at hc
  refine ⟨c, eval_eq_zero_of_aeval_eq_zero_of_indep.trans (by simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X, Nat.cast_id]; exact by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination), fun D Γ M w Ξ Y s 𝔇 β h x _ exi_145 ch dl _ => ?_⟩
  obtain ⟨lv, exists_uniform_length_of_degree_growth⟩ := ch.norm_kronecker_eq_mul
  have exi_119 := lv.2.2.1.trans lv.2.2.2
  have weighted_product_pos_and_bound : ∀ Γ, indexed_polynomial_row.Sig_100 D Γ M → ∃ δ, GradedDomain (invariant_forms_submodule M w Γ) x δ 𝔇 (𝔇.totalDegree - 1) := fun Γ l => by
    obtain ⟨x', δ, a, b⟩ := exists_uniform_witnesses D Γ M w Ξ Y s 𝔇 β h ⟨ch.emb, ch.matrix_condition_of_graded_generators, l, exists_uniform_length_of_degree_growth⟩
    exact ⟨δ, (funext fun i => Subtype.ext ((a i).1.trans (dl i).1.symm) : x' = x) ▸ b⟩
  obtain ⟨⟨δ, h_le_1938⟩, _, add_le_mul_add_div⟩ := And.intro (weighted_product_pos_and_bound _ ⟨lv.1, lv.2.1, le_rfl, exi_119⟩) (weighted_product_pos_and_bound _ ⟨lv.1, lv.2.1, exi_119, le_rfl⟩)
  have ext : ∀ {a b : BoundedProductRing D M w}, (∀ y t, eval_inv_action y t a = eval_inv_action y t b) → a = b := fun e => Subtype.ext (funext fun p => e p.1 p.2)
  obtain ⟨wei_121, tez_100, -⟩ := hom_100 ch
  obtain ⟨_, Δ, z, h_loc_13431, em, -⟩ := ch.emb
  have mollify_support_and_fderiv : ∀ N, 0 < N → D.norm_kronecker_eq_mul N ≤ D.norm_kronecker_eq_mul 3 → ∀ k n (f : Fin n → BoundedProductRing D M w), (∀ i, f i ∈ invariant_forms_submodule M w (D.norm_kronecker_eq_mul N) k) →
      LinearIndependent ℂ f → n ≤ Δ * N ^ D.n ^ 2 * (w * k + 1) ^ W.differential_anticommutes_with_action D := fun N is_compatible_lie_extension l k n f m i =>
    em.dim N _ n (fun i => fif_100 (f i)) is_compatible_lie_extension (fun i => (((h_arg_3898 D M w).2.2.2.2 _ l k _).1 (m i)).1) (Fintype.linearIndependent_iff.2
      fun a e => Fintype.linearIndependent_iff.1 i a (ext fun y t => by
        rw [hom h_arg_3898 _ l k _ (sum_mem fun i _ => Submodule.smul_mem _ _ (m i)), map_zero]
        exact mul_eq_zero_of_right _ (by simpa [eval_eq_at_one y.2] using congrFun e y)))
  obtain ⟨I, _, ε, -, ⟨i₀, e₀⟩, f670928⟩ := exi_112 (w := w) cn matrix_reduction_of_auxiliary_bounds h_arg_3898 ⟨lv.1, lv.2.1, exi_119, le_rfl⟩
  have en := (differential_index_le_dimension D).trans exi_145
  have y2 := exists_uniform_length_of_degree_growth.2.1
  refine ⟨Δ * 3 ^ D.n ^ 2 * w ^ W.differential_anticommutes_with_action D * (W.differential_anticommutes_with_action D + 2) ^ (W.differential_anticommutes_with_action D + 1), le_trans ?_ (hc Y y2), fun f _ => graded_domain_degree_bound h_le_1938 wei_121 ?_
    (mollify_support_and_fderiv M lv.1 exi_119) f fun _ => (h_arg_3898 D M w).2.2.1.ge trivial, (⨆ k, invariant_forms_submodule M w (D.norm_kronecker_eq_mul 3) k).toSubalgebra
      (Submodule.mem_iSup_of_mem 0 add_le_mul_add_div.transfer_invariant_valuation_predicate.1) fun a b u v => ?_, fun i => Submodule.mem_iSup_of_mem 1 (add_le_mul_add_div.transfer_invariant_valuation_predicate.2.1 i),
    graded_domain_degree_bound add_le_mul_add_div wei_121 le_rfl (mollify_support_and_fderiv 3 three_pos le_rfl), fun k r m => ?_⟩
  · push_cast
    exact mul_le_mul (mul_le_mul (by gcongr; norm_num) ((pow_le_pow_left₀ w.cast_nonneg tez_100 _).trans
      (pow_le_pow_right₀ (by linarith) en)) (by positivity) (by positivity)) (by exact_mod_cast pow_le_pow (by omega) (by omega) (by omega))
      (by positivity) (by positivity)
  · calc _ = Δ * 1 * w ^ W.differential_anticommutes_with_action D * (W.differential_anticommutes_with_action D + 2) ^ (W.differential_anticommutes_with_action D + 1) * M ^ D.n ^ 2 := by ring
      _ ≤ _ := by gcongr; exact Nat.one_le_pow _ _ three_pos
  · exact ((Submodule.iSup_mul _ _).trans_le (iSup_le fun i => (Submodule.mul_iSup _ _).trans_le (iSup_le fun j =>
      Submodule.mul_le.2 fun a u b v => Submodule.mem_iSup_of_mem _ (add_le_mul_add_div.transfer_invariant_valuation_predicate.2.2 i j a u b v)))) (Submodule.mul_mem_mul u v)
  replace m : r ∈ invariant_forms_submodule M w (D.norm_kronecker_eq_mul M) k := Submodule.span_mono (by exact fun _ ⟨f, a, b⟩ => ⟨f, indexed_polynomial_row.differential_independence_3.analytic_tests_antitone lv.2.2.1 a, b⟩) m
  choose v wed_100 using (f670928 k r m).2
  refine ⟨_, Multiset.mem_map.2 ⟨i₀, Finset.mem_univ_val _, ext fun y t => (wed_100 i₀ y t).trans (e₀ k r m y t)⟩,
    exists_lift_of_jacobian_ne_zero _ v fun j => ?_⟩
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := (f670928 _ _ (pow_mem_graded_piece h_le_1938 m j)).1
  exact (ext fun y t => by simp only [mem_subfield_of_algebraic_sequence, map_sum, map_pow, wed_100] : u = ∑ i, v i ^ j) ▸ Submodule.mem_iSup_of_mem _ u1
end finite_scale_index.IntegralFieldExtensions_4.A
