import P.InvariantFamilyOfCoefficientBounds_M22377

open scoped BigOperators
noncomputable section
namespace w_arith.Flat.LieFactorIsomorphism.MvPolynomialHom
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.AllDegreesForm_1 logarithmic_height_condition
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

variable {p : ℕ} [Fact p.Prime] {r : ℕ} (f : AdmissiblePolynomialFamily r) {𝒲 : Type} {o : 𝒲 → Fin 6 → ℝ} {G : 𝒲 → ℝ}

private theorem symbol_mul (x y : MvPolynomial (SevenIndexConstraint r) ℤ) : symbol p 2 (x * y) = symbol p 2 x * symbol p 2 y :=
  eval₂_mul _ _

private theorem symbol_pow (x : MvPolynomial (SevenIndexConstraint r) ℤ) (k : ℕ) : symbol p 2 (x ^ k) = symbol p 2 x ^ k :=
  eval₂_pow _ _

private theorem symbol_sub (x y : MvPolynomial (SevenIndexConstraint r) ℤ) : symbol p 2 (x - y) = symbol p 2 x - symbol p 2 y :=
  eval₂_sub _ _ _

private theorem symbol_constant_mem_filtration : (symbol p 2 f.exists_level_three_translate).coeff 0 ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (1 / p) ∧
    (symbol p 2 f.snd).coeff 0 ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (1 / p) ∧ (symbol p 2 f.snd).coeff 1 ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 1 := by
  have ha := symbol_coeff_mem_filtration (p := p) 1 (Sum.inl 0 : SevenIndexConstraint r)
  have hb := symbol_coeff_mem_filtration (p := p) 1 (Sum.inl 1 : SevenIndexConstraint r)
  have hab : (symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (SevenIndexConstraint r) ℤ)).coeff 0 ∈
      weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (1 / p) := by
    rw [show symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (SevenIndexConstraint r) ℤ) =
      symbol p 2 (X (Sum.inl 0)) + symbol p 2 (X (Sum.inl 1)) from eval₂_add _ _, WittVector.add_coeff_zero]
    exact add_mem ha.1 hb.1
  unfold AdmissiblePolynomialFamily.exists_level_three_translate AdmissiblePolynomialFamily.snd
  generalize f.valuation_comparison_of_linear_forms = i
  fin_cases i
  exacts [⟨ha.1, hb⟩, ⟨hb.1, ha⟩, ⟨hab, ha⟩]

private theorem deg_101 : f.e * f.weighted_norm_mul_le 2 = f.k * f.weighted_norm_mul_le 0 + f.e * f.weighted_norm_mul_le 1 ∧ f.weighted_norm_mul_le 3 = 7 ∧ f.weighted_norm_mul_le 4 = 7 ∧
    f.e ≠ 0 ∧ f.k + 3 * f.e + 3 ≤ iterated_square_bound r := by
  have h : iterated_square_bound r = 8 * r ^ 3 + 24 * r ^ 2 + 24 * r + 8 := by unfold iterated_square_bound; ring
  rcases f with x | j
  · have h₁ := x.2.2.1.2
    have h₂ := x.2.2.2.2
    refine ⟨?_, rfl, rfl, Nat.succ_ne_zero _, ?_⟩
    · show AdmissiblePolynomialFamily.e (.inl x) * (21 * AdmissiblePolynomialFamily.k (.inl x) + 20) =
        AdmissiblePolynomialFamily.k (.inl x) * (7 * AdmissiblePolynomialFamily.e (.inl x)) + AdmissiblePolynomialFamily.e (.inl x) * (14 * AdmissiblePolynomialFamily.k (.inl x) + 20)
      ring
    · show (x.2.2.2 : ℕ) + 3 * ((x.2.2.1 : ℕ) + 1) + 3 ≤ _
      omega
  · refine ⟨?_, rfl, rfl, one_ne_zero, ?_⟩
    · show 1 * (r + 2) = r * 1 + 1 * 2
      ring
    · show r + 3 * 1 + 3 ≤ _
      omega

private theorem symbol_coefficient_bound (hs : polynomial_relation_condition_84) (hp : p ≠ 2) (hg : ∀ v, f.WeightedOrderConstraints (o v) (G v)) :
    ∃ (u : ℕ) (Z : NormalizedMomentBounds p 2 (SevenIndexConstraint r)), f.coordinate_growth_bound 2 = u + 1 ∧
      f.weighted_norm_degree_bound = 2 * u + f.e * f.weighted_norm_mul_le 2 + (f.e - 1) * (u + 1) ∧
      ((symbol p 2 f.exists_adjoin_coeffs_of_valuation_cover).coeff 0 ∈ weighted_moment_submodule_1 p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o 1 u fun _ => 0) ∧
      (symbol p 2 f.exists_adjoin_coeffs_of_valuation_cover).coeff 0 ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (1 / p) ∧ (symbol p 2 f.exists_adjoin_coeffs_of_valuation_cover).coeff 1 ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 1 ∧
      Z ∈ weighted_moment_submodule p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o 4 (2 * u + 2) G ∧
      ((symbol p 2 f.exists_adjoin_coeffs_of_valuation_cover).coeff 0 ^ p) ^ 2 * linear_independence_of_constants_field (symbol p 2 f.exists_level_three_translate) (symbol p 2 f.snd) =
        linear_independence_of_constants_field (symbol p 2 f.top) (symbol p 2 f.exists_adjoin_coeffs_of_valuation_cover * symbol p 2 f.snd) + Z := by
  cases hf : f.shift
  · have hu : symbol p 2 f.exists_adjoin_coeffs_of_valuation_cover = 1 := by
      rw [AdmissiblePolynomialFamily.exists_adjoin_coeffs_of_valuation_cover, hf, if_neg Bool.false_ne_true]
      exact eval₂_one _ _
    refine ⟨0, 0, by simp [AdmissiblePolynomialFamily.coordinate_growth_bound, hf], by simp [AdmissiblePolynomialFamily.weighted_norm_degree_bound, AdmissiblePolynomialFamily.coordinate_growth_bound, hf], ?_, ?_, ?_,
      zero_mem _, ?_⟩ <;> rw [hu]
    · rw [WittVector.one_coeff_zero]
      exact weighted_moment_mem_mono (mem_zero_weighted_moment_submodule le_rfl (one_mem_weight_filtration _) (one_mem_weight_filtration _)) (by positivity) (by simp) (by simp)
    · rw [WittVector.one_coeff_zero]
      exact mem_weight_filtration_of_le_6 (by positivity) (one_mem_weight_filtration _)
    · rw [WittVector.one_coeff_eq_of_pos _ _ _ one_pos]
      exact zero_mem _
    · rw [WittVector.one_coeff_zero, AdmissiblePolynomialFamily.top, hf, if_neg Bool.false_ne_true, one_pow, one_pow, one_mul, one_mul,
        add_zero]
  · obtain ⟨-, w₃, w₄, -⟩ := deg_101 f
    have hu : f.exists_adjoin_coeffs_of_valuation_cover = f.thr_101 3 := by rw [AdmissiblePolynomialFamily.exists_adjoin_coeffs_of_valuation_cover, hf, if_pos rfl]
    have ht : f.top = f.thr_101 3 * f.exists_level_three_translate - f.thr_101 4 * f.snd := by rw [AdmissiblePolynomialFamily.top, hf, if_pos rfl]
    have hε := symbol_coeff_mem_moment_submodule (p := p) (w := weighted_norm_mul_le r) (g := f.gram_form_eq_quadratic_of_sum) (m := f.coordinate_growth_bound) (o := o) (.inr (f, 3))
    have hA := symbol_coeff_mem_moment_submodule (p := p) (w := weighted_norm_mul_le r) (g := f.gram_form_eq_quadratic_of_sum) (m := f.coordinate_growth_bound) (o := o) (.inr (f, 4))
    have hd := symbol_coeff_mem_filtration (p := p) 1 (.inr (f, 3) : SevenIndexConstraint r)
    rw [show weighted_norm_mul_le r (.inr (f, 3)) = 7 from w₃] at hε
    rw [show weighted_norm_mul_le r (.inr (f, 4)) = 7 from w₄] at hA
    have hl : (symbol p 2 f.exists_level_three_translate).coeff 0 ∈ weighted_moment_submodule_1 p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o 1 (1 : ℕ) fun v => o v 1 :=
      weighted_moment_submodule_mono (frame_div_pow_mem (g := f.gram_form_eq_quadratic_of_sum) 0) le_rfl le_rfl fun v => (hg v).least.1
    have hl' : (symbol p 2 f.snd).coeff 0 ∈ weighted_moment_submodule_1 p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o 1 (1 : ℕ) fun v => o v 1 :=
      frame_div_pow_mem (g := f.gram_form_eq_quadratic_of_sum) 1
    have z₁ := weighted_moment_add (weighted_moment_submodule_scale (invariant_family_of_coefficient_bounds hl') 2) (sub_mem (weighted_moment_add (invariant_family_of_coefficient_bounds hA.1) hε.2) (weighted_moment_add (invariant_family_of_coefficient_bounds hε.1) hA.2))
    have z₂ := weighted_moment_add (invariant_family_of_coefficient_bounds (mul_mem_add_filtration hε.1 hl'))
      (moment_submodule_pow_prime_le (homogeneous_eval_mem_pow (hs p hp).1 (mul_mem_add_filtration hε.1 hl) (neg_mem (mul_mem_add_filtration hA.1 hl'))))
    rw [hu, ht]
    refine ⟨7, _, by simp [AdmissiblePolynomialFamily.coordinate_growth_bound, hf], by simp [AdmissiblePolynomialFamily.weighted_norm_degree_bound, AdmissiblePolynomialFamily.coordinate_growth_bound, hf], hε.1, hd.1, hd.2,
      add_mem (weighted_moment_mem_mono z₁ (by norm_num) (by norm_num) fun v => ?_) (weighted_moment_mem_mono z₂ (by norm_num) (by norm_num) fun v => ?_),
      ?_⟩
    · have := (hg v).local_exponent_sum_sub_correction.2.2.2 hf
      push_cast
      linarith
    · linarith [(hg v).local_exponent_sum_sub_correction.2.2.2 hf]
    · simp only [AdmissiblePolynomialFamily.thr_101, symbol_sub, symbol_mul, linear_independence_of_constants_field, witt_sub_first_coeff hs hp, coeff_one_mul_1 hs hp, coeff_zero_mul_of_nonnegative,
        witt_sub_coeff_zero, sub_pow_char, mul_pow]
      ring

private theorem witt_moment_coefficient_bound (hs : polynomial_relation_condition_84) (hp : p ≠ 2) {n L Y E M : WittVector p (NormalizedMomentBounds p 2 (SevenIndexConstraint r))} (e k : ℕ)
    {a b c d : ℝ} (hn : n.coeff 0 ∈ weighted_moment_submodule_1 p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o 1 a fun v => o v 5)
    (hn₁ : n.coeff 1 ∈ weighted_moment_submodule p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o 1 a fun _ => 0)
    (hY : Y.coeff 0 ∈ weighted_moment_submodule_1 p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o 1 b fun v => o v 3)
    (h_loc_480 : Y.coeff 1 ∈ weighted_moment_submodule p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o 1 b fun _ => 0)
    (hE : E.coeff 0 ∈ weighted_moment_submodule_1 p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o 1 c fun v => o v 4)
    (h_loc_9427 : E.coeff 1 ∈ weighted_moment_submodule p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o 1 c fun _ => 0)
    (hL : L.coeff 0 ∈ weighted_moment_submodule_1 p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o 1 d fun v => o v 2)
    (hM : M.coeff 0 ∈ weighted_moment_submodule_1 p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o 2 d fun v => o v 1)
    (hom : ((e : ℝ) + 1) * a = k * b + (e + 1) * c)
    (rel : ∀ v, ((e : ℝ) + 1) * (o v 5 + o v 2) = k * o v 3 + (e + 1) * (o v 4 + o v 1)) (hg : ∀ v, f.WeightedOrderConstraints (o v) (G v)) :
    M.coeff 0 ^ p * (L.coeff 0 ^ p) ^ (e + 1) * (n ^ (e + 1)).coeff 1 -
        (M.coeff 0 ^ p) ^ (e + 2) * (Y ^ k * E ^ (e + 1)).coeff 1 +
        M.coeff 0 ^ p * aeval ![(n ^ (e + 1)).coeff 0 * L.coeff 0 ^ (e + 1),
          -((Y ^ k * E ^ (e + 1)).coeff 0 * M.coeff 0 ^ (e + 1))] (compare_local_sections p) ∈
      weighted_moment_submodule p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o (k + 3 * (e + 1) + 2) ((e + 1) * a + (e + 2) * d)
        fun v => (e + 1) * o v 5 + e * o v 2 + G v := by
  have e₀ : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have k₀ : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rw [coeff_one_mul_1 hs hp, mul_add ((M.coeff 0 ^ p) ^ (e + 2)), coeff_zero_mul_of_nonnegative, pow_coeff_zero, pow_coeff_zero,
    pow_coeff_zero]
  refine add_mem (sub_mem ?_ (add_mem ?_ ?_)) ?_
  · refine weighted_moment_mem_mono (weighted_moment_add (weighted_moment_add (invariant_family_of_coefficient_bounds hM) (weighted_moment_submodule_scale (invariant_family_of_coefficient_bounds hL) (e + 1)))
      (coeff_pow_mem_moment_submodule hs hp hn hn₁ (e + 1))) ?_ ?_ fun v => ?_ <;> push_cast
    exacts [by linarith, by linarith, by linarith [(hg v).local_exponent_sum_sub_correction.2.2.1]]
  · refine weighted_moment_mem_mono (weighted_moment_add (weighted_moment_submodule_scale (invariant_family_of_coefficient_bounds hM) (e + 2)) (weighted_moment_add (invariant_family_of_coefficient_bounds (root_pow_of_dvd hY k))
      (coeff_pow_mem_moment_submodule hs hp hE h_loc_9427 (e + 1)))) ?_ ?_ fun v => ?_ <;> push_cast
    exacts [by linarith, by linarith, by linarith [(hg v).local_exponent_sum_sub_correction.2.1, rel v]]
  · refine weighted_moment_mem_mono (weighted_moment_add (weighted_moment_submodule_scale (invariant_family_of_coefficient_bounds hM) (e + 2)) (weighted_moment_add (invariant_family_of_coefficient_bounds (root_pow_of_dvd hE (e + 1)))
      (coeff_pow_mem_moment_submodule hs hp hY h_loc_480 k))) ?_ ?_ fun v => ?_ <;> push_cast
    exacts [by linarith, by linarith, by linarith [(hg v).local_exponent_sum_sub_correction.1, rel v]]
  · refine weighted_moment_mem_mono (weighted_moment_add (invariant_family_of_coefficient_bounds hM) (moment_submodule_pow_prime_le (homogeneous_eval_mem_pow (hs p hp).1
      (weighted_moment_submodule_mono (mul_mem_add_filtration (root_pow_of_dvd hn (e + 1)) (root_pow_of_dvd hL (e + 1))) ?_ ?_ fun v => ?_)
      (neg_mem (mul_mem_add_filtration (mul_mem_add_filtration (root_pow_of_dvd hY k) (root_pow_of_dvd hE (e + 1))) (root_pow_of_dvd hM (e + 1))))))) ?_ ?_ fun v => ?_ <;>
      push_cast
    exacts [by linarith, by linarith, by linarith [rel v], by linarith, by linarith,
      by linarith [(hg v).local_exponent_sum_sub_correction.1, (hg v).nonneg 3, rel v]]

private theorem symbol_eval_weight_bound (hg : ∀ v, f.WeightedOrderConstraints (o v) (G v)) {B : MvPolynomial (Fin 2) (padic_matrix_set_transform p)} {δ : ℕ}
    (hB : B.IsHomogeneous δ) (δ₁ : p ≤ 2 * δ + 1) (δ₂ : 2 * δ ≤ p + 1) :
    aeval ![(symbol p 2 f.exists_level_three_translate).coeff 0, (symbol p 2 f.snd).coeff 0] B ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 1 ∧
    ∀ x ∈ weighted_moment_submodule p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o (iterated_square_bound r - 1) (f.weighted_norm_degree_bound + 2)
      fun v => f.six_coordinate_weight (o v) + G v, aeval ![(symbol p 2 f.exists_level_three_translate).coeff 0, (symbol p 2 f.snd).coeff 0] B * x ∈
        filtered_moments p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o (iterated_square_bound r) (f.weighted_norm_degree_bound + 5 / 2 + 1 / (2 * p))
          fun v => f.six_coordinate_weight (o v) + G v + (1 / 2 - 1 / (2 * p)) * o v 1 := by
  have p₂ := (Fact.out : p.Prime).two_le
  have p₀ : (0 : ℝ) < p := Nat.cast_pos.2 (by omega)
  have pp : (p : ℝ) * (1 / p) = 1 := mul_one_div_cancel p₀.ne'
  have a₀ : (0 : ℝ) ≤ 1 / p := by positivity
  have a₁ := mul_le_mul_of_nonneg_right (show (p : ℝ) ≤ 2 * δ + 1 by exact_mod_cast δ₁) a₀
  have a₂ := mul_le_mul_of_nonneg_right (show 2 * (δ : ℝ) ≤ p + 1 by exact_mod_cast δ₂) a₀
  have a₃ := mul_le_mul_of_nonneg_right (show (δ : ℝ) ≤ p by exact_mod_cast (by omega : δ ≤ p)) a₀
  obtain ⟨dl, h_arg_7836, -⟩ := symbol_constant_mem_filtration (p := p) f
  have hl : (symbol p 2 f.exists_level_three_translate).coeff 0 ∈ weighted_moment_submodule_1 p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o 1 (1 : ℕ) fun v => o v 1 :=
    weighted_moment_submodule_mono (frame_div_pow_mem (g := f.gram_form_eq_quadratic_of_sum) 0) le_rfl le_rfl fun v => (hg v).least.1
  have hl' : (symbol p 2 f.snd).coeff 0 ∈ weighted_moment_submodule_1 p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o 1 (1 : ℕ) fun v => o v 1 :=
    frame_div_pow_mem (g := f.gram_form_eq_quadratic_of_sum) 1
  rw [show 1 / (2 * (p : ℝ)) = 1 / p / 2 by field_simp]
  refine ⟨mem_weight_filtration_of_le_6 (by linarith) (constant_weight_filtration_bound _ _ δ (homogeneous_eval_mem_pow hB dl h_arg_7836)), fun x hx => weighted_moment_submodule_le _
    (weighted_moment_mem_mono (weighted_moment_add (moment_submodule_pow_le δ (homogeneous_eval_mem_pow hB hl hl')) hx) (by linarith) ?_ fun v => ?_)⟩
  · rw [Nat.cast_one]
    linarith
  · rw [div_eq_mul_one_div (o v 1)]
    linarith [mul_le_mul_of_nonneg_right (show 1 / 2 - 1 / (p : ℝ) / 2 ≤ δ * (1 / p) by linarith) ((hg v).nonneg 1)]

private theorem successor_symbol_identity {e : ℕ} (he : f.e = e + 1) :
    symbol p 2 f.rational_shadow_estimate = symbol p 2 (f.thr_101 2) ^ (e + 1) * symbol p 2 f.top ^ (e + 1) -
      symbol p 2 (f.thr_101 0) ^ f.k * symbol p 2 (f.thr_101 1) ^ (e + 1) * (symbol p 2 f.exists_adjoin_coeffs_of_valuation_cover * symbol p 2 f.snd) ^ (e + 1) ∧
    padic_polynomial_hom p 2 f.lead = ((symbol p 2 f.exists_adjoin_coeffs_of_valuation_cover).coeff 0 ^ p) ^ 2 *
      ((symbol p 2 (f.thr_101 2) ^ (e + 1)).coeff 0 ^ p * ((symbol p 2 f.top).coeff 0 ^ p) ^ e) := by
  constructor
  · rw [AdmissiblePolynomialFamily.rational_shadow_estimate, he]
    simp only [symbol_sub, symbol_mul, symbol_pow]
    ring
  · rw [padic_support_coefficient_identity, AdmissiblePolynomialFamily.lead, he, Nat.add_sub_cancel]
    simp only [symbol_mul, symbol_pow, coeff_zero_mul_of_nonnegative, pow_coeff_zero]
    ring

private theorem coordinate_representation_binop {S : Type} [CommRing S] {c U n L W W' Z ρ₀ ρ₁ m₀ m₁ t₁ t₂ t₃ : S} (B A l l' : S)
    (key : c * n * L * W' = c * ρ₀ * m₁ - m₀ * ρ₁ + t₁ - t₂ + t₃) (shift : U ^ 2 * W = W' + Z) :
    c * (U ^ 2 * (n * L) * (B * W + l * l' * A)) = c * (B * (n * L * Z) + A * (U ^ 2 * (n * L) * (l * l'))) +
      B * (t₁ - t₂ + t₃) + (c * (ρ₀ * (B * m₁)) - ρ₁ * (B * m₀)) := by
  linear_combination B * key + c * B * n * L * shift

theorem symbol_combination_mem (hs : polynomial_relation_condition_84) (hp : p ≠ 2) (he : f.e < p) {B A : MvPolynomial (Fin 2) (padic_matrix_set_transform p)}
    (hh : monodromy_valuation_condition_1 B A) (hg : ∀ v, f.WeightedOrderConstraints (o v) (G v)) :
    padic_polynomial_hom p 2 f.lead * hypersurface_of_finite_trdeg B A (symbol p 2 f.exists_level_three_translate) (symbol p 2 f.snd) ∈
    filtered_moments p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o (iterated_square_bound r) (f.weighted_norm_degree_bound + 5 / 2 + 1 / (2 * p))
      (fun v => f.six_coordinate_weight (o v) + G v + (1 / 2 - 1 / (2 * p)) * o v 1) ⊔
      witt_coordinate_span_1 p 2 (iterated_square_bound r) AdmissiblePolynomialFamily.rational_shadow_estimate := by
  obtain ⟨δ, hB, hA, δ₁, δ₂⟩ := hh
  obtain ⟨h_le_1636, degree_height_bounds_mul_1⟩ := symbol_eval_weight_bound f hg hB δ₁ δ₂
  obtain ⟨-, h_arg_10945⟩ := symbol_eval_weight_bound f hg hA δ₁ δ₂
  obtain ⟨u, Z, h_loc_8077, h_arg_13255, hU, h_arg_9425, h_arg_3469, int_109, hW⟩ := symbol_coefficient_bound f hs hp hg
  obtain ⟨hom, -, -, e₀, step⟩ := deg_101 f
  obtain ⟨-, h_arg_9705, dl₁⟩ := symbol_constant_mem_filtration (p := p) f
  obtain ⟨e, hfe⟩ := Nat.exists_eq_add_one_of_ne_zero e₀
  obtain ⟨hρ, hlead⟩ := successor_symbol_identity (p := p) f hfe
  have pp : (p : ℝ) * (1 / p) = 1 := mul_one_div_cancel (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hl : (symbol p 2 f.exists_level_three_translate).coeff 0 ∈ weighted_moment_submodule_1 p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o 1 (1 : ℕ) fun v => o v 0 :=
    frame_div_pow_mem (g := f.gram_form_eq_quadratic_of_sum) 0
  have hl' : (symbol p 2 f.snd).coeff 0 ∈ weighted_moment_submodule_1 p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o 1 (1 : ℕ) fun v => o v 1 :=
    frame_div_pow_mem (g := f.gram_form_eq_quadratic_of_sum) 1
  have hL : (symbol p 2 f.top).coeff 0 ∈ weighted_moment_submodule_1 p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o 1 (u + 1) fun v => o v 2 :=
    weighted_moment_submodule_mono (frame_div_pow_mem (g := f.gram_form_eq_quadratic_of_sum) 2) le_rfl (by rw [h_loc_8077, Nat.cast_succ]) fun _ => le_rfl
  have hn : (symbol p 2 (f.thr_101 2)).coeff 0 ∈ weighted_moment_submodule_1 p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o 1 (f.weighted_norm_mul_le 2) fun v => o v 5 :=
    frame_div_pow_mem (g := f.gram_form_eq_quadratic_of_sum) 5
  have hM : (symbol p 2 f.exists_adjoin_coeffs_of_valuation_cover * symbol p 2 f.snd).coeff 0 ∈
      weighted_moment_submodule_1 p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o 2 (u + 1) fun v => o v 1 := by
    rw [coeff_zero_mul_of_nonnegative]
    exact weighted_moment_submodule_mono (mul_mem_add_filtration hU hl') (by norm_num) (by norm_num) fun _ => (zero_add _).ge
  have hN := weighted_moment_add (invariant_family_of_coefficient_bounds (root_pow_of_dvd hn (e + 1))) (weighted_moment_submodule_scale (invariant_family_of_coefficient_bounds hL) e)
  rw [← pow_coeff_zero (symbol p 2 (f.thr_101 2))] at hN
  have e₁ : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have k₁ : (0 : ℝ) ≤ f.k := Nat.cast_nonneg _
  rw [hfe] at hom step h_arg_13255 he
  have step_neg_eq_sublevel : (f.k : ℝ) + 3 * (e + 1) + 3 ≤ iterated_square_bound r := by exact_mod_cast step
  have h_loc_19434 : (f.weighted_norm_degree_bound : ℝ) = 2 * u + (e + 1) * f.weighted_norm_mul_le 2 + e * (u + 1) := by exact_mod_cast h_arg_13255
  have order : ∀ v, f.six_coordinate_weight (o v) = (e + 1) * o v 5 + e * o v 2 := fun v => by
    rw [AdmissiblePolynomialFamily.six_coordinate_weight, hfe, Nat.cast_succ, add_sub_cancel_right]
  have exists_injective_partition_area_formula : ∀ v, G v ≤ o v 0 + o v 1 := fun v => by
    cases hf : f.shift
    · linarith only [(hg v).least.2.2 hf, (hg v).local_exponent_sum_sub_correction.1, (hg v).nonneg 3]
    · linarith only [(hg v).least.1, (hg v).local_exponent_sum_sub_correction.2.2.2 hf]
  have t₀ := degree_height_bounds_mul_1 _ (weighted_moment_mem_mono (weighted_moment_add hN int_109) (by push_cast; linarith only [step_neg_eq_sublevel, e₁, k₁])
    (by push_cast; linarith only [h_loc_19434]) fun v => by push_cast; linarith only [order v])
  have hY : (symbol p 2 (f.thr_101 0)).coeff 0 ∈ weighted_moment_submodule_1 p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o 1 (f.weighted_norm_mul_le 0) fun v => o v 3 :=
    frame_div_pow_mem (g := f.gram_form_eq_quadratic_of_sum) 3
  have hE : (symbol p 2 (f.thr_101 1)).coeff 0 ∈ weighted_moment_submodule_1 p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o 1 (f.weighted_norm_mul_le 1) fun v => o v 4 :=
    frame_div_pow_mem (g := f.gram_form_eq_quadratic_of_sum) 4
  have second : ∀ i, (symbol p 2 (f.thr_101 i)).coeff 1 ∈
      weighted_moment_submodule p (weighted_norm_mul_le r) f.gram_form_eq_quadratic_of_sum f.coordinate_growth_bound o 1 (f.weighted_norm_mul_le i) fun _ => 0 := fun i =>
    (symbol_coeff_mem_moment_submodule (p := p) (w := weighted_norm_mul_le r) (g := f.gram_form_eq_quadratic_of_sum) (m := f.coordinate_growth_bound) (o := o) (.inr (f, i))).2
  have hom' : ((e : ℝ) + 1) * f.weighted_norm_mul_le 2 = f.k * f.weighted_norm_mul_le 0 + (e + 1) * f.weighted_norm_mul_le 1 := by exact_mod_cast hom
  have rel : ∀ v, ((e : ℝ) + 1) * (o v 5 + o v 2) = f.k * o v 3 + (e + 1) * (o v 4 + o v 1) := fun v => by
    have := (hg v).rel
    rwa [hfe, Nat.cast_succ] at this
  have t₁ := degree_height_bounds_mul_1 _ (weighted_moment_mem_mono (witt_moment_coefficient_bound f hs hp e f.k hn (second 2) hY (second 0) hE (second 1) hL hM hom' rel hg)
    (by linarith only [step_neg_eq_sublevel]) (by linarith only [h_loc_19434]) fun v => by linarith only [order v])
  have t₂ := h_arg_10945 _ (weighted_moment_mem_mono (weighted_moment_add (weighted_moment_add (weighted_moment_submodule_scale (invariant_family_of_coefficient_bounds hU) 2) hN) (weighted_moment_add (invariant_family_of_coefficient_bounds hl) (invariant_family_of_coefficient_bounds hl')))
    (by push_cast; linarith only [step_neg_eq_sublevel, e₁, k₁]) (by push_cast; linarith only [h_loc_19434])
    fun v => by push_cast; linarith only [order v, exists_injective_partition_area_formula v])
  have s₀ := first_coeff_pow_mul_mem_witt_span (p := p) (k := iterated_square_bound r) (by omega) AdmissiblePolynomialFamily.rational_shadow_estimate f
    (mem_weight_filtration_of_le_6 (by rw [pp]; linarith only [step_neg_eq_sublevel, e₁, k₁]) (mul_mem_weight_filtration_add_2 h_le_1636
      (add_mem (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_arg_9425 p) dl₁) (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_arg_9705 p) h_arg_3469))))
  have s₁ := second_coeff_mul_mem_witt_span (p := p) (k := iterated_square_bound r) (by omega) AdmissiblePolynomialFamily.rational_shadow_estimate f
    (mem_weight_filtration_of_le_6 (by rw [mul_add, pp]; linarith only [step_neg_eq_sublevel, e₁, k₁]) (mul_mem_weight_filtration_add_2 h_le_1636 (pow_mem_weight_filtration_4 (mul_mem_weight_filtration_add_2 h_arg_9425 h_arg_9705) p)))
  rw [← coeff_one_mul_1 hs hp] at s₀
  rw [← coeff_zero_mul_of_nonnegative] at s₁
  have key := derivation_eval_quotient hs hp (symbol p 2 (f.thr_101 2) ^ (e + 1))
    (symbol p 2 (f.thr_101 0) ^ f.k * symbol p 2 (f.thr_101 1) ^ (e + 1)) (symbol p 2 f.top)
    (symbol p 2 f.exists_adjoin_coeffs_of_valuation_cover * symbol p 2 f.snd) e
  have unit : ((e + 1 : ℕ) : padic_matrix_set_transform p) ≠ 0 := fun h =>
    absurd (Nat.le_of_dvd e.succ_pos ((CharP.cast_eq_zero_iff (padic_matrix_set_transform p) p _).1 h)) he.not_ge
  have sum := Submodule.add_mem_sup (add_mem (nsmul_mem (add_mem t₀ t₂) (e + 1)) t₁) (sub_mem (nsmul_mem s₀ (e + 1)) s₁)
  rw [nsmul_eq_mul, nsmul_eq_mul] at sum
  rw [← hρ] at key
  rw [← Submodule.smul_mem_iff _ unit, Algebra.smul_def, map_natCast, hlead, hypersurface_of_finite_trdeg, coordinate_representation_binop _ _ _ _ key hW]
  exact sum

end w_arith.Flat.LieFactorIsomorphism.MvPolynomialHom
