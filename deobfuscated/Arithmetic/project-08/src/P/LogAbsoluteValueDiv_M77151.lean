module
public import P.WeightedFiltrationOfAbsoluteValue_M16056
public import P.StandardMonomialFamily_M01572
public import P.PartialMatrixCoeffEqZero_M60803
public import P.Place_M41316
public import P.WeightedCenteredEstimate_M11370

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1.NumberFieldPlace_2
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.Curves_1 Finset

theorem log_abs_mul {F : Type} [Field F] (w : AbsoluteValue F ℝ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (w (x * y)) = Real.log (w x) + Real.log (w y) := by
  rw [map_mul, Real.log_mul ((w.ne_zero_iff).2 hx) ((w.ne_zero_iff).2 hy)]

theorem log_absolute_value_div {F : Type} [Field F] (w : AbsoluteValue F ℝ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (w (x / y)) = Real.log (w x) - Real.log (w y) := by
  rw [map_div₀, Real.log_div ((w.ne_zero_iff).2 hx) ((w.ne_zero_iff).2 hy)]

theorem log_absolute_value_pow {F : Type} [Field F] (w : AbsoluteValue F ℝ) (x : F) (n : ℕ) :
    Real.log (w (x ^ n)) = n * Real.log (w x) := by
  rw [map_pow, Real.log_pow]

theorem exists_abs_sum_le_term {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    {A : Type} [Fintype A] [Nonempty A] (f : A → F) : ∃ b, w (∑ a, f a) ≤ w (f b) := by
  classical
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun a => w (f a)) Finset.univ_nonempty
  refine ⟨b, ?_⟩
  have key : ∀ t : Finset A, w (∑ a ∈ t, f a) ≤ w (f b) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      rw [Finset.sum_insert hi]
      exact (hw _ _).trans (max_le (hb i (Finset.mem_univ i)) ih)
  exact key Finset.univ

theorem polynomial_projection_bound {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) {A : Type}
    [Fintype A] [Nonempty A] (commuting_span_involution_bound : F) (bounded_polynomial_projection vec : A → F) (m : ℕ) (P μ : ℝ) (hμ : 0 ≤ μ)
    (hc : ∀ b, w (commuting_span_involution_bound * bounded_polynomial_projection b ^ m) ≤ P) (weierstrass_root_parameters : ∀ b, w (vec b) ≤ μ) :
    w (commuting_span_involution_bound * (∑ b, bounded_polynomial_projection b * vec b) ^ m) ≤ P * μ ^ m := by
  obtain ⟨b, hb⟩ := exists_abs_sum_le_term w hw fun b => bounded_polynomial_projection b * vec b
  have h1 : w (∑ b, bounded_polynomial_projection b * vec b) ≤ w (bounded_polynomial_projection b) * μ :=
    hb.trans (by rw [map_mul]; exact mul_le_mul_of_nonneg_left (weierstrass_root_parameters b) (by positivity))
  calc w (commuting_span_involution_bound * (∑ b, bounded_polynomial_projection b * vec b) ^ m) = w commuting_span_involution_bound * w (∑ b, bounded_polynomial_projection b * vec b) ^ m := by rw [map_mul, map_pow]
    _ ≤ w commuting_span_involution_bound * (w (bounded_polynomial_projection b) * μ) ^ m := by gcongr
    _ = w (commuting_span_involution_bound * bounded_polynomial_projection b ^ m) * μ ^ m := by rw [map_mul, map_pow, mul_pow, mul_assoc]
    _ ≤ P * μ ^ m := by gcongr; exact hc b

theorem projection_le_exp {F : Type} [Field F] (w : AbsoluteValue F ℝ) {commuting_span_involution_bound x : F} (hc : commuting_span_involution_bound ≠ 0) {m : ℕ}
    (hm : 0 < m) {P R : ℝ} (h : w (commuting_span_involution_bound * x ^ m) ≤ P) (hPR : Real.log P ≤ R) :
    w x ≤ Real.exp ((R - Real.log (w commuting_span_involution_bound)) / m) := by
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact (Real.exp_pos _).le
  have hpos : 0 < w (commuting_span_involution_bound * x ^ m) := (AbsoluteValue.pos_iff w).2 (mul_ne_zero hc (pow_ne_zero _ hx))
  have hl := (Real.log_le_log hpos h).trans hPR
  rw [log_abs_mul w hc (pow_ne_zero _ hx), log_absolute_value_pow] at hl
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Real.exp_log ((AbsoluteValue.pos_iff w).2 hx)]
  refine Real.exp_le_exp.2 ?_
  rw [le_div_iff₀ hm']
  linarith

theorem absolute_value_ratio_bound {F : Type} [Field F] (w : AbsoluteValue F ℝ) {s q h_arg_12972 h_arg_1815 h_arg_550 h_arg_3004 : F} {lam : ℝ}
    (hs : s = q * (h_arg_12972 / h_arg_1815 / (h_arg_550 / h_arg_3004)) / h_arg_550) (hs0 : s ≠ 0) (h_integrable_63 : h_arg_12972 ≠ 0) (h_loc_4324 : h_arg_1815 ≠ 0) (h_loc_20358 : h_arg_550 ≠ 0)
    (h_loc_11034 : h_arg_3004 ≠ 0) (hq : w q ≤ Real.exp lam) :
    Real.log (w s) ≤ lam + Real.log (w h_arg_12972) - Real.log (w h_arg_1815) - 2 * Real.log (w h_arg_550) + Real.log (w h_arg_3004) := by
  have tan_101 : q ≠ 0 := by rintro rfl; simp at hs; exact hs0 hs
  have hlq : Real.log (w q) ≤ lam := by
    rw [← Real.log_exp lam]; exact Real.log_le_log ((AbsoluteValue.pos_iff w).2 tan_101) hq
  rw [hs, log_absolute_value_div w (by positivity) h_loc_20358, log_abs_mul w tan_101 (by positivity), log_absolute_value_div w (by positivity)
    (by positivity), log_absolute_value_div w h_integrable_63 h_loc_4324, log_absolute_value_div w h_loc_20358 h_loc_11034]
  linarith

theorem log_scale_parameter_bound {F : Type} [Field F] (w : AbsoluteValue F ℝ)
    (h_loc_2470 : w_arith.tower_pairing_criterion.finite_feature_condition.nonarchimedean_weighted_minor_bound) (hw : IsNonarchimedean w) {A : Type} [Fintype A]
    (σ σ' α β : A → F) {s infinite_place_bounds_1 κ₁ d : F} {lam ε₀ ε₁ : ℝ}
    (hs : s = infinite_place_bounds_1 / κ₁ * ((∑ a, α a * σ a) * (∑ b, β b * σ' b) - (∑ b, β b * σ b) * (∑ a, α a * σ' a)) / d ^ 3)
    (hs0 : s ≠ 0) (h_ne_zero_697 : infinite_place_bounds_1 ≠ 0) (hκ₁ : κ₁ ≠ 0) (hd : d ≠ 0)
    (hW : ∀ a b, w (σ a * σ' b - σ' a * σ b) ≤ Real.exp lam ^ 3) (hα : ∀ a, w (α a) ≤ Real.exp ε₀)
    (hβ : ∀ b, w (β b) ≤ Real.exp ε₁) :
    Real.log (w s) ≤ Real.log (w infinite_place_bounds_1) - Real.log (w κ₁) + ε₀ + ε₁ + 3 * lam - 3 * Real.log (w d) := by
  set directional_polynomial_function_condition := (∑ a, α a * σ a) * (∑ b, β b * σ' b) - (∑ b, β b * σ b) * (∑ a, α a * σ' a)
  have h_ne_zero_699 : directional_polynomial_function_condition ≠ 0 := by rintro h; rw [h] at hs; simp at hs; exact hs0 hs
  have valuation_polynomial_data := h_loc_2470 F w hw A σ σ' α β (Real.exp lam ^ 3) (Real.exp ε₀) (Real.exp ε₁) (by positivity)
    (by positivity) (by positivity) hW hα hβ
  have exh_100 : Real.log (w directional_polynomial_function_condition) ≤ ε₀ + ε₁ + 3 * lam := by
    have := Real.log_le_log ((AbsoluteValue.pos_iff w).2 h_ne_zero_699) valuation_polynomial_data
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp, Real.log_exp, Real.log_exp] at this
  rw [hs, log_absolute_value_div w (by positivity) (pow_ne_zero _ hd), log_abs_mul w (div_ne_zero h_ne_zero_697 hκ₁) h_ne_zero_699,
    log_absolute_value_div w h_ne_zero_697 hκ₁, log_absolute_value_pow]
  push_cast
  linarith

theorem exists_common_finite_support_2 {F : Type} [Field F] [NumberField F]
    (hpf : w_arith.quadratic_field_conjugate_height_bound.Frame.Local_1.polynomial_extension_conclusion) (X : Finset F) {ι : Type} [Finite ι]
    (ν : ι → FinitePlace F → ℝ) (hν : ∀ i, (Function.mulSupport (ν i)).Finite) :
    ∃ T : Finset (FinitePlace F), (∀ x ∈ X, x ≠ 0 → ∀ w : FinitePlace F, Real.log (w x) ≠ 0 → w ∈ T) ∧
      ∀ i w, ν i w ≠ 1 → w ∈ T := by
  classical
  have h1 : (⋃ x ∈ X.filter (· ≠ 0), Function.support fun w : FinitePlace F => Real.log (w x)).Finite :=
    Set.Finite.biUnion (X.filter (· ≠ 0)).finite_toSet fun x hx =>
      (hpf F x (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2).1
  have h2 : (⋃ i, Function.mulSupport (ν i)).Finite := Set.finite_iUnion hν
  refine ⟨(h1.union h2).toFinset, fun x hx h0 w hw => ?_, fun i w hw => ?_⟩
  · rw [Set.Finite.mem_toFinset]
    left
    simp only [Set.mem_iUnion]
    exact ⟨x, Finset.mem_filter.2 ⟨hx, h0⟩, hw⟩
  · rw [Set.Finite.mem_toFinset]
    right
    exact Set.mem_iUnion.2 ⟨i, hw⟩

theorem log_min_eq_min_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (min x y) = min (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (Real.log_le_log hx h)]
  · rw [min_eq_right h, min_eq_right (Real.log_le_log hy h)]

theorem log_max_eq_max_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (max x y) = max (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log hx h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hy h)]

theorem log_quotient_product {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (wed_100 : 0 < v) :
    Real.log (x * y⁻¹ * u⁻¹ * v) = Real.log x - Real.log y - Real.log u + Real.log v := by
  rw [Real.log_mul (by positivity) wed_100.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul hx.ne' (by positivity), Real.log_inv, Real.log_inv]
  ring

theorem finite_place_nat_cast_le_one_8 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (FinitePlace.add_le w _ _).trans (max_le ih (by simp))

theorem infinite_place_nat_cast_8 {F : Type} [Field F] (v : InfinitePlace F) (n : ℕ) :
    v (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]


theorem log_weighted_product {A : Type} [Fintype A] (μ : A → ℝ) (e : A → ℕ) (h_inj_24 ν x : ℝ) (m : ℕ)
    (hμ : ∀ b, 0 < μ b) (h_loc_12518 : 0 < h_inj_24) (hν : 0 < ν) :
    Real.log ((∏ b, μ b ^ e b) * h_inj_24 ^ m * ν ^ x) =
      ∑ b, (e b : ℝ) * Real.log (μ b) + m * Real.log h_inj_24 + x * Real.log ν := by
  have hp : (∏ b, μ b ^ e b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hμ b).ne'
  rw [Real.log_mul (mul_ne_zero hp (pow_ne_zero _ h_loc_12518.ne')) (Real.rpow_pos_of_pos hν _).ne',
    Real.log_mul hp (pow_ne_zero _ h_loc_12518.ne'), Real.log_prod (fun b _ => pow_ne_zero _ (hμ b).ne'),
    Real.log_rpow hν, Real.log_pow]
  simp only [Real.log_pow]

theorem valuation_error_estimate {valuation_intertwining_error_le g₂ E h_loc_19327 lo ρ h_arg_8690 U Q : ℝ} (h_loc_10337 : 0 ≤ valuation_intertwining_error_le) (hg : 0 ≤ g₂) (hE : 0 ≤ E)
    (hle_130 : 0 ≤ lo) (hlo : lo ≤ h_loc_19327) (h_lt_505 : 0 ≤ ρ) (hρ : ρ ≤ h_loc_19327) (h_le_7985 : 0 ≤ h_arg_8690) (h_mem_1149 : h_arg_8690 ≤ h_loc_19327)
    (hU : U = 2 * E + (2 * valuation_intertwining_error_le + 1) * lo) (hQ : Q = ρ + g₂ * U + h_arg_8690) :
    2 * Q + 2 * U ≤ 100 * (1 + g₂) * (valuation_intertwining_error_le + 1) * (E + h_loc_19327) ∧
      8 * (Q + U) + U ≤ 100 * (1 + g₂) * (valuation_intertwining_error_le + 1) * (E + h_loc_19327) := by
  have h_lt_325 : 0 ≤ h_loc_19327 := hle_130.trans hlo
  have h_loc_10578 : 0 ≤ U := by rw [hU]; positivity
  have dedekind_valuation : U ≤ (2 * valuation_intertwining_error_le + 2) * (E + h_loc_19327) := by
    rw [hU]; nlinarith [mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 2 * valuation_intertwining_error_le + 1)]
  have hgU := mul_le_mul_of_nonneg_left dedekind_valuation hg
  have h_ne_zero_368 : 0 ≤ Q := by rw [hQ]; positivity
  have h1 := mul_nonneg h_loc_10337 hE
  have h2 := mul_nonneg h_loc_10337 h_lt_325
  have h3 := mul_nonneg hg hE
  have h4 := mul_nonneg hg h_lt_325
  have h5 := mul_nonneg (mul_nonneg hg h_loc_10337) hE
  have abv_100 := mul_nonneg (mul_nonneg hg h_loc_10337) h_lt_325
  have h_loc_3471 : 8 * (Q + U) + U ≤ 100 * (1 + g₂) * (valuation_intertwining_error_le + 1) * (E + h_loc_19327) := by
    rw [hQ]; nlinarith
  exact ⟨by linarith, h_loc_3471⟩

open w_arith.tower_pairing_criterion.finite_feature_condition.NumberFieldAbsoluteValue_1 in
theorem tangent_minor_specialization {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : Med_100 F K} {M : Type}
    [DecidableEq M] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (j : 𝓑.sta_100 ↪ M) (o : M) (a₀ a₁ : 𝓑.sta_100) (i : M)
    (z : FieldValuedPoint P.L F) (hr0 : tangent_minor_cross_identity P j o a₀ a₁ i ≠ 0)
    (m1 : P.pd (.inr i) (tangent_minor_cross_identity P j o a₀ a₁ i) / tangent_minor_cross_identity P j o a₀ a₁ i ∈ z.A) (dot_product_singleton_words : tangent_minor_cross_identity P j o a₀ a₁ i ∈ z.A)
    (d0 : dual_number_eval_1 P j a₀ i ∈ z.A) (ad_cube_apply_eq_ad_apply : (dual_number_eval_1 P j a₀ i)⁻¹ ∈ z.A)
    (h_loc_306 : z.val (tangent_minor_cross_identity P j o a₀ a₁ i) = z.val (dual_number_eval_1 P j a₁ i) * (z.val (dual_number_eval_1 P j a₁ o))⁻¹ *
      (z.val (dual_number_eval_1 P j a₀ i))⁻¹ * z.val (dual_number_eval_1 P j a₀ o)) :
    z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i) =
      z.val (P.pd (.inr i) (tangent_minor_cross_identity P j o a₀ a₁ i) / tangent_minor_cross_identity P j o a₀ a₁ i) *
        (z.val (dual_number_eval_1 P j a₁ i) / z.val (dual_number_eval_1 P j a₁ o) /
          (z.val (dual_number_eval_1 P j a₀ i) / z.val (dual_number_eval_1 P j a₀ o))) / z.val (dual_number_eval_1 P j a₀ i) := by
  have hsl' : finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i = P.pd (.inr i) (tangent_minor_cross_identity P j o a₀ a₁ i) / tangent_minor_cross_identity P j o a₀ a₁ i *
      tangent_minor_cross_identity P j o a₀ a₁ i * (dual_number_eval_1 P j a₀ i)⁻¹ := by
    rw [div_mul_cancel₀ _ hr0, ← div_eq_mul_inv]
    rfl
  rw [hsl', residue_congr_mul z (z.A.mul_mem m1 dot_product_singleton_words) ad_cube_apply_eq_ad_apply, residue_congr_mul z m1 dot_product_singleton_words, map_inv_of_mem z d0 ad_cube_apply_eq_ad_apply, h_loc_306]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

open w_arith.tower_pairing_criterion.finite_feature_condition.NumberFieldAbsoluteValue_1 w_arith.tower_pairing_criterion.finite_feature_condition.FiniteMatrixSums_4 in
theorem tangent_minor_outside_range {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : Med_100 F K} {M : Type}
    [DecidableEq M] (P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ M)) (j : 𝓑.sta_100 ↪ M) {o i : M} (a₀ a₁ : 𝓑.sta_100)
    (z : FieldValuedPoint P.L F) (hi : i ∉ Set.range j) (h_loc_3846 : o ≠ i)
    (d0 : dual_number_eval_1 P j a₀ i ∈ z.A) (h_loc_19278 : (dual_number_eval_1 P j a₀ i)⁻¹ ∈ z.A) (d1 : dual_number_eval_1 P j a₁ i ∈ z.A)
    (e0 : dual_number_eval_1 P j a₀ o ∈ z.A) (e1 : dual_number_eval_1 P j a₁ o ∈ z.A) (h_loc_19995 : (dual_number_eval_1 P j a₁ o)⁻¹ ∈ z.A)
    (hdc : ∀ a b, complex_matrix_coefficient P j a b ∈ z.A)
    (weierstrass_root_parameters : ∀ b, exi_110 P (.inr i) b ∈ z.A ∧ P.x (.inr i) (𝓑.D (𝓑.s b)) ∈ z.A)
    (h_loc_20358 : dual_number_eval_1 P j a₀ i ≠ 0) (h_loc_11034 : dual_number_eval_1 P j a₀ o ≠ 0) (h_loc_4324 : dual_number_eval_1 P j a₁ o ≠ 0) :
    z.val (finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i) = z.val (dual_number_eval_1 P j a₀ o) / z.val (dual_number_eval_1 P j a₁ o) *
      ((∑ b, z.val (complex_matrix_coefficient P j a₀ b) * z.val (exi_110 P (.inr i) b)) *
          (∑ b, z.val (complex_matrix_coefficient P j a₁ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b)))) -
        (∑ b, z.val (complex_matrix_coefficient P j a₁ b) * z.val (exi_110 P (.inr i) b)) *
          (∑ b, z.val (complex_matrix_coefficient P j a₀ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))))) /
      z.val (dual_number_eval_1 P j a₀ i) ^ 3 := by
  have h_loc_10262 : ∀ a, z.val (dual_number_eval_1 P j a i) =
      ∑ b, z.val (complex_matrix_coefficient P j a b) * z.val (exi_110 P (.inr i) b) := fun a => by
    unfold dual_number_eval_1
    rw [place_val_linear_combination z _ _ (fun b _ => z.A.mul_mem (hdc a b) (weierstrass_root_parameters b).1)]
    exact Finset.sum_congr rfl fun b _ => residue_congr_mul z (hdc a b) (weierstrass_root_parameters b).1
  have h_mem_262 : ∀ a, (∑ b, complex_matrix_coefficient P j a b * P.x (.inr i) (𝓑.D (𝓑.s b))) ∈ z.A := fun a =>
    z.A.sum_mem fun b _ => z.A.mul_mem (hdc a b) (weierstrass_root_parameters b).2
  have h_loc_21396 : ∀ a, z.val (∑ b, complex_matrix_coefficient P j a b * P.x (.inr i) (𝓑.D (𝓑.s b))) =
      ∑ b, z.val (complex_matrix_coefficient P j a b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) := fun a => by
    rw [place_val_linear_combination z _ _ (fun b _ => z.A.mul_mem (hdc a b) (weierstrass_root_parameters b).2)]
    exact Finset.sum_congr rfl fun b _ => residue_congr_mul z (hdc a b) (weierstrass_root_parameters b).2
  have h_loc_8821 := fiber_sum_eq_coordinate P j a₀ a₁ hi h_loc_3846 h_loc_20358 h_loc_11034 h_loc_4324
  rw [dual_eval_eq_sum_coordinates P j hi, dual_eval_eq_sum_coordinates P j hi] at h_loc_8821
  set W : P.L := dual_number_eval_1 P j a₀ i * (∑ b, complex_matrix_coefficient P j a₁ b * P.x (.inr i) (𝓑.D (𝓑.s b))) -
    dual_number_eval_1 P j a₁ i * (∑ b, complex_matrix_coefficient P j a₀ b * P.x (.inr i) (𝓑.D (𝓑.s b))) with h_loc_14994
  have mem_sup_multiples_iff : W ∈ z.A := z.A.sub_mem (z.A.mul_mem d0 (h_mem_262 a₁)) (z.A.mul_mem d1 (h_mem_262 a₀))
  have h_loc_3366 : z.val W = (∑ b, z.val (complex_matrix_coefficient P j a₀ b) * z.val (exi_110 P (.inr i) b)) *
        (∑ b, z.val (complex_matrix_coefficient P j a₁ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b)))) -
      (∑ b, z.val (complex_matrix_coefficient P j a₁ b) * z.val (exi_110 P (.inr i) b)) *
        (∑ b, z.val (complex_matrix_coefficient P j a₀ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b)))) := by
    rw [h_loc_14994, val_sub_1 z (z.A.mul_mem d0 (h_mem_262 a₁)) (z.A.mul_mem d1 (h_mem_262 a₀)),
      residue_congr_mul z d0 (h_mem_262 a₁), residue_congr_mul z d1 (h_mem_262 a₀), h_loc_10262, h_loc_10262, h_loc_21396, h_loc_21396]
  have hsl' : finsum_over_fiber_eq_base_add_ite P j o a₀ a₁ i = dual_number_eval_1 P j a₀ o * (dual_number_eval_1 P j a₁ o)⁻¹ * W *
      (dual_number_eval_1 P j a₀ i)⁻¹ ^ 3 := by
    rw [h_loc_8821]
    simp only [div_eq_mul_inv, inv_pow]
  rw [hsl', residue_congr_mul z (z.A.mul_mem (z.A.mul_mem e0 h_loc_19995) mem_sup_multiples_iff) (z.A.pow_mem h_loc_19278 3),
    residue_congr_mul z (z.A.mul_mem e0 h_loc_19995) mem_sup_multiples_iff, residue_congr_mul z e0 h_loc_19995, map_inv_of_mem z e1 h_loc_19995, valuation_bound_of_curve_expansion z h_loc_19278,
    map_inv_of_mem z d0 h_loc_19278, h_loc_3366]
  simp only [div_eq_mul_inv, inv_pow]

end Corollaries_1.Curves_1.NumberFieldPlace_2
