import P.ExistsSpanEqPrimePowMul_M40474
import P.ExistsBoundedPrincipalMultiple_M35350
import P.NumberFieldDegreeConditionHolds_M52525
import P.NumberFieldPolynomialRelationHolds_M31113
import P.ModularSizeMulLe_M89165

noncomputable section
namespace w_arith.Flat
namespace ideal_field_finiteness
open NumberField IsDedekindDomain Module MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1
open w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1 (number_field_height_constant_1)
open scoped nonZeroDivisors

variable {F : Type} [Field F] [NumberField F]

theorem exists_small_ideal_element (hB : integral_basis_linear_independence_condition) (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    ∃ (u : 𝓞 F) (m : Ideal (𝓞 F)), u ≠ 0 ∧ Ideal.span {u} = I * m ∧
      (∀ w : InfinitePlace F, house (u : F) ≤ 3 * w (u : F)) ∧
      lie_hom_of_commutator u ≤ number_field_height_constant_1 F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F ∧ 0 < Ideal.absNorm m ∧
      Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * number_field_height_constant_1 F := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 2 ≤ degree_exponential_bound F := (w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_degree_condition_holds_2 F).2.1
  have h_le_2447 : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  have hN : (0 : ℝ) < Ideal.absNorm I := Nat.cast_pos.2 h_le_2447
  have hN1 : (1 : ℝ) ≤ Ideal.absNorm I := Nat.one_le_cast.2 h_le_2447
  set t : ℝ := (Ideal.absNorm I : ℝ) ^ ((1 : ℝ) / finrank ℚ F) with h_arg_6956
  have ht : 0 < t := Real.rpow_pos_of_pos hN _
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := Real.one_le_rpow hN1 (by positivity)
  have htd : t ^ finrank ℚ F = Ideal.absNorm I := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le, one_div_mul_cancel hd.ne', Real.rpow_one]
  obtain ⟨v, h_mem_1099, hw⟩ := hB F (I : FractionalIdeal (𝓞 F)⁰ F) (fun _ => t)
    (FractionalIdeal.coeIdeal_ne_zero.2 hI) (fun _ => ht) (by
      rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, htd]; simp)
  obtain ⟨u, h_mem_1432, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 h_mem_1099
  have hw1 : ∀ w : InfinitePlace F, 1 ≤ w (u : F) := fun w =>
    le_trans (by nlinarith) (hw w).1
  have hu0 : u ≠ 0 := by
    rintro rfl
    have := hw1 (Classical.arbitrary _)
    norm_num at this
  have height_linear_forms_le : ∀ w : InfinitePlace F, w (u : F) ≤ 3 * degree_exponential_bound F * t := fun w => (hw w).2
  have hB1 : 1 ≤ 3 * degree_exponential_bound F * t := by nlinarith
  have h_le_2791 : Real.log (3 * degree_exponential_bound F * t) = number_field_height_constant_1 F + Real.log (Ideal.absNorm I : ℝ) / finrank ℚ F := by
    rw [Real.log_mul (by positivity) ht.ne', h_arg_6956, Real.log_rpow hN, w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_height_constant_1]
    ring
  have hh : house (u : F) ≤ 3 * degree_exponential_bound F * t := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (u : F)) φ = φ (u : F) := by simp
    rw [e1]
    have := height_linear_forms_le (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at this
  have commuting_matrix_polynomial_relation : Ideal.span {u} ≤ I := (Ideal.span_singleton_le_iff_mem _).2 h_mem_1432
  obtain ⟨m, hm⟩ := Ideal.dvd_iff_le.2 commuting_matrix_polynomial_relation
  have valuation_polynomial_data : Ideal.span {u} ≠ ⊥ := by rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hmb : m ≠ ⊥ := by
    rintro rfl
    exact valuation_polynomial_data (by rw [hm, Ideal.mul_bot])
  have h_loc_4948 : 0 < Ideal.absNorm m := Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff])
  refine ⟨u, m, hu0, hm, fun w => ?_, h_le_2791 ▸ w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.arithmetic_polynomial_bound_7.log_height_le_log_of_place_bound u hB1 height_linear_forms_le, h_loc_4948, ?_⟩
  · have := (hw w).1
    nlinarith
  have hnorm := w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.arithmetic_polynomial_bound_7.abs_norm_span_singleton_le_pow u height_linear_forms_le
  rw [hm, map_mul, Nat.cast_mul, mul_pow, htd] at hnorm
  have hm' : (Ideal.absNorm m : ℝ) ≤ (3 * degree_exponential_bound F) ^ finrank ℚ F := by
    rw [mul_comm] at hnorm
    exact le_of_mul_le_mul_right (by linarith) hN
  calc Real.log (Ideal.absNorm m : ℝ) ≤ Real.log ((3 * degree_exponential_bound F) ^ finrank ℚ F) :=
        Real.log_le_log (Nat.cast_pos.2 h_loc_4948) hm'
    _ = finrank ℚ F * number_field_height_constant_1 F := by rw [Real.log_pow, w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_height_constant_1]

theorem log_abs_norm_span_eq_neg_sum (x : 𝓞 F) (hx : x ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) = finrank ℚ F * log_residue_norm x := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs]
  exact w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.shifted_number_field_polynomial_relation.log_norm_eq_finrank_mul_log_residue_norm x hx

theorem abs_norm_span_pair_pos (x : 𝓞 F) (hx : x ≠ 0) : (0 : ℝ) < Ideal.absNorm (Ideal.span {x}) := by
  refine Nat.cast_pos.2 (Nat.pos_of_ne_zero ?_)
  rw [ne_eq, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  exact hx

theorem log_norm_ideal_product (S : Finset (HeightOneSpectrum (𝓞 F))) (e : HeightOneSpectrum (𝓞 F) → ℕ) {Δ Θ : 𝓞 F}
    (hΔ : Δ ≠ 0) (hΘ : Θ ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S, w.asIdeal ^ e w)) : ℝ) =
      finrank ℚ F * log_residue_norm Δ + (finrank ℚ F * log_residue_norm Θ + ∑ w ∈ S, (e w : ℝ) * paired_integrals_eq_diagonal w) := by
  have hw : ∀ w : HeightOneSpectrum (𝓞 F), (0 : ℝ) < Ideal.absNorm w.asIdeal := fun w =>
    Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rw [ne_eq, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot))
  have hP : (Ideal.absNorm (∏ w ∈ S, w.asIdeal ^ e w) : ℝ) = ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) ^ e w := by
    rw [map_prod, Nat.cast_prod]
    exact Finset.prod_congr rfl fun w _ => by rw [map_pow, Nat.cast_pow]
  have h_lt_117 : (0 : ℝ) < ∏ w ∈ S, (Ideal.absNorm w.asIdeal : ℝ) ^ e w :=
    Finset.prod_pos fun w _ => pow_pos (hw w) _
  rw [map_mul, map_mul, Nat.cast_mul, Nat.cast_mul, hP,
    Real.log_mul (abs_norm_span_pair_pos Δ hΔ).ne' (mul_pos (abs_norm_span_pair_pos Θ hΘ) h_lt_117).ne',
    Real.log_mul (abs_norm_span_pair_pos Θ hΘ).ne' h_lt_117.ne', log_abs_norm_span_eq_neg_sum Δ hΔ, log_abs_norm_span_eq_neg_sum Θ hΘ,
    Real.log_prod (fun w _ => (pow_pos (hw w) _).ne')]
  congr 2
  exact Finset.sum_congr rfl fun w _ => by rw [Real.log_pow]; rfl

theorem exists_bounded_normalizing_exponents {n k : ℕ} {ι κ Φ Ψ : Type} (c : SeparatingFormFamily F n k ι κ Φ Ψ) :
    ∃ (e : HeightOneSpectrum (𝓞 F) → ℕ) (S' : Finset (HeightOneSpectrum (𝓞 F))),
      (∀ v, e v = c.up v - valuation_pow_degree_le_of_total_degree_le v (aeval c.z (c.Λ (c.fin v)))) ∧ S' = c.S.filter (fun v => 0 < e v) :=
  ⟨_, _, fun _ => rfl, rfl⟩

end ideal_field_finiteness

open NumberField IsDedekindDomain Module MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1
open w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1 (number_field_height_constant_1)

open ideal_field_finiteness in
theorem ideal_field_finiteness_1 : ideal_field_finiteness := by
  intro hB hR F _ _ ι κ Φ Ψ _ n k c Δ Θ hΔ hΘ hθ height_ratio_le
  classical
  have hC := w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_degree_condition_holds_2 F
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 2 ≤ degree_exponential_bound F := hC.2.1
  have nonvanishing_on_closed_ball_of_frequently : 0 ≤ number_field_height_constant_1 F := by
    unfold w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_height_constant_1; exact Real.log_nonneg (by linarith)
  have h_le_3958 : 0 ≤ lie_hom_of_commutator Δ := Real.log_nonneg (le_max_left _ _)
  have h_le_327 : number_field_height_constant_1 F + lie_hom_of_commutator Δ ≤ c.θ / 4 := by
    unfold w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_height_constant_1; linarith
  have h_ne_zero_1249 : 0 ≤ c.θ := by linarith
  have hΛ : ∀ f, aeval c.z (c.Λ f) ≠ 0 := fun f => (c.lead f).2.1
  have h_loc_18941 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ paired_integrals_eq_diagonal v := fun v => Real.log_natCast_nonneg _
  obtain ⟨e, S', he, hS'⟩ := exists_bounded_normalizing_exponents c
  have h_subset_6 : S' ⊆ c.S := hS' ▸ Finset.filter_subset _ _
  have hε : ∀ v ∈ S', ∃ ε : 𝓞 F, 1 - ε ∈ v.asIdeal ^ e v ∧ (∀ w ∈ S', w ≠ v → ε ∈ w.asIdeal ^ e w) ∧
      ∀ y ∈ v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {aeval c.z (c.Λ (c.fin v))}) + e v),
        ε * y ∈ Ideal.span {aeval c.z (c.Λ (c.fin v))} * ∏ w ∈ S', w.asIdeal ^ e w :=
    fun v wed_100 => exists_prime_power_separator_1 S' e wed_100 (hΛ _)
  choose! ε congruent_one_pow hε2 h_le_1798 using hε
  have hP1 : 1 - ∑ v ∈ S', ε v ∈ ∏ w ∈ S', w.asIdeal ^ e w := one_sub_sum_mem_prime_powers S' e ε congruent_one_pow hε2
  have hP0 : (∏ w ∈ S', w.asIdeal ^ e w) ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact Finset.prod_ne_zero_iff.2 fun w _ => pow_ne_zero _ (by rw [Ideal.zero_eq_bot]; exact w.ne_bot)
  have h_loc_22273 : ∀ x : 𝓞 F, x ≠ 0 → Ideal.span {x} ≠ ⊥ := fun x hx => by
    rwa [ne_eq, Ideal.span_singleton_eq_bot]
  have hI₁ : Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w) ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot] at hP0 ⊢
    refine mul_ne_zero ?_ (mul_ne_zero ?_ hP0)
    · rw [Ideal.zero_eq_bot]; exact h_loc_22273 Δ hΔ
    · rw [Ideal.zero_eq_bot]; exact h_loc_22273 Θ hΘ
  obtain ⟨U, m, h_loc_10578, h_loc_6669, h_arg_12694, h_arg_13891, hm0, _⟩ := exists_small_ideal_element hB _ hI₁
  have hm : m ≠ ⊥ := by
    intro h; rw [h, Ideal.absNorm_bot] at hm0; exact lt_irrefl _ hm0
  have hI₂ : Ideal.span {Δ} ^ 2 * m ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot] at hm ⊢
    refine mul_ne_zero (pow_ne_zero _ ?_) hm
    rw [Ideal.zero_eq_bot]; exact h_loc_22273 Δ hΔ
  obtain ⟨M, m₂, first_period_eq, h_monic_27, _, h_arg_11780, _, _⟩ := exists_small_ideal_element hB _ hI₂
  have h_mem_905 : M ∈ Ideal.span {Δ} ^ 2 * m :=
    (Ideal.span_singleton_le_iff_mem _).1 (h_monic_27 ▸ Ideal.mul_le_left)
  have h_mem_1572 : U ∈ Ideal.span {Δ} :=
    (Ideal.span_singleton_le_iff_mem _).1 (h_loc_6669 ▸ (Ideal.mul_le_left.trans Ideal.mul_le_left))
  have h_loc_15638 : Δ ∣ U := Ideal.mem_span_singleton.1 h_mem_1572
  have h_loc_19723 : Δ ∣ M := Ideal.mem_span_singleton.1 ((Ideal.mul_le_left.trans (Ideal.pow_le_self two_ne_zero)) h_mem_905)
  have h_loc_21888 := log_norm_ideal_product S' e hΔ hΘ
  have h_loc_7590 := w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_polynomial_relation_holds F Δ Δ hΔ hΔ
  have h_loc_17062 := w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_polynomial_relation_holds F Θ Θ hΘ hΘ
  have h_mem_317 : Real.log (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) : ℝ) ≤
      finrank ℚ F * log_residue_norm U := by
    have hsplit : (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w) * m) : ℝ) =
        Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) * Ideal.absNorm m := by
      rw [map_mul Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) m, Nat.cast_mul]
    rw [← log_abs_norm_span_eq_neg_sum U h_loc_10578, h_loc_6669, hsplit,
      Real.log_mul (Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rwa [ne_eq, Ideal.absNorm_eq_zero_iff]))).ne'
        (Nat.cast_pos.2 hm0).ne']
    linarith [Real.log_natCast_nonneg (Ideal.absNorm m)]
  have h_mem_478 : ∑ w ∈ S', (e w : ℝ) * paired_integrals_eq_diagonal w ≤ finrank ℚ F * (k ^ 3 * c.θ) := by
    have h1 : ∑ w ∈ S', (e w : ℝ) * paired_integrals_eq_diagonal w ≤ ∑ w ∈ c.S, (c.up w : ℝ) * paired_integrals_eq_diagonal w := by
      refine (Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_right ?_ (h_loc_18941 w)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg h_subset_6 fun w _ _ => mul_nonneg (Nat.cast_nonneg _) (h_loc_18941 w))
      rw [he w]; exact_mod_cast Nat.sub_le _ _
    have h2 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * |c.V v| :=
      Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _)
    linarith [c.bounded]
  have h_le_1354 : log_residue_norm Δ ≤ lie_hom_of_commutator Δ := h_loc_7590.2.1
  refine ⟨U, M, h_loc_10578, first_period_eq, h_loc_15638, h_loc_19723, ?_, h_arg_12694, ?_, ?_, fun x => ?_⟩
  ·
    have h1 : Real.log (Ideal.absNorm (Ideal.span {Δ} ^ 2 * m) : ℝ) ≤ 2 * (finrank ℚ F * lie_hom_of_commutator Δ) + finrank ℚ F * number_field_height_constant_1 F := by
      rw [map_mul, map_pow, Nat.cast_mul, Nat.cast_pow, Real.log_mul (pow_pos (abs_norm_span_pair_pos Δ hΔ) 2).ne'
        (Nat.cast_pos.2 hm0).ne', Real.log_pow, log_abs_norm_span_eq_neg_sum Δ hΔ]
      push_cast
      nlinarith [(by assumption : Real.log (Ideal.absNorm m : ℝ) ≤ finrank ℚ F * number_field_height_constant_1 F)]
    have h2 : Real.log (Ideal.absNorm (Ideal.span {Δ} ^ 2 * m) : ℝ) / finrank ℚ F ≤ 2 * lie_hom_of_commutator Δ + number_field_height_constant_1 F := by
      rw [div_le_iff₀ hd]; linarith
    linarith
  ·
    have h1 : Real.log (Ideal.absNorm (Ideal.span {Δ} * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w)) : ℝ) /
        finrank ℚ F ≤ lie_hom_of_commutator Δ + log_residue_norm Θ + k ^ 3 * c.θ := by
      rw [div_le_iff₀ hd, h_loc_21888]; nlinarith
    nlinarith
  ·
    have h1 : ∑ v ∈ c.S, ((c.up v : ℝ) - valuation_pow_degree_le_of_total_degree_le v (aeval c.z (c.Λ (c.fin v)))) * paired_integrals_eq_diagonal v ≤
        ∑ w ∈ S', (e w : ℝ) * paired_integrals_eq_diagonal w := by
      rw [hS', Finset.sum_filter_of_ne (fun v _ h => Nat.pos_of_ne_zero fun h0 => h (by rw [h0]; simp))]
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right ?_ (h_loc_18941 v)
      rw [he v, sub_le_iff_le_add]
      exact_mod_cast le_tsub_add
    nlinarith [h_loc_7590.1]
  ·
    have h_exists_23 : ∀ f, ∃ θ' : 𝓞 F, Θ = aeval c.z (c.Λ f) * θ' := fun f =>
      (Finset.dvd_prod_of_mem (fun g => aeval c.z (c.Λ g)) (Finset.mem_univ f)).trans height_ratio_le
    choose θ' h_loc_10794 using h_exists_23
    have hlo_102 : Ideal.span {Δ * U} = (Ideal.span {Δ} ^ 2 * m) * (Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w) := by
      rw [← Ideal.span_singleton_mul_span_singleton, h_loc_6669]; ring
    have h_mem_1970 : ∀ y ∈ Ideal.span {Θ} * ∏ w ∈ S', w.asIdeal ^ e w, Δ * U ∣ M * y := fun y hy => by
      rw [← Ideal.mem_span_singleton, hlo_102]; exact Ideal.mul_mem_mul h_mem_905 hy
    have h0 : Δ * U ∣ M * Θ * x * (1 - ∑ v ∈ S', ε v) := by
      have : M * Θ * x * (1 - ∑ v ∈ S', ε v) = M * (Θ * (x * (1 - ∑ v ∈ S', ε v))) := by ring
      rw [this]
      exact h_mem_1970 _ (Ideal.mem_span_singleton_mul.2 ⟨_, Ideal.mul_mem_left _ x hP1, rfl⟩)
    obtain ⟨a, ha⟩ := h0
    have h_loc_12674 : ∀ v ∈ S', ∀ ψ ∈ c.use (c.fin v),
        Δ * U ∣ M * θ' (c.fin v) * x * ε v * aeval c.z (c.μ (c.fin v) ψ) := by
      intro v wed_100 ψ hψ
      have h_mem_1658 : v ∈ c.S := h_subset_6 wed_100
      have exi_115 : 0 < e v := by
        have hv' : v ∈ c.S.filter (fun v => 0 < e v) := hS' ▸ wed_100
        exact (Finset.mem_filter.1 hv').2
      have height_linear_forms_le : valuation_pow_degree_le_of_total_degree_le v (aeval c.z (c.Λ (c.fin v))) + e v = c.up v := by
        have := he v; omega
      have h_loc_15809 : aeval c.z (c.μ (c.fin v) ψ) ∈
          v.asIdeal ^ (multiplicity v.asIdeal (Ideal.span {aeval c.z (c.Λ (c.fin v))}) + e v) := by
        show _ ∈ v.asIdeal ^ (valuation_pow_degree_le_of_total_degree_le v (aeval c.z (c.Λ (c.fin v))) + e v)
        rw [height_linear_forms_le]; exact c.finite v h_mem_1658 ψ hψ
      obtain ⟨π, hπ, h_loc_15697⟩ := Ideal.mem_span_singleton_mul.1 (h_le_1798 v wed_100 _ h_loc_15809)
      have : M * θ' (c.fin v) * x * ε v * aeval c.z (c.μ (c.fin v) ψ) = M * (Θ * (x * π)) := by
        rw [h_loc_10794 (c.fin v)]; linear_combination (-(M * θ' (c.fin v) * x)) * h_loc_15697
      rw [this]
      exact h_mem_1970 _ (Ideal.mem_span_singleton_mul.2 ⟨_, Ideal.mul_mem_left _ x hπ, rfl⟩)
    obtain ⟨B, hB⟩ : ∃ B : Φ → 𝓞 F, B = fun f => ∑ v ∈ S' with c.fin v = f, M * θ' (c.fin v) * x * ε v :=
      ⟨_, rfl⟩
    have hsum : ∑ f, aeval c.z (c.Λ f) * B f = ∑ v ∈ S', M * Θ * x * ε v := by
      calc ∑ f, aeval c.z (c.Λ f) * B f
          = ∑ f, ∑ v ∈ S' with c.fin v = f, aeval c.z (c.Λ (c.fin v)) * (M * θ' (c.fin v) * x * ε v) := by
            refine Finset.sum_congr rfl fun f _ => ?_
            rw [hB, Finset.mul_sum]
            refine Finset.sum_congr rfl fun v wed_100 => ?_
            rw [(Finset.mem_filter.1 wed_100).2]
        _ = ∑ v ∈ S', aeval c.z (c.Λ (c.fin v)) * (M * θ' (c.fin v) * x * ε v) :=
            Finset.sum_fiberwise_of_maps_to (fun v _ => Finset.mem_univ _) _
        _ = _ := Finset.sum_congr rfl fun v _ => by rw [h_loc_10794 (c.fin v)]; ring
    have e1 : M * Θ * x = a * (Δ * U) + ∑ f, aeval c.z (c.Λ f) * B f := by
      rw [hsum, ← Finset.mul_sum]
      linear_combination ha
    have h_loc_2153 : ∀ f, Δ ∣ B f := fun f => by
      rw [hB]; exact Finset.dvd_sum fun v _ => ((h_loc_19723.mul_right _).mul_right _).mul_right _
    have h_loc_13275 : ∀ f, ∀ ψ ∈ c.use f, Δ * U ∣ B f * aeval c.z (c.μ f ψ) := by
      intro f ψ hψ
      rw [hB]; dsimp only
      rw [Finset.sum_mul]
      refine Finset.dvd_sum fun v wed_100 => ?_
      obtain ⟨hv1, rfl⟩ := Finset.mem_filter.1 wed_100
      exact h_loc_12674 v hv1 ψ hψ
    have h_ne_zero_491 : Δ * U ≠ 0 := mul_ne_zero hΔ h_loc_10578
    choose cf hcf using fun f => hR F (B f) (Δ * U) h_ne_zero_491
    refine ⟨Δ * a + ∑ f, cf f * Δ * aeval c.z (c.Λ f), fun f => B f - cf f * (Δ * U), ?_, ?_, fun f => ⟨?_, ?_, ?_⟩⟩
    · have e2 : ∑ f, (B f - cf f * (Δ * U)) * aeval c.z (c.Λ f) =
          ∑ f, aeval c.z (c.Λ f) * B f - (∑ f, cf f * Δ * aeval c.z (c.Λ f)) * U := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun f _ => by ring
      rw [e2, e1]; ring
    · exact dvd_add (dvd_mul_right _ _) (Finset.dvd_sum fun f _ => (dvd_mul_left Δ (cf f)).mul_right _)
    · exact dvd_sub (h_loc_2153 f) ((dvd_mul_right Δ U).mul_left _)
    · have hb1 : 1 ≤ degree_exponential_bound F * Real.exp (lie_hom_of_commutator Δ + lie_hom_of_commutator U) := by
        have h_le_7292 : 0 ≤ lie_hom_of_commutator U := Real.log_nonneg (le_max_left _ _)
        have := Real.one_le_exp (add_nonneg h_le_3958 h_le_7292)
        nlinarith
      have mat_106 : ∀ w : InfinitePlace F, w ((B f - cf f * (Δ * U) : 𝓞 F) : F) ≤
          degree_exponential_bound F * Real.exp (lie_hom_of_commutator Δ + lie_hom_of_commutator U) := by
        intro w
        refine (hcf f w).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
        refine (w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.arithmetic_polynomial_bound_7.infinite_place_le_exp_bound w (Δ * U)).trans ?_
        exact Real.exp_le_exp.2 ((w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.prime_norm_bound_holds_1 F Δ U).1)
      have h1 := w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.arithmetic_polynomial_bound_7.log_height_le_log_of_place_bound _ hb1 mat_106
      rw [Real.log_mul (by linarith) (Real.exp_pos _).ne', Real.log_exp] at h1
      have h2 : Real.log (degree_exponential_bound F) ≤ number_field_height_constant_1 F := by
        unfold w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.Data_1.number_field_height_constant_1
        exact Real.log_le_log (by linarith) (by linarith)
      linarith
    · intro ψ hψ
      rw [sub_mul]
      exact dvd_sub (h_loc_13275 f ψ hψ) ((dvd_mul_left (Δ * U) (cf f)).mul_right _)

end w_arith.Flat
