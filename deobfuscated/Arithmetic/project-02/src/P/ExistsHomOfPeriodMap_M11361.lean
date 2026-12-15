import P.ExistsCommonNumberField_M67462

namespace w_arith.UniformTestBounds.FiniteSpanBounds
open has_bounded_polynomial_representation.V WithZero
open scoped LaurentSeries

namespace LaurentSupport

theorem algebra_map_laurent_series {S R : Type} [Field S] [Field R] [Algebra S R] (x : S) :
    algebraMap S R⸨X⸩ x = HahnSeries.C (algebraMap S R x) := by
  rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C, PowerSeries.algebraMap_apply]

section
variable {E K : Type} [Field E] [Field K] (σ : E →+* K)

theorem exists_hom_of_period_map : ∃ ρ : E⸨X⸩ →+* K⸨X⸩, ∀ f n, (ρ f).coeff n = σ (f.coeff n) :=
  ⟨{ toFun f := f.map σ
     map_one' := HahnSeries.map_one σ.toMonoidWithZeroHom
     map_mul' _ _ := HahnSeries.map_mul σ.toNonUnitalRingHom
     map_zero' := HahnSeries.map_zero σ.toZeroHom
     map_add' _ _ := HahnSeries.map_add σ.toAddMonoidHom }, fun _ _ => rfl⟩

theorem dirichlet_series_factorization {f : E⸨X⸩} {g : K⸨X⸩} (h : ∀ n, g.coeff n = σ (f.coeff n)) : f.order = g.order := by
  by_cases pair_eq_code_of_equality : f = 0
  · have : g = 0 := by ext n; simp [h, pair_eq_code_of_equality]
    simp [pair_eq_code_of_equality, this]
  have p : g.coeff f.order ≠ 0 := by rw [h, map_ne_zero]; exact mt HahnSeries.coeff_order_eq_zero.1 pair_eq_code_of_equality
  have symmetric_shear_conjugation : g ≠ 0 := fun e => p (by simp [e])
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero ?_) (HahnSeries.order_le_of_coeff_ne_zero p)
  rw [← map_ne_zero σ, ← h]
  exact mt HahnSeries.coeff_order_eq_zero.1 symmetric_shear_conjugation

theorem exists_power_series_solution {g : K⸨X⸩} (h : ∀ n, g.coeff n ∈ σ.fieldRange) : ∃ f : E⸨X⸩, ∀ n, σ (f.coeff n) = g.coeff n := by
  choose c hc using h
  refine ⟨⟨c, g.isPWO_support.mono fun n m e => m (σ.injective ?_)⟩, hc⟩
  exact (hc n).trans (e.trans (map_zero σ).symm)

end

variable {K L : Type} [Field K] [IsAlgClosed K] [Field L] [Algebra K L] [Mie_100 K L]

theorem ev_zpow_of_unit (P : PadicComplexValuation K L) {w : L} (h : P.1 w = 1) (n : ℤ) : P.ev w ≠ 0 ∧ P.ev (w ^ n) = P.ev w ^ n := by
  have wei_121 : w ≠ 0 := fun e => by simp [e] at h
  have e0 : P.ev w ≠ 0 := fun e => ((P.ev_eq_zero_iff_valuation_lt_one h.le).1 e).ne h
  have s : ∀ n : ℤ, P.ev (w ^ (n + 1)) = P.ev (w ^ n) * P.ev w := fun n => by
    rw [zpow_add_one₀ wei_121, P.ev_mul_congr (by simp [h]) h.le]
  refine ⟨e0, ?_⟩
  induction n using Int.induction_on with
  | zero => exact P.eval_eq_quadratic_remainder (by simp)
  | succ n ih => rw [s, ih, zpow_add_one₀ e0]
  | pred n ih =>
    refine mul_right_cancel₀ e0 ?_
    rw [← s, ← zpow_add_one₀ e0, sub_add_cancel, ih]

omit [IsAlgClosed K] [Mie_100 K L] in
theorem valuation_le_of_comap_le_pow (P : PadicComplexValuation K L) (w : L) : P.1 w ≤ exp (-P.valuation_pow_degree_le_of_total_degree_le w) := by
  by_cases e : P.1 w = 0
  · simp [e]
  · rw [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, neg_neg, exp_log e]

omit [IsAlgClosed K] [Mie_100 K L] in
theorem valuation_eq_exp_neg_one_1 (P : PadicComplexValuation K L) {w : L} (h : P.valuation_pow_degree_le_of_total_degree_le w = 1) : P.1 w = exp (-1 : ℤ) := by
  have e : P.1 w ≠ 0 := fun e => by simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, e] at h
  rw [← h, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, neg_neg, exp_log e]

theorem eval_change_of_coordinates (P : PadicComplexValuation K L) {τ t : L} (hτ : P.valuation_pow_degree_le_of_total_degree_le τ = 1) (ht : P.valuation_pow_degree_le_of_total_degree_le t = 1) (w : L) : P.ev (τ / t) ≠ 0 ∧
    P.ev (w * t ^ (-P.valuation_pow_degree_le_of_total_degree_le w)) = P.ev (τ / t) ^ P.valuation_pow_degree_le_of_total_degree_le w * P.ev (w / τ ^ P.valuation_pow_degree_le_of_total_degree_le w) := by
  have u : P.1 (τ / t) = 1 := by rw [map_div₀, valuation_eq_exp_neg_one_1 P hτ, valuation_eq_exp_neg_one_1 P ht, div_self exp_ne_zero]
  have h_lt_532 : τ ≠ 0 := fun e => by simp [e] at u
  refine ⟨(ev_zpow_of_unit P u 0).1, ?_⟩
  rw [← (ev_zpow_of_unit P u _).2, ← P.ev_mul_congr (by rw [map_zpow₀, u, one_zpow])]
  · congr 1
    have := zpow_ne_zero (P.valuation_pow_degree_le_of_total_degree_le w) h_lt_532
    rw [div_zpow, zpow_neg]
    field_simp
  · rw [map_div₀, map_zpow₀, valuation_eq_exp_neg_one_1 P hτ, ← exp_zsmul]
    exact div_le_one_of_le₀ (by simpa using valuation_le_of_comap_le_pow P w) zero_le

omit [IsAlgClosed K] [Mie_100 K L] in
theorem coeff_sum_aeval_eq_coeff {A : Type} (J : L →ₐ[K] K⸨X⸩) (w : A → L) (c : A → K) (s : Finset A) (n : ℤ) :
    (J (∑ a ∈ s, c a • w a)).coeff n = ∑ a ∈ s, c a * (J (w a)).coeff n := by
  rw [map_sum, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Algebra.smul_def, map_mul, J.commutes, algebra_map_laurent_series, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul]
  rfl

end LaurentSupport
open LaurentSupport FiniteFamilies_2

theorem finite_span_of_point_hypotheses (h : FieldPointSpanHypotheses) : FiniteSpanBounds.number_field_absolute_value_condition_13 := by
  intro K L _ _ _ _ _ _ F _ _ _ _ A ψ g m x y τ t z R ap ht
  classical
  have ne : ∀ j, y j ≠ x := fun j e => ap.1 ⟨j, e⟩
  obtain ⟨s, hs⟩ := R.finite.out
  obtain ⟨J, blo_104⟩ := (h.finite_span_bound_2 K L x t).1.1 ht
  have X := (h.finite_span_bound_2 K L x t).2 J blo_104
  choose S hS using h.analytic_differentiability_condition_40 K L x t J blo_104
  have H : ∀ k : ℕ, ∃ c : A →₀ K, z k ∈ galois_double_theta_translate (k • field_range_le_of_ratios_generate x) → (c.sum fun a e => e • ψ a) = z k := fun k => by
    by_cases p : z k ∈ galois_double_theta_translate (k • field_range_le_of_ratios_generate x)
    · exact (Finsupp.mem_span_range_iff_exists_finsupp.1 (R.span k p)).imp fun _ e _ => e
    · exact ⟨0, fun q => (p q).elim⟩
  choose c hc using H
  refine ⟨(s.biUnion fun a => S (ψ a)) ∪ (Finset.Icc (2 * g) (4 * g)).biUnion fun k => (c k).support.image (c k),
    fun E _ _ σ χ v μ b hσ hχ hμ hb U => ?_⟩
  obtain ⟨ρ, hρ⟩ := exists_hom_of_period_map (σ : E →+* K)
  obtain ⟨ι, hι⟩ := exists_common_number_field (F := F) ((J : L →+* K⸨X⸩).comp ψ) ρ ρ.injective (fun a => by
      change J (ψ _) = _
      ext n
      rw [R.const, J.commutes, hρ, algebra_map_laurent_series, algebra_map_laurent_series]
      by_cases e : n = 0 <;> simp [e]) hs fun a p => by
    obtain ⟨f, e⟩ := exists_power_series_solution (σ : E →+* K) (g := J (ψ a)) fun n => Subfield.closure_le.2
      (fun r q => hσ (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨a, p, q⟩)))) (hS (ψ a) n)
    exact ⟨f, by ext n; exact (hρ f n).trans (e n)⟩
  replace hι : ∀ a n, (J (ψ a)).coeff n = σ ((ι a).coeff n) := fun a n => by
    refine Eq.trans ?_ (hρ _ n); rw [hι]; rfl
  refine ⟨ι, fun e => (eval_change_of_coordinates x R.param ht 0).1 (by rw [← hμ, e, map_zero]), fun a => ?_, fun k mk => ?_⟩
  · have o : (ι a).order = x.valuation_pow_degree_le_of_total_degree_le (ψ a) := (dirichlet_series_factorization (σ : E →+* K) (hι a)).trans (blo_104.2 _)
    refine ⟨o.trans (R.lead a).1, σ.injective ?_⟩
    have := (X (ψ a)).2.1 _ (valuation_le_of_comap_le_pow x (ψ a))
    rw [neg_neg, (eval_change_of_coordinates x R.param ht _).2, hι, ← hμ] at this
    change σ _ = σ _
    rw [HahnSeries.leadingCoeff_eq, o, this, map_mul, map_zpow₀, σ.commutes, ← (R.lead a).2, (R.lead a).1]
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates⟩ := U J blo_104 k mk
  have H : ∀ a, ∃ e, σ e = c k a := fun a => by
    by_cases p : a ∈ (c k).support
    · exact hσ (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨k, Finset.mem_Icc.2 mk, Finset.mem_image_of_mem _ p⟩)))
    · exact ⟨0, by rw [map_zero, Finsupp.notMem_support_iff.1 p]⟩
  choose e he using H
  have q : ∀ n, (J (z k)).coeff n = σ ((∑ a ∈ (c k).support, e a • ι a).coeff n) := fun n => by
    rw [← hc k map_zeta_ratio_inv_action, Finsupp.sum, LaurentSupport.coeff_sum_aeval_eq_coeff, HahnSeries.coeff_sum, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [HahnSeries.coeff_smul, smul_eq_mul, map_mul, he, hι]
  have o : (∑ a ∈ (c k).support, e a • ι a).order = -(k : ℤ) := by
    rw [dirichlet_series_factorization (σ : E →+* K) q]
    have z0 : J (z k) ≠ 0 := fun r => by simp [r] at determinant_product_equations_of_fintype
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (determinant_product_equations_of_fintype.trans_ne one_ne_zero)) (not_lt.1 fun l => ?_)
    exact z0 (HahnSeries.coeff_order_eq_zero.1 (((X (z k)).1 k).1 (by simpa using mem_divisor_space_iff.1 map_zeta_ratio_inv_action x) _ l))
  refine ⟨⟨(c k).support, e, fun a => by rw [Finsupp.mem_support_iff, ← he, map_ne_zero]⟩, _, rfl, o,
    σ.injective ?_, fun n => hb _ ?_, fun i => hb _ ?_⟩
  · change σ (∑ a ∈ (c k).support, e a • ι a).leadingCoeff = σ 1
    rw [HahnSeries.leadingCoeff_eq, o, ← q, determinant_product_equations_of_fintype, map_one]
  · exact Set.mem_of_eq_of_mem (q n).symm (unit_equation_ratio_height_le n)
  · refine Set.mem_of_eq_of_mem ?_ (four_tuple_coordinates i)
    change σ (∑ a ∈ (c k).support, e a * χ i a) = _
    rw [← hc k map_zeta_ratio_inv_action, Finsupp.sum, (polynomial_eval_congr_mod_maximal (y i) ψ (fun a => R.reg a _ (ne i)) _ _).2, map_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [map_mul, he, hχ]

end w_arith.UniformTestBounds.FiniteSpanBounds
