module

public import P.WeierstrassUniformizationCoordinate_M78254

@[expose] public section

namespace Corollaries_1

open Filter Topology

variable {L : PeriodPair}

private theorem cubic_root_derivative_identity {g₂ g₃ e₁ e₂ e₃ : ℂ}
    (h₁ : 4 * e₁ ^ 3 - g₂ * e₁ - g₃ = 0) (h₂ : 4 * e₂ ^ 3 - g₂ * e₂ - g₃ = 0)
    (h₃ : 4 * e₃ ^ 3 - g₂ * e₃ - g₃ = 0) (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) :
    -2 * (6 * e₁ ^ 2 - g₂ / 2) * (6 * e₂ ^ 2 - g₂ / 2) * (6 * e₃ ^ 2 - g₂ / 2) =
      g₂ ^ 3 - 27 * g₃ ^ 2 := by
  have hg₂ : g₂ = 4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) := by
    have h : (e₁ - e₂) * (4 * (e₁ ^ 2 + e₁ * e₂ + e₂ ^ 2) - g₂) = 0 := by
      linear_combination h₁ - h₂
    linear_combination -(mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h₁₂)
  have h_loc_22989 : g₂ = 4 * (e₁ ^ 2 + e₁ * e₃ + e₃ ^ 2) := by
    have h : (e₁ - e₃) * (4 * (e₁ ^ 2 + e₁ * e₃ + e₃ ^ 2) - g₂) = 0 := by
      linear_combination h₁ - h₃
    linear_combination -(mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h₁₃)
  have h_le_5059 : e₃ = -e₁ - e₂ := by
    have h : (e₂ - e₃) * (e₁ + e₂ + e₃) = 0 := by linear_combination (h_loc_22989 - hg₂) / 4
    linear_combination (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 h₂₃)
  have hg₃ : g₃ = 4 * e₁ * e₂ * e₃ := by linear_combination -h₁ - e₁ * hg₂ - 4 * e₁ * e₂ * h_le_5059
  subst hg₃ hg₂ h_le_5059
  ring

private def period_pair_condition (L : PeriodPair) (t : ℂ) : Prop := t ∉ L.lattice ∧ 2 * t ∈ L.lattice

private theorem period_pair_condition.exi_106 {t : ℂ} (ht : period_pair_condition L t) : period_pair_condition L (-t) :=
  ⟨fun h ↦ ht.1 (by simpa using neg_mem h), by simpa using neg_mem ht.2⟩

private theorem period_pair_condition.fg_adjoin_and_is_transcendence_basis {s t : ℂ} (hs : period_pair_condition L s) (ht : period_pair_condition L t)
    (hst : period_pair_condition L (s + t)) : period_pair_condition L (s - t) := by
  refine ⟨fun h ↦ hst.1 ?_, ?_⟩
  · rw [show s + t = s - t + 2 * t by ring]
    exact add_mem h ht.2
  · rw [show 2 * (s - t) = 2 * s - 2 * t by ring]
    exact sub_mem hs.2 ht.2

private theorem deriv_weierstrass_p_add_period_1 {l : ℂ} (hl : l ∈ L.lattice) (z : ℂ) :
    L.derivWeierstrassP (z + l) = L.derivWeierstrassP z :=
  L.derivWeierstrassP_add_coe z ⟨l, hl⟩

private theorem meromorphic_order_deriv_p_nonneg (hD : parameter_fiber_polynomial_elimination) {w : ℂ} (hw : w ∉ L.lattice) :
    0 ≤ meromorphicOrderAt L.derivWeierstrassP w := by
  by_cases h2 : 2 * w ∈ L.lattice
  · rw [(hD L w).2.1 hw h2]
    exact zero_le_one
  · exact ((hD L w).2.2 h2).ge

private theorem order_deriv_weierstrass_p_eq_one (hD : parameter_fiber_polynomial_elimination) {w t u : ℂ} (hw : w ∈ L.lattice)
    (ht : period_pair_condition L t) (hu : u = w + t) : meromorphicOrderAt L.derivWeierstrassP u = 1 := by
  subst hu
  refine (hD L (w + t)).2.1 (fun h ↦ ht.1 (by simpa using sub_mem h hw)) ?_
  rw [mul_add, two_mul w]
  exact add_mem (add_mem hw hw) ht.2

private noncomputable def period_pair_expression (L : PeriodPair) (a b z : ℂ) : ℂ :=
  L.derivWeierstrassP z * L.derivWeierstrassP (z + a) * L.derivWeierstrassP (z + b) *
    L.derivWeierstrassP (z + (a + b))

private theorem meromorphic_translated_weierstrass_deriv (a x : ℂ) :
    MeromorphicAt (fun z ↦ L.derivWeierstrassP (z + a)) x :=
  meromorphicAt_fun_comp_add_const_iff_meromorphicAt.2 (L.meromorphic_derivWeierstrassP _)

private theorem meromorphic_shifted_product (a b : ℂ) :
    Meromorphic (period_pair_expression L a b) := fun x ↦
  (((L.meromorphic_derivWeierstrassP x).mul (meromorphic_translated_weierstrass_deriv a x)).mul
    (meromorphic_translated_weierstrass_deriv b x)).mul (meromorphic_translated_weierstrass_deriv (a + b) x)

private theorem order_shifted_product (a b z : ℂ) :
    meromorphicOrderAt (period_pair_expression L a b) z =
      meromorphicOrderAt L.derivWeierstrassP z + meromorphicOrderAt L.derivWeierstrassP (z + a) +
        meromorphicOrderAt L.derivWeierstrassP (z + b) +
          meromorphicOrderAt L.derivWeierstrassP (z + (a + b)) := by
  have hP := L.meromorphic_derivWeierstrassP z
  have hA := meromorphic_translated_weierstrass_deriv (L := L) a z
  have hB := meromorphic_translated_weierstrass_deriv (L := L) b z
  have hC := meromorphic_translated_weierstrass_deriv (L := L) (a + b) z
  rw [show period_pair_expression L a b = L.derivWeierstrassP *
      (fun z ↦ L.derivWeierstrassP (z + a)) * (fun z ↦ L.derivWeierstrassP (z + b)) *
        (fun z ↦ L.derivWeierstrassP (z + (a + b))) from rfl,
    meromorphicOrderAt_mul ((hP.mul hA).mul hB) hC,
    meromorphicOrderAt_mul (hP.mul hA) hB, meromorphicOrderAt_mul hP hA,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt,
    meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt]

private theorem order_shifted_product_nonneg (hD : parameter_fiber_polynomial_elimination) {a b : ℂ}
    (ha : period_pair_condition L a) (hb : period_pair_condition L b) (hab : period_pair_condition L (a + b)) (z : ℂ) :
    0 ≤ meromorphicOrderAt (period_pair_expression L a b) z := by
  have hba : period_pair_condition L (b - a) := hb.fg_adjoin_and_is_transcendence_basis ha (by rwa [add_comm])
  have hm (w : ℂ) (hw : w ∈ L.lattice) :
      meromorphicOrderAt L.derivWeierstrassP w = ((-3 : ℤ) : WithTop ℤ) := (hD L w).1 hw
  rw [order_shifted_product]
  by_cases h0 : z ∈ L.lattice
  · rw [hm z h0, order_deriv_weierstrass_p_eq_one hD h0 ha rfl, order_deriv_weierstrass_p_eq_one hD h0 hb rfl,
      order_deriv_weierstrass_p_eq_one hD h0 hab rfl]
    norm_cast
  by_cases h1 : z + a ∈ L.lattice
  · rw [hm _ h1, order_deriv_weierstrass_p_eq_one hD h1 ha.exi_106 (by ring : z = z + a + -a),
      order_deriv_weierstrass_p_eq_one hD h1 hba (by ring : z + b = z + a + (b - a)),
      order_deriv_weierstrass_p_eq_one hD h1 hb (by ring : z + (a + b) = z + a + b)]
    norm_cast
  by_cases h2 : z + b ∈ L.lattice
  · rw [hm _ h2, order_deriv_weierstrass_p_eq_one hD h2 hb.exi_106 (by ring : z = z + b + -b),
      order_deriv_weierstrass_p_eq_one hD h2 hba.exi_106 (by ring : z + a = z + b + -(b - a)),
      order_deriv_weierstrass_p_eq_one hD h2 ha (by ring : z + (a + b) = z + b + a)]
    norm_cast
  by_cases h3 : z + (a + b) ∈ L.lattice
  · rw [hm _ h3, order_deriv_weierstrass_p_eq_one hD h3 hab.exi_106 (by ring : z = z + (a + b) + -(a + b)),
      order_deriv_weierstrass_p_eq_one hD h3 hb.exi_106 (by ring : z + a = z + (a + b) + -b),
      order_deriv_weierstrass_p_eq_one hD h3 ha.exi_106 (by ring : z + b = z + (a + b) + -a)]
    norm_cast
  exact add_nonneg (add_nonneg (add_nonneg (meromorphic_order_deriv_p_nonneg hD h0) (meromorphic_order_deriv_p_nonneg hD h1))
    (meromorphic_order_deriv_p_nonneg hD h2)) (meromorphic_order_deriv_p_nonneg hD h3)

private theorem half_period_cubic_eq_zero (hH : weierstrass_derivative_zero_locus) {t : ℂ} (ht : period_pair_condition L t) :
    4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃ = 0 := by
  have h := L.derivWeierstrassP_sq t ht.1
  rw [((hH L).2 t ht.1).2 ht.2] at h
  linear_combination -h

private theorem wp_ne_of_distinct_half_periods (hF : sharp_szpiro_conjecture_3) {s t : ℂ} (hs : period_pair_condition L s)
    (ht : period_pair_condition L t) (hst : s - t ∉ L.lattice) : L.weierstrassP s ≠ L.weierstrassP t := by
  intro h
  rcases (hF L).2 s hs.1 t ht.1 h with h | h
  · exact hst h
  · rw [show s - t = s + t - 2 * t by ring] at hst
    exact hst (sub_mem h ht.2)

private theorem tendsto_shifted_wp_deriv_div (hH : weierstrass_derivative_zero_locus) (hP : weierstrass_p_first_and_second_derivatives)
    {t : ℂ} (ht : period_pair_condition L t) :
    Tendsto (fun u ↦ L.derivWeierstrassP (u + t) / u) (𝓝[≠] 0)
      (𝓝 (6 * L.weierstrassP t ^ 2 - L.g₂ / 2)) := by
  refine (hasDerivAt_iff_tendsto_slope_zero.1 (hP L t ht.1).2).congr fun u ↦ ?_
  rw [((hH L).2 t ht.1).2 ht.2, sub_zero, smul_eq_mul, add_comm t u, div_eq_inv_mul]

private theorem tendsto_shifted_product_zero (hF : sharp_szpiro_conjecture_3) (hH : weierstrass_derivative_zero_locus)
    (hP : weierstrass_p_first_and_second_derivatives) (int_109 : weierstrass_character_condition) {a b : ℂ} (ha : period_pair_condition L a)
    (hb : period_pair_condition L b) (hab : period_pair_condition L (a + b)) :
    Tendsto (period_pair_expression L a b) (𝓝[≠] 0) (𝓝 (period_invariant L)) := by
  have hΔ := cubic_root_derivative_identity (half_period_cubic_eq_zero hH ha)
    (half_period_cubic_eq_zero hH hb) (half_period_cubic_eq_zero hH hab)
    (wp_ne_of_distinct_half_periods hF ha hb (by simpa using (hb.fg_adjoin_and_is_transcendence_basis ha (by rwa [add_comm])).exi_106.1))
    (wp_ne_of_distinct_half_periods hF ha hab (by simpa using hb.exi_106.1))
    (wp_ne_of_distinct_half_periods hF hb hab (by simpa using ha.exi_106.1))
  have h := ((((int_109 L).2.mul (tendsto_shifted_wp_deriv_div hH hP ha)).mul
    (tendsto_shifted_wp_deriv_div hH hP hb)).mul (tendsto_shifted_wp_deriv_div hH hP hab))
  rw [hΔ] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [period_pair_expression]
  field_simp [Set.mem_compl_singleton_iff.1 hu]

theorem weierstrass_arithmetic_reduction_holds : weierstrass_arithmetic_reduction := by
  intro hF hH hP int_109 h_loc_24748 hD L a b polynomial_differentiation hb2 ha hb hab z hz
  have hA : period_pair_condition L a := ⟨ha, polynomial_differentiation⟩
  have hB : period_pair_condition L b := ⟨hb, hb2⟩
  have hAB : period_pair_condition L (a + b) := ⟨hab, by rw [mul_add]; exact add_mem polynomial_differentiation hb2⟩
  obtain ⟨c, hc⟩ := h_loc_24748 L (period_pair_expression L a b) (fun _ ↦ 1)
    (meromorphic_shifted_product a b) (Meromorphic.const 1)
    (fun l hl w ↦ by
      simp only [period_pair_expression, add_right_comm w l, deriv_weierstrass_p_add_period_1 hl])
    (fun _ _ _ ↦ rfl) (fun _ ↦ by simp [meromorphicOrderAt_const])
    (fun w ↦ by
      simpa [meromorphicOrderAt_const] using
        order_shifted_product_nonneg hD hA hB hAB w)
  have hc' (w : ℂ) : Tendsto (period_pair_expression L a b) (𝓝[≠] w) (𝓝 c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hc w] with u hu
    simp [hu]
  have h_loc_8439 : z ∉ L.lattice := fun h ↦ hz (by rw [two_mul]; exact add_mem h h)
  have hnot (t : ℂ) (ht : 2 * t ∈ L.lattice) : z + t ∉ L.lattice := fun h ↦ hz (by
    rw [show 2 * z = 2 * (z + t) - 2 * t by ring, two_mul (z + t)]
    exact sub_mem (add_mem h h) ht)
  have hcont (t : ℂ) (ht : 2 * t ∈ L.lattice) :
      ContinuousAt (fun u ↦ L.derivWeierstrassP (u + t)) z :=
    (L.analyticOnNhd_derivWeierstrassP _ (hnot t ht)).continuousAt.comp_of_eq
      (continuousAt_id.add continuousAt_const : ContinuousAt (· + t) z) rfl
  have hf : ContinuousAt (period_pair_expression L a b) z :=
    (((L.analyticOnNhd_derivWeierstrassP z h_loc_8439).continuousAt.mul (hcont a polynomial_differentiation)).mul
      (hcont b hb2)).mul (hcont (a + b) hAB.2)
  have hcz : period_pair_expression L a b z = c :=
    tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds) (hc' z)
  have h_loc_3281 : c = period_invariant L :=
    tendsto_nhds_unique (hc' 0) (tendsto_shifted_product_zero hF hH hP int_109 hA hB hAB)
  exact hcz.trans h_loc_3281

end Corollaries_1
