module
public import P.AuxiliaryRelationPolynomial_M00268

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial NumberField Height Module number_field_polynomial_2 WeightedCoefficientTable

private def growth_iteration_bound (F : ℕ → ℕ) (M : ℕ) : ℕ := max M (F M)

private lemma le_growth_majorant (F : ℕ → ℕ) (M : ℕ) : M ≤ growth_iteration_bound F M := le_max_left _ _

private lemma apply_le_growth_majorant (F : ℕ → ℕ) (M : ℕ) : F M ≤ growth_iteration_bound F M := le_max_right _ _

private def iterated_growth_bound_1 (h_loc_15689 F₁ F₂ F₃ c₀ F₄ h_arg_2362 h_arg_2120 : ℕ → ℕ) (h_arg_12715 h_arg_14296 : ℕ → ℕ → ℕ)
    (N a a' : ℕ) : ℕ :=
  let M₁ := growth_iteration_bound F₁ (growth_iteration_bound h_loc_15689 N)
  let M₃ := growth_iteration_bound F₃ (growth_iteration_bound F₂ M₁)
  let M₄ := growth_iteration_bound F₄ M₃
  let M₅ := max M₄ (h_arg_12715 M₄ (c₀ M₃))
  2 * F₂ M₁ + h_arg_12715 M₄ (c₀ M₃) + h_arg_2362 M₅ + (2 * h_arg_2120 M₅ * (a + a' + 1) + 1) +
    h_arg_14296 M₅ (c₀ M₃) * (a + a' + 1)

private lemma computable_auxiliary_bounds_4 {h_loc_15689 F₁ F₂ F₃ c₀ F₄ h_arg_2362 h_arg_2120 : ℕ → ℕ}
    {h_arg_12715 h_arg_14296 : ℕ → ℕ → ℕ} (h_arg_5949 : Computable h_loc_15689) (h_arg_5429 : Computable F₁) (h_arg_11352 : Computable F₂)
    (h_arg_8961 : Computable F₃) (h_arg_4665 : Computable c₀) (h_arg_3022 : Computable F₄) (h_arg_7391 : Computable h_arg_2362)
    (h_arg_12906 : Computable h_arg_2120) (h_arg_2727 : Computable₂ h_arg_12715) (h_arg_7184 : Computable₂ h_arg_14296) :
    Computable (fun x : ℕ × ℕ × ℕ × ℕ =>
      iterated_growth_bound_1 h_loc_15689 F₁ F₂ F₃ c₀ F₄ h_arg_2362 h_arg_2120 h_arg_12715 h_arg_14296 x.1 x.2.2.1 x.2.2.2) := by
  have add_residue_representatives : ∀ {f h : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable f → Computable h →
      Computable fun x => f x + h x := fun hf hh => Primrec.nat_add.to_comp.comp hf hh
  have coeff_mul_sub_extremes_mem : ∀ {f h : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable f → Computable h →
      Computable fun x => f x * h x := fun hf hh => Primrec.nat_mul.to_comp.comp hf hh
  have h_loc_6663 : ∀ {f h : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable f → Computable h →
      Computable fun x => max (f x) (h x) := fun hf hh => Primrec.nat_max.to_comp.comp hf hh
  have cS : ∀ {F : ℕ → ℕ} {f : ℕ × ℕ × ℕ × ℕ → ℕ}, Computable F → Computable f →
      Computable fun x => growth_iteration_bound F (f x) := fun hF hf => h_loc_6663 hf (hF.comp hf)
  have computable_const_nat : ∀ k : ℕ, Computable fun _ : ℕ × ℕ × ℕ × ℕ => k := fun k => Computable.const k
  have hN : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.1 := Computable.fst
  have hA : Computable fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1 + x.2.2.2 + 1 :=
    add_residue_representatives (add_residue_representatives (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd))) (computable_const_nat 1)
  have hM₁ := cS h_arg_5429 (cS h_arg_5949 hN)
  have h_loc_4806 := cS h_arg_8961 (cS h_arg_11352 hM₁)
  have hc := h_arg_4665.comp h_loc_4806
  have h_loc_2953 := cS h_arg_3022 h_loc_4806
  have h₅ := h_arg_2727.comp h_loc_2953 hc
  have h_loc_19301 := h_loc_6663 h_loc_2953 h₅
  exact add_residue_representatives (add_residue_representatives (add_residue_representatives (add_residue_representatives (coeff_mul_sub_extremes_mem (computable_const_nat 2) (h_arg_11352.comp hM₁)) h₅) (h_arg_7391.comp h_loc_19301))
    (add_residue_representatives (coeff_mul_sub_extremes_mem (coeff_mul_sub_extremes_mem (computable_const_nat 2) (h_arg_12906.comp h_loc_19301)) hA) (computable_const_nat 1))) (coeff_mul_sub_extremes_mem (h_arg_7184.comp h_loc_19301 hc) hA)

private lemma jacobian_bound_mono {𝒞 : Cone} {N M : ℕ} (h : 𝒞.jacobian_level_condition N) (hNM : N ≤ M) :
    𝒞.jacobian_level_condition M := by
  obtain ⟨exists_finite_bihomogeneous_relations, q, hlo_136, hcard, hG, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, heq⟩ := h
  have int_109 : (N : ℤ) ≤ M := by exact_mod_cast hNM
  refine ⟨exists_finite_bihomogeneous_relations, q, hlo_136, hcard.trans hNM,
    fun G hG' => ⟨(hG G hG').1.trans hNM, fun a => ((hG G hG').2 a).trans int_109⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hNM,
      fun k => ⟨((hq y).2.2.2 k).1.trans hNM, fun a => (((hq y).2.2.2 k).2 a).trans int_109⟩⟩,
    hθ.trans hNM, hη.trans hNM, hΦ.trans hNM, hA.trans hNM, fun y => (hwt y).trans hNM,
    hk.trans hNM, fun f => ⟨(hW f).1.trans hNM, fun a => ((hW f).2 a).trans int_109⟩,
    fun α => ⟨(hΔ α).1.trans hNM, fun a => ((hΔ α).2 a).trans int_109⟩,
    fun α i => ⟨(heq α i).1.trans hNM, fun a => ((heq α i).2 a).trans int_109⟩⟩

private lemma jacobian_level_ge {𝒞 : Cone} {N : ℕ} (h : 𝒞.jacobian_level_condition N) : 𝒞.k₁ ≤ N := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hk, -⟩ := h
  exact hk

private lemma coordinate_height_mono {𝒞 : Cone} {L L' : Type} [Field L] [Field L']
    [Algebra L L'] {D : WeightedCoefficientTable 𝒞 L L'} {C C' : ℝ}
    {t : 𝒞.θ → L} {y : 𝒞.η → L'} (hC : C ≤ C') (hD : D.coordinate_height_condition C t y) :
    D.coordinate_height_condition C' t y := by
  have h₁ : Real.exp C ≤ Real.exp C' := Real.exp_le_exp.mpr hC
  have h₂ : Real.exp (-C') ≤ Real.exp (-C) := Real.exp_le_exp.mpr (neg_le_neg hC)
  obtain ⟨b₁, b₂, b₃, b₄, h_loc_19190, b₆, h_le_8812⟩ := hD
  refine ⟨fun φ => (b₁ φ).trans h₁, fun φ ψ h => h₂.trans (b₂ φ ψ h), fun φ => (b₃ φ).trans h₁,
    fun φ ψ h => h₂.trans (b₄ φ ψ h), fun φ => ?_, fun φ => ?_, fun φ f => (h_le_8812 φ f).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, szp_100⟩ := h_loc_19190 φ
    exact ⟨⟨i, h₂.trans hi⟩, fun v => (szp_100 v).trans h₁⟩
  · obtain ⟨⟨i, hi⟩, szp_100⟩ := b₆ φ
    exact ⟨⟨i, h₂.trans hi⟩, fun f => (szp_100 f).trans h₁⟩

private lemma le_mul_of_le_of_nonneg {x j : ℝ} {c c' : ℕ} (hj : 0 ≤ j) (hc : c ≤ c') (h : x ≤ c * j) :
    x ≤ c' * j :=
  h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hj)

private lemma derivation_product_eq_log {n : ℤ} (hn : 0 < n) : w_arith.derivation_finset_prod n = Real.log n := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold w_arith.derivation_finset_prod
  rw [abs_of_pos (by linarith), max_eq_right hn₁]

private lemma log_height_le_log_add {x n : ℤ} {c : ℝ} (hn : 0 < n) (hc : 0 ≤ c)
    (hx : |(x : ℝ)| ≤ n * Real.exp c) : w_arith.derivation_finset_prod x ≤ Real.log n + c := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he₁ : 1 ≤ Real.exp c := Real.one_le_exp hc
  unfold w_arith.derivation_finset_prod
  rw [← Real.log_exp c, ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  apply max_le
  · nlinarith
  · exact hx

private lemma prime_product_pos {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) (A : ℤ) :
    0 < arithmetic_support_bound S A :=
  Finset.prod_pos fun q hq => pow_pos (hS q hq).pos _

private lemma zeta_zero_eq_num {𝒞 : Cone} {d₀ d' : ℕ} {X : ℚ} {S : Finset ℕ}
    {ζ : number_field_polynomial_2 𝒞 d₀ d' → ℤ} (h : dedekind_coefficient_condition d₀ d' X S ζ) : ζ (exists_alg_closed_valuation_extension 0) = X.num := by
  obtain ⟨h₁, hc, hX, -⟩ := h
  rw [← hX]
  exact (Rat.num_div_eq_of_coprime h₁ (Int.isCoprime_iff_gcd_eq_one.mp hc)).symm

private def combine_polynomial_branches {𝒞 : Cone} {d₀ d' : ℕ} (h_arg_12272 h_loc_18295 h_arg_13291 : number_field_polynomial_2 𝒞 d₀ d' → ℤ)
    (h_loc_22486 : Fin 6 → ℤ) : number_field_polynomial_2 𝒞 d₀ d' → ℤ
  | Sum.inl (true, l) => h_arg_12272 (Sum.inl (true, l))
  | Sum.inl (false, l) => h_loc_18295 (Sum.inl (false, l))
  | Sum.inr (Sum.inl l) => h_arg_13291 (Sum.inr (Sum.inl l))
  | Sum.inr (Sum.inr i) => h_loc_22486 i

theorem number_field_extension_condition_136 : eventual_positivity_bound := by
  rintro ⟨h_loc_15689, h_arg_5949, h_le_822⟩ ⟨F₁, h_arg_5429, h_arg_11826⟩ ⟨F₂, h_arg_11352, h_le_675⟩ ⟨F₃, h_arg_8961, h_loc_14536⟩ ⟨h_arg_9050, F₄, h_arg_4665, h_arg_3022, h_arg_2840⟩
    ⟨h_arg_12715, h_arg_2727, h_le_7061⟩ ⟨h_arg_2362, h_arg_7391, h_le_3236⟩ h_loc_15435 ⟨h_arg_2120, h_arg_12906, h_arg_14697⟩ ⟨h_arg_14296, h_arg_7184, analytic_polynomial_condition_13⟩ h_arg_8016
  refine ⟨fun n => 2 * (n + 1), fun N _ a a' => iterated_growth_bound_1 h_loc_15689 F₁ F₂ F₃ h_arg_9050 F₄ h_arg_2362 h_arg_2120 h_arg_12715 h_arg_14296
    N a a', (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.succ)).to_comp,
    computable_auxiliary_bounds_4 h_arg_5949 h_arg_5429 h_arg_11352 h_arg_8961 h_arg_4665 h_arg_3022 h_arg_7391 h_arg_12906 h_arg_2727 h_arg_7184, ?_⟩
  intro 𝒞 N g e d n h𝒞 hg h_loc_11898 heN h_le_4383 a ha d₀ d' a' a₀ α L L' _ _ _ _ _ hL hL' hd t y hadj hrel
    hΔ ht h_arg_10105
  subst hL hL'
  obtain ⟨M₀, h_loc_3537⟩ : ∃ M, M = growth_iteration_bound h_loc_15689 N := ⟨_, rfl⟩
  obtain ⟨M₁, hM₁⟩ : ∃ M, M = growth_iteration_bound F₁ M₀ := ⟨_, rfl⟩
  obtain ⟨M₂, hM₂⟩ : ∃ M, M = growth_iteration_bound F₂ M₁ := ⟨_, rfl⟩
  obtain ⟨M₃, h_loc_4806⟩ : ∃ M, M = growth_iteration_bound F₃ M₂ := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c, c = h_arg_9050 M₃ := ⟨_, rfl⟩
  obtain ⟨M₄, h_loc_2953⟩ : ∃ M, M = growth_iteration_bound F₄ M₃ := ⟨_, rfl⟩
  obtain ⟨M₅, h_loc_19301⟩ : ∃ M, M = max M₄ (h_arg_12715 M₄ c₀) := ⟨_, rfl⟩
  have h_loc_13171 : iterated_growth_bound_1 h_loc_15689 F₁ F₂ F₃ h_arg_9050 F₄ h_arg_2362 h_arg_2120 h_arg_12715 h_arg_14296 N a a' =
      2 * F₂ M₁ + h_arg_12715 M₄ c₀ + h_arg_2362 M₅ + (2 * h_arg_2120 M₅ * (a + a' + 1) + 1) +
        h_arg_14296 M₅ c₀ * (a + a' + 1) := by
    subst h_loc_3537 hM₁ hM₂ h_loc_4806 hc₀ h_loc_2953 h_loc_19301; rfl
  obtain ⟨C₁, hC₁⟩ : ∃ C, C = F₁ M₀ := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C, C = F₂ M₁ := ⟨_, rfl⟩
  obtain ⟨C₃, h_loc_13037⟩ : ∃ C, C = F₃ M₂ := ⟨_, rfl⟩
  obtain ⟨C₄, h_loc_13704⟩ : ∃ C, C = F₄ M₃ := ⟨_, rfl⟩
  obtain ⟨C₅, h_le_3560⟩ : ∃ C, C = h_arg_12715 M₄ c₀ := ⟨_, rfl⟩
  obtain ⟨C₆, h_loc_16794⟩ : ∃ C, C = h_arg_2362 M₅ := ⟨_, rfl⟩
  obtain ⟨C₇, h_arg_13240⟩ : ∃ C, C = h_arg_2120 M₅ := ⟨_, rfl⟩
  obtain ⟨C₈, h_arg_2312⟩ : ∃ C, C = h_arg_14296 M₅ c₀ := ⟨_, rfl⟩
  have n₀ : N ≤ M₀ := h_loc_3537 ▸ le_growth_majorant _ _
  have h₀ : h_loc_15689 N ≤ M₀ := h_loc_3537 ▸ apply_le_growth_majorant _ _
  have n₁ : M₀ ≤ M₁ := hM₁ ▸ le_growth_majorant _ _
  have k₁ : C₁ ≤ M₁ := hC₁ ▸ hM₁ ▸ apply_le_growth_majorant _ _
  have n₂ : M₁ ≤ M₂ := hM₂ ▸ le_growth_majorant _ _
  have k₂ : C₂ ≤ M₂ := hC₂ ▸ hM₂ ▸ apply_le_growth_majorant _ _
  have n₃ : M₂ ≤ M₃ := h_loc_4806 ▸ le_growth_majorant _ _
  have k₃ : C₃ ≤ M₃ := h_loc_13037 ▸ h_loc_4806 ▸ apply_le_growth_majorant _ _
  have n₄ : M₃ ≤ M₄ := h_loc_2953 ▸ le_growth_majorant _ _
  have k₄ : C₄ ≤ M₄ := h_loc_13704 ▸ h_loc_2953 ▸ apply_le_growth_majorant _ _
  have h_le_2987 : M₄ ≤ M₅ := h_loc_19301 ▸ le_max_left _ _
  have hle_110 : C₅ ≤ M₅ := h_le_3560 ▸ h_loc_19301 ▸ le_max_right _ _
  set K : ℕ := max 𝒞.k₁ (h_loc_15689 N) with hK
  have h_le_5104 : K ≤ M₀ := max_le ((jacobian_level_ge h𝒞).trans n₀) h₀
  have hN : number_field_family_height t = logHeight t / (finrank ℚ L : ℝ) := rfl
  rw [← hN] at h_arg_10105
  set ε : ℝ := 1 / ((n : ℝ) + 1) with h_arg_3884
  have hε : 0 < ε := by positivity
  have blo_104 : 0 ≤ number_field_family_height t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hJ₁ : 0 ≤ number_field_family_height t + 1 := by linarith
  have hg₀ : (0 : ℝ) < g := by exact_mod_cast hg
  have hδ : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
    have h₁ : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    have h₂ : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := Int.cast_abs
    rw [← h₂]
    exact_mod_cast h₁
  have hC₀ : (0 : ℝ) ≤ (iterated_growth_bound_1 h_loc_15689 F₁ F₂ F₃ h_arg_9050 F₄ h_arg_2362 h_arg_2120 h_arg_12715 h_arg_14296 N a a' : ℕ) :=
    Nat.cast_nonneg _
  have h_le_6873 : 0 ≤ ((e : ℝ) + ε) * number_field_family_height t := mul_nonneg (by positivity) blo_104
  have h_le_1418 : 0 ≤ (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) := mul_nonneg hg₀.le hδ
  have hW : ∃ f, aeval (𝒞.extend_coordinates t y) (𝒞.W f) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h₀ : (fun f => aeval (𝒞.extend_coordinates t y) (𝒞.W f)) = 0 := funext hcon
    rw [h₀, logHeight_zero, zero_div, mul_zero] at h_arg_10105
    linarith
  have h_loc_19991 : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ (K : ℝ) * (number_field_family_height t + 1) := by
    have h_le_6269 := h_le_822 𝒞 N h𝒞 L L' t y hrel
    rw [mul_div_assoc, ← hN] at h_le_6269
    have h₁ := mul_le_mul_of_nonneg_left h_le_6269 hg₀.le
    have h₂ : (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) <
        g * (𝒞.k₁ * number_field_family_height t + h_loc_15689 N) := by linarith
    have h₃ := lt_of_mul_lt_mul_left h₂ hg₀.le
    have hk : (𝒞.k₁ : ℝ) ≤ K := by exact_mod_cast le_max_left _ _
    have hch : (h_loc_15689 N : ℝ) ≤ K := by exact_mod_cast le_max_right _ _
    nlinarith [mul_le_mul_of_nonneg_right hk blo_104]
  have hlo_168 : 𝒞.cone_height_condition d (K : ℝ) a₀ α t y := ⟨hd, hadj, hrel, hΔ, ht, hW, h_loc_19991⟩
  have s₀ := jacobian_bound_mono h𝒞 n₀
  have s₁ := jacobian_bound_mono h𝒞 (n₀.trans n₁)
  have s₂ := jacobian_bound_mono h𝒞 (n₀.trans (n₁.trans n₂))
  have s₃ := jacobian_bound_mono h𝒞 (n₀.trans (n₁.trans (n₂.trans n₃)))
  have s₄ := jacobian_bound_mono h𝒞 (n₀.trans (n₁.trans (n₂.trans (n₃.trans n₄))))
  have s₅ := jacobian_bound_mono h𝒞 (n₀.trans (n₁.trans (n₂.trans (n₃.trans (n₄.trans h_le_2987)))))
  obtain ⟨D, h_loc_17076, h_loc_20842, h_le_6526, h_loc_679, h_le_429, h_arg_3139, h_arg_1475⟩ :=
    h_arg_11826 𝒞 M₀ g d K a₀ α s₀ (by omega) (by omega) h_le_5104 L L' t y hlo_168
  rw [← hC₁] at h_loc_20842 h_le_6526 h_loc_679 h_le_429 h_arg_3139 h_arg_1475
  obtain ⟨h_arg_12272, h_lt_688, h_arg_9340, h_arg_801⟩ := h_le_675 𝒞 M₁ g d K C₁ a₀ α s₁ (by omega) (by omega) (by omega) k₁
    L L' t y D hlo_168 h_loc_17076 h_loc_20842 h_le_6526 h_loc_679 h_le_429 h_arg_3139 h_arg_1475
  rw [← hC₂] at h_arg_9340 h_arg_801
  have hn : 0 < h_arg_12272 (den true) := h_lt_688.1
  have b₁₂ : (C₁ : ℝ) ≤ M₂ := by exact_mod_cast k₁.trans n₂
  obtain ⟨S, hSp, h_mem_2392, h_mem_2445⟩ := h_loc_14536 𝒞 M₂ g d K M₂ a₀ α s₂ (by omega) (by omega) (by omega) le_rfl
    L L' t y D (h_arg_12272 (den true)) hlo_168 h_loc_17076 (coordinate_height_mono b₁₂ h_loc_20842)
    (le_mul_of_le_of_nonneg hJ₁ (k₁.trans n₂) h_le_6526) (le_mul_of_le_of_nonneg hJ₁ (k₁.trans n₂) h_loc_679)
    (fun v => le_mul_of_le_of_nonneg hJ₁ (k₁.trans n₂) (h_le_429 v)) (le_mul_of_le_of_nonneg hJ₁ (k₁.trans n₂) h_arg_3139)
    hn (le_mul_of_le_of_nonneg hJ₁ k₂ h_arg_9340)
  rw [← h_loc_13037] at h_mem_2445
  have b₁₃ : (C₁ : ℝ) ≤ M₃ := by exact_mod_cast k₁.trans (n₂.trans n₃)
  obtain ⟨-, h_arg_14569⟩ := h_arg_2840 𝒞 M₃ g d K M₃ a₀ α s₃ (by omega) (by omega) (by omega) le_rfl
  obtain ⟨bounded_power_series_subring, h_loc_24510, h_arg_5620, hS₁, hS₂, h_loc_18089, h_exists_121, h_arg_6534, h_arg_10658⟩ := h_arg_14569 L L' t y D (h_arg_12272 (den true)) S
    hlo_168 h_loc_17076 (coordinate_height_mono b₁₃ h_loc_20842)
    (fun v => le_mul_of_le_of_nonneg hJ₁ (k₁.trans (n₂.trans n₃)) (h_le_429 v)) hSp h_mem_2392
    (le_mul_of_le_of_nonneg hJ₁ k₃ h_mem_2445)
  rw [← hc₀] at h_arg_5620
  rw [← h_loc_13704] at hS₁ hS₂ h_loc_18089 h_exists_121 h_arg_6534 h_arg_10658
  obtain ⟨h_loc_18295, h_loc_18158, h_arg_3618, h_arg_11012, h_arg_8471⟩ := h_le_7061 𝒞 M₄ g d K M₄ c₀ a₀ α s₄ (by omega) (by omega)
    (by omega) le_rfl L L' t y bounded_power_series_subring S hSp hlo_168 h_loc_24510 h_arg_5620 (le_mul_of_le_of_nonneg hJ₁ k₄ hS₁)
    (le_mul_of_le_of_nonneg hJ₁ k₄ hS₂) (fun v => le_mul_of_le_of_nonneg hJ₁ k₄ (h_exists_121 v))
    (le_mul_of_le_of_nonneg hJ₁ k₄ h_arg_6534) (fun f => le_mul_of_le_of_nonneg hJ₁ k₄ (h_arg_10658 f))
  rw [← h_le_3560] at h_arg_11012 h_arg_8471
  have hnS : 0 < h_loc_18295 (den false) := h_loc_18158.1
  have h_le_5283 : C₁ ≤ M₅ := by omega
  have h_le_5102 : C₂ ≤ M₅ := by omega
  have h_le_5662 : C₄ ≤ M₅ := by omega
  obtain ⟨h_arg_13291, h_loc_3589, h_arg_819⟩ := h_le_3236 𝒞 M₅ g d K M₅ a₀ α s₅ (by omega) (by omega) (by omega) le_rfl
    L L' t y D bounded_power_series_subring hlo_168 h_loc_17076 h_loc_24510 (le_mul_of_le_of_nonneg hJ₁ h_le_5283 h_le_6526) (le_mul_of_le_of_nonneg hJ₁ h_le_5662 hS₁)
    (le_mul_of_le_of_nonneg hJ₁ h_le_5283 h_loc_679) (le_mul_of_le_of_nonneg hJ₁ h_le_5662 h_loc_18089)
  rw [← h_loc_16794] at h_arg_819
  obtain ⟨h_le_5730, h_loc_10002⟩ := h_arg_14697 𝒞 M₅ g e d K M₅ a₀ α s₅ (by omega) (by omega) (by omega) (by omega)
    le_rfl a a' L L' t y D bounded_power_series_subring (h_arg_12272 (den true)) (h_loc_18295 (den false)) hlo_168 h_loc_17076 h_loc_24510
    (le_mul_of_le_of_nonneg hJ₁ h_le_5283 h_loc_679) (le_mul_of_le_of_nonneg hJ₁ h_le_5662 hS₂)
    (le_mul_of_le_of_nonneg hJ₁ h_le_5283 h_arg_3139) (le_mul_of_le_of_nonneg hJ₁ h_le_5662 h_arg_6534)
    (le_mul_of_le_of_nonneg hJ₁ h_le_5662 h_loc_18089) hn hnS (le_mul_of_le_of_nonneg hJ₁ h_le_5102 h_arg_9340)
    (le_mul_of_le_of_nonneg hJ₁ hle_110 h_arg_11012)
  rw [← h_arg_13240] at h_loc_10002
  obtain ⟨h_loc_22486, h_loc_16132⟩ := h_loc_15435 𝒞 (finrank ℚ L) (finrank ℚ L')
    (weighted_coefficient_pairing D bounded_power_series_subring (h_arg_12272 (den true)) (h_loc_18295 (den false)) g e a a') S h_le_5730 hSp
  let ζ : number_field_polynomial_2 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ := combine_polynomial_branches h_arg_12272 h_loc_18295 h_arg_13291 h_loc_22486
  obtain ⟨h_loc_22298, h_arg_9434⟩ := h_loc_16132 ζ fun _ => rfl
  have h_loc_18781 : D.Isw_100 _ _ true t y ζ := h_lt_688
  have h_loc_12394 : bounded_power_series_subring.Isw_100 _ _ false t y ζ := h_loc_18158
  have h_loc_15137 : weighted_table_relation _ _ D bounded_power_series_subring ζ := h_loc_3589
  have h_loc_14180 : dedekind_coefficient_condition _ _ (weighted_coefficient_pairing D bounded_power_series_subring (ζ (den true)) (ζ (den false)) g e a a') S ζ :=
    h_loc_22298
  obtain ⟨h_loc_8005, hunit⟩ := h_arg_8016 𝒞 g e d a a' K a₀ α L L' t y D bounded_power_series_subring S ζ hlo_168 h_loc_17076 h_loc_24510 h_loc_18781 h_loc_12394 h_loc_15137
    h_loc_14180
  have hu : ζ (exists_alg_closed_valuation_extension 2) = (arithmetic_support_bound S (weighted_coefficient_pairing D bounded_power_series_subring (h_arg_12272 (den true)) (h_loc_18295 (den false))
      g e a a').num : ℤ) := by
    rw [h_loc_22298.2.2.2.1, zeta_zero_eq_num h_loc_22298]
  have ha₁ : 2 ≤ (a : ℝ) * ε := by
    have ha' : 2 * (n + 1) ≤ a := ha
    have h₂ : ((2 * (n + 1) : ℕ) : ℝ) ≤ a := by exact_mod_cast ha'
    push_cast at h₂
    rw [h_arg_3884, mul_one_div, le_div_iff₀ (by positivity)]
    linarith
  have ha₀ : 0 < a := by
    have ha' : 2 * (n + 1) ≤ a := ha
    omega
  have h_loc_4271 := analytic_polynomial_condition_13 𝒞 M₅ g e d K M₅ c₀ a₀ α s₅ (by omega) (by omega) (by omega) (by omega) le_rfl
    a a' ha₀ L L' t y D bounded_power_series_subring (h_arg_12272 (den true)) (h_loc_18295 (den false)) S hlo_168 h_loc_17076
    (coordinate_height_mono (by exact_mod_cast h_le_5283) h_loc_20842) hSp h_mem_2392 hn h_loc_24510 h_arg_5620 hnS h_arg_3618
  rw [← h_arg_2312] at h_loc_4271
  have h_loc_2007 : w_arith.derivation_finset_prod (h_arg_12272 (den true)) = Real.log (h_arg_12272 (den true)) := derivation_product_eq_log hn
  have hd₁ : (1 : ℝ) ≤ finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have ha₂ : (1 : ℝ) ≤ a := by exact_mod_cast ha₀
  have hsum : (0 : ℝ) ≤ a + a' + 1 := by positivity
  have h_loc_14091 : ((iterated_growth_bound_1 h_loc_15689 F₁ F₂ F₃ h_arg_9050 F₄ h_arg_2362 h_arg_2120 h_arg_12715 h_arg_14296 N a a' : ℕ) : ℝ) =
      2 * (C₂ : ℝ) + C₅ + C₆ + (2 * C₇ * ((a : ℝ) + a' + 1) + 1) + C₈ * ((a : ℝ) + a' + 1) := by
    rw [h_loc_13171, ← hC₂, ← h_le_3560, ← h_loc_16794, ← h_arg_13240, ← h_arg_2312]
    push_cast
    ring
  have c₂ : (0 : ℝ) ≤ C₂ := Nat.cast_nonneg _
  have h_loc_8047 : (0 : ℝ) ≤ C₅ := Nat.cast_nonneg _
  have c₆ : (0 : ℝ) ≤ C₆ := Nat.cast_nonneg _
  have h_loc_2858 : (0 : ℝ) ≤ C₇ := Nat.cast_nonneg _
  have h_loc_12923 : (0 : ℝ) ≤ C₈ := Nat.cast_nonneg _
  have h_loc_19763 : (0 : ℝ) ≤ C₇ * ((a : ℝ) + a' + 1) := mul_nonneg h_loc_2858 hsum
  have h_loc_16625 : (0 : ℝ) ≤ C₈ * ((a : ℝ) + a' + 1) := mul_nonneg h_loc_12923 hsum
  refine ⟨ζ, h_loc_8005, hunit, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    exact_mod_cast prime_product_pos hSp _
  · intro l
    change w_arith.derivation_finset_prod (ζ l) ≤ ((iterated_growth_bound_1 h_loc_15689 F₁ F₂ F₃ h_arg_9050 F₄ h_arg_2362 h_arg_2120 h_arg_12715 h_arg_14296 N a a' : ℕ) : ℝ) *
      (number_field_family_height t + 1)
    rw [h_loc_14091]
    set s : ℝ := (a : ℝ) + a' + 1 with hs
    set T : ℝ := 2 * (C₂ : ℝ) + C₅ + C₆ + (2 * C₇ * s + 1) + C₈ * s with hT
    rcases l with ⟨c, l⟩ | l | i
    · cases c
      · have h₁ : w_arith.derivation_finset_prod (h_loc_18295 (Sum.inl (false, l))) ≤ C₅ * (number_field_family_height t + 1) :=
          h_arg_8471 (Sum.inl (false, l)) rfl
        change w_arith.derivation_finset_prod (h_loc_18295 _) ≤ _
        exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
      · have h₁ := log_height_le_log_add hn (Nat.cast_nonneg _) (h_arg_801 (Sum.inl (true, l)) rfl)
        have h₂ : (C₂ : ℝ) ≤ C₂ * (number_field_family_height t + 1) :=
          le_mul_of_one_le_right c₂ (by linarith)
        have h₃ : w_arith.derivation_finset_prod (h_arg_12272 (Sum.inl (true, l))) ≤ (2 * C₂) * (number_field_family_height t + 1) := by
          linarith
        change w_arith.derivation_finset_prod (h_arg_12272 _) ≤ _
        exact h₃.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
    · have h₁ := h_arg_819 l
      change w_arith.derivation_finset_prod (h_arg_13291 _) ≤ _
      exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
    · have h₁ := h_arg_9434 i
      have h₂ : w_arith.derivation_finset_prod (h_loc_22486 i) ≤ (2 * C₇ * s + 1) * (number_field_family_height t + 1) := by
        calc w_arith.derivation_finset_prod (h_loc_22486 i) ≤ 2 * (C₇ * s * (number_field_family_height t + 1)) + 1 * (number_field_family_height t + 1) := by
              linarith
          _ = (2 * C₇ * s + 1) * (number_field_family_height t + 1) := by ring
      change w_arith.derivation_finset_prod (h_loc_22486 i) ≤ _
      exact h₂.trans (mul_le_mul_of_nonneg_right (by linarith) hJ₁)
  · intro l hl
    change w_arith.derivation_finset_prod (ζ l) ≤ w_arith.derivation_finset_prod (ζ (den true)) +
      ((iterated_growth_bound_1 h_loc_15689 F₁ F₂ F₃ h_arg_9050 F₄ h_arg_2362 h_arg_2120 h_arg_12715 h_arg_14296 N a a' : ℕ) : ℝ)
    rw [h_loc_14091]
    rcases l with ⟨c, l⟩ | l
    · cases c
      · exact absurd hl (by simp [has_left_tag])
      · have h₁ := log_height_le_log_add hn (Nat.cast_nonneg _) (h_arg_801 (Sum.inl (true, l)) rfl)
        change w_arith.derivation_finset_prod (h_arg_12272 _) ≤ w_arith.derivation_finset_prod (h_arg_12272 (den true)) + _
        rw [h_loc_2007]
        linarith
    · exact absurd hl (by simp [has_left_tag])
  · change (a' : ℝ) * w_arith.derivation_finset_prod (h_arg_12272 (den true)) +
        a * (logHeight t / finrank ℚ L) / (2 * ((n : ℝ) + 1)) ≤
      Real.log ((ζ (exists_alg_closed_valuation_extension 2) : ℤ) : ℝ)
    rw [hu, h_loc_2007, ← hN, Int.cast_natCast]
    have h_loc_15535 : (a : ℝ) * number_field_family_height t / (2 * ((n : ℝ) + 1)) = ε * a * number_field_family_height t / 2 := by
      rw [h_arg_3884]
      field_simp
    rw [h_loc_15535]
    set Q := (g : ℝ) * (logHeight (fun f => aeval (𝒞.extend_coordinates t y) (𝒞.W f)) / finrank ℚ L') -
      e * number_field_family_height t - g * (Real.log |(discr L : ℝ)| / finrank ℚ L) with hQ
    have hQ₁ : ε * number_field_family_height t + ((iterated_growth_bound_1 h_loc_15689 F₁ F₂ F₃ h_arg_9050 F₄ h_arg_2362 h_arg_2120 h_arg_12715 h_arg_14296 N a a' : ℕ) :
        ℝ) < Q := by rw [hQ]; linarith
    rw [h_loc_14091] at hQ₁
    have eventually_det_norm_controls_sum : (1 : ℝ) ≤ a * finrank ℚ L' := one_le_mul_of_one_le_of_one_le ha₂ hd₁
    have h₁ := mul_le_mul_of_nonneg_left hQ₁.le (by positivity : (0 : ℝ) ≤ a * finrank ℚ L')
    have h₂ : (a : ℝ) * ε / 2 ≤ finrank ℚ L' * ((a : ℝ) * ε - 1) := by
      have h := mul_le_mul_of_nonneg_right hd₁ (by linarith : (0 : ℝ) ≤ a * ε - 1)
      linarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ blo_104
    have h_le_1542 : (0 : ℝ) ≤ 2 * (C₂ : ℝ) + C₅ + C₆ + (2 * C₇ * ((a : ℝ) + a' + 1) + 1) +
        C₈ * ((a : ℝ) + a' + 1) := by linarith only [c₂, h_loc_8047, c₆, h_loc_19763, h_loc_16625]
    have h₄ := mul_le_mul_of_nonneg_right eventually_det_norm_controls_sum h_le_1542
    linarith only [h_loc_4271, h₁, h₃, h₄, c₂, h_loc_8047, c₆, h_loc_19763, h_loc_16625]

end w_arith.AbelianHeights_1
