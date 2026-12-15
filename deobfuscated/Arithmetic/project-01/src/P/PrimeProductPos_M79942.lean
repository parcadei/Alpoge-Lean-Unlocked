module
public import P.ExistsNormalizedGenericPoint_M71067

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial NumberField Height Module number_field_polynomial_2 WeightedCoefficientTable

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

private lemma le_mul_of_le_coefficient {x c c' j : ℝ} (hj : 0 ≤ j) (hc : c ≤ c') (h : x ≤ c * j) :
    x ≤ c' * j :=
  h.trans (mul_le_mul_of_nonneg_right hc hj)

private lemma derivation_product_eq_log {n : ℤ} (hn : 0 < n) : w_arith.derivation_finset_prod n = Real.log n := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold w_arith.derivation_finset_prod
  rw [abs_of_pos (by linarith), max_eq_right hn₁]

private lemma log_height_le_log_add {x n : ℤ} {c : ℝ} (hn : 0 < n) (hx : |(x : ℝ)| ≤ n * Real.exp c) :
    w_arith.derivation_finset_prod x ≤ Real.log n + max c 0 := by
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he : Real.exp c ≤ Real.exp (max c 0) := Real.exp_le_exp.mpr (le_max_left _ _)
  have he₁ : 1 ≤ Real.exp (max c 0) := Real.one_le_exp (le_max_right _ _)
  unfold w_arith.derivation_finset_prod
  rw [← Real.log_exp (max c 0), ← Real.log_mul (by positivity) (by positivity)]
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  apply max_le
  · nlinarith
  · exact hx.trans (mul_le_mul_of_nonneg_left he (by linarith))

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

theorem dedekind_polynomial_criterion : dedekind_extension_condition_37 := by
  intro h_le_822 h_arg_11826 h_le_675 h_loc_14536 h_arg_2840 h_le_7061 h_le_3236 h_loc_15435 h_arg_14697 analytic_polynomial_condition_13 h_arg_8016 𝒞 g e d ε hg hε
  refine ⟨⌈2 / ε⌉₊ + 1, fun a ha d₀ d' a' a₀ α => ?_⟩
  obtain ⟨ScaledLaurentMonomialData, h_le_3895⟩ := h_le_822 𝒞
  obtain ⟨C₁, hC₁⟩ := h_arg_11826 𝒞 g d (max (max (𝒞.k₁ : ℝ) ScaledLaurentMonomialData) 0) a₀ α
  obtain ⟨C₂, hC₂⟩ := h_le_675 𝒞 g d (max (max (𝒞.k₁ : ℝ) ScaledLaurentMonomialData) 0) C₁ a₀ α
  obtain ⟨C₃, h_loc_13037⟩ := h_loc_14536 𝒞 g d (max (max (𝒞.k₁ : ℝ) ScaledLaurentMonomialData) 0) (max C₁ C₂) a₀ α
  obtain ⟨c₀, C₄, -, h_loc_13704⟩ := h_arg_2840 𝒞 g d (max (max (𝒞.k₁ : ℝ) ScaledLaurentMonomialData) 0) (max (max C₁ C₂) C₃) a₀ α
  obtain ⟨C₅, h_le_3560⟩ := h_le_7061 𝒞 g d (max (max (𝒞.k₁ : ℝ) ScaledLaurentMonomialData) 0) C₄ c₀ a₀ α
  obtain ⟨C₆, h_loc_16794⟩ := h_le_3236 𝒞 g d (max (max (𝒞.k₁ : ℝ) ScaledLaurentMonomialData) 0) (max C₁ C₄) a₀ α
  obtain ⟨C₇, h_arg_13240⟩ :=
    h_arg_14697 𝒞 g e d (max (max (𝒞.k₁ : ℝ) ScaledLaurentMonomialData) 0) (max (max C₁ C₄) (max C₂ C₅)) a₀ α
  obtain ⟨C₈, h_arg_2312⟩ := analytic_polynomial_condition_13 𝒞 g e d (max (max (𝒞.k₁ : ℝ) ScaledLaurentMonomialData) 0) C₁ c₀ a₀ α
  have hsum : (0 : ℝ) ≤ a + a' + 1 := by positivity
  obtain ⟨C, hC₀, h_arg_11795, h_arg_13736, h_arg_946, h_arg_5023, h_arg_9602⟩ : ∃ C : ℝ, 0 ≤ C ∧ 2 * |C₂| ≤ C ∧ C₅ ≤ C ∧
      C₆ ≤ C ∧ 2 * |C₇| * (a + a' + 1) + 1 ≤ C ∧ |C₈| * (a + a' + 1) ≤ C := by
    have h₇ : 0 ≤ 2 * |C₇| * (a + a' + 1) + 1 := by positivity
    have h₈ : 0 ≤ |C₈| * (a + a' + 1) := by positivity
    refine ⟨2 * |C₂| + |C₅| + |C₆| + (2 * |C₇| * (a + a' + 1) + 1) + |C₈| * (a + a' + 1),
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    linarith [abs_nonneg C₂, abs_nonneg C₅, abs_nonneg C₆, le_abs_self C₅, le_abs_self C₆]
  refine ⟨C, ?_⟩
  intro L L' _ _ _ _ _ hL hL' hd t y hadj hrel hΔ ht h_arg_10105
  subst hL hL'
  set K : ℝ := max (max (𝒞.k₁ : ℝ) ScaledLaurentMonomialData) 0 with hK
  have hN : number_field_family_height t = logHeight t / (finrank ℚ L : ℝ) := rfl
  rw [← hN] at h_arg_10105
  have blo_104 : 0 ≤ number_field_family_height t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hJ₁ : 0 ≤ number_field_family_height t + 1 := by linarith
  have hg₀ : (0 : ℝ) < g := by exact_mod_cast hg
  have hδ : 0 ≤ Real.log |(discr L : ℝ)| / finrank ℚ L := by
    refine div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _)
    have h₁ : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    have h₂ : ((|discr L| : ℤ) : ℝ) = |(discr L : ℝ)| := Int.cast_abs
    rw [← h₂]
    exact_mod_cast h₁
  have h_le_6873 : 0 ≤ ((e : ℝ) + ε) * number_field_family_height t := mul_nonneg (by positivity) blo_104
  have h_le_1418 : 0 ≤ (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) := mul_nonneg hg₀.le hδ
  have hW : ∃ f, aeval (𝒞.extend_coordinates t y) (𝒞.W f) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h₀ : (fun f => aeval (𝒞.extend_coordinates t y) (𝒞.W f)) = 0 := funext hcon
    rw [h₀, logHeight_zero, zero_div, mul_zero] at h_arg_10105
    linarith
  have h_loc_19991 : Real.log |(discr L : ℝ)| / finrank ℚ L ≤ K * (number_field_family_height t + 1) := by
    have h_le_6269 := h_le_3895 L L' t y hrel
    rw [mul_div_assoc, ← hN] at h_le_6269
    have h₁ := mul_le_mul_of_nonneg_left h_le_6269 hg₀.le
    have h₂ : (g : ℝ) * (Real.log |(discr L : ℝ)| / finrank ℚ L) <
        g * (𝒞.k₁ * number_field_family_height t + ScaledLaurentMonomialData) := by linarith
    have h₃ := lt_of_mul_lt_mul_left h₂ hg₀.le
    have hk : (𝒞.k₁ : ℝ) ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
    have hch : ScaledLaurentMonomialData ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
    linarith [mul_le_mul_of_nonneg_right hk blo_104]
  have hlo_168 : 𝒞.cone_height_condition d K a₀ α t y := ⟨hd, hadj, hrel, hΔ, ht, hW, h_loc_19991⟩
  obtain ⟨D, h_loc_17076, h_loc_20842, h_le_6526, h_loc_679, h_le_429, h_arg_3139, h_arg_1475⟩ := hC₁ L L' t y hlo_168
  obtain ⟨h_arg_12272, h_lt_688, h_arg_9340, h_arg_801⟩ := hC₂ L L' t y D hlo_168 h_loc_17076 h_loc_20842 h_le_6526 h_loc_679 h_le_429 h_arg_3139 h_arg_1475
  have hn : 0 < h_arg_12272 (den true) := h_lt_688.1
  have m₁₂ : C₁ ≤ max C₁ C₂ := le_max_left _ _
  obtain ⟨S, hSp, h_mem_2392, h_mem_2445⟩ := h_loc_13037 L L' t y D (h_arg_12272 (den true)) hlo_168 h_loc_17076
    (coordinate_height_mono m₁₂ h_loc_20842) (le_mul_of_le_coefficient hJ₁ m₁₂ h_le_6526)
    (le_mul_of_le_coefficient hJ₁ m₁₂ h_loc_679) (fun v => le_mul_of_le_coefficient hJ₁ m₁₂ (h_le_429 v))
    (le_mul_of_le_coefficient hJ₁ m₁₂ h_arg_3139) hn (le_mul_of_le_coefficient hJ₁ (le_max_right _ _) h_arg_9340)
  have h_le_6469 : C₁ ≤ max (max C₁ C₂) C₃ := le_trans m₁₂ (le_max_left _ _)
  obtain ⟨bounded_power_series_subring, h_loc_24510, h_arg_5620, hS₁, hS₂, h_loc_18089, h_exists_121, h_arg_6534, h_arg_10658⟩ := h_loc_13704 L L' t y D (h_arg_12272 (den true)) S hlo_168
    h_loc_17076 (coordinate_height_mono h_le_6469 h_loc_20842) (fun v => le_mul_of_le_coefficient hJ₁ h_le_6469 (h_le_429 v)) hSp h_mem_2392
    (le_mul_of_le_coefficient hJ₁ (le_max_right _ _) h_mem_2445)
  obtain ⟨h_loc_18295, h_loc_18158, h_arg_3618, h_arg_11012, h_arg_8471⟩ := h_le_3560 L L' t y bounded_power_series_subring S hSp hlo_168 h_loc_24510 h_arg_5620 hS₁ hS₂ h_exists_121 h_arg_6534 h_arg_10658
  have hnS : 0 < h_loc_18295 (den false) := h_loc_18158.1
  obtain ⟨h_arg_13291, h_loc_3589, h_arg_819⟩ := h_loc_16794 L L' t y D bounded_power_series_subring hlo_168 h_loc_17076 h_loc_24510
    (le_mul_of_le_coefficient hJ₁ (le_max_left _ _) h_le_6526) (le_mul_of_le_coefficient hJ₁ (le_max_right _ _) hS₁)
    (le_mul_of_le_coefficient hJ₁ (le_max_left _ _) h_loc_679) (le_mul_of_le_coefficient hJ₁ (le_max_right _ _) h_loc_18089)
  have m₁ : C₁ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_left _ _) (le_max_left _ _)
  have m₄ : C₄ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_right _ _) (le_max_left _ _)
  have m₂ : C₂ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_loc_20820 : C₅ ≤ max (max C₁ C₄) (max C₂ C₅) := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨h_le_5730, h_loc_10002⟩ := h_arg_13240 a a' L L' t y D bounded_power_series_subring (h_arg_12272 (den true)) (h_loc_18295 (den false)) hlo_168 h_loc_17076 h_loc_24510
    (le_mul_of_le_coefficient hJ₁ m₁ h_loc_679) (le_mul_of_le_coefficient hJ₁ m₄ hS₂)
    (le_mul_of_le_coefficient hJ₁ m₁ h_arg_3139) (le_mul_of_le_coefficient hJ₁ m₄ h_arg_6534)
    (le_mul_of_le_coefficient hJ₁ m₄ h_loc_18089) hn hnS (le_mul_of_le_coefficient hJ₁ m₂ h_arg_9340)
    (le_mul_of_le_coefficient hJ₁ h_loc_20820 h_arg_11012)
  obtain ⟨h_loc_22486, h_loc_16132⟩ := h_loc_15435 𝒞 (finrank ℚ L) (finrank ℚ L')
    (weighted_coefficient_pairing D bounded_power_series_subring (h_arg_12272 (den true)) (h_loc_18295 (den false)) g e a a') S h_le_5730 hSp
  let ζ : number_field_polynomial_2 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ := combine_polynomial_branches h_arg_12272 h_loc_18295 h_arg_13291 h_loc_22486
  obtain ⟨h_loc_22298, h_arg_9434⟩ := h_loc_16132 ζ fun _ => rfl
  have h_loc_18781 : D.Isw_100 _ _ true t y ζ := h_lt_688
  have h_loc_12394 : bounded_power_series_subring.Isw_100 _ _ false t y ζ := h_loc_18158
  have h_loc_15137 : weighted_table_relation _ _ D bounded_power_series_subring ζ := h_loc_3589
  have h_loc_14180 : dedekind_coefficient_condition _ _ (weighted_coefficient_pairing D bounded_power_series_subring (ζ (den true)) (ζ (den false)) g e a a') S ζ :=
    h_loc_22298
  obtain ⟨h_loc_8005, hunit⟩ := h_arg_8016 𝒞 g e d a a' K a₀ α L L' t y D bounded_power_series_subring S ζ hlo_168 h_loc_17076 h_loc_24510 h_loc_18781 h_loc_12394 h_loc_15137 h_loc_14180
  have hu : ζ (exists_alg_closed_valuation_extension 2) = (arithmetic_support_bound S (weighted_coefficient_pairing D bounded_power_series_subring (h_arg_12272 (den true)) (h_loc_18295 (den false))
      g e a a').num : ℤ) := by
    rw [h_loc_22298.2.2.2.1, zeta_zero_eq_num h_loc_22298]
  have ha₁ : 2 ≤ (a : ℝ) * ε := by
    have h₁ : 2 / ε ≤ (a : ℝ) := by
      have := Nat.le_ceil (2 / ε)
      have h₂ : ((⌈2 / ε⌉₊ + 1 : ℕ) : ℝ) ≤ a := by exact_mod_cast ha
      push_cast at h₂
      linarith
    exact (div_le_iff₀ hε).mp h₁
  have ha₀ : 0 < a := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp at ha₁; linarith
    · exact h
  have h_loc_4271 := h_arg_2312 a a' ha₀ L L' t y D bounded_power_series_subring (h_arg_12272 (den true)) (h_loc_18295 (den false)) S hlo_168 h_loc_17076 h_loc_20842 hSp h_mem_2392
    hn h_loc_24510 h_arg_5620 hnS h_arg_3618
  have h_loc_2007 : w_arith.derivation_finset_prod (h_arg_12272 (den true)) = Real.log (h_arg_12272 (den true)) := derivation_product_eq_log hn
  have hd₁ : (1 : ℝ) ≤ finrank ℚ L' := by exact_mod_cast Module.finrank_pos
  have ha₂ : (1 : ℝ) ≤ a := by exact_mod_cast ha₀
  have h_le_7110 : max C₂ 0 ≤ |C₂| := max_le (le_abs_self _) (abs_nonneg _)
  refine ⟨ζ, h_loc_8005, hunit, ?_, ?_, ?_, ?_⟩
  · rw [hu]
    exact_mod_cast prime_product_pos hSp _
  · intro l
    change w_arith.derivation_finset_prod (ζ l) ≤ C * (number_field_family_height t + 1)
    rcases l with ⟨c, l⟩ | l | i
    · cases c
      · exact le_mul_of_le_coefficient hJ₁ h_arg_13736 (h_arg_8471 _ rfl)
      · have h₁ := log_height_le_log_add hn (h_arg_801 (Sum.inl (true, l)) rfl)
        have h₂ := mul_le_mul_of_nonneg_right (le_abs_self C₂) hJ₁
        have h₃ := mul_le_mul_of_nonneg_right h_arg_11795 hJ₁
        change w_arith.derivation_finset_prod (h_arg_12272 _) ≤ C * (number_field_family_height t + 1)
        linarith [mul_nonneg (abs_nonneg C₂) blo_104]
    · exact le_mul_of_le_coefficient hJ₁ h_arg_946 (h_arg_819 l)
    · have h₁ := h_arg_9434 i
      have h₂ := mul_le_mul_of_nonneg_right (le_abs_self C₇)
        (mul_nonneg hsum hJ₁)
      have h₃ := mul_le_mul_of_nonneg_right h_arg_5023 hJ₁
      change w_arith.derivation_finset_prod (h_loc_22486 i) ≤ C * (number_field_family_height t + 1)
      linarith
  · intro l hl
    rcases l with ⟨c, l⟩ | l
    · cases c
      · exact absurd hl (by simp [has_left_tag])
      · have h₁ := log_height_le_log_add hn (h_arg_801 (Sum.inl (true, l)) rfl)
        change w_arith.derivation_finset_prod (h_arg_12272 _) ≤ w_arith.derivation_finset_prod (h_arg_12272 (den true)) + C
        rw [h_loc_2007]
        linarith [abs_nonneg C₂]
    · exact absurd hl (by simp [has_left_tag])
  · change (a' : ℝ) * w_arith.derivation_finset_prod (h_arg_12272 (den true)) + ε * a * (logHeight t / finrank ℚ L) / 2 ≤
      Real.log ((ζ (exists_alg_closed_valuation_extension 2) : ℤ) : ℝ)
    rw [hu, h_loc_2007, ← hN, Int.cast_natCast]
    set Q := (g : ℝ) * (logHeight (fun f => aeval (𝒞.extend_coordinates t y) (𝒞.W f)) / finrank ℚ L') -
      e * number_field_family_height t - g * (Real.log |(discr L : ℝ)| / finrank ℚ L) with hQ
    have hQ₁ : ε * number_field_family_height t + C < Q := by rw [hQ]; linarith
    have eventually_det_norm_controls_sum : (1 : ℝ) ≤ a * finrank ℚ L' := one_le_mul_of_one_le_of_one_le ha₂ hd₁
    have h₁ := mul_le_mul_of_nonneg_left hQ₁.le (by positivity : (0 : ℝ) ≤ a * finrank ℚ L')
    have h₂ : (a : ℝ) * ε / 2 ≤ finrank ℚ L' * ((a : ℝ) * ε - 1) := by
      have h := mul_le_mul_of_nonneg_right hd₁ (by linarith : (0 : ℝ) ≤ a * ε - 1)
      linarith
    have h₃ := mul_le_mul_of_nonneg_right h₂ blo_104
    have h₄ := mul_le_mul_of_nonneg_right eventually_det_norm_controls_sum hC₀
    have h₅ := mul_le_mul_of_nonneg_right (le_abs_self C₈) hsum
    linarith

end w_arith.AbelianHeights_1
