import P.LocalSumAddBaseLeBound_M55182
import P.IdealEstimateLinearIndependence_M28107

noncomputable section
namespace w_arith.AllDegreesForm_1
open NumberField Module NumberFieldAbsoluteValue

section Lemmas
variable {F : Type} [Field F] [NumberField F]

private lemma house_le_of_forall_le {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨φ⟩ := (inferInstance : Nonempty (F →+* ℂ))
  have hB : 0 ≤ B := by
    have h0 := h (InfinitePlace.mk φ)
    rw [InfinitePlace.apply] at h0
    exact (norm_nonneg _).trans h0
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun ψ => ?_
  rw [canonicalEmbedding.apply_at]
  have h1 := h (InfinitePlace.mk ψ)
  rwa [InfinitePlace.apply] at h1

private lemma le_exp_pos_log (x : ℝ) : x ≤ Real.exp (Real.posLog x) := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (Real.exp_pos _).le
  · calc x = Real.exp (Real.log x) := (Real.exp_log hx).symm
      _ ≤ Real.exp (Real.posLog x) := Real.exp_le_exp.mpr (le_max_right _ _)

private lemma ideal_log_sum_estimate {D ε : ℝ} (hD : 2 * matrix_height_constant F + 5 ≤ D) (hε : 0 < ε)
    (J : Ideal (𝓞 F)) (blo_104 : J ≠ ⊥) (Z : InfinitePlace F → ℝ) (int_109 : ∀ w, 0 ≤ Z w)
    (hsum : Real.log (Ideal.absNorm J) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (Real.exp (7 * D) * Z w / (4 * ε)) ≤
        2 * finrank ℚ F * D) :
    ∃ a ∈ J, a ≠ 0 ∧ ∀ w : InfinitePlace F, w (a : F) ≤ Real.exp (4 * D) ∧ w (a : F) * Z w ≤ ε := by
  obtain ⟨-, h_le_2791, -, matrix_geometry_eq⟩ := degree_bound_lower_estimates hD
  have hμ : 0 < degree_exponential_bound F := by
    unfold degree_exponential_bound
    have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
    positivity
  obtain ⟨p, hp⟩ : ∃ p : InfinitePlace F → ℝ,
      p = fun w => Real.posLog (Real.exp (4 * D) * Z w / ε) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : InfinitePlace F → ℝ,
      N = fun w => Real.exp (4 * D - p w - Real.log (3 * degree_exponential_bound F)) := ⟨_, rfl⟩
  have h_le_1119 : ∀ w, 0 < N w := fun w => by rw [hN]; exact Real.exp_pos _
  have h_loc_2275 : ∀ w, 3 * degree_exponential_bound F * N w = Real.exp (4 * D - p w) := by
    intro w
    rw [hN]
    dsimp only
    rw [Real.exp_sub (4 * D - p w), Real.exp_log (by positivity)]
    field_simp
  have hp0 : ∀ w, 0 ≤ p w := fun w => by rw [hp]; exact Real.posLog_nonneg
  have h_loc_16021 : (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 := by
    simpa [FractionalIdeal.coeIdeal_eq_zero] using blo_104
  have h_loc_331 : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have matrix_submodule_geometry : 5 ≤ D := by linarith
  have h4 : 4 * Real.exp (4 * D) ≤ Real.exp (7 * D) := by
    have he : Real.exp (7 * D) = Real.exp (3 * D) * Real.exp (4 * D) := by
      rw [← Real.exp_add]; ring_nf
    have h3 : (4 : ℝ) ≤ Real.exp (3 * D) := by
      have := Real.add_one_le_exp (3 * D); linarith
    rw [he]
    exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
  have hlo_148 : ∀ w, p w ≤ Real.posLog (Real.exp (7 * D) * Z w / (4 * ε)) := by
    intro w
    rw [hp]
    have h_loc_4923 := int_109 w
    apply Real.posLog_le_posLog
    · have : 0 ≤ Real.exp (4 * D) * Z w / ε := by positivity
      linarith
    · rw [div_le_div_iff₀ hε (by positivity)]
      have := mul_le_mul_of_nonneg_right h4 (mul_nonneg h_loc_4923 hε.le)
      nlinarith
  have hnorm : ((FractionalIdeal.absNorm (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) : ℚ) : ℝ) ≤
      ∏ w, N w ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm]
    have h_loc_8441 : (0 : ℝ) < Ideal.absNorm J := by
      exact_mod_cast Nat.pos_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff] using blo_104)
    have height_bound_prod : ∏ w, N w ^ w.mult = Real.exp (∑ w : InfinitePlace F,
        (w.mult : ℝ) * (4 * D - p w - Real.log (3 * degree_exponential_bound F))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun w _ => ?_
      rw [hN]
      dsimp only
      rw [← Real.exp_nat_mul]
    rw [height_bound_prod]
    push_cast
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∑ w : InfinitePlace F, (w.mult : ℝ) * (4 * D - p w - Real.log (3 * degree_exponential_bound F)) =
        finrank ℚ F * (4 * D - Real.log (3 * degree_exponential_bound F)) - ∑ w : InfinitePlace F,
          (w.mult : ℝ) * p w := by
      rw [← h_loc_331, Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun w _ => by ring
    have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * p w ≤ ∑ w : InfinitePlace F,
        (w.mult : ℝ) * Real.posLog (Real.exp (7 * D) * Z w / (4 * ε)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hlo_148 w) (Nat.cast_nonneg _)
    have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    have hlo_102 : 0 ≤ (finrank ℚ F : ℝ) * (2 * D - Real.log (3 * degree_exponential_bound F)) :=
      mul_nonneg has_matrix_derivative_at_ratio (by linarith)
    calc (Ideal.absNorm J : ℝ) = Real.exp (Real.log (Ideal.absNorm J)) := (Real.exp_log h_loc_8441).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]; nlinarith)
  obtain ⟨u, hu, h_loc_19390⟩ :=
    ideal_estimate_linear_independence F (J : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) N h_loc_16021 h_le_1119 hnorm
  obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hu
  have hwa : ∀ w : InfinitePlace F, w (a : F) ≤ Real.exp (4 * D - p w) := fun w => by
    rw [← h_loc_2275]; exact (h_loc_19390 w).2
  refine ⟨a, ha, ?_, fun w => ⟨?_, ?_⟩⟩
  · intro h0
    have wei_121 : InfinitePlace F := Classical.arbitrary _
    have h1 := (h_loc_19390 wei_121).1
    rw [h0] at h1
    simp only [map_zero] at h1
    have := mul_pos hμ (h_le_1119 wei_121)
    linarith
  · exact (hwa w).trans (Real.exp_le_exp.mpr (by linarith [hp0 w]))
  · have hx' : p w = Real.posLog (Real.exp (4 * D) * Z w / ε) := by rw [hp]
    have h1 : w (a : F) * Z w ≤ Real.exp (4 * D - p w) * Z w :=
      mul_le_mul_of_nonneg_right (hwa w) (int_109 w)
    have h2 : Real.exp (4 * D - p w) * Z w =
        (Real.exp (4 * D) * Z w / ε) * ε * Real.exp (- p w) := by
      rw [sub_eq_add_neg, Real.exp_add]; field_simp
    have h3 : (Real.exp (4 * D) * Z w / ε) * ε * Real.exp (- p w) ≤
        Real.exp (p w) * ε * Real.exp (- p w) := by
      rw [hx']
      gcongr
      exact le_exp_pos_log _
    have h5 : Real.exp (p w) * ε * Real.exp (- p w) = ε := by
      rw [mul_comm (Real.exp (p w)), mul_assoc, ← Real.exp_add]; simp
    linarith

private lemma denominator_ideal_zero : denominator_ideal_2 (0 : F) = ⊤ := by
  refine (Ideal.eq_top_iff_one _).2 ?_
  rw [mem_denominator_ideal_iff]
  intro i
  exact ⟨0, by simp⟩

private lemma infinite_place_sub_le {R ε D : ℝ} (hR : 0 < R) (hε : 0 < ε) {g y : F}
    (h : local_sum_add_base_le_bound R ε D g y) (w : InfinitePlace F) :
    w (g - y) ≤ ε / R * Real.exp (finrank ℚ F * D) := by
  obtain ⟨-, hb⟩ := h
  have hN : 0 ≤ Real.log (Ideal.absNorm (denominator_ideal_2 y)) := Real.log_natCast_nonneg _
  have h_loc_5629 : (w.mult : ℝ) * Real.posLog (R * w (g - y) / ε) ≤
      ∑ v : InfinitePlace F, v.mult * Real.posLog (R * v (g - y) / ε) :=
    Finset.single_le_sum
      (f := fun v : InfinitePlace F => (v.mult : ℝ) * Real.posLog (R * v (g - y) / ε))
      (fun v _ => mul_nonneg (by positivity) Real.posLog_nonneg) (Finset.mem_univ w)
  have mat_106 : Real.posLog (R * w (g - y) / ε) ≤ finrank ℚ F * D := by
    have h1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
    have h0 := Real.posLog_nonneg (x := R * w (g - y) / ε)
    nlinarith
  have hx0 : 0 ≤ w (g - y) := apply_nonneg w _
  rcases hx0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · have hq : 0 < R * w (g - y) / ε := by positivity
    have exh_100 : Real.log (R * w (g - y) / ε) ≤ finrank ℚ F * D := by
      rw [Real.posLog_apply] at mat_106
      exact le_trans (le_max_right _ _) mat_106
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : R * w (g - y) / ε ≤ Real.exp (finrank ℚ F * D) := by
      rw [← Real.exp_log hq]; exact Real.exp_le_exp.2 exh_100
    rw [div_le_iff₀ hε] at parabolic_lie_automorphism_exp_of_nilpotent_ad
    rw [div_mul_eq_mul_div, le_div_iff₀ hR]
    nlinarith

private lemma infinite_place_error_bound {R ε D : ℝ} (hR : 0 < R) (hε : 0 < ε) (t : Finset F) (y : F → F)
    (ht : ∀ u ∈ t.powerset, local_sum_add_base_le_bound R ε D (∑ g ∈ u, g) (∑ g ∈ u, y g))
    (V : InfinitePlace F → ℝ) (hV : ∀ w, V w = 0 ∨ ∃ g ∈ t, 0 ≤ V w ∧ V w ≤ w (g - y g)) :
    Real.log (Ideal.absNorm (t.inf fun g => denominator_ideal_2 (y g))) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (R * V w / (2 * ε)) ≤ 2 * finrank ℚ F * D := by
  have hN : (0 : ℝ) < 2 ^ t.card := by positivity
  have h_loc_13933 : (2 : ℝ) ^ t.card * Real.log (Ideal.absNorm (t.inf fun g => denominator_ideal_2 (y g))) ≤
      2 * ∑ u ∈ t.powerset, Real.log (Ideal.absNorm (denominator_ideal_2 (∑ g ∈ u, y g))) := by
    have hle := denominator_powerset_product_le t y 0
    simp only [zero_add] at hle
    have hdvd := Ideal.absNorm_dvd_absNorm_of_le hle
    simp only [map_pow, map_prod] at hdvd
    have height_bound_prod : (∏ u ∈ t.powerset, Ideal.absNorm (denominator_ideal_2 (∑ g ∈ u, y g)) ^ 2) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro u hu
      exact pow_ne_zero _ fun h => (ht u hu).1 (Ideal.absNorm_eq_zero_iff.1 h)
    have hpos := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero height_bound_prod hdvd)
    have hle' := Nat.le_of_dvd (Nat.pos_of_ne_zero height_bound_prod) hdvd
    have h_loc_10827 : ((Ideal.absNorm (t.inf fun g => denominator_ideal_2 (y g)) ^ 2 ^ t.card : ℕ) : ℝ) ≤
        ((∏ u ∈ t.powerset, Ideal.absNorm (denominator_ideal_2 (∑ g ∈ u, y g)) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hle'
    have exh_100 := Real.log_le_log (by exact_mod_cast hpos) h_loc_10827
    push_cast at exh_100
    rw [Real.log_pow, Real.log_prod] at exh_100
    · simp only [Real.log_pow] at exh_100
      rw [Finset.mul_sum]
      push_cast at exh_100
      exact exh_100
    · intro u hu
      exact pow_ne_zero _ (by exact_mod_cast fun h => (ht u hu).1 (Ideal.absNorm_eq_zero_iff.1 h))
  have h_loc_5752 : ∀ w : InfinitePlace F, (2 : ℝ) ^ t.card * Real.posLog (R * V w / (2 * ε)) ≤
      2 * ∑ u ∈ t.powerset, Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε) := by
    intro w
    rcases hV w with h0 | ⟨g, hg, hV0, h_loc_3394⟩
    · rw [h0]
      simp only [mul_zero, zero_div, Real.posLog_zero]
      exact mul_nonneg zero_le_two (Finset.sum_nonneg fun u _ => Real.posLog_nonneg)
    · have hc : 0 ≤ R / ε := by positivity
      have key := pos_log_le_powerset_sum        t (fun h => h - y h) 0 w hc hg
      have h1 : Real.posLog (R * V w / (2 * ε)) ≤ Real.posLog (R / ε * w (g - y g) / 2) := by
        apply Real.posLog_le_posLog
        · have : 0 ≤ R * V w / (2 * ε) := by positivity
          linarith
        · rw [show R * V w / (2 * ε) = R / ε * V w / 2 by ring]
          gcongr
      have h2 : ∀ u ∈ t.powerset, Real.posLog (R / ε * w (0 + ∑ h ∈ u, (h - y h))) =
          Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε) := by
        intro u _
        rw [zero_add, Finset.sum_sub_distrib]
        ring_nf
      rw [Finset.sum_congr rfl h2] at key
      calc (2 : ℝ) ^ t.card * Real.posLog (R * V w / (2 * ε))
          ≤ 2 ^ t.card * Real.posLog (R / ε * w (g - y g) / 2) := by gcongr
        _ ≤ _ := key
  have h_loc_12195 : ∑ u ∈ t.powerset, (Real.log (Ideal.absNorm (denominator_ideal_2 (∑ g ∈ u, y g))) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) *
        Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε)) ≤
      2 ^ t.card * (finrank ℚ F * D) := by
    calc _ ≤ ∑ u ∈ t.powerset, ((finrank ℚ F : ℝ) * D) :=
          Finset.sum_le_sum fun u hu => (ht u hu).2
      _ = _ := by rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]; push_cast; ring
  have h_loc_3471 : (2 : ℝ) ^ t.card * (Real.log (Ideal.absNorm (t.inf fun g => denominator_ideal_2 (y g))) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (R * V w / (2 * ε))) ≤
      2 ^ t.card * (2 * finrank ℚ F * D) := by
    rw [mul_add, Finset.mul_sum]
    calc _ ≤ 2 * ∑ u ∈ t.powerset, Real.log (Ideal.absNorm (denominator_ideal_2 (∑ g ∈ u, y g))) +
          ∑ w : InfinitePlace F, (w.mult : ℝ) *
            (2 * ∑ u ∈ t.powerset, Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε)) := by
          refine add_le_add h_loc_13933 (Finset.sum_le_sum fun w _ => ?_)
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (h_loc_5752 w) (by positivity)
      _ = 2 * ∑ u ∈ t.powerset, (Real.log (Ideal.absNorm (denominator_ideal_2 (∑ g ∈ u, y g))) +
          ∑ w : InfinitePlace F, (w.mult : ℝ) *
            Real.posLog (R * w (∑ g ∈ u, g - ∑ g ∈ u, y g) / ε)) := by
          rw [Finset.sum_add_distrib, mul_add]
          congr 1
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 2 * (2 ^ t.card * (finrank ℚ F * D)) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h_loc_3471 hN

private lemma finite_approximation_height_bound {S : Set F} {D ε : ℝ} (hD : 2 * matrix_height_constant F + 5 ≤ D) (hε : 0 < ε)
    (congruent_one_pow : ε ≤ 1) (y : F → F) (hy : ∀ g ∈ S, local_sum_add_base_le_bound (Real.exp (7 * D)) ε D g (y g))
    (hB : ∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
      ∃ z, local_sum_add_base_le_bound (Real.exp (7 * D)) ε D (∑ g ∈ t, g) z)
    (t : Finset F) (ht : (t : Set F) ⊆ S) (hc : (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1) :
    local_sum_add_base_le_bound (Real.exp (7 * D)) ε D (∑ g ∈ t, g) (∑ g ∈ t, y g) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    have h5 : (5 : ℝ) ≤ D := by obtain ⟨h1, -, h2, -⟩ := degree_bound_lower_estimates hD; linarith
    have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ finrank ℚ F := by positivity
    obtain ⟨z, hz⟩ := hB ∅ (by simp) (by simp; nlinarith)
    have h0 : local_sum_add_base_le_bound (Real.exp (7 * D)) ε D ((0 : F) + 0) z := by simpa using hz
    have := local_sum_bound_combination hD hε congruent_one_pow hz hz h0
    have h_loc_8439 : z = 0 := by simpa using this
    simpa [h_loc_8439] using hz
  | insert a t ha ih =>
    have polynomial_criterion_of_level_bounds : (t : Set F) ⊆ S := fun x hx => ht (by simp [hx])
    have hct : (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 := by
      refine le_trans ?_ hc
      exact_mod_cast Finset.card_le_card (Finset.subset_insert a t)
    obtain ⟨z, hz⟩ := hB (insert a t) ht hc
    rw [Finset.sum_insert ha] at hz ⊢
    have hz' := local_sum_bound_combination hD hε congruent_one_pow (hy a (ht (by simp))) (ih polynomial_criterion_of_level_bounds hct) hz
    rw [Finset.sum_insert ha, ← hz']
    exact hz

end Lemmas

theorem auxiliary_mv_polynomial : bounded_common_denominator := by
  intro F _ _ S D ε hD hε congruent_one_pow hS
  classical
  obtain ⟨hdisc, hcov, hD1, analytic_norm_bound_eq⟩ := degree_bound_lower_estimates hD
  set R := Real.exp (7 * D) with h_loc_18331
  have hR : 0 < R := Real.exp_pos _
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hB : ∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
      ∃ z, local_sum_add_base_le_bound R ε D (∑ g ∈ t, g) z := fun t ht hc => exists_local_approximation (hS t ht hc)
  have h_loc_6107 : ∀ g ∈ S, ∃ z, local_sum_add_base_le_bound R ε D g z := by
    intro g hg
    obtain ⟨z, hz⟩ := hB {g} (by simpa using hg) (by simp; nlinarith)
    exact ⟨z, by simpa using hz⟩
  set y : F → F := fun g => if h : g ∈ S then Classical.choose (h_loc_6107 g h) else 0 with h_arg_2900
  have hy : ∀ g ∈ S, local_sum_add_base_le_bound R ε D g (y g) := by
    intro g hg
    simp only [h_arg_2900, hg, ↓reduceDIte]
    exact Classical.choose_spec (h_loc_6107 g hg)
  have hI : ∀ g, denominator_ideal_2 (y g) ≠ ⊥ := by
    intro g
    by_cases hg : g ∈ S
    · exact (hy g hg).1
    · simp [h_arg_2900, hg, denominator_ideal_zero]
  have hsum := finite_approximation_height_bound hD hε congruent_one_pow y hy hB
  rcases S.eq_empty_or_nonempty with h_loc_16074 | eva_108
  · refine ⟨1, one_ne_zero, house_le_of_forall_le fun w => ?_, by simp [h_loc_16074]⟩
    simpa using Real.one_le_exp (by linarith)
  have hbdd : ∀ w : InfinitePlace F, BddAbove ((fun g => w (g - y g)) '' S) := by
    intro w
    refine ⟨ε / R * Real.exp (finrank ℚ F * D), ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact infinite_place_sub_le hR hε (hy g hg) w
  set Z : InfinitePlace F → ℝ := fun w => sSup ((fun g => w (g - y g)) '' S) with h_arg_7554
  have h_le_4196 : ∀ w, ∀ g ∈ S, w (g - y g) ≤ Z w :=
    fun w g hg => le_csSup (hbdd w) ⟨g, hg, rfl⟩
  have h_diff : ∀ w, 0 ≤ Z w := by
    intro w
    obtain ⟨g, hg⟩ := eva_108
    exact le_trans (by positivity) (h_le_4196 w g hg)
  have h_loc_18451 : ∀ w : InfinitePlace F, ∃ g ∈ S, Z w / 2 ≤ w (g - y g) := by
    intro w
    rcases (h_diff w).eq_or_lt with h0 | hpos
    · obtain ⟨g, hg⟩ := eva_108
      exact ⟨g, hg, by rw [← h0]; simp⟩
    · obtain ⟨_, ⟨g, hg, rfl⟩, hlt⟩ :=
        exists_lt_of_lt_csSup (eva_108.image _) (show Z w / 2 < Z w by linarith)
      exact ⟨g, hg, hlt.le⟩
  choose exists_simultaneous_valuation_decomposition h_arg_351 h_loc_18451 using h_loc_18451
  set k₀ : ℕ := ⌈3 * finrank ℚ F * D⌉₊ with hk₀
  have h_loc_11418 : (k₀ : ℝ) ≤ 3 * finrank ℚ F * D + 1 :=
    (Nat.ceil_lt_add_one (by nlinarith)).le
  have h_loc_2764 : ∀ t : Finset F, (t : Set F) ⊆ S → (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 →
      Real.log (Ideal.absNorm (t.inf fun g => denominator_ideal_2 (y g))) ≤ 2 * finrank ℚ F * D := by
    intro t ht hc
    have := infinite_place_error_bound hR hε t y
      (fun u hu => hsum u (fun x hx => ht (Finset.mem_powerset.1 hu hx))
        (le_trans (by exact_mod_cast Finset.card_le_card (Finset.mem_powerset.1 hu)) hc))
      (fun _ => 0) (fun _ => Or.inl rfl)
    simpa using this
  obtain ⟨t₀, h_arg_8503, h_loc_23041, ht₀⟩ := exists_bounded_ideal_intersection S (fun g => denominator_ideal_2 (y g)) hI
    (Real.exp (2 * finrank ℚ F * D)) k₀ (by
      have h_loc_20489 : 0 < (finrank ℚ F : ℝ) * D := by nlinarith
      have hl : (2 : ℝ) / 3 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have hk : 3 * (finrank ℚ F : ℝ) * D ≤ k₀ := Nat.le_ceil _
      calc Real.exp (2 * finrank ℚ F * D) < Real.exp (Real.log 2 * k₀) :=
            Real.exp_lt_exp.2 (by nlinarith)
        _ = 2 ^ k₀ := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]) (by
      intro t ht hc
      have hpos : 0 < (Ideal.absNorm (t.inf fun g => denominator_ideal_2 (y g)) : ℝ) :=
        Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h =>
          finite_ideal_intersection_ne_bot _ hI _ (Ideal.absNorm_eq_zero_iff.1 h))
      have := h_loc_2764 t ht (by
        have : (t.card : ℝ) ≤ k₀ := by exact_mod_cast hc
        nlinarith)
      calc (Ideal.absNorm (t.inf fun g => denominator_ideal_2 (y g)) : ℝ)
          = Real.exp (Real.log (Ideal.absNorm (t.inf fun g => denominator_ideal_2 (y g)))) :=
            (Real.exp_log hpos).symm
        _ ≤ Real.exp (2 * finrank ℚ F * D) := Real.exp_le_exp.2 this)
  set t := t₀ ∪ Finset.univ.image exists_simultaneous_valuation_decomposition with h_arg_10601
  have htS : (t : Set F) ⊆ S := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · exact h_arg_8503 h
    · obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 h
      exact h_arg_351 w
  have h_le_1181 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
    rw [← InfinitePlace.sum_mult_eq, ← Finset.card_univ, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun w _ => InfinitePlace.mult_pos
  have htc : (t.card : ℝ) ≤ 5 * finrank ℚ F * D + 1 := by
    have h1 : t.card ≤ t₀.card + (Finset.univ.image exists_simultaneous_valuation_decomposition).card := Finset.card_union_le _ _
    have h2 : (Finset.univ.image exists_simultaneous_valuation_decomposition).card ≤ Fintype.card (InfinitePlace F) :=
      Finset.card_image_le.trans (by simp)
    have : (t.card : ℝ) ≤ k₀ + finrank ℚ F := by
      exact_mod_cast h1.trans (add_le_add h_loc_23041 (h2.trans h_le_1181))
    nlinarith
  have h_loc_21451 := infinite_place_error_bound hR hε t y
    (fun u hu => hsum u (fun x hx => htS (Finset.mem_powerset.1 hu hx))
      (le_trans (by exact_mod_cast Finset.card_le_card (Finset.mem_powerset.1 hu)) htc))
    (fun w => Z w / 2) (fun w => Or.inr ⟨exists_simultaneous_valuation_decomposition w, by simp [h_arg_10601], by linarith [h_diff w], h_loc_18451 w⟩)
  set J := t.inf fun g => denominator_ideal_2 (y g) with h_loc_2352
  have blo_104 : J ≠ ⊥ := finite_ideal_intersection_ne_bot _ hI _
  have h_le_7274 : ∀ g ∈ S, J ≤ denominator_ideal_2 (y g) := fun g hg =>
    le_trans (Finset.inf_mono Finset.subset_union_left) (ht₀ g hg)
  obtain ⟨a, haJ, ha0, ha⟩ := ideal_log_sum_estimate hD hε J blo_104 Z h_diff (by
    convert h_loc_21451 using 4 with w
    rw [h_loc_18331]
    ring_nf)
  refine ⟨a, ha0, house_le_of_forall_le fun w => (ha w).1, fun g hg => ?_⟩
  refine ⟨(a : F) * y g, (mem_denominator_ideal_iff).1 (h_le_7274 g hg haJ), house_le_of_forall_le fun w => ?_⟩
  have : (a : F) * g - (a : F) * y g = (a : F) * (g - y g) := by ring
  rw [this, map_mul]
  calc w (a : F) * w (g - y g) ≤ w (a : F) * Z w :=
        mul_le_mul_of_nonneg_left (h_le_4196 w g hg) (by positivity)
    _ ≤ ε := (ha w).2


theorem auxiliary_arithmetic_polynomial_condition : bounded_common_denominator := auxiliary_mv_polynomial

end w_arith.AllDegreesForm_1
