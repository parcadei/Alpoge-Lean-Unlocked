module
public import P.WeightedPlaceVector_M58418
public import P.GaloisFieldMeasureCondition_M09036
public import P.UltrascaleLowerBounds_M82894
public import P.ExistsUniformAuxiliaryThreshold_M63088
public import P.RankOneFamilyEstimate_M97058
public import P.OneLePolynomialSize_M04715
public import P.ExistsBoundedAnnihilatorOfAeval_M11961

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal

namespace com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticBalls
open com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem place_coordinate_index_injective_label {κ : Type} {Ps : Finset (PadicComplexValuation L)} {n : ℕ} (p : Ps) {j j' : ℕ} {α α' : κ}
    (h : (place_coordinate_index p j α : local_coordinate_family κ Ps n) = place_coordinate_index p j' α') : α = α' := by
  unfold place_coordinate_index at h
  split_ifs at h <;> simp_all

theorem local_coordinate_index_eq_inr {κ : Type} {Ps : Finset (PadicComplexValuation L)} {n : ℕ} (p : Ps) {j : ℕ} (hj : j ≠ 0) (α : κ) :
    (place_coordinate_index p j α : local_coordinate_family κ Ps n) =
      Sum.inr (p, α, ⟨(j - 1) % (2 * n + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩) := if_neg hj

theorem place_coordinate_ne_succ {κ : Type} {Ps : Finset (PadicComplexValuation L)} {n : ℕ} (p : Ps) {j : ℕ} (hj : j ≤ 2 * n) (α : κ) :
    (place_coordinate_index p j α : local_coordinate_family κ Ps n) ≠ place_coordinate_index p (j + 1) α := by
  intro h
  rw [local_coordinate_index_eq_inr p (Nat.succ_ne_zero j)] at h
  by_cases h0 : j = 0
  · subst h0
    simp [place_coordinate_index] at h
  · rw [local_coordinate_index_eq_inr p h0] at h
    simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and] at h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem compare_by_coordinate_updates {κ ν : Type} [Fintype κ] [DecidableEq κ] (F : (κ → ν) → ℝ) (a b : κ → ν) (ε : ℝ)
    (h : ∀ (M : Finset κ) (α₀ : κ), α₀ ∉ M →
      F (fun α => if α ∈ M then b α else a α) ≤
        F (Function.update (fun α => if α ∈ M then b α else a α) α₀ (b α₀)) + ε) :
    F a ≤ F b + Fintype.card κ * ε := by
  have key : ∀ M : Finset κ, F a ≤ F (fun α => if α ∈ M then b α else a α) + M.card * ε := by
    intro M
    induction M using Finset.induction_on with
    | empty => simp
    | insert x M hx ih =>
      have h1 := h M x hx
      have e : Function.update (fun α => if α ∈ M then b α else a α) x (b x) =
          fun α => if α ∈ insert x M then b α else a α := by
        funext α
        by_cases hα : α = x
        · subst hα; simp
        · simp [Function.update, hα]
      rw [e] at h1
      rw [Finset.card_insert_of_notMem hx]
      push_cast
      linarith
  have := key Finset.univ
  simpa using this

theorem le_shift_add_mul_error (G : ℕ → ℝ) (n k : ℕ) (ε : ℝ) (h : ∀ j, n ≤ j → j < n + k → G j ≤ G (j + 1) + ε) :
    G n ≤ G (n + k) + k * ε := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (fun j hj hjk => h j hj (by omega))
    have h2 := h (n + k) (by omega) (by omega)
    show G n ≤ G (n + k + 1) + ((k + 1 : ℕ) : ℝ) * ε
    push_cast
    linarith

theorem pow_mul_exp_scale_le_half (β η a t P : ℝ) (f : ℕ) (hβ : 0 < β) (hf : 1 ≤ f) (hP : 0 < P)
    (h_lt_382 : 16 * Real.exp ((t - a) * η) ≤ P) :
    P ^ (f - 1) * (β * Real.exp (t * η)) ≤ P ^ f * (β * Real.exp (a * η)) / 2 := by
  have hA : 0 ≤ P ^ (f - 1) * (β * Real.exp (a * η)) := by positivity
  have he : Real.exp (t * η) = Real.exp (a * η) * Real.exp ((t - a) * η) := by
    rw [← Real.exp_add]; ring_nf
  have hPf : P ^ f = P ^ (f - 1) * P := by rw [← pow_succ]; congr 1; omega
  rw [he, hPf]
  have h2 : Real.exp ((t - a) * η) ≤ P / 2 := by linarith [Real.exp_pos ((t - a) * η)]
  calc P ^ (f - 1) * (β * (Real.exp (a * η) * Real.exp ((t - a) * η)))
      = (P ^ (f - 1) * (β * Real.exp (a * η))) * Real.exp ((t - a) * η) := by ring
    _ ≤ (P ^ (f - 1) * (β * Real.exp (a * η))) * (P / 2) := mul_le_mul_of_nonneg_left h2 hA
    _ = P ^ (f - 1) * P * (β * Real.exp (a * η)) / 2 := by ring

theorem pow_pred_mul_le_half (x y P : ℝ) (f : ℕ) (hx : 0 ≤ x) (hf : 1 ≤ f) (hP : 0 < P) (h : 4 * x / P ≤ y) :
    P ^ (f - 1) * x ≤ P ^ f * y / 2 := by
  have hPf : P ^ f = P ^ (f - 1) * P := by rw [← pow_succ]; congr 1; omega
  have hq : 0 ≤ P ^ (f - 1) := by positivity
  have h' : 4 * x ≤ y * P := by rwa [div_le_iff₀ hP] at h
  rw [hPf]
  nlinarith [mul_le_mul_of_nonneg_left h' hq, mul_nonneg hq hx]

theorem finite_ball_bound_mono (g : FiniteSetWithZeroAndFinset) {i i' : ℕ} (h : i ≤ i') : ball_scale g i ≤ ball_scale g i' := by
  unfold ball_scale
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 h) g.inv_sq_pos.le)) g.beta_condition.le

theorem base_le_ball_scale (g : FiniteSetWithZeroAndFinset) (i : ℕ) : g.β ≤ ball_scale g i := by
  have := finite_ball_bound_mono g (Nat.zero_le i)
  simpa [ball_scale] using this

theorem exp_neg_mul_ball_scale_succ (g : FiniteSetWithZeroAndFinset) (i : ℕ) : Real.exp (-g.η) * ball_scale g (i + 1) = ball_scale g i := by
  unfold ball_scale
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  push_cast
  ring

end com_125.Field.Quantitative_1.subspace_bound_condition.ArithmeticBalls

namespace com_125.Field.Quantitative_1.subspace_bound_condition
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem exists_galois_scale_threshold (hH : galois_field_measure_condition L) : ∃ h_arg_2484 : ℕ, 10 ≤ h_arg_2484 ∧ ∀ c₂ : ℕ, h_arg_2484 ≤ c₂ → ∀ cF : ℕ, c₂ ≤ cF → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (σ : L ≃ₐ[ℚ] L) (κ : Type) [Fintype κ] [DecidableEq κ]
      (iA is_term_binary_apply : κ → ℕ) (S : κ → ValuativeRankOneBounds g) (q : κ → ℕ) [∀ α, NeZero (q α)]
      (J : ∀ α, w.scaled_measure_family sc (q α) (fun τ' => (conjugate_bound_family σ (g.rank_one_bounds_of_indices (iA α) (is_term_binary_apply α)) (S α) τ').concatenate_intervals))
      (Θ : κ → Type) [∀ α, Fintype (Θ α)] [∀ α, DecidableEq (Θ α)] [∀ α, Nonempty (Θ α)]
      (X : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (q α)) (V : ∀ α, characteristic_locus → Θ α) (Ps : Finset (PadicComplexValuation L)) (s : κ → PadicComplexValuation L → ℝ),
      UltrafilterGaloisBounds w c sc g σ iA is_term_binary_apply S q X V Ps s →
      σ ≠ 1 →
    ∀ U : ValuativeScaleFamily w c c₂ cF sc g σ iA is_term_binary_apply S q J X V Ps, letI := U.lv.h_arg_7989; ∀ p (hp : p ∈ Ps),
      matrix_family_bilinear_form (w.map_105 p (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq))
               (w.map_105 p ((U.ctx p hp).U.small_range_observable _ ((U.ctx p hp).small_range_sequence_of_bounds fun α => (U.paired_bounds p hp).2 _)
                 fun α => U.lv.normalization_eq (place_coordinate_index ⟨p, hp⟩ sc.n α))) ≤
        matrix_family_bilinear_form (w.map_105 p (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq))
          (w.map_105 p ((U.ctx p hp).U.small_range_observable _ ((U.ctx p hp).small_range_sequence_of_bounds fun α => (U.paired_bounds p hp).2 _)
            fun α => U.lv.normalization_eq (place_coordinate_index ⟨p, hp⟩ (2 * sc.n + 1) α))) +
        (sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ := by

  obtain ⟨isa_101, h_loc_24499, hA⟩ := exists_uniform_galois_threshold_2 hH
  obtain ⟨coordinate_transform, h_loc_13642, hB⟩ := exists_large_galois_threshold hH
  refine ⟨max isa_101 coordinate_transform, le_trans (by norm_num) (le_trans h_loc_24499 (le_max_left _ _)), ?_⟩
  intro c₂ hc₂ cF hcF
  obtain ⟨c1, h1⟩ := exists_rank_one_scale_threshold (L := L) c₂ cF
  obtain ⟨c2, h2⟩ := exists_rank_one_scale_threshold_1 (L := L) c₂ cF
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, h3⟩ := exists_uniform_rank_one_threshold (L := L) c₂ cF
  obtain ⟨integer_ring_criterion_of_saturation, h4⟩ := QuotientMeasure.rank_one_family_estimate hH c₂ cF
  refine ⟨max (max c1 c2) (max curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation), ?_⟩
  intro c hc w sc g σ κ _ _ iA is_term_binary_apply S q _ J Θ _ _ _ X V Ps s hyp hσ U
  intro p hp
  letI := U.lv.h_arg_7989
  have hc1 : c1 ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have nor_101 : c2 ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc3 : curve_point_vanishing_of_fiber_hypotheses ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have hlo_110 : integer_ring_criterion_of_saturation ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  have uniform_point_valuation_bound := h4 c hlo_110 w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp U
  have h_loc_10103 := U.paired_bounds p hp
  have h_loc_1265 : (U.ctx p hp).iA = iA := U.context_index_eq p hp
  have h_ne_79 := h3 c hc3 w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp U p hp hσ
  have hn1 : 1 ≤ sc.n := sc.one_le_parameter
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_loc_12435 : Real.exp (g.K * g.η) ≤ sc.T := hyp.log_terms_le_fractional_powers.1.2.2.1
  have hf := GaloisFields.one_le_polynomial_size p
  have h_lt_117 : (0 : ℝ) < place_index p := by exact_mod_cast p.1.P.2.pos
  have h_loc_3705 : (1 : ℝ) ≤ padic_place_weight p := one_le_pow₀ (by exact_mod_cast p.1.P.2.one_lt.le)
  have hunif : siegel_uniformization_1 (fun o γ => U.lv.normalization_eq γ o) := (Ari_102.PrimeLocalAnalysis.PrimeIndexedMeasures.uniform_marginals_and_independence U.lv.local_measure_condition_8).1
  have hε : sc.T ^ (-30 : ℤ) = (sc.T ^ 30)⁻¹ := by rw [zpow_neg]; norm_cast
  have h_loc_23479 : ∀ k, k ≠ 0 → k ≤ 2 * sc.n + 1 → ∀ α,
      (U.ctx p hp).RelativeDifferentialPointData (ball_index_weight (Ps := Ps) g sc.T sc.n q (place_coordinate_index ⟨p, hp⟩ k α)) := by
    intro k hk _ α
    rw [ArithmeticBalls.local_coordinate_index_eq_inr _ hk]
    exact h1 c hc1 w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp U p hp α _
  have h_le_5558 : ∀ i, i ≤ g.K → ball_scale g i ≤ g.β * sc.T ^ 2 := by
    intro i hi
    unfold ball_scale
    refine mul_le_mul_of_nonneg_left ?_ g.beta_condition.le
    calc Real.exp (i * g.η) ≤ Real.exp (g.K * g.η) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hi) g.inv_sq_pos.le)
      _ ≤ sc.T := h_loc_12435
      _ ≤ sc.T ^ 2 := by nlinarith
  have h_lt_382 : ∀ α : κ, (16 : ℝ) ≤ place_index p := by
    intro α
    have h := (hyp.finite_place_sum_bound p hp).2.2.2 α
    have : (1 : ℝ) ≤ Real.exp ((is_term_binary_apply α - iA α : ℝ) * g.η) :=
      Real.one_le_exp (mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 (hyp.tiles α).1)) g.inv_sq_pos.le)
    linarith
  let F : (κ → local_coordinate_family κ Ps sc.n) → ℝ := fun pos =>
    matrix_family_bilinear_form (w.map_105 p (U.lv.Λ.field_range_le_of_ratios_generate U.lv.normalization_eq))
      (w.map_105 p ((U.ctx p hp).U.small_range_observable (fun α => ball_index_weight (Ps := Ps) g sc.T sc.n q (pos α))
        ((U.ctx p hp).small_range_sequence_of_bounds fun α => h_loc_10103.2 (pos α)) fun α => U.lv.normalization_eq (pos α)))
  have h_loc_9611 : ∀ j, sc.n ≤ j → j < sc.n + (sc.n + 1) →
      F (fun α => place_coordinate_index ⟨p, hp⟩ j α) ≤
        F (fun α => place_coordinate_index ⟨p, hp⟩ (j + 1) α) + Fintype.card κ * (sc.T ^ 30)⁻¹ := by
    intro j hj1 hj2
    apply ArithmeticBalls.compare_by_coordinate_updates
    intro M α₀ hα₀
    have hj0 : j ≠ 0 := by omega
    have hxy := ArithmeticBalls.place_coordinate_ne_succ (κ := κ) (Ps := Ps) (n := sc.n) ⟨p, hp⟩
      (by omega : j ≤ 2 * sc.n) α₀
    have hinj : Function.Injective (fun α => if α ∈ M then place_coordinate_index ⟨p, hp⟩ (j + 1) α
        else (place_coordinate_index ⟨p, hp⟩ j α : local_coordinate_family κ Ps sc.n)) := by
      intro α α' h
      simp only at h
      split_ifs at h <;> exact ArithmeticBalls.place_coordinate_index_injective_label _ h
    have hy : (place_coordinate_index ⟨p, hp⟩ (j + 1) α₀ : local_coordinate_family κ Ps sc.n) ∉ Set.range (fun α => if α ∈ M then
        place_coordinate_index ⟨p, hp⟩ (j + 1) α else (place_coordinate_index ⟨p, hp⟩ j α : local_coordinate_family κ Ps sc.n)) := by
      rintro ⟨α, hα⟩
      have e : α = α₀ := by
        simp only at hα
        split_ifs at hα <;> exact ArithmeticBalls.place_coordinate_index_injective_label _ hα
      subst e
      simp only [hα₀, if_false] at hα
      exact hxy hα
    have hpos : (fun α => if α ∈ M then place_coordinate_index ⟨p, hp⟩ (j + 1) α
        else (place_coordinate_index ⟨p, hp⟩ j α : local_coordinate_family κ Ps sc.n)) α₀ = place_coordinate_index ⟨p, hp⟩ j α₀ := by
      simp [hα₀]
    have h_lt_1189 : ∀ α, (U.ctx p hp).RelativeDifferentialPointData (ball_index_weight (Ps := Ps) g sc.T sc.n q ((fun α => if α ∈ M then
        place_coordinate_index ⟨p, hp⟩ (j + 1) α else (place_coordinate_index ⟨p, hp⟩ j α : local_coordinate_family κ Ps sc.n)) α)) := by
      intro α
      simp only
      split_ifs
      · exact h_loc_23479 (j + 1) (by omega) (by omega) α
      · exact h_loc_23479 j hj0 (by omega) α
    have hΓ : (ball_index_weight (Ps := Ps) g sc.T sc.n q (place_coordinate_index ⟨p, hp⟩ (j + 1) α₀) : ℝ) * (U.ctx p hp).Γ ≤
        ball_index_weight (Ps := Ps) g sc.T sc.n q (place_coordinate_index ⟨p, hp⟩ j α₀) := by
      exact_mod_cast h2 c nor_101 w sc g σ κ iA is_term_binary_apply S q J Θ X V Ps s hyp U p hp α₀ j (by omega)
    have h_loc_8795 : ∀ m μ, (scaled_ball_weight (finite_ball_data_1 g sc.T) ((U.ctx p hp).iA α₀) (padic_place_weight p) m μ : ℝ) ≠ 0 →
        ball_scale g (iA α₀ + 1) ≤ μ ∧ μ ≤ ball_scale g (iA α₀) * padic_place_weight p * Real.exp (-g.η) := by
      intro m μ hm
      have hP := (log_sub_le_weight_integral (finite_ball_data_1 g sc.T) ((U.ctx p hp).iA α₀) h_loc_3705).2.2.2 m μ
        (fun h => hm (by rw [h, NNReal.coe_zero]))
      rw [h_loc_1265] at hP
      exact ⟨hP.1.le, hP.2⟩
    have hle_130 : 0 ≤ ball_scale g (iA α₀) := le_trans g.beta_condition.le (ArithmeticBalls.base_le_ball_scale g _)
    rcases Nat.lt_or_ge j (sc.n + 1) with hjn | hjn
    ·
      have hj : j = sc.n := by omega
      subst hj
      have := hA c₂ (le_trans (le_max_left _ _) hc₂) cF hcF w U.sc₂ (finite_ball_data_1 g sc.T) sc.T σ p κ (U.ctx p hp)
        (local_coordinate_family κ Ps sc.n) (ball_index_weight (Ps := Ps) g sc.T sc.n q) (conjugate_weight_family g σ sc.n iA is_term_binary_apply S) _ U.lv.Λ le_rfl
        h_loc_10103 uniform_point_valuation_bound.1 U.lv.normalization_eq hunif uniform_point_valuation_bound.2
        (place_coordinate_index ⟨p, hp⟩ sc.n α₀) (place_coordinate_index ⟨p, hp⟩ (sc.n + 1) α₀) (ball_scale g (iA α₀)) (ball_scale g (is_term_binary_apply α₀))
        hxy hσ (ArithmeticBalls.base_le_ball_scale g _) (ArithmeticBalls.finite_ball_bound_mono g (hyp.tiles α₀).1)
        (h_le_5558 _ (hyp.tiles α₀).2)
        (h_loc_23479 _ hj0 (by omega) α₀) (h_loc_23479 _ (by omega) (by omega) α₀) hΓ
        _ hinj h_lt_1189 α₀ hpos hy _ _ h_loc_8795 (h_ne_79 α₀).2.1
        (ArithmeticBalls.finite_ball_bound_mono g (Nat.le_succ _))
        (by
          have := ArithmeticBalls.pow_mul_exp_scale_le_half g.β g.η (iA α₀) (is_term_binary_apply α₀) (place_index p) (polynomial_size_2 p) g.beta_condition hf h_lt_117
            ((hyp.finite_place_sum_bound p hp).2.2.2 α₀)
          unfold ball_scale padic_place_weight
          exact this)
        (le_of_eq (by show _ = Real.exp (-g.η) * _ * _; ring))
      rw [hε] at this
      exact this
    ·
      obtain ⟨r, hr⟩ : ∃ r, j = sc.n + 1 + r := ⟨j - (sc.n + 1), by omega⟩
      subst hr
      have hrn : r < sc.n := by omega
      have hO := (h_ne_79 α₀).2.2 r hrn
      rw [show sc.n + 2 + r = sc.n + 1 + r + 1 by ring] at hO
      have h_le_3288 : 4 ≤ place_index p := by
        have := h_lt_382 α₀
        exact_mod_cast (by linarith : (4 : ℝ) ≤ place_index p)
      have h_loc_23611 := ball_index_scale_le g (iA α₀) (place_index p) h_le_3288
      have := hB c₂ (le_trans (le_max_right _ _) hc₂) cF hcF w U.sc₂ (finite_ball_data_1 g sc.T) sc.T σ p κ (U.ctx p hp)
        (local_coordinate_family κ Ps sc.n) (ball_index_weight (Ps := Ps) g sc.T sc.n q) (conjugate_weight_family g σ sc.n iA is_term_binary_apply S) _ U.lv.Λ le_rfl
        h_loc_10103 uniform_point_valuation_bound.1 U.lv.normalization_eq hunif uniform_point_valuation_bound.2
        (place_coordinate_index ⟨p, hp⟩ (sc.n + 1 + r) α₀) (place_coordinate_index ⟨p, hp⟩ (sc.n + 1 + r + 1) α₀)
        (ball_scale g (ball_index_bound g (iA α₀) (place_index p))) (ball_scale g (iA α₀))
        hxy hσ (ArithmeticBalls.base_le_ball_scale g _) (ArithmeticBalls.finite_ball_bound_mono g (Nat.sub_le _ _))
        (h_le_5558 _ ((hyp.tiles α₀).1.trans (hyp.tiles α₀).2))
        (h_loc_23479 _ hj0 (by omega) α₀) (h_loc_23479 _ (by omega) (by omega) α₀) hΓ
        _ hinj h_lt_1189 α₀ hpos hy _ _ h_loc_8795 hO
        (le_of_eq (ArithmeticBalls.exp_neg_mul_ball_scale_succ g (iA α₀)).symm)
        (mul_le_of_le_one_right (mul_nonneg hle_130 (by linarith))
          (Real.exp_le_one_iff.2 (by linarith [g.inv_sq_pos, (finite_ball_data_1 g sc.T).inv_sq_pos])))
        (by
          have := ArithmeticBalls.pow_pred_mul_le_half (ball_scale g (iA α₀)) (ball_scale g (ball_index_bound g (iA α₀) (place_index p))) (place_index p) (polynomial_size_2 p)
            hle_130 hf h_lt_117 h_loc_23611.1
          unfold padic_place_weight
          rw [mul_comm (ball_scale g (iA α₀))]
          exact this)
      rw [hε] at this
      exact this
  have hch := ArithmeticBalls.le_shift_add_mul_error (fun j => F (fun α => place_coordinate_index ⟨p, hp⟩ j α)) sc.n (sc.n + 1) _ h_loc_9611
  rw [show sc.n + (sc.n + 1) = 2 * sc.n + 1 by ring] at hch
  have e : ((sc.n + 1 : ℕ) : ℝ) * (Fintype.card κ * (sc.T ^ 30)⁻¹) =
      (sc.n + 1) * Fintype.card κ * (sc.T ^ 30)⁻¹ := by push_cast; ring
  rw [e] at hch
  exact hch

end com_125.Field.Quantitative_1.subspace_bound_condition
