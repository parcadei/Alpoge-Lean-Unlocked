module

public import P.GenericPointDegreeComparison_M86723
public import P.IntervalIntegrableExpTail_M25324
public import P.PrimePowerStepSum_M49037
public import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

noncomputable section

open scoped BigOperators

namespace ExtendedRiemannHypothesis_1.PrimeAverages_3

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

namespace ContinuousMeasure_4

theorem measurable_step_comp {η' : ℝ} {f : ℝ → ℝ} (hst : compatible_reduction_step η' f) : Measurable f := by
  have h : f = fun u => (fun k : ℤ => f (η' * k)) ⌊u / η'⌋ := funext hst
  have hm : Measurable fun u : ℝ => ⌊u / η'⌋ := Int.measurable_floor.comp (measurable_id.div_const η')
  have h2 := (measurable_of_countable (fun k : ℤ => f (η' * k))).comp hm
  rw [h]
  exact h2

theorem interval_integrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun u => ∑ i ∈ s, f i u) MeasureTheory.volume a b := by
  have := IntervalIntegrable.sum s h
  convert this using 1
  funext u
  simp [Finset.sum_apply]

theorem interval_integrable_of_dominated {g h : ℝ → ℝ} (hg : Measurable g) (hh : Continuous h) (hb : ∀ u, |g u| ≤ h u) (a b : ℝ) :
    IntervalIntegrable g MeasureTheory.volume a b :=
  IntervalIntegrable.mono_fun' (hh.intervalIntegrable a b) hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => by simpa only [Real.norm_eq_abs] using hb u)

theorem sum_comm_dependent {α δ ε : Type*} (X : Finset α) (T : Finset δ) (K : δ → Finset ε) (f : α → δ → ε → ℝ) :
    ∑ x ∈ X, ∑ τ ∈ T, ∑ t ∈ K τ, f x τ t = ∑ τ ∈ T, ∑ t ∈ K τ, ∑ x ∈ X, f x τ t := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun τ _ => Finset.sum_comm

theorem sum_five_comm {α β γ δ ε : Type*} (A : Finset α) (B : α → Finset β) (C : Finset γ) (T : Finset δ)
    (K : δ → Finset ε) (f : α → β → γ → δ → ε → ℝ) :
    ∑ a ∈ A, ∑ b ∈ B a, ∑ c ∈ C, ∑ τ ∈ T, ∑ t ∈ K τ, f a b c τ t =
      ∑ τ ∈ T, ∑ t ∈ K τ, ∑ a ∈ A, ∑ b ∈ B a, ∑ c ∈ C, f a b c τ t := by
  calc _ = ∑ a ∈ A, ∑ b ∈ B a, ∑ τ ∈ T, ∑ t ∈ K τ, ∑ c ∈ C, f a b c τ t :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => sum_comm_dependent C T K _
    _ = ∑ a ∈ A, ∑ τ ∈ T, ∑ t ∈ K τ, ∑ b ∈ B a, ∑ c ∈ C, f a b c τ t :=
        Finset.sum_congr rfl fun a _ => sum_comm_dependent (B a) T K _
    _ = _ := sum_comm_dependent A T K _

end ContinuousMeasure_4

theorem weighted_count_error_bound (sh : G → ℕ → ℝ) (h_loc_20222 : ∀ c p, 0 ≤ sh c p) (K₀ : ℕ) (C : ℝ)
    (hC : ∀ σ : G, ∀ ξ : ℝ, 1 ≤ ξ → |shift_profile_1 sh K₀ σ ξ - ξ / Fintype.card G| ≤ C * ξ ^ (9 / 10 : ℝ))
    {η' l L Z : ℝ} {n J : ℕ} (hη : 0 < η') (hl : 0 ≤ l) (h_loc_18130 : l < L) (int_109 : Real.exp (2 * L) ≤ Z)
    (F P : G → ℝ → ℝ) (hF0 : ∀ τ u, 0 ≤ F τ u) (hFn : ∀ τ u, F τ u ≤ n)
    (hFs : ∀ τ u, u < 0 ∨ l ≤ u → F τ u = 0) (h_arg_11102 : ∀ τ, compatible_reduction_step η' (F τ))
    (blo_104 : ∀ τ, prime_power_window_iterate_jump_1 η' (F τ) (-1) (⌈l / η'⌉ + 1) ≤ J)
    (hP0 : ∀ τ u, 0 ≤ P τ u) (h_mem_1963 : ∀ τ u, P τ u ≤ n) (hPs : ∀ τ u, u < L ∨ 2 * L ≤ u → P τ u = 0)
    (h_loc_17776 : ∀ τ, compatible_reduction_step η' (P τ)) :
    interval_log_integral l F * (∑ τ : G, ∫ u in L..2 * L, P τ u) / Fintype.card G -
        2 * |C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * (J + 1) * L * Real.exp (-(L - l) / 10) ≤
      shifted_correlation sh K₀ Z (2 * L) F P := by
  classical
  choose K Δ hKc hK h_mem_1416 using fun τ =>
    IntegralMajorants.admissible_iteration_bound hη hl (hF0 τ) (hFn τ) (hFs τ) (h_arg_11102 τ) (blo_104 τ)
  have has_matrix_derivative_at_ratio : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h_lt_325 : 0 < L := by linarith
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have analytic_geometry : 0 ≤ |C| := abs_nonneg C
  have h_loc_544 : ∀ τ, ∑ t ∈ K τ, Δ τ t = 0 := by
    intro τ
    have h := (h_mem_1416 τ l).symm
    rw [hFs τ l (Or.inr le_rfl)] at h
    rw [← h]
    exact Finset.sum_congr rfl fun t ht => (if_pos (hK τ t ht).2.1).symm
  have h_loc_18941 : interval_log_integral l F = ∑ τ, ∑ t ∈ K τ, Δ τ t * Real.exp (-t) := by
    unfold interval_log_integral
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [← IntegralMajorants.integral_step_mul_exp hl (fun t ht => ⟨(hK τ t ht).1, (hK τ t ht).2.1⟩) (h_loc_544 τ)]
    refine intervalIntegral.integral_congr fun x _ => ?_
    simp only [h_mem_1416 τ x]
  have h_le_464 : 0 ≤ interval_log_integral l F := by
    unfold interval_log_integral
    exact Finset.sum_nonneg fun τ _ =>
      intervalIntegral.integral_nonneg hl fun u _ => mul_nonneg (hF0 τ u) (Real.exp_pos _).le
  have h_monic_9 : ∀ τ, Measurable (F τ) := fun τ => ContinuousMeasure_4.measurable_step_comp (h_arg_11102 τ)
  have h_loc_542 : ∀ τ, Measurable (P τ) := fun τ => ContinuousMeasure_4.measurable_step_comp (h_loc_17776 τ)
  have h_loc_2376 : ∀ τ u, |F τ u| ≤ n := fun τ u => abs_le.2 ⟨by linarith [hF0 τ u], hFn τ u⟩
  have h_le_1366 : ∀ τ u, |P τ u| ≤ n := fun τ u => abs_le.2 ⟨by linarith [hP0 τ u], h_mem_1963 τ u⟩
  have hg : ∀ (s : ℝ) (τ σ : G),
      IntervalIntegrable (fun u => F τ (u - s) * P σ u * Real.exp (-u)) MeasureTheory.volume 0 (2 * L) := by
    intro s τ σ
    have h1 := h_monic_9 τ
    have h2 := h_loc_542 σ
    refine ContinuousMeasure_4.interval_integrable_of_dominated (h := fun u => (n : ℝ) * n * Real.exp (-u)) (by fun_prop) (by fun_prop) ?_ _ _
    intro u
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (h_loc_2376 τ _) (h_le_1366 σ u) (abs_nonneg _) form_nonneg_of_mem) (Real.exp_pos _).le
  have hPi : ∀ τ, IntervalIntegrable (P τ) MeasureTheory.volume 0 (2 * L) := fun τ =>
    ContinuousMeasure_4.interval_integrable_of_dominated (h := fun _ => (n : ℝ)) (h_loc_542 τ) continuous_const (h_le_1366 τ) _ _
  have h_lt_962 : ∀ τ (a b : ℝ), IntervalIntegrable (P τ) MeasureTheory.volume a b := fun τ a b =>
    ContinuousMeasure_4.interval_integrable_of_dominated (h := fun _ => (n : ℝ)) (h_loc_542 τ) continuous_const (h_le_1366 τ) _ _
  have hA : shifted_correlation sh K₀ Z (2 * L) F P = ∫ u in (0 : ℝ)..2 * L,
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
        Real.log p * ∑ c : G, sh c p * ∑ τ : G,
          F τ (u - j * Real.log p) * P (c ^ j * τ) u * Real.exp (-u) := by
    unfold shifted_correlation
    rw [intervalIntegral.integral_finsetSum fun p _ => ContinuousMeasure_4.interval_integrable_finset_sum _ fun j _ =>
      (ContinuousMeasure_4.interval_integrable_finset_sum _ fun c _ => (ContinuousMeasure_4.interval_integrable_finset_sum _ fun τ _ => hg _ τ _).const_mul _).const_mul _]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [intervalIntegral.integral_finsetSum fun j _ =>
      (ContinuousMeasure_4.interval_integrable_finset_sum _ fun c _ => (ContinuousMeasure_4.interval_integrable_finset_sum _ fun τ _ => hg _ τ _).const_mul _).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun c _ =>
      (ContinuousMeasure_4.interval_integrable_finset_sum _ fun τ _ => hg _ τ _).const_mul _]
    congr 1
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun τ _ => hg _ τ _]
  have hB : ∀ u ∈ Set.Icc (0 : ℝ) (2 * L),
      (∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
        Real.log p * ∑ c : G, sh c p * ∑ τ : G,
          F τ (u - j * Real.log p) * P (c ^ j * τ) u * Real.exp (-u)) =
        ∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) * shift_profile_1 sh K₀ σ (Real.exp (u - t)) := by
    intro u hu
    have key : ∀ (x : ℝ) (σ : G), ∑ τ, F τ x * P (σ * τ) u * Real.exp (-u) =
        ∑ τ, ∑ t ∈ K τ, if t ≤ x then Δ τ t * (P (σ * τ) u * Real.exp (-u)) else 0 := by
      intro x σ
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [h_mem_1416 τ x, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> ring
    have hlo_133 : ∀ τ, ∀ t ∈ K τ,
        (∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
          Real.log p * ∑ c : G, sh c p *
            (if t ≤ u - j * Real.log p then Δ τ t * (P (c ^ j * τ) u * Real.exp (-u)) else 0)) =
          ∑ σ : G, Δ τ t * (P (σ * τ) u * Real.exp (-u)) * shift_profile_1 sh K₀ σ (Real.exp (u - t)) := by
      intro τ t ht
      have h_loc_6922 : Real.exp (u - t) ≤ Z :=
        (Real.exp_le_exp.2 (by linarith [hu.2, (hK τ t ht).1])).trans int_109
      exact FinitePrimeBounds.prime_power_step_sum sh K₀ h_loc_6922 fun σ => Δ τ t * (P (σ * τ) u * Real.exp (-u))
    simp_rw [key]
    rw [← Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl (hlo_133 τ)]
    simp only [Finset.mul_sum]
    exact ContinuousMeasure_4.sum_five_comm _ _ _ _ _ _
  set inverse_matrix_relations : ℝ := |C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * J * Real.exp (-(L - l) / 10) with h_loc_1940
  have h_le_4938 : 0 ≤ inverse_matrix_relations := by positivity
  have hCB : ∀ u ∈ Set.Icc (0 : ℝ) (2 * L),
      interval_log_integral l F * (∑ τ, P τ u) / Fintype.card G - inverse_matrix_relations ≤
        ∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) * shift_profile_1 sh K₀ σ (Real.exp (u - t)) := by
    intro u hu
    have h_loc_3471 : interval_log_integral l F * (∑ τ, P τ u) / Fintype.card G = ∑ τ, ∑ t ∈ K τ, ∑ σ : G,
        Δ τ t * (P (σ * τ) u * Real.exp (-u)) * (Real.exp (u - t) / Fintype.card G) := by
      have hP : ∀ τ, ∑ σ : G, P (σ * τ) u = ∑ σ, P σ u := fun τ =>
        Equiv.sum_comp (Equiv.mulRight τ) (fun σ => P σ u)
      rw [h_loc_18941, Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [Finset.sum_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun t _ => ?_
      have he : Real.exp (-u) * Real.exp (u - t) = Real.exp (-t) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [← hP τ, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← he]
      ring
    have h_loc_5629 : ∀ τ, ∀ t ∈ K τ, ∀ σ : G,
        |Δ τ t * (P (σ * τ) u * Real.exp (-u)) *
            (shift_profile_1 sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G)| ≤
          n * (n * (|C| * Real.exp (-(L - l) / 10))) := by
      intro τ t ht σ
      obtain ⟨exc_101, core_of_structural_hypotheses, hΔ⟩ := hK τ t ht
      have hR : 0 ≤ (n : ℝ) * (n * (|C| * Real.exp (-(L - l) / 10))) := by positivity
      rcases lt_or_ge u L with hul | hul
      · rw [hPs (σ * τ) u (Or.inl hul)]
        simpa using hR
      have hξ : 1 ≤ Real.exp (u - t) := Real.one_le_exp (by linarith)
      have hch := hC σ _ hξ
      have ten_101 : Real.exp (u - t) ^ (9 / 10 : ℝ) = Real.exp ((u - t) * (9 / 10)) := by
        rw [← Real.exp_mul]
      rw [ten_101] at hch
      have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-u) * Real.exp ((u - t) * (9 / 10)) ≤ Real.exp (-(L - l) / 10) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
      have hX : Real.exp (-u) * |shift_profile_1 sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G| ≤
          |C| * Real.exp (-(L - l) / 10) := by
        calc _ ≤ Real.exp (-u) * (C * Real.exp ((u - t) * (9 / 10))) :=
              mul_le_mul_of_nonneg_left hch (Real.exp_pos _).le
          _ ≤ Real.exp (-u) * (|C| * Real.exp ((u - t) * (9 / 10))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le) (Real.exp_pos _).le
          _ = |C| * (Real.exp (-u) * Real.exp ((u - t) * (9 / 10))) := by ring
          _ ≤ |C| * Real.exp (-(L - l) / 10) := mul_le_mul_of_nonneg_left parabolic_lie_automorphism_exp_of_nilpotent_ad analytic_geometry
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-u)), abs_of_nonneg (hP0 _ _)]
      have h_loc_13359 := h_mem_1963 (σ * τ) u
      have h_le_3726 := hP0 (σ * τ) u
      calc |Δ τ t| * (P (σ * τ) u * Real.exp (-u)) *
            |shift_profile_1 sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G|
          = |Δ τ t| * (P (σ * τ) u * (Real.exp (-u) *
            |shift_profile_1 sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G|)) := by ring
        _ ≤ n * (n * (|C| * Real.exp (-(L - l) / 10))) := by
          gcongr
    have hdiff : (∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) * shift_profile_1 sh K₀ σ (Real.exp (u - t))) -
        interval_log_integral l F * (∑ τ, P τ u) / Fintype.card G = ∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) *
            (shift_profile_1 sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G) := by
      rw [h_loc_3471]
      simp only [mul_sub, Finset.sum_sub_distrib]
    have habs : |∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) *
            (shift_profile_1 sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G)| ≤ inverse_matrix_relations := by
      calc _ ≤ ∑ τ, ∑ t ∈ K τ, ∑ σ : G, |Δ τ t * (P (σ * τ) u * Real.exp (-u)) *
            (shift_profile_1 sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τ _ =>
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ =>
                Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ τ : G, ∑ t ∈ K τ, ∑ _σ : G, (n : ℝ) * (n * (|C| * Real.exp (-(L - l) / 10))) :=
            Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun t ht =>
              Finset.sum_le_sum fun σ _ => h_loc_5629 τ t ht σ
        _ ≤ ∑ h_arg_5252 : G, (J : ℝ) * ((Fintype.card G : ℝ) * (n * (n * (|C| * Real.exp (-(L - l) / 10))))) := by
            refine Finset.sum_le_sum fun τ _ => ?_
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have : ((K τ).card : ℝ) ≤ J := by exact_mod_cast hKc τ
            gcongr
        _ = inverse_matrix_relations := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h_loc_1940]
            ring
    have := neg_abs_le (∑ τ, ∑ t ∈ K τ, ∑ σ : G,
          Δ τ t * (P (σ * τ) u * Real.exp (-u)) *
            (shift_profile_1 sh K₀ σ (Real.exp (u - t)) - Real.exp (u - t) / Fintype.card G))
    linarith
  have h_mem_1009 : IntervalIntegrable (fun u =>
      ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p, ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
        Real.log p * ∑ c : G, sh c p * ∑ τ : G,
          F τ (u - j * Real.log p) * P (c ^ j * τ) u * Real.exp (-u)) MeasureTheory.volume 0 (2 * L) :=
    ContinuousMeasure_4.interval_integrable_finset_sum _ fun p _ => ContinuousMeasure_4.interval_integrable_finset_sum _ fun j _ =>
      (ContinuousMeasure_4.interval_integrable_finset_sum _ fun c _ => (ContinuousMeasure_4.interval_integrable_finset_sum _ fun τ _ => hg _ τ _).const_mul _).const_mul _
  have h_loc_12217 : IntervalIntegrable (fun u => interval_log_integral l F * (∑ τ, P τ u) / Fintype.card G - inverse_matrix_relations)
      MeasureTheory.volume 0 (2 * L) :=
    ((((ContinuousMeasure_4.interval_integrable_finset_sum _ fun τ _ => hPi τ).const_mul (interval_log_integral l F)).div_const _).sub
      intervalIntegrable_const)
  have hei_109 : ∫ u in (0 : ℝ)..2 * L, (interval_log_integral l F * (∑ τ, P τ u) / Fintype.card G - inverse_matrix_relations) ≤
      shifted_correlation sh K₀ Z (2 * L) F P := by
    rw [hA]
    refine intervalIntegral.integral_mono_on (by linarith) h_loc_12217 h_mem_1009 fun u hu => ?_
    rw [hB u hu]
    exact hCB u hu
  have com_102 : ∫ u in (0 : ℝ)..2 * L, (interval_log_integral l F * (∑ τ, P τ u) / Fintype.card G - inverse_matrix_relations) =
      interval_log_integral l F * (∑ τ, ∫ u in (0 : ℝ)..2 * L, P τ u) / Fintype.card G - 2 * L * inverse_matrix_relations := by
    rw [intervalIntegral.integral_sub (((ContinuousMeasure_4.interval_integrable_finset_sum _ fun τ _ => hPi τ).const_mul _).div_const _)
      intervalIntegrable_const, intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum fun τ _ => hPi τ, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    ring
  have hsplit : ∑ τ, ∫ u in L..2 * L, P τ u ≤ ∑ τ, ∫ u in (0 : ℝ)..2 * L, P τ u := by
    refine Finset.sum_le_sum fun τ _ => ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals (h_lt_962 τ 0 L) (h_lt_962 τ L (2 * L))]
    have : 0 ≤ ∫ u in (0 : ℝ)..L, P τ u := intervalIntegral.integral_nonneg h_lt_325.le fun u _ => hP0 τ u
    linarith
  have hJ1 : (J : ℝ) ≤ J + 1 := by linarith
  have hlo_101 : 2 * L * inverse_matrix_relations ≤ 2 * |C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * (J + 1) * L *
      Real.exp (-(L - l) / 10) := by
    rw [h_loc_1940]
    have h0 : 0 ≤ 2 * L * (|C| * (Fintype.card G : ℝ) ^ 2 * (n : ℝ) ^ 2 * Real.exp (-(L - l) / 10)) := by
      positivity
    nlinarith [mul_le_mul_of_nonneg_left hJ1 h0]
  have hmono : interval_log_integral l F * (∑ τ, ∫ u in L..2 * L, P τ u) / Fintype.card G ≤
      interval_log_integral l F * (∑ τ, ∫ u in (0 : ℝ)..2 * L, P τ u) / Fintype.card G := by
    gcongr
  linarith

end ExtendedRiemannHypothesis_1.PrimeAverages_3
