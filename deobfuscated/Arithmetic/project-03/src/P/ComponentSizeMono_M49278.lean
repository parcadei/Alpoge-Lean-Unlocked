module
public import P.LogWeight_M04994

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.LiftingLogEstimate
open Finset Real LogarithmicSums
open scoped Classical

variable {Ω Ω₁ Ω₂ α β : Type}

private theorem probability_eq_sum_over_fibers (μ : AdicLiftingConditions Ω) (lam : Ω → α) (E : Ω → Prop) :
    μ.analytic_component_size E = ∑ l ∈ μ.supp.image lam, μ.analytic_component_size (fun ω => lam ω = l ∧ E ω) := by
  unfold AdicLiftingConditions.analytic_component_size
  rw [← Finset.sum_fiberwise_of_maps_to (s := μ.supp.filter E) (t := μ.supp.image lam) (g := lam)
    (fun ω hω => Finset.mem_image_of_mem lam (Finset.mem_filter.mp hω).1)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.filter_filter]
  congr 1
  ext ω
  simp only [Finset.mem_filter]
  tauto

private theorem component_size_mono_2 (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.analytic_component_size E ≤ μ.analytic_component_size F :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.monotone_filter_right _ fun ω _ hω => h ω hω)
    fun ω _ _ => hμ.1 ω

private theorem component_size_nonneg (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (E : Ω → Prop) : 0 ≤ μ.analytic_component_size E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private theorem le_mul_log_weight {a m : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) :
    a ≤ m * log_weight (a / m) := by
  rcases (ha.trans ham).eq_or_lt with hm | hm
  · subst hm; linarith
  have tan_101 : 0 ≤ a / m := div_nonneg ha hm.le
  have tangent_size_one_of_height_axioms : a / m ≤ 1 := (div_le_one hm).mpr ham
  have exh_100 : a / m * Real.log (a / m) ≤ 0 := Real.mul_log_nonpos tan_101 tangent_size_one_of_height_axioms
  have : m * (a / m) = a := by field_simp
  unfold log_weight
  nlinarith

private theorem log_weight_le_one {q : ℝ} (hq : 0 ≤ q) : log_weight q ≤ 1 := by
  unfold log_weight
  rcases hq.eq_or_lt with h | h
  · subst h; simp
  have := Real.one_sub_inv_le_log_of_pos h
  have h2 : q * (1 - q⁻¹) ≤ q * Real.log q := mul_le_mul_of_nonneg_left this h.le
  have h3 : q * (1 - q⁻¹) = q - 1 := by field_simp
  linarith

private theorem conditional_tail_le_two (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (X : Ω → ℤ) (lam : Ω → α) (R : ℝ) :
    weighted_log_sum_1 μ X lam R ≤ 2 := by
  have bounded_field_representation_one : ∑ l ∈ μ.supp.image lam, μ.analytic_component_size (fun ω => lam ω = l) = 1 := by
    have := probability_eq_sum_over_fibers μ lam (fun _ => True)
    simp only [and_true] at this
    rw [← this]
    unfold AdicLiftingConditions.analytic_component_size
    simpa using hμ.2
  have side : ∀ s : ℤ, ∑ l ∈ μ.supp.image lam, μ.analytic_component_size (fun ω => lam ω = l) *
      log_weight (μ.analytic_component_size (fun ω => lam ω = l ∧ R < ((s * X ω : ℤ) : ℝ)) / μ.analytic_component_size (fun ω => lam ω = l))
        ≤ 1 := by
    intro s
    calc _ ≤ ∑ l ∈ μ.supp.image lam, μ.analytic_component_size (fun ω => lam ω = l) * 1 := by
          refine Finset.sum_le_sum fun l _ => ?_
          have hm := component_size_nonneg μ hμ (fun ω => lam ω = l)
          have ha := component_size_nonneg μ hμ (fun ω => lam ω = l ∧ R < ((s * X ω : ℤ) : ℝ))
          exact mul_le_mul_of_nonneg_left (log_weight_le_one (div_nonneg ha hm)) hm
      _ = 1 := by simpa using bounded_field_representation_one
  unfold weighted_log_sum_1
  rw [Finset.sum_pair (by norm_num : (1 : ℤ) ≠ -1)]
  linarith [side 1, side (-1)]

private theorem tail_le_conditional_tail (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (X : Ω → ℤ) (lam : Ω → α) {t : ℝ}
    (ht : 0 ≤ t) : μ.analytic_component_size (fun ω => t < |(X ω : ℝ)|) ≤ weighted_log_sum_1 μ X lam t := by
  have split : μ.analytic_component_size (fun ω => t < |(X ω : ℝ)|) =
      μ.analytic_component_size (fun ω => t < ((1 * X ω : ℤ) : ℝ)) + μ.analytic_component_size (fun ω => t < ((-1 * X ω : ℤ) : ℝ)) := by
    unfold AdicLiftingConditions.analytic_component_size
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    push_cast
    simp only [one_mul, neg_one_mul, lt_abs]
    by_cases h1 : t < (X ω : ℝ) <;> by_cases h2 : t < -(X ω : ℝ)
    · exfalso; linarith
    all_goals simp [h1, h2]
  have side : ∀ s : ℤ, μ.analytic_component_size (fun ω => t < ((s * X ω : ℤ) : ℝ)) ≤
      ∑ l ∈ μ.supp.image lam, μ.analytic_component_size (fun ω => lam ω = l) *
        log_weight (μ.analytic_component_size (fun ω => lam ω = l ∧ t < ((s * X ω : ℤ) : ℝ)) / μ.analytic_component_size (fun ω => lam ω = l)) := by
    intro s
    rw [probability_eq_sum_over_fibers μ lam]
    refine Finset.sum_le_sum fun l _ => le_mul_log_weight (component_size_nonneg μ hμ _) ?_
    exact component_size_mono_2 μ hμ fun ω h => h.1
  rw [split]
  unfold weighted_log_sum_1
  rw [Finset.sum_pair (by norm_num : (1 : ℤ) ≠ -1)]
  exact add_le_add (side 1) (side (-1))

private theorem abs_int_cast_real (n : ℤ) : |(n : ℝ)| = (n.natAbs : ℝ) := by
  rw [Nat.cast_natAbs, Int.cast_abs]

private theorem tail_eq_zero_of_bounded (μ : AdicLiftingConditions Ω) (X : Ω → ℤ) (T : ℕ)
    (hT : ∀ ω ∈ μ.supp, (X ω).natAbs ≤ T) : μ.analytic_component_size (fun ω => (T : ℝ) < |(X ω : ℝ)|) = 0 := by
  unfold AdicLiftingConditions.analytic_component_size
  refine Finset.sum_eq_zero fun ω hω => ?_
  rw [Finset.mem_filter] at hω
  have h1 := hT ω hω.1
  have h3 : (T : ℝ) < |(X ω : ℝ)| := hω.2
  rw [abs_int_cast_real] at h3
  have h2 : T < (X ω).natAbs := by exact_mod_cast h3
  omega

private theorem expectation_eq_sum_tails (μ : AdicLiftingConditions Ω) (X : Ω → ℤ) (T : ℕ)
    (hT : ∀ ω ∈ μ.supp, (X ω).natAbs ≤ T) :
    μ.adic_integral (fun ω => |(X ω : ℝ)|) = ∑ t ∈ range T, μ.analytic_component_size (fun ω => (t : ℝ) < |(X ω : ℝ)|) := by
  unfold AdicLiftingConditions.adic_integral AdicLiftingConditions.analytic_component_size
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω hω => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have h_loc_4613 : (range T).filter (fun t : ℕ => (t : ℝ) < |(X ω : ℝ)|) = range (X ω).natAbs := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, abs_int_cast_real, Nat.cast_lt]
    have := hT ω hω
    omega
  rw [h_loc_4613, Finset.card_range, abs_int_cast_real, mul_comm]

private def adic_lifting_index (μ : AdicLiftingConditions Ω) (X : Ω → ℤ) : ℕ := μ.supp.sup fun ω => (X ω).natAbs

private theorem nat_abs_le_lifting_index (μ : AdicLiftingConditions Ω) (X : Ω → ℤ) {ω : Ω} (hω : ω ∈ μ.supp) :
    (X ω).natAbs ≤ adic_lifting_index μ X :=
  Finset.le_sup (f := fun ω => (X ω).natAbs) hω

theorem exists_truncation_eq_zero (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (X : Ω₁ → ℤ) (Y : Ω₂ → ℤ) :
    ∃ T : ℕ, truncated_pair_statistic μ₁ μ₂ X Y T = 0 := by
  refine ⟨adic_lifting_index μ₁ X + adic_lifting_index μ₂ Y, ?_⟩
  unfold truncated_pair_statistic
  rw [tail_eq_zero_of_bounded μ₁ X _ fun ω hω => (nat_abs_le_lifting_index μ₁ X hω).trans (Nat.le_add_right _ _),
    tail_eq_zero_of_bounded μ₂ Y _ fun ω hω => (nat_abs_le_lifting_index μ₂ Y hω).trans (Nat.le_add_left _ _), add_zero]

private theorem sum_geometric_range_le (u g : ℕ → ℝ) (R₁ : ℕ) (hanti : Antitone u)
    (hu2 : ∀ t, u t ≤ 2) (h_loc_1141 : ∀ t, u t ≤ g t) (h_le_4488 : g R₁ ≤ 4)
    (decay : ∀ R, R₁ ≤ R → g (4 * R) ≤ g R / 8) (n : ℕ) :
    ∑ t ∈ range (4 ^ n * R₁), u t ≤ 26 * R₁ - 24 * R₁ / 2 ^ n := by
  have hg : ∀ n : ℕ, g (4 ^ n * R₁) ≤ 4 / 8 ^ n := by
    intro n
    induction n with
    | zero => simpa using h_le_4488
    | succ n ih =>
      have hle : R₁ ≤ 4 ^ n * R₁ := Nat.le_mul_of_pos_left _ (by positivity)
      have h := decay _ hle
      rw [show 4 ^ (n + 1) * R₁ = 4 * (4 ^ n * R₁) by ring]
      calc g (4 * (4 ^ n * R₁)) ≤ g (4 ^ n * R₁) / 8 := h
        _ ≤ 4 / 8 ^ n / 8 := by linarith
        _ = 4 / 8 ^ (n + 1) := by rw [pow_succ]; field_simp
  induction n with
  | zero =>
    simp only [pow_zero, one_mul, div_one]
    calc ∑ t ∈ range R₁, u t ≤ ∑ t ∈ range R₁, (2 : ℝ) := Finset.sum_le_sum fun t _ => hu2 t
      _ = 26 * R₁ - 24 * R₁ := by simp; ring
  | succ n ih =>
    have hmono : 4 ^ n * R₁ ≤ 4 ^ (n + 1) * R₁ :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
    rw [← Finset.sum_range_add_sum_Ico _ hmono]
    have h_mem_258 : ∑ t ∈ Ico (4 ^ n * R₁) (4 ^ (n + 1) * R₁), u t ≤ 12 * R₁ / 2 ^ n := by
      calc ∑ t ∈ Ico (4 ^ n * R₁) (4 ^ (n + 1) * R₁), u t
          ≤ ∑ t ∈ Ico (4 ^ n * R₁) (4 ^ (n + 1) * R₁), (4 / 8 ^ n : ℝ) :=
            Finset.sum_le_sum fun t ht =>
              (hanti (Finset.mem_Ico.mp ht).1).trans ((h_loc_1141 _).trans (hg n))
        _ = 12 * R₁ / 2 ^ n := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hmono]
          have h_loc_9582 : (8 : ℝ) ^ n = 4 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
          push_cast
          rw [h_loc_9582, pow_succ]
          field_simp
          ring
    have h2 : (24 : ℝ) * R₁ / 2 ^ (n + 1) = 12 * R₁ / 2 ^ n := by rw [pow_succ]; field_simp; ring
    have h3 : (24 : ℝ) * R₁ / 2 ^ n = 2 * (12 * R₁ / 2 ^ n) := by ring
    linarith

theorem exists_large_scale_bound (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (X : Ω₁ → ℤ) (lam : Ω₁ → α) (Y : Ω₂ → ℤ)
    (mu : Ω₂ → β) (h₁ : μ₁.adic_lifting_property) (h₂ : μ₂.adic_lifting_property) (R₁ : ℕ) (hR₁ : 1 ≤ R₁)
    (decay : ∀ R : ℕ, R₁ ≤ R → weighted_log_sum_1 μ₁ X lam (4 * R) + weighted_log_sum_1 μ₂ Y mu (4 * R) ≤
        (weighted_log_sum_1 μ₁ X lam R + weighted_log_sum_1 μ₂ Y mu R) / 8) :
    μ₁.adic_integral (fun ω => |(X ω : ℝ)|) + μ₂.adic_integral (fun ω => |(Y ω : ℝ)|) ≤ 26 * R₁ := by
  set T := adic_lifting_index μ₁ X + adic_lifting_index μ₂ Y
  have hX : ∀ ω ∈ μ₁.supp, (X ω).natAbs ≤ T := fun ω hω =>
    (nat_abs_le_lifting_index μ₁ X hω).trans (Nat.le_add_right _ _)
  have hY : ∀ ω ∈ μ₂.supp, (Y ω).natAbs ≤ T := fun ω hω =>
    (nat_abs_le_lifting_index μ₂ Y hω).trans (Nat.le_add_left _ _)
  set u : ℕ → ℝ := fun t => truncated_pair_statistic μ₁ μ₂ X Y t with hu
  set g : ℕ → ℝ := fun R => weighted_log_sum_1 μ₁ X lam R + weighted_log_sum_1 μ₂ Y mu R with hg
  have hsum : μ₁.adic_integral (fun ω => |(X ω : ℝ)|) + μ₂.adic_integral (fun ω => |(Y ω : ℝ)|) = ∑ t ∈ range T, u t := by
    rw [expectation_eq_sum_tails μ₁ X T hX, expectation_eq_sum_tails μ₂ Y T hY, ← Finset.sum_add_distrib]
    rfl
  have hu0 : ∀ t, 0 ≤ u t := fun t => add_nonneg (component_size_nonneg μ₁ h₁ _) (component_size_nonneg μ₂ h₂ _)
  have hanti : Antitone u := by
    intro t t' htt'
    have hc : (t : ℝ) ≤ t' := by exact_mod_cast htt'
    exact add_le_add (component_size_mono_2 μ₁ h₁ fun ω h => lt_of_le_of_lt hc h)
      (component_size_mono_2 μ₂ h₂ fun ω h => lt_of_le_of_lt hc h)
  have bounded_field_representation_one : ∀ (Ω : Type) (μ : AdicLiftingConditions Ω), μ.adic_lifting_property → ∀ E : Ω → Prop, μ.analytic_component_size E ≤ 1 := by
    intro Ω μ hμ E
    calc μ.analytic_component_size E ≤ μ.analytic_component_size (fun _ => True) := component_size_mono_2 μ hμ fun _ _ => trivial
      _ = 1 := by unfold AdicLiftingConditions.analytic_component_size; simpa using hμ.2
  have hu2 : ∀ t, u t ≤ 2 := fun t => by
    have := bounded_field_representation_one _ μ₁ h₁ (fun ω => (t : ℝ) < |(X ω : ℝ)|)
    have := bounded_field_representation_one _ μ₂ h₂ (fun ω => (t : ℝ) < |(Y ω : ℝ)|)
    simp only [hu, truncated_pair_statistic]
    linarith
  have h_loc_1141 : ∀ t, u t ≤ g t := fun t =>
    add_le_add (tail_le_conditional_tail μ₁ h₁ X lam (Nat.cast_nonneg t))
      (tail_le_conditional_tail μ₂ h₂ Y mu (Nat.cast_nonneg t))
  have h_le_4488 : g R₁ ≤ 4 := by
    have := conditional_tail_le_two μ₁ h₁ X lam R₁
    have := conditional_tail_le_two μ₂ h₂ Y mu R₁
    simp only [hg]
    linarith
  have h_le_3747 : ∀ R, R₁ ≤ R → g (4 * R) ≤ g R / 8 := fun R hR => by
    have := decay R hR
    simp only [hg]
    push_cast
    exact this
  have hT : T ≤ 4 ^ T * R₁ :=
    (Nat.lt_pow_self (by norm_num : 1 < 4)).le.trans (Nat.le_mul_of_pos_right _ hR₁)
  have h_loc_3471 := sum_geometric_range_le u g R₁ hanti hu2 h_loc_1141 h_le_4488 h_le_3747 T
  have hsub : ∑ t ∈ range T, u t ≤ ∑ t ∈ range (4 ^ T * R₁), u t :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hT) fun t _ _ => hu0 t
  have hpos : 0 ≤ (24 : ℝ) * R₁ / 2 ^ T := by positivity
  linarith

end Corollaries_1.SumProduct_1.LiftingLogEstimate
