module
public import P.WeightedLevelValueNonneg_M52581

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.configuration_measure_condition_1
open Finset Real LogarithmicSums LogarithmicSum_1 FiniteEnumeration_7
open scoped Classical

variable {Ω Ω₁ Ω₂ α β : Type}

private theorem analytic_component_size_nonneg (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (E : Ω → Prop) : 0 ≤ μ.analytic_component_size E :=
  Finset.sum_nonneg fun ω _ => hμ.1 ω

private theorem component_size_mono_3 (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) {E F : Ω → Prop} (h : ∀ ω, E ω → F ω) :
    μ.analytic_component_size E ≤ μ.analytic_component_size F := by
  unfold AdicLiftingConditions.analytic_component_size
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => by simp only [Finset.mem_filter] at hω ⊢; exact ⟨hω.1, h ω hω.2⟩) (fun ω _ _ => hμ.1 ω)

private theorem mass_true (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) : μ.analytic_component_size (fun _ => True) = 1 := by
  unfold AdicLiftingConditions.analytic_component_size
  simpa using hμ.2

private theorem support_nonempty_1 (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) : μ.supp.Nonempty :=
  Finset.nonempty_of_sum_ne_zero (by rw [hμ.2]; exact one_ne_zero)

theorem product_event_measure (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (E : Ω₁ → Prop) (F : Ω₂ → Prop) :
    (μ₁.witt_filtration_finset_prod μ₂).analytic_component_size (fun ω => E ω.1 ∧ F ω.2) = μ₁.analytic_component_size E * μ₂.analytic_component_size F := by
  simp only [AdicLiftingConditions.analytic_component_size, AdicLiftingConditions.witt_filtration_finset_prod]
  rw [Finset.filter_product, Finset.sum_product, Finset.sum_mul_sum]

theorem product_measure_fst (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (h₂ : μ₂.adic_lifting_property) (E : Ω₁ → Prop) :
    (μ₁.witt_filtration_finset_prod μ₂).analytic_component_size (fun ω => E ω.1) = μ₁.analytic_component_size E := by
  have h := product_event_measure μ₁ μ₂ E (fun _ => True)
  simp only [and_true] at h
  rw [h, mass_true μ₂ h₂, mul_one]

theorem product_component_size_snd (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (h₁ : μ₁.adic_lifting_property) (F : Ω₂ → Prop) :
    (μ₁.witt_filtration_finset_prod μ₂).analytic_component_size (fun ω => F ω.2) = μ₂.analytic_component_size F := by
  have h := product_event_measure μ₁ μ₂ (fun _ => True) F
  simp only [true_and] at h
  rw [h, mass_true μ₁ h₁, one_mul]

theorem adic_lifting_product (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (h₁ : μ₁.adic_lifting_property) (h₂ : μ₂.adic_lifting_property) : (μ₁.witt_filtration_finset_prod μ₂).adic_lifting_property := by
  refine ⟨fun ω => mul_nonneg (h₁.1 ω.1) (h₂.1 ω.2), ?_⟩
  simp only [AdicLiftingConditions.witt_filtration_finset_prod]
  rw [Finset.sum_product, ← Finset.sum_mul_sum, h₁.2, h₂.2, one_mul]

private theorem image_product_fst {δ : Type} (s : Finset Ω₁) (t : Finset Ω₂) (ht : t.Nonempty) (h : Ω₁ → δ) :
    (s ×ˢ t).image (fun ω => h ω.1) = s.image h := by
  ext x
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, -⟩, rfl⟩
    exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨b, hb⟩ := ht
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

private theorem image_product_snd {δ : Type} (s : Finset Ω₁) (t : Finset Ω₂) (hs : s.Nonempty) (h : Ω₂ → δ) :
    (s ×ˢ t).image (fun ω => h ω.2) = t.image h := by
  ext x
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨a, b, ⟨-, hb⟩, rfl⟩
    exact ⟨b, hb, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨a, ha⟩ := hs
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

private theorem entropy_product_fst (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (h₂ : μ₂.adic_lifting_property) {δ : Type} (h : Ω₁ → δ) :
    (μ₁.witt_filtration_finset_prod μ₂).exists_uniform_residue_bound (fun ω => h ω.1) = μ₁.exists_uniform_residue_bound h := by
  have hsupp : (μ₁.witt_filtration_finset_prod μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  simp only [AdicLiftingConditions.exists_uniform_residue_bound]
  rw [hsupp, image_product_fst _ _ (support_nonempty_1 μ₂ h₂)]
  exact Finset.sum_congr rfl fun x _ => congrArg negMulLog (product_measure_fst μ₁ μ₂ h₂ (fun a => h a = x))

private theorem entropy_product_snd (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (h₁ : μ₁.adic_lifting_property) {δ : Type} (h : Ω₂ → δ) :
    (μ₁.witt_filtration_finset_prod μ₂).exists_uniform_residue_bound (fun ω => h ω.2) = μ₂.exists_uniform_residue_bound h := by
  have hsupp : (μ₁.witt_filtration_finset_prod μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  simp only [AdicLiftingConditions.exists_uniform_residue_bound]
  rw [hsupp, image_product_snd _ _ (support_nonempty_1 μ₁ h₁)]
  exact Finset.sum_congr rfl fun x _ => congrArg negMulLog (product_component_size_snd μ₁ μ₂ h₁ (fun a => h a = x))

theorem joint_information_product_fst (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (h₂ : μ₂.adic_lifting_property) (f : Ω₁ → α) (g : Ω₁ → β) :
    (μ₁.witt_filtration_finset_prod μ₂).joint_information (fun ω => f ω.1) (fun ω => g ω.1) = μ₁.joint_information f g := by
  unfold AdicLiftingConditions.joint_information
  exact congrArg₂ (· - ·) (entropy_product_fst μ₁ μ₂ h₂ (fun x => (f x, g x))) (entropy_product_fst μ₁ μ₂ h₂ g)

theorem joint_information_product_snd (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (h₁ : μ₁.adic_lifting_property) (f : Ω₂ → α) (g : Ω₂ → β) :
    (μ₁.witt_filtration_finset_prod μ₂).joint_information (fun ω => f ω.2) (fun ω => g ω.2) = μ₂.joint_information f g := by
  unfold AdicLiftingConditions.joint_information
  exact congrArg₂ (· - ·) (entropy_product_snd μ₁ μ₂ h₁ (fun x => (f x, g x))) (entropy_product_snd μ₁ μ₂ h₁ g)

theorem weighted_level_product_fst (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (h₂ : μ₂.adic_lifting_property) (Z : Ω₁ → ℤ) (lam : Ω₁ → α)
    (t : ℝ) : weighted_level_value (μ₁.witt_filtration_finset_prod μ₂) (fun ω => Z ω.1) (fun ω => lam ω.1) t = weighted_level_value μ₁ Z lam t := by
  have hsupp : (μ₁.witt_filtration_finset_prod μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  unfold weighted_level_value
  rw [hsupp, image_product_fst _ _ (support_nonempty_1 μ₂ h₂)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show ((μ₁.witt_filtration_finset_prod μ₂).analytic_component_size fun ω => lam ω.1 = l) = μ₁.analytic_component_size fun ω => lam ω = l from
      product_measure_fst μ₁ μ₂ h₂ (fun a => lam a = l),
    show ((μ₁.witt_filtration_finset_prod μ₂).analytic_component_size fun ω => lam ω.1 = l ∧ t < (Z ω.1 : ℝ)) = μ₁.analytic_component_size fun ω => lam ω = l ∧ t < (Z ω : ℝ)
      from product_measure_fst μ₁ μ₂ h₂ (fun a => lam a = l ∧ t < (Z a : ℝ))]

theorem weighted_level_product_snd (μ₁ : AdicLiftingConditions Ω₁) (μ₂ : AdicLiftingConditions Ω₂) (h₁ : μ₁.adic_lifting_property) (Z : Ω₂ → ℤ) (lam : Ω₂ → α)
    (t : ℝ) : weighted_level_value (μ₁.witt_filtration_finset_prod μ₂) (fun ω => Z ω.2) (fun ω => lam ω.2) t = weighted_level_value μ₂ Z lam t := by
  have hsupp : (μ₁.witt_filtration_finset_prod μ₂).supp = μ₁.supp ×ˢ μ₂.supp := rfl
  unfold weighted_level_value
  rw [hsupp, image_product_snd _ _ (support_nonempty_1 μ₁ h₁)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show ((μ₁.witt_filtration_finset_prod μ₂).analytic_component_size fun ω => lam ω.2 = l) = μ₂.analytic_component_size fun ω => lam ω = l from
      product_component_size_snd μ₁ μ₂ h₁ (fun a => lam a = l),
    show ((μ₁.witt_filtration_finset_prod μ₂).analytic_component_size fun ω => lam ω.2 = l ∧ t < (Z ω.2 : ℝ)) = μ₂.analytic_component_size fun ω => lam ω = l ∧ t < (Z ω : ℝ)
      from product_component_size_snd μ₁ μ₂ h₁ (fun a => lam a = l ∧ t < (Z a : ℝ))]

private theorem le_mul_log_weight_1 {a m : ℝ} (ha : 0 ≤ a) (ham : a ≤ m) :
    a ≤ m * log_weight (a / m) := by
  rcases eq_or_lt_of_le (ha.trans ham) with hm | hm
  · have : a = 0 := le_antisymm (hm ▸ ham) ha
    rw [this, ← hm]
    simp
  · have h1 : a / m ≤ 1 := (div_le_one hm).mpr ham
    have h2 := FiniteEnumeration_11.le_log_weight (div_nonneg ha hm.le) h1
    calc a = m * (a / m) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hm.le

theorem tail_measure_le_weighted_level (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (Z : Ω → ℤ) (lam : Ω → α) (t : ℝ) :
    μ.analytic_component_size (fun ω => t < (Z ω : ℝ)) ≤ weighted_level_value μ Z lam t := by
  unfold weighted_level_value
  calc μ.analytic_component_size (fun ω => t < (Z ω : ℝ))
      = ∑ l ∈ μ.supp.image lam, μ.analytic_component_size (fun ω => lam ω = l ∧ t < (Z ω : ℝ)) := by
        rw [← FiniteEnumeration_11.sum_fiber_mass μ (fun ω => t < (Z ω : ℝ)) lam]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        funext ω
        exact propext and_comm
    _ ≤ _ := Finset.sum_le_sum fun l _ =>
        le_mul_log_weight_1 (analytic_component_size_nonneg μ hμ _) (component_size_mono_3 μ hμ fun ω h => h.1)

theorem weighted_level_value_antitone (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (Z : Ω → ℤ) (lam : Ω → α) {t t' : ℝ} (h : t ≤ t') :
    weighted_level_value μ Z lam t' ≤ weighted_level_value μ Z lam t := by
  unfold weighted_level_value
  refine Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ?_ (analytic_component_size_nonneg μ hμ _)
  have hm := analytic_component_size_nonneg μ hμ (fun ω => lam ω = l)
  exact FiniteEnumeration_11.log_weight_mono (div_nonneg (analytic_component_size_nonneg μ hμ _) hm)
    (div_le_div_of_nonneg_right (component_size_mono_3 μ hμ fun ω hω => ⟨hω.1, lt_of_le_of_lt h hω.2⟩) hm)
    (div_le_one_of_le₀ (component_size_mono_3 μ hμ fun ω hω => hω.1) hm)

theorem log_weight_le_sqrt_mul {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    log_weight x ≤ 3 * Real.sqrt x := by
  rcases eq_or_lt_of_le h0 with hx0 | hxpos
  · rw [← hx0]
    simp [log_weight]
  have hsq := Real.sqrt_pos.mpr hxpos
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt h0
  have h_le_3549 : Real.sqrt x ≤ 1 := by
    have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_one] at this
  have exh_100 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt h0
  have hlo_102 : Real.sqrt x * (-Real.log (Real.sqrt x)) ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hsq)
    rw [Real.log_inv] at h
    have e : Real.sqrt x * (Real.sqrt x)⁻¹ = 1 := mul_inv_cancel₀ hsq.ne'
    nlinarith
  have hneg : -(x * Real.log x) ≤ 2 * Real.sqrt x := by
    have e : -(x * Real.log x) = 2 * Real.sqrt x * (Real.sqrt x * (-Real.log (Real.sqrt x))) := by
      rw [exh_100]
      calc -(x * Real.log x) = -((Real.sqrt x * Real.sqrt x) * Real.log x) := by rw [hss]
        _ = _ := by ring
    rw [e]
    nlinarith
  have hxs : x ≤ Real.sqrt x := by nlinarith
  unfold log_weight
  linarith

theorem exists_log_threshold {ε : ℝ} (hε : 0 < ε) (congruent_one_pow : ε ≤ 1) : ∃ θ : ℝ, entropy_parameter_condition ε θ := by
  have h_lt_325 : 0 ≤ Real.log (256 / ε) := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  set τ := Real.exp (-(256 / ε) * Real.log (256 / ε)) with hτ
  have h_le_4907 : 0 < τ := Real.exp_pos _
  have hτ1 : τ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [show (0 : ℝ) ≤ 256 / ε by positivity])
  set c := (ε / 9216) ^ 2 / 3 with hc
  have hc0 : 0 < c := by positivity
  have h_le_2638 : 3 * c = (ε / 9216) ^ 2 := by rw [hc]; ring
  have hε' : ε / 9216 ≤ 1 / 9216 := by linarith
  have hc1 : 3 * c ≤ 1 / 1000 := by
    rw [h_le_2638]
    have : 0 ≤ ε / 9216 := by positivity
    nlinarith
  have hφ : log_weight (3 * c) ≤ ε / 3072 := by
    calc log_weight (3 * c) ≤ 3 * Real.sqrt (3 * c) :=
          log_weight_le_sqrt_mul (by positivity) (by linarith)
      _ = ε / 3072 := by rw [h_le_2638, Real.sqrt_sq (by positivity)]; ring
  have hmono : ∀ y, 0 ≤ y → y ≤ 3 * c → log_weight y ≤ ε / 3072 := fun y hy h =>
    (FiniteEnumeration_11.log_weight_mono hy h (by linarith)).trans hφ
  have height_ratio_le : τ * c / τ = c := by field_simp
  refine ⟨τ * c, ?_⟩
  unfold entropy_parameter_condition
  refine ⟨by positivity, by nlinarith, ?_, τ, h_le_4907, hτ1, ?_, ?_, ?_⟩
  · have := hmono (2 * (τ * c)) (by positivity) (by nlinarith)
    linarith
  · rw [one_div, Real.log_inv, hτ, Real.log_exp]
    apply le_of_eq
    field_simp
  · rw [height_ratio_le]
    nlinarith
  · rw [height_ratio_le]
    have := hmono (c + 2 * (τ * c)) (by positivity) (by nlinarith)
    linarith

end Corollaries_1.SumProduct_1.configuration_measure_condition_1
