module
public import P.ExistsQuarticDuplicationMatrix_M46938
public import P.ComponentSizeMono_M96991
public import P.ProductEventSumBound_M63642
public import P.ExistsReindexedComponentBound_M07443

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1
open Finset Real
open scoped Classical

private theorem log_sqrt_estimate (p κ S : ℝ) (hpk : p ≤ κ) (hκ : 0 < κ) (h_le_1043 : κ ≤ 1 / 4)
    (hS : 0 ≤ S) :
    (1 - p) * -Real.log (1 - κ) + p * (Real.log 2 - Real.log κ) + Real.sqrt p * (S / 2) ≤
      κ * (1 - Real.log κ) + κ * Real.log 2 + Real.sqrt κ * S := by
  have h_le_1469 : 0 < 1 - κ := by linarith
  have hd : Real.log κ ≤ Real.log (1 - κ) := Real.log_le_log hκ (by linarith)
  have h_loc_5194 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hb : 1 - (1 - κ)⁻¹ ≤ Real.log (1 - κ) := Real.one_sub_inv_le_log_of_pos h_le_1469
  have he : (1 - κ) * (1 - (1 - κ)⁻¹) = -κ := by field_simp; ring
  have hb' : -κ ≤ (1 - κ) * Real.log (1 - κ) := he ▸ mul_le_mul_of_nonneg_left hb h_le_1469.le
  have hsq : Real.sqrt p * (S / 2) ≤ Real.sqrt κ * S := by
    have := Real.sqrt_le_sqrt hpk
    nlinarith [Real.sqrt_nonneg p, Real.sqrt_nonneg κ]
  have h1 := mul_le_mul_of_nonneg_right hpk (sub_nonneg.mpr hd)
  have h2 := mul_le_mul_of_nonneg_right hpk h_loc_5194
  nlinarith

theorem dedekind_prime_condition_holds_1 : dedekind_prime_condition_10 := by
  intro h_loc_23921 κ hκ h_le_1043 Ω₁ Ω₂ G α β γ _ μ₁ μ₂ x al y be W h₁ h₂ hW h_mem_832
  have hμ : (μ₁.witt_filtration_finset_prod μ₂).adic_lifting_property := WeightedFiberSum.adic_lifting_product h₁ h₂
  have hw₁ := h₁.1
  have hw₂ := h₂.1
  have hp₁ : ∀ E, 0 ≤ μ₁.analytic_component_size E := fun E => Finset.sum_nonneg fun ω _ => hw₁ ω
  have hp₂ : ∀ E, 0 ≤ μ₂.analytic_component_size E := fun E => Finset.sum_nonneg fun ω _ => hw₂ ω
  obtain ⟨m, hm⟩ := RealFinset.exists_reindexed_component_bound (μ₁.witt_filtration_finset_prod μ₂) hμ (fun ω => x ω.1) W
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : G → Ω₁ → ℝ, ∀ a ω, R₁ a ω =
      μ₁.analytic_component_size (fun ω' => x ω' = a ∧ al ω' = al ω) / μ₁.analytic_component_size (fun ω' => al ω' = al ω) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨R₂, hR₂⟩ : ∃ R₂ : G → Ω₂ → ℝ, ∀ v ω, R₂ v ω =
      μ₂.analytic_component_size (fun ω' => y ω' = v ∧ be ω' = be ω) / μ₂.analytic_component_size (fun ω' => be ω' = be ω) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : G → Ω₁ × Ω₂ → ℝ, ∀ a ω, Q a ω =
      if a = m (W ω) then 1 - κ else κ * ((R₁ a ω.1 + R₂ (x ω.1 + y ω.2 - a) ω.2) / 2) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨i, hi⟩ : ∃ i : Ω₁ → ℝ, ∀ ω, i ω = Real.log (μ₁.analytic_component_size fun ω' => al ω' = al ω) -
      Real.log (μ₁.analytic_component_size fun ω' => x ω' = x ω ∧ al ω' = al ω) := ⟨_, fun _ => rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : Ω₂ → ℝ, ∀ ω, j ω = Real.log (μ₂.analytic_component_size fun ω' => be ω' = be ω) -
      Real.log (μ₂.analytic_component_size fun ω' => y ω' = y ω ∧ be ω' = be ω) := ⟨_, fun _ => rfl⟩
  have h_le_6735 : ∀ a ω, 0 ≤ R₁ a ω := fun a ω => by rw [hR₁]; exact div_nonneg (hp₁ _) (hp₁ _)
  have h_le_6097 : ∀ v ω, 0 ≤ R₂ v ω := fun v ω => by rw [hR₂]; exact div_nonneg (hp₂ _) (hp₂ _)
  have hpos₁ : ∀ ω ∈ μ₁.supp, 0 < μ₁.w ω → 0 < μ₁.analytic_component_size (fun ω' => x ω' = x ω ∧ al ω' = al ω) ∧
      μ₁.analytic_component_size (fun ω' => x ω' = x ω ∧ al ω' = al ω) ≤ μ₁.analytic_component_size (fun ω' => al ω' = al ω) := fun ω hω hw =>
    ⟨WeightedFiberSum.event_mass_pos μ₁ hw₁ hω hw ⟨rfl, rfl⟩, WeightedFiberSum.component_size_mono_2 μ₁ hw₁ fun _ h => h.2⟩
  have hpos₂ : ∀ ω ∈ μ₂.supp, 0 < μ₂.w ω → 0 < μ₂.analytic_component_size (fun ω' => y ω' = y ω ∧ be ω' = be ω) ∧
      μ₂.analytic_component_size (fun ω' => y ω' = y ω ∧ be ω' = be ω) ≤ μ₂.analytic_component_size (fun ω' => be ω' = be ω) := fun ω hω hw =>
    ⟨WeightedFiberSum.event_mass_pos μ₂ hw₂ hω hw ⟨rfl, rfl⟩, WeightedFiberSum.component_size_mono_2 μ₂ hw₂ fun _ h => h.2⟩
  have h_lt_1149 : ∀ ω ∈ (μ₁.witt_filtration_finset_prod μ₂).supp, 0 < (μ₁.witt_filtration_finset_prod μ₂).w ω →
      ω.1 ∈ μ₁.supp ∧ ω.2 ∈ μ₂.supp ∧ 0 < μ₁.w ω.1 ∧ 0 < μ₂.w ω.2 := by
    intro ω hω hw
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hω
    have hw' : 0 < μ₁.w ω.1 * μ₂.w ω.2 := hw
    refine ⟨h1, h2, lt_of_le_of_ne (hw₁ _) fun h => ?_, lt_of_le_of_ne (hw₂ _) fun h => ?_⟩
    · rw [← h, zero_mul] at hw'; exact lt_irrefl _ hw'
    · rw [← h, mul_zero] at hw'; exact lt_irrefl _ hw'
  have mul_vec_mem_kernel : ∀ ω ∈ μ₁.supp, 0 < μ₁.w ω → 0 ≤ i ω := fun ω hω hw => by
    obtain ⟨h1, h2⟩ := hpos₁ ω hω hw
    rw [hi]; exact sub_nonneg.mpr (Real.log_le_log h1 h2)
  have hj0 : ∀ ω ∈ μ₂.supp, 0 < μ₂.w ω → 0 ≤ j ω := fun ω hω hw => by
    obtain ⟨h1, h2⟩ := hpos₂ ω hω hw
    rw [hj]; exact sub_nonneg.mpr (Real.log_le_log h1 h2)
  have hG := WeightedFiberSum.weighted_information_bound (μ₁.witt_filtration_finset_prod μ₂) (fun ω => x ω.1) W Q hμ ?hQ ?hnn ?hsum ?hpos
  case hQ =>
    intro ω hω ω' h_loc_10146 h_loc_4569 a
    have e := hW ω hω ω' h_loc_10146 h_loc_4569
    simp only [Prod.mk.injEq] at e
    obtain ⟨e1, e2, spe_100⟩ := e
    rw [hQ, hQ, hR₁, hR₁, hR₂, hR₂, h_loc_4569, e1, e2, spe_100]
  case hnn =>
    intro ω _ a
    rw [hQ]
    split_ifs
    · linarith
    · exact mul_nonneg hκ.le (div_nonneg (add_nonneg (h_le_6735 _ _) (h_le_6097 _ _)) two_pos.le)
  case hsum =>
    intro ω _
    set T := ((μ₁.witt_filtration_finset_prod μ₂).supp.filter fun ω' => W ω' = W ω).image fun ω => x ω.1
    have hS₁ : ∑ a ∈ T, R₁ a ω.1 ≤ 1 := by
      simp only [hR₁, ← Finset.sum_div]
      exact div_le_one_of_le₀ (WeightedFiberSum.sum_measure_le_of_bounded_overlap μ₁ hw₁ x T _) (hp₁ _)
    have hS₂ : ∑ a ∈ T, R₂ (x ω.1 + y ω.2 - a) ω.2 ≤ 1 := by
      simp only [hR₂, ← Finset.sum_div]
      refine div_le_one_of_le₀ (le_trans (le_of_eq ?_) (WeightedFiberSum.sum_measure_le_of_bounded_overlap μ₂ hw₂
        (fun ω' => x ω.1 + y ω.2 - y ω') T (fun ω' => be ω' = be ω.2))) (hp₂ _)
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold AdicLiftingConditions.analytic_component_size
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext ω'
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨h, h1, h2⟩; exact ⟨h, by rw [h1]; abel, h2⟩
      · rintro ⟨h, h1, h2⟩; exact ⟨h, by rw [← h1]; abel, h2⟩
    calc ∑ a ∈ T, Q a ω ≤ ∑ a ∈ T, ((if a = m (W ω) then 1 - κ else 0) +
          κ * ((R₁ a ω.1 + R₂ (x ω.1 + y ω.2 - a) ω.2) / 2)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [hQ]
          split_ifs
          · have := mul_nonneg hκ.le (div_nonneg (add_nonneg (h_le_6735 a ω.1)
              (h_le_6097 (x ω.1 + y ω.2 - a) ω.2)) two_pos.le)
            linarith
          · simp
      _ = (∑ a ∈ T, if a = m (W ω) then 1 - κ else 0) +
          κ * ((∑ a ∈ T, R₁ a ω.1 + ∑ a ∈ T, R₂ (x ω.1 + y ω.2 - a) ω.2) / 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
      _ ≤ (1 - κ) + κ * ((1 + 1) / 2) := by
          gcongr
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · linarith
      _ = 1 := by ring
  case hpos =>
    intro ω hω hw
    obtain ⟨m1, dot_product_singleton_words, tez_100, twm_100⟩ := h_lt_1149 ω hω hw
    rw [hQ]
    split_ifs
    · linarith
    · refine mul_pos hκ (div_pos (add_pos_of_pos_of_nonneg ?_ (h_le_6097 _ _)) two_pos)
      obtain ⟨h1, h2⟩ := hpos₁ ω.1 m1 tez_100
      rw [hR₁]; exact div_pos h1 (h1.trans_le h2)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ ω ∈ (μ₁.witt_filtration_finset_prod μ₂).supp, (μ₁.witt_filtration_finset_prod μ₂).w ω * -Real.log (Q (x ω.1) ω) ≤
      (μ₁.witt_filtration_finset_prod μ₂).w ω * (if x ω.1 ≠ m (W ω) then (Real.log 2 - Real.log κ) + min (i ω.1) (j ω.2)
        else -Real.log (1 - κ)) := by
    intro ω hω
    rcases (hμ.1 ω).eq_or_lt with h0 | hw
    · rw [← h0, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ hw.le
    obtain ⟨m1, dot_product_singleton_words, tez_100, twm_100⟩ := h_lt_1149 ω hω hw
    rw [hQ]
    by_cases h_arg_14014 : x ω.1 = m (W ω)
    · simp only [h_arg_14014, ne_eq, not_true_eq_false, ↓reduceIte, le_refl]
    simp only [h_arg_14014, ne_eq, not_false_eq_true, ↓reduceIte, add_sub_cancel_left]
    obtain ⟨a1, a2⟩ := hpos₁ ω.1 m1 tez_100
    obtain ⟨evr_100, blm_100⟩ := hpos₂ ω.2 dot_product_singleton_words twm_100
    have hr1 : 0 < R₁ (x ω.1) ω.1 := by rw [hR₁]; exact div_pos a1 (a1.trans_le a2)
    have rea_104 : 0 < R₂ (y ω.2) ω.2 := by rw [hR₂]; exact div_pos evr_100 (evr_100.trans_le blm_100)
    have l1 : Real.log (R₁ (x ω.1) ω.1) = -i ω.1 := by
      rw [hR₁, Real.log_div a1.ne' (a1.trans_le a2).ne', hi]; ring
    have exists_square_decomposition_of_quartic : Real.log (R₂ (y ω.2) ω.2) = -j ω.2 := by
      rw [hR₂, Real.log_div evr_100.ne' (evr_100.trans_le blm_100).ne', hj]; ring
    have hsum := add_pos hr1 rea_104
    have exh_100 : Real.log (κ * ((R₁ (x ω.1) ω.1 + R₂ (y ω.2) ω.2) / 2)) =
        Real.log κ + Real.log (R₁ (x ω.1) ω.1 + R₂ (y ω.2) ω.2) - Real.log 2 := by
      rw [Real.log_mul hκ.ne' (div_pos hsum two_pos).ne', Real.log_div hsum.ne' two_ne_zero]; ring
    have shifted_commutator_sandwich_eq_zero := Real.log_le_log hr1 (le_add_of_nonneg_right rea_104.le)
    have mul_106 := Real.log_le_log rea_104 (le_add_of_nonneg_left hr1.le)
    have : -Real.log (R₁ (x ω.1) ω.1 + R₂ (y ω.2) ω.2) ≤ min (i ω.1) (j ω.2) :=
      le_min (by linarith) (by linarith)
    rw [exh_100]; linarith
  set p := (μ₁.witt_filtration_finset_prod μ₂).analytic_component_size fun ω => x ω.1 ≠ m (W ω) with h_loc_5588
  have hsplit : ∑ ω ∈ (μ₁.witt_filtration_finset_prod μ₂).supp, (μ₁.witt_filtration_finset_prod μ₂).w ω *
      (if x ω.1 ≠ m (W ω) then (Real.log 2 - Real.log κ) + min (i ω.1) (j ω.2) else -Real.log (1 - κ)) =
      (1 - p) * -Real.log (1 - κ) + p * (Real.log 2 - Real.log κ) +
        ∑ ω ∈ (μ₁.witt_filtration_finset_prod μ₂).supp, (μ₁.witt_filtration_finset_prod μ₂).w ω * (if x ω.1 ≠ m (W ω) then min (i ω.1) (j ω.2) else 0) := by
    have hp : p = ∑ ω ∈ (μ₁.witt_filtration_finset_prod μ₂).supp, if x ω.1 ≠ m (W ω) then (μ₁.witt_filtration_finset_prod μ₂).w ω else 0 := by
      simp only [h_loc_5588, AdicLiftingConditions.analytic_component_size, Finset.sum_filter]
    have e : ∀ ω, (μ₁.witt_filtration_finset_prod μ₂).w ω * (if x ω.1 ≠ m (W ω) then (Real.log 2 - Real.log κ) + min (i ω.1) (j ω.2)
        else -Real.log (1 - κ)) = -Real.log (1 - κ) * (μ₁.witt_filtration_finset_prod μ₂).w ω -
          -Real.log (1 - κ) * (if x ω.1 ≠ m (W ω) then (μ₁.witt_filtration_finset_prod μ₂).w ω else 0) +
        (Real.log 2 - Real.log κ) * (if x ω.1 ≠ m (W ω) then (μ₁.witt_filtration_finset_prod μ₂).w ω else 0) +
        (μ₁.witt_filtration_finset_prod μ₂).w ω * (if x ω.1 ≠ m (W ω) then min (i ω.1) (j ω.2) else 0) := by
      intro ω; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun ω _ => e ω, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hμ.2, ← hp]
    ring
  have hCS := FiniteRealSum.product_event_sum_bound μ₁ μ₂ h₁ h₂ i j mul_vec_mem_kernel hj0 fun ω => x ω.1 ≠ m (W ω)
  have five_dimensional_bracket : μ₁.adic_integral i = μ₁.joint_information x al := by
    rw [WeightedFiberSum.information_log_ratio, AdicLiftingConditions.adic_integral]; exact Finset.sum_congr rfl fun ω _ => by rw [hi]
  have h_loc_24662 : μ₂.adic_integral j = μ₂.joint_information y be := by
    rw [WeightedFiberSum.information_log_ratio, AdicLiftingConditions.adic_integral]; exact Finset.sum_congr rfl fun ω _ => by rw [hj]
  rw [five_dimensional_bracket, h_loc_24662, ← h_loc_5588] at hCS
  have hS : 0 ≤ μ₁.joint_information x al + μ₂.joint_information y be :=
    add_nonneg (h_loc_23921 μ₁ x al al h₁).1 (h_loc_23921 μ₂ y be be h₂).1
  calc (μ₁.witt_filtration_finset_prod μ₂).joint_information (fun ω => x ω.1) W
      ≤ ∑ ω ∈ (μ₁.witt_filtration_finset_prod μ₂).supp, (μ₁.witt_filtration_finset_prod μ₂).w ω * -Real.log (Q (x ω.1) ω) := hG
    _ ≤ _ := Finset.sum_le_sum exists_ad_nilpotent_eigenvector_of_row_pairings
    _ = _ := hsplit
    _ ≤ (1 - p) * -Real.log (1 - κ) + p * (Real.log 2 - Real.log κ) +
        Real.sqrt p * ((μ₁.joint_information x al + μ₂.joint_information y be) / 2) := by
        gcongr
        convert hCS using 4
    _ ≤ _ := log_sqrt_estimate p κ _ (hm.trans h_mem_832) hκ h_le_1043 hS

end Corollaries_1.SumProduct_1
