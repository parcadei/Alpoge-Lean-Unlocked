module

public import P.EvalEqQuadraticRemainder_M11484
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

open MeasureTheory
open scoped BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.NormalizedActionData

def indicator_transform_at_six (ε norm_kronecker_eq_mul : ℝ) (e : Fin 3 → ℤ) : Set ℝ :=
  {μ | μ ∈ Set.Ioc (ε * norm_kronecker_eq_mul) norm_kronecker_eq_mul ∧ ev (μ / norm_kronecker_eq_mul) = e ∧ 0 < ideal_tuple_condition (μ / norm_kronecker_eq_mul)}

private theorem measurable_eval_cast (v : Fin 3) : Measurable (fun x : ℝ => ((ev x v : ℤ) : ℝ)) := by
  have h : (fun x : ℝ => ((ev x v : ℤ) : ℝ)) =
      fun x => 1 + ∑ v' ∈ Finset.univ.erase v, ((⌊A v' / x⌋ : ℤ) : ℝ) := by
    funext x
    simp [ev]
  rw [h]
  exact measurable_const.add (Finset.measurable_sum _ fun v' _ =>
    measurable_from_top.comp ((measurable_const.div measurable_id).floor))

private theorem measurable_ideal_tuple_condition : Measurable ideal_tuple_condition := by
  have h : ideal_tuple_condition = fun x => max 0 (x - ∑ v, |exists_bounded_projective_scaling v - ((ev x v : ℤ) : ℝ) * x|) / 2 := by
    funext x
    rfl
  rw [h]
  exact (measurable_const.max (measurable_id.sub (Finset.measurable_sum _ fun v _ =>
    continuous_abs.measurable.comp
      (measurable_const.sub ((measurable_eval_cast v).mul measurable_id))))).div_const 2

private theorem pos_of_ideal_tuple_pos {x : ℝ} (h : 0 < ideal_tuple_condition x) : 0 < x := by
  by_contra hx
  rw [not_lt] at hx
  have hs : 0 ≤ ∑ v, |exists_bounded_projective_scaling v - ((ev x v : ℤ) : ℝ) * x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h0 : ideal_tuple_condition x = 0 := by
    unfold ideal_tuple_condition
    rw [max_eq_left (by linarith)]
    simp
  linarith

private theorem measurable_set_indicator_transform (ε norm_kronecker_eq_mul : ℝ) (e : Fin 3 → ℤ) : MeasurableSet (indicator_transform_at_six ε norm_kronecker_eq_mul e) := by
  have exi_115 : {μ : ℝ | ev (μ / norm_kronecker_eq_mul) = e} =
      ⋂ v, (fun μ : ℝ => ((ev (μ / norm_kronecker_eq_mul) v : ℤ) : ℝ)) ⁻¹' {((e v : ℤ) : ℝ)} := by
    ext μ
    simp [funext_iff]
  have hB : MeasurableSet {μ : ℝ | ev (μ / norm_kronecker_eq_mul) = e} := by
    rw [exi_115]
    exact MeasurableSet.iInter fun v =>
      ((measurable_eval_cast v).comp (measurable_id.div_const norm_kronecker_eq_mul)) (measurableSet_singleton _)
  have hC : MeasurableSet {μ : ℝ | 0 < ideal_tuple_condition (μ / norm_kronecker_eq_mul)} :=
    measurableSet_lt measurable_const (measurable_ideal_tuple_condition.comp (measurable_id.div_const norm_kronecker_eq_mul))
  exact measurableSet_Ioc.inter (hB.inter hC)

theorem scaled_sum_eq_interval_integral {ε norm_kronecker_eq_mul : ℝ} (hε : 0 < ε) (h_loc_9611 : 0 < norm_kronecker_eq_mul) :
    ∃ E : Finset (Fin 3 → ℤ), (∀ e, MeasurableSet (indicator_transform_at_six ε norm_kronecker_eq_mul e)) ∧
      ∑ e ∈ E, ∫ μ in indicator_transform_at_six ε norm_kronecker_eq_mul e, ideal_tuple_condition (μ / norm_kronecker_eq_mul) / μ = ∫ x in Set.Ioc ε 1, ideal_tuple_condition x / x := by
  classical
  set g : ℝ → ℝ := fun μ => ideal_tuple_condition (μ / norm_kronecker_eq_mul) / μ with hg
  have hgm : Measurable g := (measurable_ideal_tuple_condition.comp (measurable_id.div_const norm_kronecker_eq_mul)).div measurable_id
  have hint : IntegrableOn g (Set.Ioc (ε * norm_kronecker_eq_mul) norm_kronecker_eq_mul) := by
    refine Measure.integrableOn_of_bounded (M := 1 / (2 * norm_kronecker_eq_mul)) measure_Ioc_lt_top.ne
      hgm.aestronglyMeasurable ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun μ hμ => ?_
    have hμ0 : 0 < μ := lt_trans (mul_pos hε h_loc_9611) hμ.1
    have hD0 : 0 ≤ ideal_tuple_condition (μ / norm_kronecker_eq_mul) := weight_nonneg_3 _
    have hD1 : ideal_tuple_condition (μ / norm_kronecker_eq_mul) ≤ μ / norm_kronecker_eq_mul / 2 := tuple_weight_le_half (div_pos hμ0 h_loc_9611).le
    simp only [hg]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hD0 hμ0.le), div_le_iff₀ hμ0]
    calc ideal_tuple_condition (μ / norm_kronecker_eq_mul) ≤ μ / norm_kronecker_eq_mul / 2 := hD1
      _ = 1 / (2 * norm_kronecker_eq_mul) * μ := by field_simp
  let E : Finset (Fin 3 → ℤ) := (finite_eval_image_and_card_le hε).1.toFinset
  refine ⟨E, measurable_set_indicator_transform ε norm_kronecker_eq_mul, ?_⟩
  have hdisj : Set.Pairwise (E : Set (Fin 3 → ℤ)) (Function.onFun Disjoint (indicator_transform_at_six ε norm_kronecker_eq_mul)) := by
    intro e _ e' _ eva_108
    refine Set.disjoint_left.2 fun μ h h' => eva_108 ?_
    exact h.2.1.symm.trans h'.2.1
  have hsub : (⋃ e ∈ E, indicator_transform_at_six ε norm_kronecker_eq_mul e) ⊆ Set.Ioc (ε * norm_kronecker_eq_mul) norm_kronecker_eq_mul := by
    intro μ hμ
    simp only [Set.mem_iUnion] at hμ
    obtain ⟨e, _, h⟩ := hμ
    exact h.1
  have house_zero_2 : ∀ μ ∈ Set.Ioc (ε * norm_kronecker_eq_mul) norm_kronecker_eq_mul \ ⋃ e ∈ E, indicator_transform_at_six ε norm_kronecker_eq_mul e, g μ = 0 := by
    intro μ hμ
    have hμ0 : 0 < μ := lt_trans (mul_pos hε h_loc_9611) hμ.1.1
    have hx : μ / norm_kronecker_eq_mul ∈ Set.Ioc ε 1 :=
      ⟨(lt_div_iff₀ h_loc_9611).2 hμ.1.1, (div_le_one h_loc_9611).2 hμ.1.2⟩
    have hD : ideal_tuple_condition (μ / norm_kronecker_eq_mul) = 0 := by
      by_contra eva_108
      have hpos : 0 < ideal_tuple_condition (μ / norm_kronecker_eq_mul) := lt_of_le_of_ne (weight_nonneg_3 _) (Ne.symm eva_108)
      apply hμ.2
      simp only [Set.mem_iUnion]
      refine ⟨ev (μ / norm_kronecker_eq_mul), ?_, hμ.1, rfl, hpos⟩
      simp only [E, Set.Finite.mem_toFinset]
      exact ⟨μ / norm_kronecker_eq_mul, hx, rfl⟩
    simp [hg, hD]
  have hsum : ∑ e ∈ E, ∫ μ in indicator_transform_at_six ε norm_kronecker_eq_mul e, g μ = ∫ μ in Set.Ioc (ε * norm_kronecker_eq_mul) norm_kronecker_eq_mul, g μ := by
    rw [← integral_biUnion_finset E (fun e _ => measurable_set_indicator_transform ε norm_kronecker_eq_mul e) hdisj
      (fun e _ => hint.mono_set fun μ h => h.1),
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioc hsub house_zero_2]
  rw [hsum]
  rcases le_or_gt ε 1 with h1 | h1
  · rw [← intervalIntegral.integral_of_le h1,
      ← intervalIntegral.integral_of_le (by nlinarith : ε * norm_kronecker_eq_mul ≤ norm_kronecker_eq_mul)]
    have h_loc_24996 : (fun x => ideal_tuple_condition x / x) = fun x => norm_kronecker_eq_mul * g (norm_kronecker_eq_mul * x) := by
      funext x
      simp only [hg]
      rw [mul_div_cancel_left₀ _ h_loc_9611.ne', ← mul_div_assoc, mul_div_mul_left _ _ h_loc_9611.ne']
    have hc := intervalIntegral.integral_comp_mul_left (a := ε) (b := 1) g h_loc_9611.ne'
    rw [h_loc_24996, intervalIntegral.integral_const_mul, hc, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ h_loc_9611.ne', one_mul, mul_one, mul_comm norm_kronecker_eq_mul ε]
  · have hA : Set.Ioc ε 1 = ∅ := Set.Ioc_eq_empty (not_lt.2 h1.le)
    have hB : Set.Ioc (ε * norm_kronecker_eq_mul) norm_kronecker_eq_mul = ∅ := Set.Ioc_eq_empty (not_lt.2 (by nlinarith))
    rw [hA, hB]
    simp

theorem constant_indicator_subset_upper_half {ε norm_kronecker_eq_mul : ℝ} (h_loc_9611 : 0 < norm_kronecker_eq_mul) : indicator_transform_at_six ε norm_kronecker_eq_mul (fun _ => 1) ⊆ Set.Ioc (norm_kronecker_eq_mul / 2) norm_kronecker_eq_mul := by
  intro μ hμ
  obtain ⟨hI, he, hD⟩ := hμ
  have hx : 0 < μ / norm_kronecker_eq_mul := pos_of_ideal_tuple_pos hD
  have h2 : ev (μ / norm_kronecker_eq_mul) 2 = 1 := by rw [he]
  have hs : ∑ v' ∈ Finset.univ.erase (2 : Fin 3), ⌊A v' / (μ / norm_kronecker_eq_mul)⌋ = 0 := by
    unfold ev at h2
    linarith
  have hnn : ∀ v' ∈ Finset.univ.erase (2 : Fin 3), 0 ≤ ⌊A v' / (μ / norm_kronecker_eq_mul)⌋ := by
    intro v' _
    refine Int.floor_nonneg.2 (div_nonneg ?_ hx.le)
    fin_cases v' <;> simp [A] <;> norm_num
  have h0 : ⌊A 0 / (μ / norm_kronecker_eq_mul)⌋ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hs 0 (by decide)
  have hlt : A 0 / (μ / norm_kronecker_eq_mul) < 1 := by
    have := Int.floor_eq_zero_iff.1 h0
    exact this.2
  have h_ne_zero_861 : A 0 = 2 / 5 := by simp [A]
  rw [h_ne_zero_861, div_lt_one hx] at hlt
  have h_loc_2946 := (mem_interval_of_tuple_pos hlt hD).1
  refine ⟨?_, hI.2⟩
  rw [lt_div_iff₀ h_loc_9611] at h_loc_2946
  linarith

theorem indicator_subset_scaled_interval {ε norm_kronecker_eq_mul : ℝ} (h_loc_9611 : 0 < norm_kronecker_eq_mul) {e : Fin 3 → ℤ} (he : e ≠ fun _ => 1) :
    indicator_transform_at_six ε norm_kronecker_eq_mul e ⊆ Set.Ioc (ε * norm_kronecker_eq_mul) (2 / 5 * norm_kronecker_eq_mul) := by
  intro μ hμ
  obtain ⟨hI, exi_115, _⟩ := hμ
  refine ⟨hI.1, ?_⟩
  by_contra hgt
  rw [not_le] at hgt
  have hx : 2 / 5 < μ / norm_kronecker_eq_mul := by rw [lt_div_iff₀ h_loc_9611]; linarith
  apply he
  rw [← exi_115]
  funext v
  exact ev_eq_one hx v

end ExtendedRiemannHypothesis_1.Filter.NormalizedActionData
