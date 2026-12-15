module

public import P.MRingComplexityFiltration_M81685

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace Ari_102.FiniteMeasureAverages
open Con_101 CompleteValuedLattice

structure frame_relation_condition (w : ℝ → ℝ) : Prop where
  lim : Tendsto w atTop (𝓝 0)
  int : ∃ r, IntegrableOn (fun a => a * w a) (Ioi r)

theorem frame_relation_condition.exists_bounded_local_ideal_expansion : frame_relation_condition fun _ => 0 := ⟨tendsto_const_nhds, 0, by simp⟩

theorem frame_relation_condition.add {u w : ℝ → ℝ} (hu : frame_relation_condition u) (hw : frame_relation_condition w) : frame_relation_condition fun a => u a + w a := by
  obtain ⟨r, hr⟩ := hu.int
  obtain ⟨r', hr'⟩ := hw.int
  refine ⟨by simpa using hu.lim.add hw.lim, max r r', ?_⟩
  simp only [mul_add]
  exact (hr.mono_set (Ioi_subset_Ioi (le_max_left r r'))).add
    (hr'.mono_set (Ioi_subset_Ioi (le_max_right r r')))

theorem frame_relation_condition.expansion_const_mul {w : ℝ → ℝ} (hw : frame_relation_condition w) (C : ℝ) : frame_relation_condition fun a => C * w a := by
  obtain ⟨r, hr⟩ := hw.int
  exact ⟨by simpa using hw.lim.const_mul C, r, by simp only [mul_left_comm]; exact hr.const_mul C⟩

theorem frame_relation_condition.hol_100 {w : ℝ → ℝ} (hw : frame_relation_condition w) {k : ℝ} (hk : 0 < k) : frame_relation_condition fun a => w (a / k) := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨hw.lim.comp (tendsto_id.atTop_div_const hk), r * k, ?_⟩
  have h := (integrableOn_Ioi_comp_mul_right_iff (fun t => t * w t) (r * k) (inv_pos.2 hk)).2
    (by rwa [mul_inv_cancel_right₀ hk.ne'])
  refine IntegrableOn.congr_fun (h.const_mul k) (fun a _ => ?_) measurableSet_Ioi
  field_simp

theorem frame_relation_condition.integrable_on_positive_ray_1 {v w : ℝ → ℝ} (hw : frame_relation_condition w) (anti : Antitone v)
    (nonneg : ∀ a, 0 ≤ v a) (le : ∀ᶠ a in atTop, v a ≤ w a) :
    IntegrableOn (fun a => a * v a) (Ioi 0) := by
  obtain ⟨r, hr⟩ := hw.int
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 le
  obtain ⟨R, hrR, h_le_7068, hR⟩ : ∃ R, r ≤ R ∧ R₀ ≤ R ∧ 0 ≤ R := ⟨max r (max R₀ 0), by simp⟩
  rw [← Ioc_union_Ioi_eq_Ioi hR]
  refine IntegrableOn.union (IntegrableOn.mono_set ?_ Ioc_subset_Icc_self) ?_
  · exact (anti.locallyIntegrable.integrableOn_isCompact isCompact_Icc).continuousOn_mul
      continuousOn_id isCompact_Icc
  refine Integrable.mono' (hr.mono_set (Ioi_subset_Ioi hrR))
    (measurable_id.mul anti.measurable).aestronglyMeasurable.restrict
    (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
  have ha0 : 0 ≤ a := hR.trans ha.le
  rw [Real.norm_of_nonneg (mul_nonneg ha0 (nonneg a))]
  exact mul_le_mul_of_nonneg_left (hR₀ a (h_le_7068.trans ha.le)) ha0

variable {L : Type*} [CompleteValuedLattice L]

theorem integrable_negative_iff_reflected_positive (v : ℝ → ℝ) :
    IntegrableOn (fun a => a * v a) (Iio 0) ↔ IntegrableOn (fun a => a * v (-a)) (Ioi 0) := by
  have e := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (MeasurableEquiv.neg ℝ).measurableEmbedding (f := fun a => a * v a) (s := Iio 0)
  rw [show Neg.neg ⁻¹' Iio (0 : ℝ) = Ioi 0 by ext; simp] at e
  simpa [Function.comp_def, neg_mul, IntegrableOn] using e.symm

theorem step_value_frame_relation (x : Mri_100 L) : frame_relation_condition fun a => val (x.step a) :=
  ⟨by simpa [x.bot, CompleteValuedLattice.val_bot] using CompleteValuedLattice.tendsto_val_iinf x.anti, 0, x.integrable_of_antitone⟩

theorem reflected_frame_relation (x : Mri_100 L) : frame_relation_condition fun a => paired_integrals_eq_diagonal L - val (x.step (-a)) := by
  have h := (CompleteValuedLattice.tendsto_val_isup_of_monotone fun a b h => x.anti (neg_le_neg h)).const_sub (paired_integrals_eq_diagonal L)
  rw [neg_surjective.iSup_comp x.step, x.top] at h
  exact ⟨by simpa [paired_integrals_eq_diagonal] using h, 0,
    (integrable_negative_iff_reflected_positive fun a => paired_integrals_eq_diagonal L - val (x.step a)).1 x.integral_difference_integrable⟩

def filtration_step_condition (s : ℝ → L) : Prop := ∀ a, ⨅ b ∈ Iio a, s b ≤ s a

theorem complete_filtration_from_bounds {s : ℝ → L} (anti : Antitone s) (left : filtration_step_condition s) {u w : ℝ → ℝ}
    (hu : frame_relation_condition u) (hw : frame_relation_condition w) (hi : ∀ᶠ a in atTop, val (s a) ≤ u a)
    (lo : ∀ᶠ a in atTop, paired_integrals_eq_diagonal L - val (s (-a)) ≤ w a) : IsCompleteFiltration s := by
  refine ⟨anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (left a), ?_, ?_,
    hu.integrable_on_positive_ray_1 (fun a b h => val_mono (anti h)) (fun a => padic_val_rat_nonneg_of_abs_le_one _) hi, ?_⟩
  · refine eq_top_of_le_val (le_of_tendsto (f := fun a => paired_integrals_eq_diagonal L - w a)
      (by simpa using hw.lim.const_sub (paired_integrals_eq_diagonal L)) (lo.mono fun a h => ?_))
    linarith [val_mono (le_iSup s (-a))]
  · exact eq_bot_of_val_nonpos_1 (ge_of_tendsto hu.lim (hi.mono fun a h => (val_mono (iInf_le s a)).trans h))
  · exact (integrable_negative_iff_reflected_positive fun a => paired_integrals_eq_diagonal L - val (s a)).2
      (hw.integrable_on_positive_ray_1 (fun a b h => sub_le_sub_left (val_mono (anti (neg_le_neg h))) _)
        (fun a => sub_nonneg.2 (val_le_total _)) lo)

theorem is_complete_filtration_of_steps {s : ℝ → L} (anti : Antitone s) (left : filtration_step_condition s) (x y : Mri_100 L) {k : ℝ}
    (hk : 0 < k) (hi : ∀ᶠ a in atTop, s a ≤ x.step (a / k))
    (lo : ∀ᶠ a in atTop, y.step (-(a / k)) ≤ s (-a)) : IsCompleteFiltration s :=
  complete_filtration_from_bounds anti left ((step_value_frame_relation x).hol_100 hk) ((reflected_frame_relation y).hol_100 hk)
    (hi.mono fun _ h => val_mono h) (lo.mono fun _ h => sub_le_sub_left (val_mono h) _)

theorem complete_filtration_of_eventually_constant {s : ℝ → L} (anti : Antitone s) (left : filtration_step_condition s)
    (hi : ∀ᶠ a in atTop, s a = ⊥) (lo : ∀ᶠ a in atTop, s (-a) = ⊤) : IsCompleteFiltration s :=
  complete_filtration_from_bounds anti left frame_relation_condition.exists_bounded_local_ideal_expansion frame_relation_condition.exists_bounded_local_ideal_expansion (hi.mono fun _ h => by simp [h, CompleteValuedLattice.val_bot])
    (lo.mono fun _ h => by simp [h, paired_integrals_eq_diagonal])

theorem left_condition_of_eventually_le {s : ℝ → L} (h : ∀ a, ∀ᶠ b in 𝓝[<] a, s b ≤ s a) : filtration_step_condition s := by
  intro a
  obtain ⟨b, hb, hb'⟩ := ((h a).and eventually_mem_nhdsWithin).exists
  exact (iInf₂_le b hb').trans hb

theorem eventually_le_iff_at_left (a c : ℝ) : ∀ᶠ b in 𝓝[<] a, b ≤ c ↔ a ≤ c := by
  rcases le_or_gt a c with h | h
  · exact eventually_mem_nhdsWithin.mono fun b hb => iff_of_true ((le_of_lt hb).trans h) h
  · exact Eventually.mono (Ioo_mem_nhdsLT h) fun b hb =>
      iff_of_false (not_le.2 hb.1) (not_le.2 h)

theorem comparison_family_bound (x : Mri_100 L) {S : L} {a : ℝ} (h : ∀ b < a, S ≤ x.step b) : S ≤ x.step a := by
  rw [x.left a]
  exact le_iInf₂ h

theorem directed_steps_below (x : Mri_100 L) (a : ℝ) : Directed (· ≥ ·) fun b : Iio a => x.step b :=
  fun i j => ⟨⟨max (i : ℝ) j, max_lt i.2 j.2⟩, x.anti (le_max_left _ _), x.anti (le_max_right _ _)⟩

theorem step_eq_inf_steps_below (x : Mri_100 L) (a : ℝ) : x.step a = ⨅ b : Iio a, x.step b := by
  rw [x.left a, iInf_subtype']

theorem complete_filtration_reindex (x : Mri_100 L) {g : ℝ → ℝ} (mono : Monotone g)
    (left : ∀ a, ∀ b < g a, ∃ c < a, b ≤ g c) {k : ℝ} (hk : 0 < k)
    (hi : ∀ᶠ a in atTop, a / k ≤ g a) (lo : ∀ᶠ a in atTop, g (-a) ≤ -(a / k)) :
    IsCompleteFiltration fun a => x.step (g a) := by
  refine is_complete_filtration_of_steps (fun a b h => x.anti (mono h)) (fun a => comparison_family_bound x fun b hb => ?_) x x hk
    (hi.mono fun _ h => x.anti h) (lo.mono fun _ h => x.anti h)
  obtain ⟨c, hc, hbc⟩ := left a b hb
  exact (iInf₂_le c hc).trans (x.anti hbc)

end Ari_102.FiniteMeasureAverages
