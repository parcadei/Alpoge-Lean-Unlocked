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
  obtain ⟨t, ht⟩ := hw.int
  refine ⟨by simpa using hu.lim.add hw.lim, max r t, ?_⟩
  simp only [mul_add]
  exact (hr.mono_set (Ioi_subset_Ioi (le_max_left r t))).add (ht.mono_set (Ioi_subset_Ioi (le_max_right r t)))

theorem frame_relation_condition.expansion_const_mul {w : ℝ → ℝ} (hw : frame_relation_condition w) (C : ℝ) : frame_relation_condition fun a => C * w a := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨by simpa using hw.lim.const_mul C, r, ?_⟩
  simp only [mul_left_comm _ C]
  exact hr.const_mul C

theorem frame_relation_condition.hol_100 {w : ℝ → ℝ} (hw : frame_relation_condition w) {k : ℝ} (hk : 0 < k) : frame_relation_condition fun a => w (a / k) := by
  obtain ⟨r, hr⟩ := hw.int
  refine ⟨hw.lim.comp (tendsto_id.atTop_div_const hk), r * k, ?_⟩
  have h := (integrableOn_Ioi_comp_mul_right_iff (fun a => a * w a) (r * k) (inv_pos.2 hk)).2
    (by rwa [mul_inv_cancel_right₀ hk.ne'])
  refine IntegrableOn.congr_fun (h.const_mul k) (fun a _ => ?_) measurableSet_Ioi
  simp only [div_eq_mul_inv]
  field_simp

theorem frame_relation_condition.integrable_on_positive_ray_1 {v w : ℝ → ℝ} (hw : frame_relation_condition w) (anti : Antitone v) (nonneg : ∀ a, 0 ≤ v a)
    (le : ∀ᶠ a in atTop, v a ≤ w a) : IntegrableOn (fun a => a * v a) (Ioi 0) := by
  obtain ⟨r, hr⟩ := hw.int
  obtain ⟨t, ht⟩ := eventually_atTop.1 le
  set R := max 0 (max r t)
  have hR : 0 ≤ R := le_max_left _ _
  have hrR : r ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have h_le_6537 : t ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have mab_100 : IntegrableOn (fun a => a * v a) (Icc 0 R) :=
    ((anti.antitoneOn _).integrableOn_isCompact isCompact_Icc).continuousOn_mul continuousOn_id isCompact_Icc
  have nonproportional_of_distinct_unit_residues : IntegrableOn (fun a => a * v a) (Ioi R) := by
    refine Integrable.mono' (hr.mono_set (Ioi_subset_Ioi hrR))
      (measurable_id.mul anti.measurable).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
    have ha₀ : 0 ≤ a := hR.trans (le_of_lt ha)
    rw [Real.norm_of_nonneg (mul_nonneg ha₀ (nonneg a))]
    exact mul_le_mul_of_nonneg_left (ht a (h_le_6537.trans (le_of_lt ha))) ha₀
  refine (mab_100.union nonproportional_of_distinct_unit_residues).mono_set fun a ha => ?_
  rcases le_or_gt a R with h | h
  · exact Or.inl ⟨le_of_lt ha, h⟩
  · exact Or.inr h

variable {L : Type*} [CompleteValuedLattice L]

theorem integrable_negative_iff_reflected_positive (v : ℝ → ℝ) :
    IntegrableOn (fun a => a * v a) (Iio 0) ↔ IntegrableOn (fun a => a * v (-a)) (Ioi 0) := by
  constructor
  · intro h
    rw [← neg_zero] at h
    simpa using h.comp_neg_Ioi.neg
  · intro h
    rw [← neg_zero] at h
    simpa using h.comp_neg_Iio.neg

theorem step_value_frame_relation (x : Mri_100 L) : frame_relation_condition fun a => val (x.step a) := by
  refine ⟨?_, 0, x.integrable_of_antitone⟩
  have := tendsto_val_iinf x.anti
  rwa [x.bot, val_bot] at this

theorem reflected_frame_relation (x : Mri_100 L) : frame_relation_condition fun a => paired_integrals_eq_diagonal L - val (x.step (-a)) := by
  refine ⟨?_, 0, (integrable_negative_iff_reflected_positive _).1 x.integral_difference_integrable⟩
  have mono : Monotone fun a => x.step (-a) := fun a b h => x.anti (neg_le_neg h)
  have top : ⨆ a, x.step (-a) = ⊤ := by rw [← x.top]; exact neg_surjective.iSup_comp x.step
  have := (tendsto_val_isup_of_monotone mono).const_sub (paired_integrals_eq_diagonal L)
  rwa [top, paired_integrals_eq_diagonal, sub_self] at this

def filtration_step_condition (s : ℝ → L) : Prop := ∀ a, ⨅ b ∈ Iio a, s b ≤ s a

theorem complete_filtration_from_bounds {s : ℝ → L} (anti : Antitone s) (left : filtration_step_condition s) {u w : ℝ → ℝ} (hu : frame_relation_condition u)
    (hw : frame_relation_condition w) (hi : ∀ᶠ a in atTop, val (s a) ≤ u a) (lo : ∀ᶠ a in atTop, paired_integrals_eq_diagonal L - val (s (-a)) ≤ w a) :
    IsCompleteFiltration s where
  anti := anti
  left a := le_antisymm (le_iInf₂ fun _ hb => anti (le_of_lt hb)) (left a)
  top := by
    refine eq_top_of_le_val (sub_nonpos.1 (ge_of_tendsto hw.lim (lo.mono fun a ha => le_trans ?_ ha)))
    exact sub_le_sub_left (val_mono (le_iSup s (-a))) _
  bot := eq_bot_of_val_nonpos_1 (ge_of_tendsto hu.lim (hi.mono fun a ha => (val_mono (iInf_le s a)).trans ha))
  integrable_of_antitone := hu.integrable_on_positive_ray_1 (fun _ _ h => val_mono (anti h)) (fun _ => padic_val_rat_nonneg_of_abs_le_one _) hi
  integral_difference_integrable := (integrable_negative_iff_reflected_positive fun a => paired_integrals_eq_diagonal L - val (s a)).2 <|
    hw.integrable_on_positive_ray_1 (fun _ _ h => sub_le_sub_left (val_mono (anti (neg_le_neg h))) _)
      (fun _ => sub_nonneg.2 (val_le_total _)) lo

theorem is_complete_filtration_of_steps {s : ℝ → L} (anti : Antitone s) (left : filtration_step_condition s) (x y : Mri_100 L) {k : ℝ} (hk : 0 < k)
    (hi : ∀ᶠ a in atTop, s a ≤ x.step (a / k)) (lo : ∀ᶠ a in atTop, y.step (-(a / k)) ≤ s (-a)) : IsCompleteFiltration s :=
  complete_filtration_from_bounds anti left ((step_value_frame_relation x).hol_100 hk) ((reflected_frame_relation y).hol_100 hk) (hi.mono fun _ h => val_mono h)
    (lo.mono fun _ h => sub_le_sub_left (val_mono h) _)

theorem complete_filtration_of_eventually_constant {s : ℝ → L} (anti : Antitone s) (left : filtration_step_condition s)
    (hi : ∀ᶠ a in atTop, s a = ⊥) (lo : ∀ᶠ a in atTop, s (-a) = ⊤) : IsCompleteFiltration s :=
  complete_filtration_from_bounds anti left .exists_bounded_local_ideal_expansion .exists_bounded_local_ideal_expansion (hi.mono fun _ h => by rw [h, val_bot])
    (lo.mono fun _ h => by rw [h, paired_integrals_eq_diagonal, sub_self])

theorem left_condition_of_eventually_le {s : ℝ → L} (h : ∀ a, ∀ᶠ b in 𝓝[<] a, s b ≤ s a) : filtration_step_condition s := fun a => by
  obtain ⟨b, hb, hba⟩ := ((h a).and self_mem_nhdsWithin).exists
  exact iInf₂_le_of_le b hba hb

theorem eventually_le_iff_at_left (a c : ℝ) : ∀ᶠ b in 𝓝[<] a, b ≤ c ↔ a ≤ c := by
  rcases le_or_gt a c with h | h
  · filter_upwards [self_mem_nhdsWithin] with b hb
    exact iff_of_true ((le_of_lt hb).trans h) h
  · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds h)] with b hb
    exact iff_of_false (not_le.2 hb) h.not_ge

theorem comparison_family_bound (x : Mri_100 L) {S : L} {a : ℝ} (h : ∀ b < a, S ≤ x.step b) : S ≤ x.step a := by
  rw [x.left a]
  exact le_iInf₂ h

theorem directed_steps_below (x : Mri_100 L) (a : ℝ) : Directed (· ≥ ·) fun b : Iio a => x.step b :=
  Antitone.directed_ge fun _ _ h => x.anti h

theorem step_eq_inf_steps_below (x : Mri_100 L) (a : ℝ) : x.step a = ⨅ b : Iio a, x.step b := by
  rw [x.left a, iInf_subtype']

theorem complete_filtration_reindex (x : Mri_100 L) {g : ℝ → ℝ} (mono : Monotone g) (left : ∀ a, ∀ b < g a, ∃ c < a, b ≤ g c)
    {k : ℝ} (hk : 0 < k) (hi : ∀ᶠ a in atTop, a / k ≤ g a) (lo : ∀ᶠ a in atTop, g (-a) ≤ -(a / k)) :
    IsCompleteFiltration fun a => x.step (g a) := by
  refine is_complete_filtration_of_steps (x.anti.comp_monotone mono) (fun a => comparison_family_bound x fun b hb => ?_) x x hk
    (hi.mono fun _ h => x.anti h) (lo.mono fun _ h => x.anti h)
  obtain ⟨c, hc, hbc⟩ := left a b hb
  exact iInf₂_le_of_le c hc (x.anti hbc)

end Ari_102.FiniteMeasureAverages
