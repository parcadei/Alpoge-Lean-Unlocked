module

public import P.FieldRangeLeOfRatiosGenerate_M02502

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Mri_100.FiniteSumIntegration
variable {L : Type*} [CompleteValuedLattice L]

private theorem exists_antitone_coinitial_sequence {U : Set ℝ} (eva_108 : U.Nonempty) :
    ∃ a : ℕ → ℝ, Antitone a ∧ (∀ n, a n ∈ U) ∧ ∀ b ∈ U, ∃ n, a n ≤ b := by
  by_cases stable_subspace_of_commuting_span : ∃ m ∈ U, ∀ b ∈ U, m ≤ b
  · obtain ⟨m, hm, hle⟩ := stable_subspace_of_commuting_span
    exact ⟨fun _ => m, antitone_const, fun _ => hm, fun b hb => ⟨0, hle b hb⟩⟩
  push Not at stable_subspace_of_commuting_span
  obtain ⟨u, hu, -, hlim, hmem⟩ :=
    (isGLB_sInf (((↑) : ℝ → EReal) '' U)).exists_seq_antitone_tendsto (eva_108.image _)
  choose a haU hau using hmem
  refine ⟨a, fun m n h => by simpa [← hau] using hu h, haU, fun b hb => ?_⟩
  obtain ⟨c, hc, hcb⟩ := stable_subspace_of_commuting_span b hb
  have hlt := (sInf_le (mem_image_of_mem _ hc)).trans_lt (EReal.coe_lt_coe_iff.2 hcb)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hlt)).exists
  exact ⟨n, by simpa [← hau] using hn.le⟩

private theorem isup_eq_of_coinitial {α : Type*} [CompleteLattice α] {f : ℝ → α} (hf : Antitone f)
    {U : Set ℝ} {a : ℕ → ℝ} (haU : ∀ n, a n ∈ U) (h_loc_11972 : ∀ b ∈ U, ∃ n, a n ≤ b) :
    ⨆ b ∈ U, f b = ⨆ n, f (a n) :=
  le_antisymm (iSup₂_le fun b hb => (h_loc_11972 b hb).elim fun n hn => (hf hn).trans (le_iSup (f ∘ a) n))
    (iSup_le fun n => le_iSup₂_of_le (a n) (haU n) le_rfl)

theorem measure_union_of_ord_connected {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (z : Mri_100 L) (w : L)
    {s : ℝ → Set Ω} (hs : Antitone s) (h : ∀ a, μ.real (s a) = val (w ⊓ z.step a)) {U : Set ℝ}
    (hU : U.OrdConnected) : μ.real (⋃ a ∈ U, s a) = val (w ⊓ ⨆ a ∈ U, z.step a) := by
  rcases U.eq_empty_or_nonempty with rfl | eva_108
  · simp [CompleteValuedLattice.val_bot]
  obtain ⟨a, ha, haU, h_loc_11972⟩ := exists_antitone_coinitial_sequence eva_108
  have hmono : Monotone fun n => z.step (a n) := Antitone.comp z.anti ha
  rw [show ⋃ b ∈ U, s b = _ from isup_eq_of_coinitial hs haU h_loc_11972,
    isup_eq_of_coinitial z.anti haU h_loc_11972, CompleteValuedLattice.inf_sup_of_directed hmono.directed_le]
  exact measure_real_iunion_eq_val_isup (Antitone.comp hs ha) (monotone_const.inf hmono) fun n => h (a n)

theorem union_ici_of_upper_set {U : Set ℝ} (hU : IsUpperSet U) : ⋃ a ∈ U, Ici a = U :=
  Subset.antisymm (iUnion₂_subset fun _ ha _ hat => hU hat ha) fun _ ht => mem_biUnion ht le_rfl

theorem rectangle_measure_eq_inf_value (x y : Mri_100 L) {U V : Set ℝ} (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (theta_add_two_smul x y).real (U ×ˢ V) = val ((⨆ a ∈ U, x.step a) ⊓ ⨆ b ∈ V, y.step b) := by
  have height_bihomogeneous_le : ∀ a, (theta_add_two_smul x y).real (Ici a ×ˢ V) = val (x.step a ⊓ ⨆ b ∈ V, y.step b) := fun a => by
    rw [← measure_union_of_ord_connected (s := fun b => Ici a ×ˢ Ici b) y (x.step a)
      (fun b c h => prod_mono subset_rfl (Ici_subset_Ici.2 h)) (measure_upper_rectangle_eq_inf x y a) hV.ordConnected,
      ← prod_iUnion₂, union_ici_of_upper_set hV]
  rw [inf_comm, ← measure_union_of_ord_connected (s := fun a => Ici a ×ˢ V) x _
    (fun a c h => prod_mono (Ici_subset_Ici.2 h) subset_rfl) (fun a => by rw [height_bihomogeneous_le, inf_comm])
    hU.ordConnected, ← iUnion₂_prod_const, union_ici_of_upper_set hU]

theorem joint_measure_comp (φ ψ : ℝ → ℝ) (hφ : ThresholdIndexedPath φ) (hψ : ThresholdIndexedPath ψ) (x y : Mri_100 L) :
    theta_add_two_smul (comp φ hφ x) (comp ψ hψ y) = (theta_add_two_smul x y).map fun p => (φ p.1, ψ p.2) := by
  have := hφ.mono.measurable
  have := hψ.mono.measurable
  refine joint_measure_eq_of_upper_rectangles _ _ fun a b => ?_
  rw [measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    ← measureReal_def, comp_step, comp_step]
  exact rectangle_measure_eq_inf_value x y (U := {t | a ≤ φ t}) (V := {t | b ≤ ψ t})
    (fun _ _ h h' => h'.trans (hφ.mono h)) fun _ _ h h' => h'.trans (hψ.mono h)

theorem joint_measure_self_eq_diagonal (x : Mri_100 L) : theta_add_two_smul x x = x.exists_computable_theta_level.map fun a => (a, a) := by
  refine joint_measure_eq_of_upper_rectangles _ _ fun a b => ?_
  have hpre : (fun t : ℝ => (t, t)) ⁻¹' (Ici a ×ˢ Ici b) = Ici (max a b) := by ext; simp
  rw [measureReal_def, Measure.map_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici),
    ← measureReal_def, hpre, measure_ici_eq_step]
  rcases le_total a b with h | h <;> simp [h, x.anti h]

theorem sup_step_ici (x : Mri_100 L) (a : ℝ) : ⨆ b ∈ Ici a, x.step b = x.step a :=
  le_antisymm (iSup₂_le fun _ hb => x.anti hb) (le_iSup₂_of_le a le_rfl le_rfl)

theorem weighted_norm_smul_2 (t : ℝ≥0) : ThresholdIndexedPath fun a => (t : ℝ) * a :=
  ⟨fun a b hab => by gcongr, t, fun a => by rw [abs_mul, NNReal.abs_eq]; gcongr; linarith⟩

theorem weighted_scale_eq_comp (t : ℝ≥0) (x : Mri_100 L) : eval_weighted_homogeneous_scale t x = comp _ (weighted_norm_smul_2 t) x := by
  refine Mri_100.ext (funext fun a => ?_)
  rw [comp_step]
  rcases eq_or_ne t 0 with rfl | ht
  · by_cases ha : a ≤ 0 <;> simp [unitriangular_reduction_step, const_step, ha, x.top]
  · have h_loc_4613 : {b : ℝ | a ≤ (t : ℝ) * b} = Ici (a / t) := by
      ext b
      simp [div_le_iff₀' (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))]
    rw [h_loc_4613, sup_step_ici, scaled_filtration_step_1 ht]

theorem paired_measure_smul (s t : ℝ≥0) (x y : Mri_100 L) :
    theta_add_two_smul (eval_weighted_homogeneous_scale s x) (eval_weighted_homogeneous_scale t y) = (theta_add_two_smul x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) := by
  rw [weighted_scale_eq_comp, weighted_scale_eq_comp, joint_measure_comp]

theorem polynomial_backward_orbit_id : ThresholdIndexedPath id :=
  ⟨monotone_id, ⟨1, fun a => by simp only [id, one_mul]; linarith [abs_nonneg a]⟩⟩

theorem comp_id_1 (x : Mri_100 L) : comp id polynomial_backward_orbit_id x = x :=
  Mri_100.ext (funext fun a => by rw [comp_step]; exact sup_step_ici x a)

theorem upper_set_indicator_orbit {U : Set ℝ} (hU : IsUpperSet U) : ThresholdIndexedPath (U.indicator 1) :=
  ⟨fun a b hab => by by_cases ha : a ∈ U <;> by_cases hb : b ∈ U <;> simp_all [hU hab],
    1, fun a => by by_cases ha : a ∈ U <;> simp [ha]; positivity⟩

theorem residual_isup_step (x : Mri_100 L) {U : Set ℝ} (hU : IsUpperSet U) :
    algebraic_independent_of_adjoin_eq_top (⨆ b ∈ U, x.step b) = comp _ (upper_set_indicator_orbit hU) x := by
  refine Mri_100.ext (funext fun a => ?_)
  rw [single_step_apply, comp_step]
  have h_loc_4613 : {b | a ≤ U.indicator 1 b} = if a ≤ 0 then univ else if a ≤ 1 then U else ∅ := by
    ext b
    by_cases b ∈ U <;> split_ifs <;> simp [*]
    linarith
  split_ifs at h_loc_4613 ⊢ <;> simp [h_loc_4613, x.top]

end Ari_102.Mri_100.FiniteSumIntegration
