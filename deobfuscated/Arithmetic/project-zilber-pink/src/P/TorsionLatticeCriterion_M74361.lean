module

public import P.MRingComplexityFiltration_M81685
import P.EventuallyNormSubFderivLeSecondVariabl_M96915
import P.ValLeVal_M50206

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Ari_102.ContinuousMeasures
open Con_101 CompleteValuedLattice
variable {L : Type*} [CompleteValuedLattice L]

theorem antitone_val_inf_step_1 (S : L) (x : Mri_100 L) : Antitone fun a => val (S ⊓ x.step a) :=
  fun _ _ h => Con_101.val_mono (inf_le_inf_left S (x.anti h))

theorem exists_lt_step_val_lt (x : Mri_100 L) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b < a, val (x.step b) < val (x.step a) + ε := by
  have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
  have h := CompleteValuedLattice.tendsto_val_iinf (a := fun b : Iio a => x.step b) fun _ _ h => x.anti h
  rw [iInf_subtype'', ← x.left] at h
  obtain ⟨b, hb⟩ := (h.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
  exact ⟨b, b.2, hb⟩

theorem continuous_left_inf_step_value (S : L) (x : Mri_100 L) (a : ℝ) :
    ContinuousWithinAt (fun b => val (S ⊓ x.step b)) (Iic a) a := by
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨b, hb, wed_100⟩ := exists_lt_step_val_lt x a hε
  refine ⟨a - b, sub_pos.2 hb, fun {c} hc hd => ?_⟩
  rw [Real.dist_eq, abs_lt] at hd ⊢
  have h2 := Con_101.inf_val_sub_le S (x.anti (mem_Iic.1 hc))
  have h3 := Con_101.val_mono (x.anti (show b ≤ c by linarith))
  constructor <;> linarith [antitone_val_inf_step_1 S x (mem_Iic.1 hc)]

theorem tendsto_inf_step_value_zero (S : L) (x : Mri_100 L) :
    Tendsto (fun a => val (S ⊓ x.step a)) atTop (𝓝 0) := by
  have h := CompleteValuedLattice.tendsto_val_iinf (a := fun a => S ⊓ x.step a)
    fun _ _ h => inf_le_inf_left S (x.anti h)
  rwa [le_bot_iff.1 ((iInf_mono fun a => inf_le_right).trans x.bot.le), CompleteValuedLattice.val_bot] at h

theorem tendsto_val_inf_step_at_bot (S : L) (x : Mri_100 L) :
    Tendsto (fun a => val (S ⊓ x.step a)) atBot (𝓝 (val S)) := by
  have hl := CompleteValuedLattice.is_lub_val_directed_range
    (Antitone.directed_le fun _ _ h => inf_le_inf_left S (x.anti h))
  rw [← CompleteValuedLattice.inf_sup_of_directed x.anti.directed_le, x.top, inf_top_eq] at hl
  exact hl.ciSup_eq ▸ tendsto_atBot_ciSup (antitone_val_inf_step_1 S x) hl.bddAbove

theorem algebraic_interpolation_bound (x : Mri_100 L) {S T : L} (h : T ≤ S) : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
    ∀ a, μ.real (Ici a) = val (S ⊓ x.step a) - val (T ⊓ x.step a) := by
  have anti : Antitone fun a => val (S ⊓ x.step a) - val (T ⊓ x.step a) := fun a b hab => by
    have := Con_101.inf_val_sub_le T (inf_le_inf_left S (x.anti hab))
    rw [← inf_assoc, ← inf_assoc, inf_eq_left.2 h] at this
    linarith
  refine exists_finite_measure_of_tail (M := val S) anti
    (fun a => (continuous_left_inf_step_value S x a).sub (continuous_left_inf_step_value T x a))
    (by simpa using (tendsto_inf_step_value_zero S x).sub (tendsto_inf_step_value_zero T x)) fun a => ?_
  linarith [CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one (T ⊓ x.step a), Con_101.val_mono (inf_le_left : S ⊓ x.step a ≤ S)]

def slice (x : Mri_100 L) (S : L) : Measure ℝ := (algebraic_interpolation_bound x (bot_le : ⊥ ≤ S)).choose

instance (x : Mri_100 L) (S : L) : IsFiniteMeasure (slice x S) :=
  (algebraic_interpolation_bound x (bot_le : ⊥ ≤ S)).choose_spec.1

theorem slice_ici (x : Mri_100 L) (S : L) (a : ℝ) : (slice x S).real (Ici a) = val (S ⊓ x.step a) := by
  have := (algebraic_interpolation_bound x (bot_le : ⊥ ≤ S)).choose_spec.2 a
  rwa [bot_inf_eq, CompleteValuedLattice.val_bot, sub_zero] at this

private theorem slice_ici_eq_val_inf (x : Mri_100 L) (S : L) (a : ℝ) :
    slice x S (Ici a) = ENNReal.ofReal (val (S ⊓ x.step a)) := by
  rw [← slice_ici, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem slice_mono (x : Mri_100 L) {S T : L} (h : T ≤ S) : slice x T ≤ slice x S := by
  obtain ⟨ρ, hρ, h_subset_79⟩ := algebraic_interpolation_bound x h
  refine (Measure.le_add_right (ν' := ρ) le_rfl).trans_eq (Measure.ext_of_Ici _ _ fun a => ?_)
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.add_apply,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  simp only [← measureReal_def, slice_ici, h_subset_79]
  ring

theorem slice_univ (x : Mri_100 L) (S : L) : slice x S univ = ENNReal.ofReal (val S) := by
  refine tendsto_nhds_unique (tendsto_measure_Ici_atBot _) ?_
  simpa only [slice_ici_eq_val_inf] using ENNReal.tendsto_ofReal (tendsto_val_inf_step_at_bot S x)

theorem torsion_lattice_criterion (x y : Mri_100 L) : ∃ ν : Measure (ℝ × ℝ), IsFiniteMeasure ν ∧
    ∀ a b, ν.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) := by
  have top := tendsto_val_inf_step_at_bot ⊤ y
  have zero := tendsto_inf_step_value_zero ⊤ y
  simp only [top_inf_eq] at top zero
  obtain ⟨ν, hν, h_loc_11455⟩ := exists_common_pairing_cone (μ := slice x ⊤) (m := fun b => slice x (y.step b))
    (fun _ => slice_mono x le_top) (fun _ _ h => slice_mono x (y.anti h))
    (fun t ht => (slice_univ x ⊤).trans_le <| le_of_tendsto' (ENNReal.tendsto_ofReal top)
      fun b => by simpa [slice_univ] using ht b)
    fun t ht => le_zero_iff.1 <| by
      simpa using ge_of_tendsto' (ENNReal.tendsto_ofReal zero)
        fun b => by simpa [slice_univ] using ht b
  refine ⟨ν, hν, fun a b => ?_⟩
  obtain ⟨h1, h2⟩ := h_loc_11455 (Ici a) measurableSet_Ici b
  simp only [slice_ici_eq_val_inf, inf_comm (y.step _)] at h1 h2
  have hc := (continuous_left_inf_step_value (x.step a) y b).mono Iio_subset_Iic_self
  rw [measureReal_def, le_antisymm (ge_of_tendsto (ENNReal.tendsto_ofReal hc)
    (eventually_nhdsWithin_of_forall h2)) h1, ENNReal.toReal_ofReal (CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one _)]

end Ari_102.ContinuousMeasures
