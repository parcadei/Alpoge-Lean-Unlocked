module

public import P.IntegrableOnPositiveRay_M56139
public import P.ValLeVal_M50206

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace Ari_102
namespace ProjectiveKobayashiChain
open ShiftedValuedLattice Con_101
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L]

theorem filtration_comparison_nonneg (F G : ProjectiveKobayashiChain L) (r : ℝ) : 0 ≤ exists_monic_annihilator_of_commute F G r := rel_nonneg _ _

theorem comparison_antitone (F G : ProjectiveKobayashiChain L) : Antitone (exists_monic_annihilator_of_commute F G) :=
  fun _ _ h => rel_antitone_right_1 _ (G.monotone_shift_1 h)

theorem frame_dist_sq_eq_integral (F G : ProjectiveKobayashiChain L) : dist F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (exists_monic_annihilator_of_commute F G r + exists_monic_annihilator_of_commute G F r) := by
  rw [dist_eq_sqrt_integral, Real.sq_sqrt (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi
    fun r _ => add_nonneg (filtration_comparison_nonneg F G r) (filtration_comparison_nonneg G F r)))]

theorem monotone_shift {a : L} (ha : ∀ s, 0 ≤ s → a ≤ ShiftedValuedLattice.shift s a) :
    Monotone fun s => ShiftedValuedLattice.shift s a := fun s t h => by
  simpa [← ShiftedValuedLattice.shift_add] using (ShiftedValuedLattice.shift s).monotone (ha (t - s) (sub_nonneg.2 h))

theorem integrable_on_shift_rel (x : L) {a : L} (ha : ∀ s, 0 ≤ s → a ≤ ShiftedValuedLattice.shift s a)
    {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (h : ∀ r, rel x (ShiftedValuedLattice.shift r a) ≤ f r) :
    IntegrableOn (fun r => rel x (ShiftedValuedLattice.shift r a)) (Ioi 0) :=
  hf.mono' (Antitone.measurable fun _ _ h =>
    rel_antitone_right_1 x (monotone_shift ha h)).aestronglyMeasurable
    (.of_forall fun r => (Real.norm_of_nonneg (rel_nonneg _ _)).trans_le (h r))

theorem inf_le_shift_inf (F G : ProjectiveKobayashiChain L) (s : ℝ) (hs : 0 ≤ s) :
    F.pt ⊓ G.pt ≤ ShiftedValuedLattice.shift s (F.pt ⊓ G.pt) :=
  (inf_le_inf (F.chain s hs) (G.chain s hs)).trans_eq (OrderIso.map_inf _ _ _).symm

theorem sup_le_shift_sup (F G : ProjectiveKobayashiChain L) (s : ℝ) (hs : 0 ≤ s) :
    F.pt ⊔ G.pt ≤ ShiftedValuedLattice.shift s (F.pt ⊔ G.pt) :=
  (sup_le_sup (F.chain s hs) (G.chain s hs)).trans_eq (OrderIso.map_sup _ _ _).symm

def log_quadratic_bound (F G : ProjectiveKobayashiChain L) : ProjectiveKobayashiChain L where
  pt := F.pt ⊓ G.pt
  chain := inf_le_shift_inf F G
  integrable_point_shift_base := integrable_on_shift_rel _ ShiftedValuedLattice.base_le_shift F.integrable_point_shift_base fun _ => rel_monotone_left inf_le_left _
  integrable_base_shift_point := integrable_on_shift_rel _ (inf_le_shift_inf F G) (Integrable.add F.integrable_base_shift_point G.integrable_base_shift_point) fun _ =>
    (congrArg (rel _) (OrderIso.map_inf _ _ _)).trans_le (rel_inf_le_add_1 _ _ _)

def ana_100 (F G : ProjectiveKobayashiChain L) : ProjectiveKobayashiChain L where
  pt := F.pt ⊔ G.pt
  chain := sup_le_shift_sup F G
  integrable_point_shift_base := integrable_on_shift_rel _ ShiftedValuedLattice.base_le_shift (Integrable.add F.integrable_point_shift_base G.integrable_point_shift_base)
    fun _ => relation_join_bound _ _ _
  integrable_base_shift_point := integrable_on_shift_rel _ (sup_le_shift_sup F G) F.integrable_base_shift_point
    fun r => rel_antitone_right_1 _ ((ShiftedValuedLattice.shift r).monotone le_sup_left)

@[simp] theorem chain_meet_point (F G : ProjectiveKobayashiChain L) : (F.log_quadratic_bound G).pt = F.pt ⊓ G.pt := rfl
@[simp] theorem point_join_eq_sup (F G : ProjectiveKobayashiChain L) : (F.ana_100 G).pt = F.pt ⊔ G.pt := rfl

private theorem pairing_four_term_bound (H A B : ProjectiveKobayashiChain L) (r : ℝ) :
    exists_monic_annihilator_of_commute H (A.ana_100 B) r + exists_monic_annihilator_of_commute (A.ana_100 B) H r + (exists_monic_annihilator_of_commute H (A.log_quadratic_bound B) r + exists_monic_annihilator_of_commute (A.log_quadratic_bound B) H r) ≤
      exists_monic_annihilator_of_commute H A r + exists_monic_annihilator_of_commute A H r + (exists_monic_annihilator_of_commute H B r + exists_monic_annihilator_of_commute B H r) := by
  simp only [exists_monic_annihilator_of_commute, rel, point_join_eq_sup, chain_meet_point, OrderIso.map_sup, OrderIso.map_inf,
    inf_comm _ (ShiftedValuedLattice.shift r H.pt)]
  linarith [meet_value_supermodular H.pt (ShiftedValuedLattice.shift r A.pt) (ShiftedValuedLattice.shift r B.pt),
    meet_value_supermodular (ShiftedValuedLattice.shift r H.pt) A.pt B.pt, Con_101.sym_101 A.pt B.pt]

private theorem integrable_annihilator_sum (F G : ProjectiveKobayashiChain L) :
    IntegrableOn (fun r => exists_monic_annihilator_of_commute F G r + exists_monic_annihilator_of_commute G F r) (Ioi 0) :=
  Integrable.add (integrable_on_positive_ray F G) (integrable_on_positive_ray G F)

theorem dist_sq_lattice_inequality (H A B : ProjectiveKobayashiChain L) :
    dist H (A.ana_100 B) ^ 2 + dist H (A.log_quadratic_bound B) ^ 2 ≤ dist H A ^ 2 + dist H B ^ 2 := by
  simp only [frame_dist_sq_eq_integral, ← mul_add]
  rw [← integral_add (integrable_annihilator_sum H _) (integrable_annihilator_sum H _),
    ← integral_add (integrable_annihilator_sum H _) (integrable_annihilator_sum H _)]
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on ((integrable_annihilator_sum H _).add
    (integrable_annihilator_sum H _)) ((integrable_annihilator_sum H _).add (integrable_annihilator_sum H _))
    measurableSet_Ioi fun r _ => pairing_four_term_bound H A B r) zero_le_two

theorem rel_shift_le (F : ProjectiveKobayashiChain L) (s t : ℝ) :
    rel (ShiftedValuedLattice.shift s F.pt) (ShiftedValuedLattice.shift t F.pt) ≤ |s - t| * rank L := by
  rcases le_total s t with h | h
  · exact (ree_100 (F.monotone_shift_1 h)).trans_le (mul_nonneg (abs_nonneg _) ShiftedValuedLattice.cyclic_kernel_rank_nonneg)
  · rw [rel, inf_eq_right.2 (F.monotone_shift_1 h), ShiftedValuedLattice.eval_append_replicate, ShiftedValuedLattice.eval_append_replicate,
      abs_of_nonneg (sub_nonneg.2 h)]
    linarith

theorem dist_shift_le_abs_mul_sqrt_rank (F G : ProjectiveKobayashiChain L) (s t : ℝ) :
    dist ((F.shift s).log_quadratic_bound G) ((F.shift t).log_quadratic_bound G) ≤ |s - t| * √(rank L) := by
  have key : ∀ s t : ℝ,
      ((F.shift s).log_quadratic_bound G).pt ≤ ShiftedValuedLattice.shift |s - t| ((F.shift t).log_quadratic_bound G).pt := fun s t => by
    simpa [← ShiftedValuedLattice.shift_add] using inf_le_inf (F.monotone_shift_1
      (by linarith [le_abs_self (s - t)] : s ≤ |s - t| + t)) (G.chain _ (abs_nonneg _))
  exact distance_bound_of_mutual_shifts (abs_nonneg _) (key s t) (abs_sub_comm s t ▸ key t s)

theorem continuous_log_bound_shift (F G : ProjectiveKobayashiChain L) : Continuous fun s => (F.shift s).log_quadratic_bound G :=
  (LipschitzWith.of_dist_le' fun s t =>
    (dist_shift_le_abs_mul_sqrt_rank F G s t).trans_eq (by rw [Real.dist_eq, mul_comm])).continuous

private theorem pairing_shift_eq_integral (F G : ProjectiveKobayashiChain L) (s : ℝ) :
    ∫ r in Ioi (0:ℝ), exists_monic_annihilator_of_commute G (F.shift s) r = ∫ u in Ioi s, exists_monic_annihilator_of_commute G F u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  conv_rhs => rw [← integral_add_right_eq_self _ s]
  congr 1 with r
  simp [Set.indicator, exists_monic_annihilator_of_commute, ← ShiftedValuedLattice.shift_add]

theorem tendsto_shifted_bound_at_top (F G : ProjectiveKobayashiChain L) : Tendsto (fun s => (F.shift s).log_quadratic_bound G) atTop (𝓝 G) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hg := ((tendsto_setIntegral_of_antitone (μ := volume) (f := exists_monic_annihilator_of_commute G F)
    (fun _ => measurableSet_Ioi) (fun _ _ h => Ioi_subset_Ioi h)
    ⟨0, integrable_on_positive_ray G F⟩).const_mul 2).sqrt
  simp only [(iInter_eq_empty_iff (f := (Ioi : ℝ → Set ℝ))).2 fun x => ⟨x, lt_irrefl x⟩,
    Measure.restrict_empty, integral_zero_measure, mul_zero, Real.sqrt_zero] at hg
  refine squeeze_zero (fun _ => dist_nonneg) (fun s => ?_) hg
  rw [← pairing_shift_eq_integral F G s]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ((frame_dist_sq_eq_integral _ _).trans_le ?_))
  refine mul_le_mul_of_nonneg_left (setIntegral_mono_on (integrable_annihilator_sum _ _)
    (integrable_on_positive_ray _ _) measurableSet_Ioi fun r hr => ?_) zero_le_two
  have h := rel_inf_le_add_1 G.pt (ShiftedValuedLattice.shift r (F.shift s).pt) (ShiftedValuedLattice.shift r G.pt)
  rw [ree_100 (G.chain r hr.le)] at h
  simp only [exists_monic_annihilator_of_commute, chain_meet_point, OrderIso.map_inf, ree_100 (inf_le_right.trans (G.chain r hr.le))]
  linarith

end ProjectiveKobayashiChain
end Ari_102
