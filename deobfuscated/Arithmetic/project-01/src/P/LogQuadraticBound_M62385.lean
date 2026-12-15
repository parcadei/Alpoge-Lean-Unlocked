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

theorem filtration_comparison_nonneg (F G : ProjectiveKobayashiChain L) (r : ℝ) : 0 ≤ exists_monic_annihilator_of_commute F G r := rel_nonneg ..

theorem comparison_antitone (F G : ProjectiveKobayashiChain L) : Antitone (exists_monic_annihilator_of_commute F G) := fun _ _ h => rel_antitone_right_1 _ (G.monotone_shift_1 h)

theorem frame_dist_sq_eq_integral (F G : ProjectiveKobayashiChain L) : dist F G ^ 2 = 2 * ∫ r in Ioi (0:ℝ), (exists_monic_annihilator_of_commute F G r + exists_monic_annihilator_of_commute G F r) := by
  rw [dist_eq_sqrt_integral, Real.sq_sqrt]
  exact mul_nonneg two_pos.le (integral_nonneg fun r => add_nonneg (filtration_comparison_nonneg ..) (filtration_comparison_nonneg ..))

theorem monotone_shift {a : L} (ha : ∀ s, 0 ≤ s → a ≤ ShiftedValuedLattice.shift s a) :
    Monotone fun s => ShiftedValuedLattice.shift s a := fun s t h => by
  have := (ShiftedValuedLattice.shift s).monotone (ha (t - s) (sub_nonneg.2 h))
  rwa [← shift_add, add_sub_cancel] at this

theorem integrable_on_shift_rel (x : L) {a : L} (ha : ∀ s, 0 ≤ s → a ≤ ShiftedValuedLattice.shift s a) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (h : ∀ r, rel x (ShiftedValuedLattice.shift r a) ≤ f r) :
    IntegrableOn (fun r => rel x (ShiftedValuedLattice.shift r a)) (Ioi 0) := by
  have anti : Antitone fun r => rel x (ShiftedValuedLattice.shift r a) := fun _ _ h => rel_antitone_right_1 _ (monotone_shift ha h)
  exact Integrable.mono' hf anti.measurable.aestronglyMeasurable
    (ae_of_all _ fun r => by rw [Real.norm_of_nonneg (rel_nonneg ..)]; exact h r)

theorem inf_le_shift_inf (F G : ProjectiveKobayashiChain L) (s : ℝ) (hs : 0 ≤ s) : F.pt ⊓ G.pt ≤ ShiftedValuedLattice.shift s (F.pt ⊓ G.pt) := by
  rw [OrderIso.map_inf]; exact inf_le_inf (F.chain s hs) (G.chain s hs)

theorem sup_le_shift_sup (F G : ProjectiveKobayashiChain L) (s : ℝ) (hs : 0 ≤ s) : F.pt ⊔ G.pt ≤ ShiftedValuedLattice.shift s (F.pt ⊔ G.pt) := by
  rw [OrderIso.map_sup]; exact sup_le_sup (F.chain s hs) (G.chain s hs)

def log_quadratic_bound (F G : ProjectiveKobayashiChain L) : ProjectiveKobayashiChain L where
  pt := F.pt ⊓ G.pt
  chain := inf_le_shift_inf F G
  integrable_point_shift_base := integrable_on_shift_rel _ base_le_shift F.integrable_point_shift_base fun _ => rel_monotone_left inf_le_left _
  integrable_base_shift_point := integrable_on_shift_rel _ (inf_le_shift_inf F G) (F.integrable_base_shift_point.add G.integrable_base_shift_point) fun _ => by
    rw [OrderIso.map_inf]; exact rel_inf_le_add_1 ..

def ana_100 (F G : ProjectiveKobayashiChain L) : ProjectiveKobayashiChain L where
  pt := F.pt ⊔ G.pt
  chain := sup_le_shift_sup F G
  integrable_point_shift_base := integrable_on_shift_rel _ base_le_shift (F.integrable_point_shift_base.add G.integrable_point_shift_base) fun _ => relation_join_bound ..
  integrable_base_shift_point := integrable_on_shift_rel _ (sup_le_shift_sup F G) F.integrable_base_shift_point fun r =>
    rel_antitone_right_1 _ ((ShiftedValuedLattice.shift r).monotone le_sup_left)

@[simp] theorem chain_meet_point (F G : ProjectiveKobayashiChain L) : (F.log_quadratic_bound G).pt = F.pt ⊓ G.pt := rfl
@[simp] theorem point_join_eq_sup (F G : ProjectiveKobayashiChain L) : (F.ana_100 G).pt = F.pt ⊔ G.pt := rfl

theorem dist_sq_lattice_inequality (H A B : ProjectiveKobayashiChain L) :
    dist H (A.ana_100 B) ^ 2 + dist H (A.log_quadratic_bound B) ^ 2 ≤ dist H A ^ 2 + dist H B ^ 2 := by
  have int : ∀ C : ProjectiveKobayashiChain L, IntegrableOn (fun r => exists_monic_annihilator_of_commute H C r + exists_monic_annihilator_of_commute C H r) (Ioi 0) :=
    fun C => (integrable_on_positive_ray H C).add (integrable_on_positive_ray C H)
  simp only [frame_dist_sq_eq_integral, ← mul_add]
  rw [← integral_add (int _) (int _), ← integral_add (int _) (int _)]
  refine mul_le_mul_of_nonneg_left (integral_mono ((int _).add (int _)) ((int _).add (int _)) fun r => ?_) two_pos.le
  have h₁ := meet_value_supermodular H.pt (ShiftedValuedLattice.shift r A.pt) (ShiftedValuedLattice.shift r B.pt)
  have h₂ := meet_value_supermodular (ShiftedValuedLattice.shift r H.pt) A.pt B.pt
  have h₃ := sym_101 A.pt B.pt
  simp only [inf_comm (ShiftedValuedLattice.shift r H.pt)] at h₂
  simp only [exists_monic_annihilator_of_commute, rel, point_join_eq_sup, chain_meet_point, OrderIso.map_inf, OrderIso.map_sup]
  linarith

theorem rel_shift_le (F : ProjectiveKobayashiChain L) (s t : ℝ) :
    rel (ShiftedValuedLattice.shift s F.pt) (ShiftedValuedLattice.shift t F.pt) ≤ |s - t| * rank L := by
  rcases le_total s t with h | h
  · rw [ree_100 (F.monotone_shift_1 h)]; exact mul_nonneg (abs_nonneg _) cyclic_kernel_rank_nonneg
  · rw [rel, inf_eq_right.2 (F.monotone_shift_1 h), eval_append_replicate, eval_append_replicate, abs_of_nonneg (sub_nonneg.2 h)]
    exact le_of_eq (by ring)

theorem dist_shift_le_abs_mul_sqrt_rank (F G : ProjectiveKobayashiChain L) (s t : ℝ) :
    dist ((F.shift s).log_quadratic_bound G) ((F.shift t).log_quadratic_bound G) ≤ |s - t| * √(rank L) := by
  have key : ∀ s t : ℝ, ((F.shift s).log_quadratic_bound G).pt ≤ ShiftedValuedLattice.shift |s - t| ((F.shift t).log_quadratic_bound G).pt := fun s t => by
    simp only [chain_meet_point, residue_weight_pair_of_open_set, OrderIso.map_inf, ← shift_add]
    exact inf_le_inf (F.monotone_shift_1 (by linarith [le_abs_self (s - t)])) (G.chain _ (abs_nonneg _))
  exact distance_bound_of_mutual_shifts (abs_nonneg _) (key s t) (by rw [abs_sub_comm]; exact key t s)

theorem continuous_log_bound_shift (F G : ProjectiveKobayashiChain L) : Continuous fun s => (F.shift s).log_quadratic_bound G :=
  (LipschitzWith.of_dist_le' (K := √(rank L)) fun s t => by
    rw [Real.dist_eq, mul_comm]; exact dist_shift_le_abs_mul_sqrt_rank F G s t).continuous

theorem tendsto_shifted_bound_at_top (F G : ProjectiveKobayashiChain L) : Tendsto (fun s => (F.shift s).log_quadratic_bound G) atTop (𝓝 G) := by
  have sq : ∀ s, dist ((F.shift s).log_quadratic_bound G) G ^ 2 = 2 * ∫ r in Ioi s, exists_monic_annihilator_of_commute G F r := fun s => by
    have e : EqOn (fun r => exists_monic_annihilator_of_commute ((F.shift s).log_quadratic_bound G) G r + exists_monic_annihilator_of_commute G ((F.shift s).log_quadratic_bound G) r) (fun r => exists_monic_annihilator_of_commute G F (r + s))
        (Ioi 0) := fun r hr => by
      have le := G.chain r (le_of_lt hr)
      simp only [exists_monic_annihilator_of_commute, chain_meet_point, residue_weight_pair_of_open_set, OrderIso.map_inf, ← shift_add]
      rw [ree_100 (inf_le_right.trans le), zero_add, rel, rel, inf_left_comm, inf_eq_left.2 le, inf_comm]
    have move := (measurePreserving_add_right volume s).setIntegral_preimage_emb
      (measurableEmbedding_addRight s) (exists_monic_annihilator_of_commute G F) (Ioi s)
    rw [preimage_add_const_Ioi, sub_self] at move
    rw [frame_dist_sq_eq_integral, setIntegral_congr_fun measurableSet_Ioi e, move]
  have lim := ((tendsto_integral_Ioi_zero (f := exists_monic_annihilator_of_commute G F) (μ := volume) tendsto_id).const_mul 2).sqrt
  rw [mul_zero, Real.sqrt_zero] at lim
  exact tendsto_iff_dist_tendsto_zero.2 (lim.congr fun s => by rw [id, ← sq, Real.sqrt_sq dist_nonneg])

end ProjectiveKobayashiChain
end Ari_102
