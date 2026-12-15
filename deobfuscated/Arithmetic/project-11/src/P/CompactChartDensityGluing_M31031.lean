module

public import P.IsAlgebraicOfMemAdjoin_M49428
public import P.ExistsSeqLiftWithAlgebraicExtension_M03765
import P.IntegrableTranslateOfAntitone_M75145

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

@[ext] structure ProjectiveKobayashiChain (L : Type*) [Lattice L] [ShiftedValuedLattice L] where
  pt : L
  chain : ∀ s, 0 ≤ s → pt ≤ ShiftedValuedLattice.shift s pt
  integrable_point_shift_base : IntegrableOn (fun r => Con_101.rel pt (ShiftedValuedLattice.shift r ShiftedValuedLattice.base)) (Set.Ioi 0)
  integrable_base_shift_point : IntegrableOn (fun r => Con_101.rel ShiftedValuedLattice.base (ShiftedValuedLattice.shift r pt)) (Set.Ioi 0)
namespace ProjectiveKobayashiChain
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L]
def exists_monic_annihilator_of_commute (F G : ProjectiveKobayashiChain L) (r : ℝ) : ℝ := Con_101.rel F.pt (ShiftedValuedLattice.shift r G.pt)
def chain_distance (F G : ProjectiveKobayashiChain L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (exists_monic_annihilator_of_commute F G r + exists_monic_annihilator_of_commute G F r))
theorem integrable_shifted_base_pairing : IntegrableOn
    (fun r => Con_101.rel (ShiftedValuedLattice.base : L) (ShiftedValuedLattice.shift r ShiftedValuedLattice.base)) (Set.Ioi 0) :=
  integrableOn_zero.congr_fun (fun r hr => (Con_101.ree_100 (ShiftedValuedLattice.base_le_shift r (le_of_lt hr))).symm)
    measurableSet_Ioi
def o : ProjectiveKobayashiChain L := ⟨ShiftedValuedLattice.base, ShiftedValuedLattice.base_le_shift, integrable_shifted_base_pairing, integrable_shifted_base_pairing⟩
def compact_chart_density_gluing (F : ProjectiveKobayashiChain L) : ℝ := val F.pt
end ProjectiveKobayashiChain
namespace ShiftedValuedLattice
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L]
theorem shift_zero_eq_value (a : L) : shift 0 a = a := (shift 0).injective (by rw [← shift_add, add_zero])
theorem shift_neg_shift_1 (s : ℝ) (a : L) : shift (-s) (shift s a) = a := by rw [← shift_add, neg_add_cancel, shift_zero_eq_value]
theorem shift_comm_1 (s t : ℝ) (a : L) : shift s (shift t a) = shift t (shift s a) := by
  rw [← shift_add, ← shift_add, add_comm]
theorem relation_shift (s : ℝ) (a b : L) : Con_101.rel (shift s a) (shift s b) = Con_101.rel a b := by
  simp only [Con_101.rel, ← OrderIso.map_inf, eval_append_replicate]; ring
theorem cyclic_kernel_rank_nonneg : 0 ≤ rank L := by
  have := Con_101.val_mono (base_le_shift (L := L) 1 zero_le_one)
  rw [eval_append_replicate] at this; linarith
end ShiftedValuedLattice
namespace ProjectiveKobayashiChain
variable {L : Type*} [Lattice L] [ShiftedValuedLattice L]
theorem monotone_shift_1 (F : ProjectiveKobayashiChain L) : Monotone fun s => ShiftedValuedLattice.shift s F.pt := fun s t h => by
  have := (ShiftedValuedLattice.shift s).monotone (F.chain (t - s) (sub_nonneg.2 h))
  rwa [← ShiftedValuedLattice.shift_add, add_sub_cancel] at this
private theorem relation_shift_antitone (a : L) (G : ProjectiveKobayashiChain L) : Antitone fun r => Con_101.rel a (ShiftedValuedLattice.shift r G.pt) :=
  fun _ _ h => Con_101.rel_antitone_right_1 a (G.monotone_shift_1 h)
theorem shifted_lattice_relation (s : ℝ) (F : ProjectiveKobayashiChain L) :
    IntegrableOn (fun r => Con_101.rel (ShiftedValuedLattice.shift s F.pt) (ShiftedValuedLattice.shift r ShiftedValuedLattice.base)) (Set.Ioi 0) ∧
    IntegrableOn (fun r => Con_101.rel ShiftedValuedLattice.base (ShiftedValuedLattice.shift r (ShiftedValuedLattice.shift s F.pt))) (Set.Ioi 0) := by
  constructor
  · refine (integrable_translate_of_antitone (relation_shift_antitone F.pt o) F.integrable_point_shift_base (-s)).congr_fun (fun r _ => ?_)
      measurableSet_Ioi
    refine (ShiftedValuedLattice.relation_shift s _ _).symm.trans ?_
    rw [← ShiftedValuedLattice.shift_add, add_add_neg_cancel'_right]
    rfl
  · simpa only [← ShiftedValuedLattice.shift_add] using integrable_translate_of_antitone (relation_shift_antitone _ F) F.integrable_base_shift_point s
def shift (s : ℝ) (F : ProjectiveKobayashiChain L) : ProjectiveKobayashiChain L where
  pt := ShiftedValuedLattice.shift s F.pt
  chain t ht := by rw [ShiftedValuedLattice.shift_comm_1]; exact (ShiftedValuedLattice.shift s).monotone (F.chain t ht)
  integrable_point_shift_base := (shifted_lattice_relation s F).1
  integrable_base_shift_point := (shifted_lattice_relation s F).2
@[simp] theorem residue_weight_pair_of_open_set (s : ℝ) (F : ProjectiveKobayashiChain L) : (F.shift s).pt = ShiftedValuedLattice.shift s F.pt := rfl
@[simp] theorem origin_point_eq_base : (o : ProjectiveKobayashiChain L).pt = ShiftedValuedLattice.base := rfl
theorem density_shift (s : ℝ) (F : ProjectiveKobayashiChain L) : (F.shift s).compact_chart_density_gluing = F.compact_chart_density_gluing + s * ShiftedValuedLattice.rank L := ShiftedValuedLattice.eval_append_replicate s F.pt
theorem base_shift_relation_on_positive {F G : ProjectiveKobayashiChain L} {a : L} (h₁ : F.pt ≤ a) (h₂ : a ≤ G.pt) :
    IntegrableOn (fun r => Con_101.rel a (ShiftedValuedLattice.shift r ShiftedValuedLattice.base)) (Set.Ioi 0) ∧
    IntegrableOn (fun r => Con_101.rel ShiftedValuedLattice.base (ShiftedValuedLattice.shift r a)) (Set.Ioi 0) := by
  have back : ∀ r, Con_101.rel ShiftedValuedLattice.base (ShiftedValuedLattice.shift r a) = Con_101.rel (ShiftedValuedLattice.shift (-r) o.pt) a :=
    fun r => by rw [← ShiftedValuedLattice.relation_shift (-r), ShiftedValuedLattice.shift_neg_shift_1, origin_point_eq_base]
  have anti : Antitone fun r => Con_101.rel ShiftedValuedLattice.base (ShiftedValuedLattice.shift r a) := fun r r' h => by
    simpa only [back] using Con_101.rel_monotone_left (o.monotone_shift_1 (neg_le_neg h)) a
  exact ⟨G.integrable_point_shift_base.mono_nonneg (relation_shift_antitone a o).measurable.aestronglyMeasurable
      (.of_forall fun _ => Con_101.rel_nonneg _ _) (.of_forall fun _ => Con_101.rel_monotone_left h₂ _),
    F.integrable_base_shift_point.mono_nonneg anti.measurable.aestronglyMeasurable (.of_forall fun _ => Con_101.rel_nonneg _ _)
      (.of_forall fun r => Con_101.rel_antitone_right_1 _ ((ShiftedValuedLattice.shift r).monotone h₁))⟩
variable {L' : Type*} [Lattice L'] [ShiftedValuedLattice L']
def map_kobayashi_chain (f : L → L') (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b) (wed_100 : ∀ a, val (f a) = val a)
    (hs : ∀ s a, f (ShiftedValuedLattice.shift s a) = ShiftedValuedLattice.shift s (f a)) (hb : f ShiftedValuedLattice.base = ShiftedValuedLattice.base)
    (F : ProjectiveKobayashiChain L) : ProjectiveKobayashiChain L' where
  pt := f F.pt
  chain s h := by rw [← hs, ← inf_eq_left, ← hi, inf_eq_left.2 (F.chain s h)]
  integrable_point_shift_base := by simpa only [← hb, ← hs, Con_101.rel, ← hi, wed_100] using F.integrable_point_shift_base
  integrable_base_shift_point := by simpa only [← hb, ← hs, Con_101.rel, ← hi, wed_100] using F.integrable_base_shift_point
end ProjectiveKobayashiChain

end Ari_102
