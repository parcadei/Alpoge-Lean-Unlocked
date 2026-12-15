module
public import P.LieRepresentationOfAdjointGeneration_M35296
import P.SquareCornerBounds_M24769

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace Ari_102.valuation_descent
open Closed_1
variable {T : Closed_1} {ι : Type} [Fintype ι] {S S' : T.Sub ι}

theorem relative_measure_eq_density_sub (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) :
    T.rel S S' = ENNReal.ofReal (T.toCommensurableSublatticeFamily.compact_chart_density_gluing S - T.toCommensurableSublatticeFamily.compact_chart_density_gluing S') := by
  rw [← chart_density_sub hS hS', Closed_1.exists_common_coordinate_indexing, T.ree_100 le, ENNReal.toReal_zero, sub_zero,
    ENNReal.ofReal_toReal (CommensurableSublatticeFamily.rel_ne_top_of_generic_fiberwise ⟨S, hS⟩ ⟨S', hS'⟩)]

theorem chart_density_mono_1 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) : T.toCommensurableSublatticeFamily.compact_chart_density_gluing S' ≤ T.toCommensurableSublatticeFamily.compact_chart_density_gluing S := by
  have h := chart_density_sub hS hS'
  rw [Closed_1.exists_common_coordinate_indexing, T.ree_100 le, ENNReal.toReal_zero, sub_zero] at h
  linarith [ENNReal.toReal_nonneg (a := T.rel S S')]

theorem exists_lub_with_prescribed_value {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (mono : Monotone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toCommensurableSublatticeFamily.compact_chart_density_gluing (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsLUB (Set.range a) b ∧ T.toCommensurableSublatticeFamily.compact_chart_density_gluing b = v := by
  obtain ⟨b, hb, lb⟩ := T.toCommensurableSublatticeFamily.tendsto_density_of_sequence ι (fun n => ⟨a n, ha n⟩) (fun _ _ h => mono h) lim.bddAbove_range
  refine ⟨b.1, b.2, ⟨by rintro _ ⟨n, rfl⟩; exact hb n, fun U hU => T.strict (nonpos_iff_eq_zero.1 ?_)⟩,
    tendsto_nhds_unique lb lim⟩
  refine ge_of_tendsto' (by simpa using ENNReal.tendsto_ofReal (lb.const_sub (T.toCommensurableSublatticeFamily.compact_chart_density_gluing b.1))) fun n => ?_
  exact (T.rel_triangle_1 _ (a n) U).trans_eq (by rw [T.ree_100 (hU ⟨n, rfl⟩), add_zero, relative_measure_eq_density_sub b.2 (ha n) (hb n)])

theorem exists_glb_of_value_tendsto {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (anti : Antitone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toCommensurableSublatticeFamily.compact_chart_density_gluing (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsGLB (Set.range a) b ∧ T.toCommensurableSublatticeFamily.compact_chart_density_gluing b = v := by
  obtain ⟨b, hb, lb⟩ := T.toCommensurableSublatticeFamily.tendsto_density_of_limit ι (fun n => ⟨a n, ha n⟩) (fun _ _ h => anti h) lim.bddBelow_range
  refine ⟨b.1, b.2, ⟨by rintro _ ⟨n, rfl⟩; exact hb n, fun U hU => T.strict (nonpos_iff_eq_zero.1 ?_)⟩,
    tendsto_nhds_unique lb lim⟩
  refine ge_of_tendsto' (by simpa using ENNReal.tendsto_ofReal (lb.sub_const (T.toCommensurableSublatticeFamily.compact_chart_density_gluing b.1))) fun n => ?_
  exact (T.rel_triangle_1 U (a n) _).trans_eq (by rw [T.ree_100 (hU ⟨n, rfl⟩), zero_add, relative_measure_eq_density_sub (ha n) b.2 (hb n)])

theorem exists_lub_mem_of_bounded {G : Set (T.Sub ι)} (hG : ∀ g ∈ G, g ∈ T.C ι) {φ : ℝ} (hφ : T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι) ∈ G)
    (hS : S ∈ T.L ι) (le : S ∈ upperBounds G) : ∃ N ∈ T.L ι, IsLUB G N := by
  let K := {X | X ∈ T.L ι ∧ X ∈ lowerBounds (upperBounds G)}
  have sup_mem : ∀ X ∈ K, ∀ Y ∈ K, X ⊔ Y ∈ K := fun X hX Y hY =>
    ⟨(T.L ι).sup_mem hX.1 hY.1, fun U hU => sup_le (hX.2 hU) (hY.2 hU)⟩
  have bdd : BddAbove (T.toCommensurableSublatticeFamily.compact_chart_density_gluing '' K) := ⟨_, by rintro _ ⟨X, hX, rfl⟩; exact chart_density_mono_1 hS hX.1 (hX.2 le)⟩
  have w : T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι) ∈ K := ⟨transform_mem_of_mem φ (T.mem_valuation_subring_of_is_integral_2 ι), fun U hU => hU hφ⟩
  obtain ⟨u, -, hu, h_loc_12531⟩ := exists_seq_tendsto_sSup ⟨_, Set.mem_image_of_mem T.toCommensurableSublatticeFamily.compact_chart_density_gluing w⟩ bdd
  choose X hX h_loc_20584 using h_loc_12531
  have aeval_mem_valuation_subring_2 : ∀ n, partialSups X n ∈ K := fun n => by
    rw [partialSups_apply]; exact Finset.sup'_induction _ _ sup_mem fun i _ => hX i
  obtain ⟨b, hbL, h_loc_5499, wed_100⟩ := exists_lub_with_prescribed_value (fun n => (aeval_mem_valuation_subring_2 n).1) (partialSups X).monotone
    (tendsto_of_tendsto_of_tendsto_of_le_of_le (hu.congr fun n => (h_loc_20584 n).symm) tendsto_const_nhds
      (fun n => chart_density_mono_1 (aeval_mem_valuation_subring_2 n).1 (hX n).1 (le_partialSups X n)) fun n => le_csSup bdd ⟨_, aeval_mem_valuation_subring_2 n, rfl⟩)
  have h_le_7069 : b ∈ K := ⟨hbL, fun U hU => h_loc_5499.2 (by rintro _ ⟨n, rfl⟩; exact (aeval_mem_valuation_subring_2 n).2 hU)⟩
  refine ⟨b, hbL, fun g hg => ?_, fun U hU => h_le_7069.2 hU⟩
  have hc : b ⊔ T.exists_group_factorization φ g ∈ K := sup_mem b h_le_7069 _ ⟨T.matrix_mem φ g (hG g hg), fun U hU => sup_le (hU hg) (hU hφ)⟩
  have hcb : b ⊔ T.exists_group_factorization φ g ≤ b := T.strict (by
    rw [relative_measure_eq_density_sub hc.1 hbL le_sup_left, ENNReal.ofReal_eq_zero, sub_nonpos, wed_100]
    exact le_csSup bdd ⟨_, hc, rfl⟩)
  exact (show g ≤ T.exists_group_factorization φ g from le_sup_left).trans (le_sup_right.trans hcb)

end Ari_102.valuation_descent
