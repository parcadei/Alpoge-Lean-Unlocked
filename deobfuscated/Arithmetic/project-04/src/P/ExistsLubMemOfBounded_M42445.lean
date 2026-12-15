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
  have fin : T.rel S S' ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(T.fin S hS).1, (T.fin S' hS').2⟩) (T.rel_triangle_1 _ _ _)
  rw [← chart_density_sub hS hS', exists_common_coordinate_indexing, T.ree_100 le, ENNReal.toReal_zero, sub_zero, ENNReal.ofReal_toReal fin]

theorem chart_density_mono_1 (hS : S ∈ T.L ι) (hS' : S' ∈ T.L ι) (le : S' ≤ S) : T.toCommensurableSublatticeFamily.compact_chart_density_gluing S' ≤ T.toCommensurableSublatticeFamily.compact_chart_density_gluing S :=
  (T.toCommensurableSublatticeFamily.chart_density_strict_mono ι).monotone (show (⟨S', hS'⟩ : T.L ι) ≤ ⟨S, hS⟩ from le)

theorem exists_lub_with_prescribed_value {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (mono : Monotone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toCommensurableSublatticeFamily.compact_chart_density_gluing (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsLUB (Set.range a) b ∧ T.toCommensurableSublatticeFamily.compact_chart_density_gluing b = v := by
  obtain ⟨b, le, lim'⟩ := T.toCommensurableSublatticeFamily.tendsto_density_of_sequence ι (fun n => ⟨a n, ha n⟩) mono lim.bddAbove_range
  refine ⟨b, b.2, ⟨Set.forall_mem_range.2 le, fun U hU => T.dir_103 (l := atTop) (.square_corner_bounds_of_tendsto_zero
    (by simpa using ENNReal.tendsto_ofReal (lim'.const_sub (T.toCommensurableSublatticeFamily.compact_chart_density_gluing b.1))) (.of_forall fun n => ?_))⟩,
    tendsto_nhds_unique lim' lim⟩
  exact (T.rel_antitone_right_1 _ (hU ⟨n, rfl⟩)).trans_eq (relative_measure_eq_density_sub b.2 (ha n) (le n))

theorem exists_glb_of_value_tendsto {a : ℕ → T.Sub ι} (ha : ∀ n, a n ∈ T.L ι) (anti : Antitone a) {v : ℝ}
    (lim : Tendsto (fun n => T.toCommensurableSublatticeFamily.compact_chart_density_gluing (a n)) atTop (𝓝 v)) :
    ∃ b ∈ T.L ι, IsGLB (Set.range a) b ∧ T.toCommensurableSublatticeFamily.compact_chart_density_gluing b = v := by
  obtain ⟨b, le, lim'⟩ := T.toCommensurableSublatticeFamily.tendsto_density_of_limit ι (fun n => ⟨a n, ha n⟩) anti lim.bddBelow_range
  refine ⟨b, b.2, ⟨Set.forall_mem_range.2 le, fun U hU => T.dir_103 (l := atTop) (.square_corner_bounds_of_tendsto_zero
    (by simpa using ENNReal.tendsto_ofReal (lim'.sub_const (T.toCommensurableSublatticeFamily.compact_chart_density_gluing b.1))) (.of_forall fun n => ?_))⟩,
    tendsto_nhds_unique lim' lim⟩
  exact (T.rel_monotone_left (hU ⟨n, rfl⟩) _).trans_eq (relative_measure_eq_density_sub (ha n) b.2 (le n))

theorem exists_lub_mem_of_bounded {G : Set (T.Sub ι)} (hG : ∀ g ∈ G, g ∈ T.C ι) {φ : ℝ} (hφ : T.exists_uniform_valuation_bound_of_is_algebraic φ (T.o.pow ι) ∈ G)
    (hS : S ∈ T.L ι) (le : S ∈ upperBounds G) : ∃ N ∈ T.L ι, IsLUB G N := by
  let s : Set (T.L ι) := {J | J.1 ∈ lowerBounds (upperBounds G)}
  have exists_group_factorization : ∀ g (hg : g ∈ G), (⟨_, T.matrix_mem φ g (hG g hg)⟩ : T.L ι) ∈ s :=
    fun g hg U hU => sup_le (hU hg) (hU hφ)
  obtain ⟨N, hN, wed_100⟩ := Con_101.exists_lub_mem_of_bounded (s := s)
    (fun J blo_104 J' hJ' => ⟨J ⊔ J', fun U hU => sup_le (blo_104 hU) (hJ' hU), le_sup_left, le_sup_right⟩)
    ⟨_, exists_group_factorization _ hφ⟩ ⟨_, Set.forall_mem_image.2 fun J blo_104 => chart_density_mono_1 hS J.2 (blo_104 le)⟩
  refine ⟨N, N.2, fun g hg => le_sup_left.trans (show _ ≤ N.1 from hN.1 (exists_group_factorization g hg)),
    fun U hU => T.le_of_relative_measure_arbitrarily_small fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h_loc_11568⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hδ₀ : 0 < δ := ENNReal.ofReal_pos.1 h_loc_11568.1
  obtain ⟨_, ⟨J, blo_104, rfl⟩, lt, -⟩ := wed_100.exists_between (sub_lt_self _ hδ₀)
  refine (T.rel_antitone_right_1 _ (blo_104 hU)).trans ((relative_measure_eq_density_sub N.2 J.2 (hN.1 blo_104)).trans_le ?_)
  exact (ENNReal.ofReal_le_ofReal (sub_le_comm.1 lt.le)).trans h_loc_11568.2.le

end Ari_102.valuation_descent
