module
public import P.LocalComponentLifting_M17457
import P.RelNeTopOfGenericFiberwise_M93406
import P.RatioMultiplierMono_M87874

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace com_125.Field.NumberFieldPrimeSets
open Ari_102 Ari_102.weighted_atlas_transform

variable {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} {T : Closed_1} (b : SubobjectRealization M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem inf_truncation_mem (hn : n ∈ T.L Unit) (S : M.Sub ι) : mat_100 b n E S ∈ T.C ι :=
  (T.C ι).inf_mem (Closed_1.pow_mem_witt_evaluation_submodule (T.matrix_card_le Unit hn)) (T.iterate_mem_ratio_closure _ _ (b.pure S).1.1)

theorem span_power_maps_commute {T : Closed_1} {ι : Type} [Fintype ι] {X : T.Sub ι} (hX : X ∈ T.C ι) (s t : ℝ) :
    T.exists_uniform_valuation_bound_of_is_algebraic t (T.exists_uniform_valuation_bound_of_is_algebraic s X) = T.exists_uniform_valuation_bound_of_is_algebraic s (T.exists_uniform_valuation_bound_of_is_algebraic t X) := by
  rw [← Closed_1.matrix_pow_prod_add_single _ _ hX, ← Closed_1.matrix_pow_prod_add_single _ _ hX, add_comm]

theorem power_le_scaled_power {T : Closed_1} {ι : Type} [Fintype ι] {n : T.Sub Unit} {E : ℝ}
    (h_loc_10796 : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) T.o) : n.pow ι ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) (T.o.pow ι) := by
  have h_loc_4813 : T.o ∈ T.C Unit := T.matrix_card_le Unit Ari_102.FiniteMatrixIntegration.origin_mem_lattice
  rw [Closed_1.transform_pow _ h_loc_4813]
  exact int_102.Sub.span_insert_one_pow_mono h_loc_10796

theorem average_distance_le_local_mean_square {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} {T : Closed_1} (b : SubobjectRealization M T) {n : T.Sub Unit}
    {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hon : T.o ≤ n) (S : M.Sub ι) : b.disjoint_average_norm_dist_bounds S ≤ mat_100 b n E S := by
  have hB := (b.pure S).1
  refine le_inf (hB.2.1.trans (int_102.Sub.span_insert_one_pow_mono hon)) ?_
  have h := Closed_1.span_power_bound_antitone_1 (show -E ≤ 0 by linarith) hB.1
  rwa [Closed_1.zero_stage_eq_self hB.1] at h

theorem average_distance_ne_top_1 {𝔽 : Type} [Field 𝔽] {M : Fin_101.{0} 𝔽} {T : Closed_1} (b : SubobjectRealization M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (S : M.Sub ι) : T.rel (mat_100 b n E S) (b.disjoint_average_norm_dist_bounds S) ≠ ⊤ := by
  have h := RelativeSubmoduleMeasure.rel_monotone_left _ (inf_le_right : mat_100 b n E S ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) (b.disjoint_average_norm_dist_bounds S)) (b.disjoint_average_norm_dist_bounds S)
  rw [Ari_102.FiniteMatrixIntegration.measure_slice_to_zero (b.pure S).1] at h
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h

theorem local_mean_square_scale (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_loc_10796 : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) T.o)
    (S : M.Sub ι) {t : ℝ} (ht : 0 ≤ t) :
    mat_100 b n E S ⊓ T.exists_uniform_valuation_bound_of_is_algebraic t (n.pow ι) = T.exists_uniform_valuation_bound_of_is_algebraic t (mat_100 b n E S) := by
  clear hE hon
  have hB := (b.pure S).1
  have hBC : b.disjoint_average_norm_dist_bounds S ∈ T.C ι := hB.1
  have h_loc_18583 : n.pow ι ∈ T.C ι := Closed_1.pow_mem_witt_evaluation_submodule (T.matrix_card_le Unit hn)
  have h_loc_4813 : T.o.pow ι ∈ T.C ι := Closed_1.origin_mem_unit_cone_1
  have h_loc_14001 : T.exists_uniform_valuation_bound_of_is_algebraic (-E) (b.disjoint_average_norm_dist_bounds S) ∈ T.C ι := T.iterate_mem_ratio_closure _ _ hBC
  have hnt : T.exists_uniform_valuation_bound_of_is_algebraic t (n.pow ι) ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) (T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow ι)) := by
    rw [← span_power_maps_commute h_loc_4813]
    exact (Closed_1.transform_le_transform_iff t h_loc_18583 (T.iterate_mem_ratio_closure _ _ h_loc_4813)).2 (power_le_scaled_power h_loc_10796)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : T.exists_uniform_valuation_bound_of_is_algebraic (-E) (T.exists_uniform_valuation_bound_of_is_algebraic t (b.disjoint_average_norm_dist_bounds S)) = T.exists_uniform_valuation_bound_of_is_algebraic (-E) (b.disjoint_average_norm_dist_bounds S) ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-E) (T.exists_uniform_valuation_bound_of_is_algebraic t (T.o.pow ι)) := by
    rw [← hB.2.2 t ht, Closed_1.shift_inf _ hBC (T.iterate_mem_ratio_closure _ _ h_loc_4813)]
  have hmono : T.exists_uniform_valuation_bound_of_is_algebraic (-E) (T.exists_uniform_valuation_bound_of_is_algebraic t (b.disjoint_average_norm_dist_bounds S)) ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) (b.disjoint_average_norm_dist_bounds S) :=
    (Closed_1.transform_le_transform_iff (-E) (T.iterate_mem_ratio_closure _ _ hBC) hBC).2 (T.ackermann_iterate_bound t ht _ hBC)
  rw [mat_100, Closed_1.shift_inf t h_loc_18583 h_loc_14001, span_power_maps_commute hBC]
  apply le_antisymm
  · refine le_inf inf_le_right ?_
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
    exact le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans hnt)
  · exact le_inf (le_inf (inf_le_left.trans (T.ackermann_iterate_bound t ht _ h_loc_18583)) (inf_le_right.trans hmono)) inf_le_left

theorem scaled_rank_measure (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_loc_10796 : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) T.o)
    (S : M.Sub ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel (mat_100 b n E S) (T.exists_uniform_valuation_bound_of_is_algebraic t (n.pow ι)) = ENNReal.ofReal (t * Fin_101.eta_100 S) := by
  have hB := (b.pure S).1
  have hBC : b.disjoint_average_norm_dist_bounds S ∈ T.C ι := hB.1
  have hX : mat_100 b n E S ∈ T.C ι := inf_truncation_mem b hn S
  have hBX : b.disjoint_average_norm_dist_bounds S ≤ mat_100 b n E S := average_distance_le_local_mean_square b hE hon S
  have hfin := average_distance_ne_top_1 b (n := n) (E := E) S
  have h_loc_4551 : T.exists_uniform_valuation_bound_of_is_algebraic t (mat_100 b n E S) ≤ mat_100 b n E S := T.ackermann_iterate_bound t ht _ hX
  have hBt : T.exists_uniform_valuation_bound_of_is_algebraic t (b.disjoint_average_norm_dist_bounds S) ≤ b.disjoint_average_norm_dist_bounds S := T.ackermann_iterate_bound t ht _ hBC
  have h_le_2886 : T.exists_uniform_valuation_bound_of_is_algebraic t (b.disjoint_average_norm_dist_bounds S) ≤ T.exists_uniform_valuation_bound_of_is_algebraic t (mat_100 b n E S) := (Closed_1.transform_le_transform_iff t hBC hX).2 hBX
  have e1 := T.rel_add hBt hBX
  have e2 := T.rel_add h_le_2886 h_loc_4551
  rw [Closed_1.rel_transform_eq t hX hBC, e1] at e2
  have spe_100 : T.rel (mat_100 b n E S) (T.exists_uniform_valuation_bound_of_is_algebraic t (n.pow ι)) = T.rel (mat_100 b n E S) (T.exists_uniform_valuation_bound_of_is_algebraic t (mat_100 b n E S)) := by
    apply RelativeSubmoduleMeasure.rel_eq_of_inf_eq
    rw [local_mean_square_scale b hE hn hon h_loc_10796 S ht, inf_eq_right.2 h_loc_4551]
  rw [spe_100, ← (b.pure S).2, ← Ari_102.FiniteMatrixIntegration.measure_scaled_span_eq_of_real hB t]
  rw [add_comm (T.rel (mat_100 b n E S) (T.exists_uniform_valuation_bound_of_is_algebraic t (mat_100 b n E S)))] at e2
  exact ((ENNReal.add_right_inj hfin).1 e2).symm

theorem average_distance_relative_bound (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_loc_10796 : n ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) T.o)
    (S : M.Sub ι) :
    T.rel (mat_100 b n E S) (b.disjoint_average_norm_dist_bounds S) ≠ ⊤ ∧ T.relative_subobject_weight (b.disjoint_average_norm_dist_bounds S) n = (T.rel (mat_100 b n E S) (b.disjoint_average_norm_dist_bounds S)).toReal := by
  refine ⟨average_distance_ne_top_1 b S, ?_⟩
  rw [Closed_1.relative_weight_of_level_bound (b.pure S).1 hn h_loc_10796]
  exact Ari_102.FiniteMatrixIntegration.relative_dimension_of_ge (average_distance_le_local_mean_square b hE hon S)

end com_125.Field.NumberFieldPrimeSets
