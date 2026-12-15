module
public import P.OriginMemUnitCone_M18674
import P.Bounded_M58991
import P.RelNeTopOfGenericFiberwise_M93406
import P.PowUnit_M38715
import P.RelTriangle_M51352

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.Sub_100.FiniteIntegration_2

open Ari_102 ExtendedRiemannHypothesis_1.Sub_100 ExtendedRiemannHypothesis_1.Sub_100.Closed_1

variable {T : Closed_1} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

theorem relative_weight_difference (h : TrivialPolynomialReduction T Λ) {E : ℝ} (hE : 0 ≤ E) (hb : T.Bounded_1 Λ E) {S : T.Sub ι}
    (hS : T.PrincipalPartBasis S) {n : T.Sub Unit} (hn : n ∈ T.L Unit) :
    (T.prime_condition_change_point Λ h).relative_subobject_weight (Λ.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-E) S) n = T.relative_subobject_weight S n - T.relative_subobject_weight S Λ := by
  set X := Λ.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-E) S
  have hSC : S ∈ T.C ι := hS.1
  have hXC : X ∈ T.C ι :=
    (T.C ι).inf_mem (Ari_102.Closed_1.pow_mem_witt_evaluation_submodule (T.matrix_card_le Unit h.1)) (T.iterate_mem_ratio_closure (-E) S hSC)
  have h_le_8419 : X ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-E) S := inf_le_right
  have h_le_6677 : T.exists_uniform_valuation_bound_of_is_algebraic E S ≤ X := by
    refine le_inf ?_ (Ari_102.Closed_1.span_power_bound_antitone_1 (by linarith) hSC)
    calc T.exists_uniform_valuation_bound_of_is_algebraic E S = S ⊓ T.exists_uniform_valuation_bound_of_is_algebraic E (T.o.pow ι) := (hS.2.2 E hE).symm
      _ ≤ T.exists_uniform_valuation_bound_of_is_algebraic E (T.o.pow ι) := inf_le_right
      _ = (T.exists_uniform_valuation_bound_of_is_algebraic E T.o).pow ι := Ari_102.Closed_1.transform_pow E (T.matrix_card_le Unit FiniteMatrixIntegration.origin_mem_lattice)
      _ ≤ Λ.pow ι := Ari_102.int_102.Sub.span_insert_one_pow_mono hb.1
  have hei_109 : ∀ φ : ℝ, T.exists_uniform_valuation_bound_of_is_algebraic (-(φ + -E)) S ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) X := fun φ => by
    have := (Ari_102.Closed_1.transform_le_transform_iff (-φ) (T.iterate_mem_ratio_closure E S hSC) hXC).2 h_le_6677
    rwa [← Ari_102.Closed_1.matrix_pow_prod_add_single _ _ hSC, show -φ + E = -(φ + -E) by ring] at this
  have height_linear_forms_le : ∀ φ : ℝ, T.exists_uniform_valuation_bound_of_is_algebraic (-φ) X ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-(φ + E)) S := fun φ => by
    have := (Ari_102.Closed_1.transform_le_transform_iff (-φ) hXC (T.iterate_mem_ratio_closure (-E) S hSC)).2 h_le_8419
    rwa [← Ari_102.Closed_1.matrix_pow_prod_add_single _ _ hSC, show -φ + -E = -(φ + E) by ring] at this
  have h_loc_5690 : ∀ ψ : ℝ, T.rel (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-ψ) S) S ≠ ∞ := fun ψ =>
    FiniteMatrixIntegration.relative_weight_finite_of_le hS inf_le_right
  have h_loc_23923 : ∀ ψ : ℝ, T.rel S (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-ψ) S) ≠ ∞ := fun ψ =>
    FiniteMatrixIntegration.rel_inf_shift_ne_top hS hn (-ψ)
  have h_ne_137 : T.rel X S ≠ ∞ := FiniteMatrixIntegration.relative_weight_finite_of_le hS h_le_8419
  have h_ne_87 : T.rel S X ≠ ∞ := FiniteMatrixIntegration.rel_inf_shift_ne_top hS h.1 (-E)
  have key : ∀ ψ : ℝ, T.exists_common_coordinate_indexing (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-ψ) S) X =
      T.exists_common_coordinate_indexing (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-ψ) S) S + T.exists_common_coordinate_indexing S X := fun ψ =>
    Ari_102.Closed_1.relative_index_add (h_loc_5690 ψ) (h_loc_23923 ψ) h_ne_87 h_ne_137
  have lo : ∀ φ : ℝ, T.exists_common_coordinate_indexing (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-(φ + -E)) S) X ≤ T.exists_common_coordinate_indexing (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) X) X :=
    fun φ => FiniteMatrixIntegration.coordinate_index_comparison (inf_le_inf_left _ (hei_109 φ))
      (FiniteMatrixIntegration.rel_ne_top_trans h_ne_137 (h_loc_23923 _))
      (ne_top_of_le_ne_top (FiniteMatrixIntegration.rel_ne_top_trans (h_loc_5690 (φ + E)) h_ne_87)
        (MatrixSubspaces_1.rel_monotone_left _ (inf_le_inf_left _ (height_linear_forms_le φ)) X))
  have hi : ∀ φ : ℝ, T.exists_common_coordinate_indexing (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) X) X ≤ T.exists_common_coordinate_indexing (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-(φ + E)) S) X :=
    fun φ => FiniteMatrixIntegration.coordinate_index_comparison (inf_le_inf_left _ (height_linear_forms_le φ))
      (ne_top_of_le_ne_top (FiniteMatrixIntegration.rel_ne_top_trans h_ne_137 (h_loc_23923 (φ + -E)))
        (MatrixSubspaces_1.rel_antitone_right_1 _ X (inf_le_inf_left _ (hei_109 φ))))
      (FiniteMatrixIntegration.rel_ne_top_trans (h_loc_5690 _) h_ne_87)
  have hΛ : T.relative_subobject_weight S Λ = T.exists_common_coordinate_indexing X S := Ari_102.Closed_1.relative_weight_of_level_bound hS h.1 hb.2
  have h_loc_17227 : T.exists_common_coordinate_indexing S X = -T.exists_common_coordinate_indexing X S := by
    rw [Ari_102.Closed_1.exists_common_coordinate_indexing, Ari_102.Closed_1.exists_common_coordinate_indexing]; ring
  have tb := Ari_102.Closed_1.tendsto_relative_weight hS hn
  have shift : ∀ c : ℝ, Tendsto (fun φ : ℝ => T.exists_common_coordinate_indexing (n.pow ι ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-(φ + c)) S) X) atTop
      (𝓝 (T.relative_subobject_weight S n - T.relative_subobject_weight S Λ)) := fun c => by
    have h1 : Tendsto (fun φ : ℝ => φ + c) atTop atTop := tendsto_atTop_add_const_right _ c tendsto_id
    have h2 := (tb.comp h1).add_const (T.exists_common_coordinate_indexing S X)
    rw [h_loc_17227, ← hΛ, ← sub_eq_add_neg] at h2
    refine h2.congr fun φ => ?_
    simp only [Function.comp_apply]
    rw [key (φ + c), h_loc_17227, hΛ]
  have tX := tendsto_of_tendsto_of_tendsto_of_le_of_le (shift (-E)) (shift E) lo hi
  have etale_solution_span_pow := Ari_102.Closed_1.tendsto_relative_weight (T := T.prime_condition_change_point Λ h) (lattice_inf_negative_power_eq h hE hb hS).1 hn
  exact tendsto_nhds_unique etale_solution_span_pow tX

end ExtendedRiemannHypothesis_1.Sub_100.FiniteIntegration_2
