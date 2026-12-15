module

public import P.ExistsRescaledParameterBounds_M33708
import P.SubLeSubOfStep_M14080
import P.EffectiveBoundOfPrimePowerWindow_M61303
import P.ExistsUniformValuationBoundOfIsAlgebra_M21882

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.ContinuousFiniteFamilies
variable {V X : Type} [Fintype V] [DecidableEq V] [Fintype X]

private theorem continuous_prepend_eval (F : Flat) {Y : Type} [Fintype Y] (S : (Option V → Y) → ℚ) (y : V → double_block_equiv) :
    Continuous fun q => F.val (is_term_eval_section S (prepend_point q y)) :=
  continuousOn_univ.1 ((convex_on_prepend_eval F S y).continuousOn isOpen_univ)

private theorem line_map_mem_segment (o b : double_block_equiv) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t) :
    AffineMap.lineMap o b s ∈ segment ℝ o (AffineMap.lineMap o b t) := by
  rw [segment_eq_image_lineMap]
  refine ⟨s / t, ⟨by positivity, (div_le_one ht).2 hst⟩, ?_⟩
  rw [AffineMap.lineMap_lineMap_right]
  congr 1
  field_simp

theorem translated_frame_evaluation (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [Nonempty I] [MulAction G I]
    [MulAction.IsPretransitive G I] {T : (V → X) → ℚ} (h0 : T ≠ 0) {u : V} {c : X → I} (hG : TranslatedFrame G T u c)
    (y : V → double_block_equiv) (b : double_block_equiv) :
    F.val (is_term_eval_section T y) + (F.g (prepend_point b y) - F.g y) * Real.log (Fintype.card I) ≤
      F.val (is_term_eval_section (colored_extension_weight T u c) (prepend_point b y)) := by
  let pt : ℝ → double_block_equiv := AffineMap.lineMap (y u) b
  have exists_ad_nilpotent_eigenvector_of_row_pairings : Continuous pt := AffineMap.lineMap_continuous
  have total := sub_le_sub_of_step (𝔲 := fun t => F.val (is_term_eval_section (colored_extension_weight T u c) (prepend_point (pt t) y)))
    (h := fun t => F.g (prepend_point (pt t) y) * Real.log (Fintype.card I)) ((continuous_prepend_eval F _ y).comp exists_ad_nilpotent_eigenvector_of_row_pairings)
    ((((continuous_prepend_eval F _ y).comp exists_ad_nilpotent_eigenvector_of_row_pairings).div_const _).mul_const _) fun η r hη hr h1 => by
      rw [← sub_mul]
      refine con_101 F hG h0 (line_map_mem_segment _ _ (by linarith) (by linarith) (by linarith))
        (line_map_mem_segment _ _ (by linarith) (by linarith) (by linarith)) ?_
      simp only [pt, AffineMap.lineMap_apply_module]
      module
  have start : F.g (prepend_point (y u) y) = F.g y := F.value_eq_of_range_eq <| by
    ext q
    simpa [Option.exists] using fun h => ⟨u, h⟩
  have change_box_modulus := colored_extension_evaluation T u c F.toMonotoneTensorFunctional y
  simp only [pt, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, start] at total
  rw [sub_mul]
  linarith

end Ari_102.FiniteConfigurations.ContinuousFiniteFamilies
