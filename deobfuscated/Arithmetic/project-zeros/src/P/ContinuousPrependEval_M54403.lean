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

private theorem continuous_prepend_eval (F : Flat) {Y : Type} [Fintype Y] (S : (Option V → Y) → ℚ)
    (y : V → double_block_equiv) :
    Continuous fun q => F.val (is_term_eval_section S (prepend_point q y)) :=
  continuousOn_univ.1 ((convex_on_prepend_eval F S y).continuousOn isOpen_univ)

private theorem line_map_mem_segment (o b : double_block_equiv) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (ht : 0 < t) :
    AffineMap.lineMap o b s ∈ segment ℝ o (AffineMap.lineMap o b t) := by
  rw [segment_eq_image_lineMap]
  exact ⟨s / t, ⟨div_nonneg hs ht.le, div_le_one_of_le₀ hst ht.le⟩, by
    rw [AffineMap.lineMap_lineMap_right, div_mul_cancel₀ _ ht.ne']⟩

theorem translated_frame_evaluation (F : Flat) {G I : Type} [Group G] [Fintype I] [DecidableEq I] [Nonempty I]
    [MulAction G I] [MulAction.IsPretransitive G I] {T : (V → X) → ℚ} (h0 : T ≠ 0) {u : V}
    {c : X → I} (hG : TranslatedFrame G T u c) (y : V → double_block_equiv) (b : double_block_equiv) :
    F.val (is_term_eval_section T y) + (F.g (prepend_point b y) - F.g y) * Real.log (Fintype.card I) ≤
      F.val (is_term_eval_section (colored_extension_weight T u c) (prepend_point b y)) := by
  have key := sub_le_sub_of_step
    (𝔲 := fun r => F.val (is_term_eval_section (colored_extension_weight T u c) (prepend_point (AffineMap.lineMap (y u) b r) y)))
    (h := fun r => F.g (prepend_point (AffineMap.lineMap (y u) b r) y) * Real.log (Fintype.card I))
    ((continuous_prepend_eval F _ y).comp AffineMap.lineMap_continuous)
    ((((continuous_prepend_eval F _ y).div_const _).comp AffineMap.lineMap_continuous).mul
      continuous_const) fun η r hη hr hr1 => by
      have := con_101 F hG h0
        (line_map_mem_segment (y u) b (sub_nonneg.2 hr) (by linarith) (hη.trans_le hr))
        (line_map_mem_segment (y u) b (by linarith) (le_add_of_nonneg_right hη.le)
          (by linarith))
        (by simp [AffineMap.lineMap_apply_module]; module)
      linarith
  have hr : Set.range (prepend_point (y u) y) = Set.range y := by
    ext; constructor
    · rintro ⟨_ | v, rfl⟩ <;> exact ⟨_, rfl⟩
    · exact fun ⟨v, h⟩ => ⟨some v, h⟩
  simp only [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, F.value_eq_of_range_eq hr] at key
  linarith [colored_extension_evaluation T u c F.toMonotoneTensorFunctional y]

end Ari_102.FiniteConfigurations.ContinuousFiniteFamilies
