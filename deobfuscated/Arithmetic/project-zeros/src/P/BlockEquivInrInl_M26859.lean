module

public import P.MapPolynomialFamilyComp_M57794
public import P.ExistsBoundedLocalIdealExpansion_M19127

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring.NumberFieldMeasure_20

open Ari_102 com_125 com_125.Field MetricCone ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

def three_block_equiv (k b : ℕ) : (Fin k × Fin b) ⊕ ((Fin k × Fin (2 * b)) ⊕ (Fin k × Fin b)) ≃ Fin k × Fin (2 * (2 * b)) :=
  ((Equiv.sumCongr (Equiv.refl _) (Equiv.prodSumDistrib _ _ _).symm).trans
    (Equiv.prodSumDistrib _ _ _).symm).trans
    (Equiv.prodCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
      (finSumFinEquiv.trans (finCongr (by ring)))))

theorem block_equiv_first {k b : ℕ} (v : Fin k) (i : Fin b) :
    three_block_equiv k b (Sum.inl (v, i)) = (v, ⟨i, by omega⟩) :=
  Prod.ext (by simp [three_block_equiv]) (Fin.ext (by simp [three_block_equiv]))

theorem block_equiv_inr_inl {k b : ℕ} (v : Fin k) (j : Fin (2 * b)) :
    three_block_equiv k b (Sum.inr (Sum.inl (v, j))) = (v, ⟨b + j, by omega⟩) :=
  Prod.ext (by simp [three_block_equiv]) (Fin.ext (by simp [three_block_equiv]))

theorem block_equiv_last {k b : ℕ} (v : Fin k) (j : Fin b) :
    three_block_equiv k b (Sum.inr (Sum.inr (v, j))) = (v, ⟨b + (2 * b + j), by omega⟩) :=
  Prod.ext (by simp [three_block_equiv]) (Fin.ext (by simp [three_block_equiv]))

theorem middle_siegel_subspace_eq {k : ℕ} (u : Fin k → h.W.M.F) (b : ℕ) (hu : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (u v) b) :
    ∃ σ : (Fin k × Fin b) ⊕ ((Fin k × Fin (2 * b)) ⊕ (Fin k × Fin b)) ≃ Fin k × Fin (2 * (2 * b)),
      siegel_geometry_of_analytic_data h u (2 * b) =
        ((⊥ : h.W.M.Sub (Fin k × Fin b)).sum_index_submodule ((siegel_geometry_of_analytic_data h u b).sum_index_submodule (⊤ : h.W.M.Sub (Fin k × Fin b)))).map
          (reindexing_matrix L σ) := by
  refine ⟨three_block_equiv k b, ?_⟩
  have hbot : ∀ (v : Fin k) (a : ℝ), (b : ℝ) + 1 ≤ a → (u v).step a = ⊥ := fun v a ha =>
    le_bot_iff.mp ((hu v).2.2 ▸ (u v).anti ha)
  have htop : ∀ (v : Fin k) (a : ℝ), a ≤ -(b : ℝ) → (u v).step a = ⊤ := fun v a ha =>
    top_le_iff.mp ((hu v).2.1 ▸ (u v).anti ha)
  have hmid : ∀ j : ℕ, ((2 * b : ℕ) : ℝ) - ((b + j : ℕ) : ℝ) = (b : ℝ) - (j : ℝ) := fun j => by
    push_cast; ring
  rw [GaloisBasis.reindexing_matrix_eq_inverse]
  ext x
  rw [int_102.Sub.mem_map_reindex_iff]
  unfold siegel_geometry_of_analytic_data
  constructor
  · intro hx
    rw [weighted_atlas_transform.mem_coordinate_product_iff] at hx
    refine ⟨x ∘ three_block_equiv k b, ?_, by ext p; simp⟩
    rw [int_102.Sub.mem_sum_index_submodule_iff, int_102.Sub.mem_sum_index_submodule_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [int_102.Sub.bot_val, Submodule.mem_bot]
      funext ⟨v, i⟩
      have hxi := hx (three_block_equiv k b (Sum.inl (v, i)))
      rw [block_equiv_first] at hxi
      rw [hbot v _ (by have := i.isLt; push_cast; linarith [(by exact_mod_cast this : (i : ℝ) + 1 ≤ b)]),
        int_102.Sub.bot_val, Submodule.mem_bot] at hxi
      exact congrFun hxi ()
    · rw [weighted_atlas_transform.mem_coordinate_product_iff]
      rintro ⟨v, j⟩
      have hxj := hx (three_block_equiv k b (Sum.inr (Sum.inl (v, j))))
      rw [block_equiv_inr_inl] at hxj
      simp only at hxj
      rw [hmid] at hxj
      simpa [block_equiv_inr_inl] using hxj
    · rw [int_102.Sub.top_carrier]
      exact Submodule.mem_top
  · rintro ⟨y, hy, rfl⟩
    rw [int_102.Sub.mem_sum_index_submodule_iff, int_102.Sub.mem_sum_index_submodule_iff, int_102.Sub.bot_val, Submodule.mem_bot, weighted_atlas_transform.mem_coordinate_product_iff] at hy
    obtain ⟨hy0, hy1, -⟩ := hy
    rw [weighted_atlas_transform.mem_coordinate_product_iff]
    intro p
    rcases hs : (three_block_equiv k b).symm p with ⟨v, i⟩ | ⟨v, j⟩ | ⟨v, j⟩
    · have hp : p = three_block_equiv k b (Sum.inl (v, i)) := (Equiv.symm_apply_eq _).mp hs
      have h0 : y (Sum.inl (v, i)) = 0 := congrFun hy0 (v, i)
      simp only [Function.comp_apply, hs, h0]
      exact Submodule.zero_mem _
    · have hp : p = three_block_equiv k b (Sum.inr (Sum.inl (v, j))) := (Equiv.symm_apply_eq _).mp hs
      have h1 := hy1 (v, j)
      simp only [Function.comp_apply, hs]
      rw [hp, block_equiv_inr_inl]
      simp only
      rw [hmid]
      exact h1
    · have hp : p = three_block_equiv k b (Sum.inr (Sum.inr (v, j))) := (Equiv.symm_apply_eq _).mp hs
      simp only [Function.comp_apply, hs]
      rw [hp, block_equiv_last]
      simp only
      rw [htop v _ (by push_cast; linarith), int_102.Sub.top_carrier]
      exact Submodule.mem_top

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring.NumberFieldMeasure_20
