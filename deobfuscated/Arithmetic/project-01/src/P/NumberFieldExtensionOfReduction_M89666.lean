import P.ReductionAndAtlasHypotheses_M18148
import P.PolynomialExpressionBoundMapOfMonomial_M43274
import P.AevalPderivPolynomialAeval_M79748

set_option autoImplicit false

open Metric SmoothHypersurfaces_1.FiniteProductDerivative

theorem ProjectiveVarieties_1.number_field_extension_of_reduction : ProjectiveVarieties_1.ReductionAndAtlasHypotheses → ProjectiveVarieties_1.chart_number_field_extension_condition := by
  intro _ k E _ _ _ _ p m A τ δ₀ δ y hb hr hδ
  have top : Algebra.adjoin k (Set.range y) = ⊤ := Subalgebra.map_injective (f := A.val) Subtype.val_injective (by
    rw [AlgHom.map_adjoin, Algebra.map_top, Subalgebra.range_val, ← Set.range_comp]
    exact hr.gen.symm)
  choose c₀ B₀ constantZero_1 d using fun j => all (δ j) top
  have differential_field_condition_11 : 0 ≤ ∑ j, B₀ j := Finset.sum_nonneg fun j _ => (constantZero_1 j).le
  have d' := fun j i => (d j i).mono (Finset.single_le_sum (f := c₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    (Finset.single_le_sum (fun j _ => (constantZero_1 j).le) (Finset.mem_univ j))
  obtain ⟨B, c, vector_submodule_of_matrix, h⟩ := ProjectiveVarieties_1.ContinuousAnalyticMap.prime_specialization_of_uniformizer (S := PolynomialExpressionBound k y) (fun j _ _ _ h => h.aev_100 differential_field_condition_11 (d' j)) differential_field_condition_11 (fun i => by simpa using (PolynomialExpressionBound.algebraic_relation_of_cofinite_specializations (k := k) (y := y) 1).var i)
    (fun φ R r l _ _ _ h => h.val φ r l) top (τ := τ) fun i j => Subtype.ext ((hδ i _).trans ((hb.dual i j).trans (by split_ifs <;> rfl)))
  refine ⟨B, c, vector_submodule_of_matrix, fun φ R r l => ?_⟩
  obtain ⟨Φ, a, z, b⟩ := h φ R r l
  have e : ∀ w ∈ ball (fun i => φ (τ i)) (B * R ^ c)⁻¹, (w - fun i => φ (τ i)) ∈ ball (0 : Fin p → ℂ) (B * R ^ c)⁻¹ := fun w q =>
    mem_ball_zero_iff.2 (mem_ball_iff_norm.1 q)
  refine ⟨fun w => Φ (w - fun i => φ (τ i)), ⟨isOpen_ball, fun x w q => ?_, fun w q i => ((b _ (e w q)).1 i).trans (add_sub_cancel _ _)⟩,
    (congrArg Φ (sub_self _)).trans z, fun w q => (b _ (e w q)).2⟩
  exact AnalyticAt.comp (f := fun w => w - fun i => φ (τ i)) (a x _ (e w q)) (analyticAt_id.sub analyticAt_const)
