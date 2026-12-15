import P.TranslatedThresholdFamily_M97857
import P.PowMulMemOfSpanMulLe_M04593

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Data_1

open Module IntermediateFieldIndependence_2 IntermediateField RingExpr IntegralZeroSetBounds Filter DynamicalSetting_1 Val
open scoped Classical NNReal

theorem signed_coordinate : modular_rank_bound_1 := by
  intro exists_integral_regular_representation _ chart_linear_comp_eq_transition en no k K _ _ _ _ g n₀ n₁ m s r N L L' L₁ z X b e u hf hm hL' hL₁ f' f₁' h' h₁'
  have fin (L : ℕ) : (eq_zero_of_grid_vanishing X b L).Finite := by
    obtain ⟨M, Q, hQ⟩ := en k K X s b hf.branch L
    exact hQ ▸ Set.finite_range Q
  let W : Set K := ({X.x} ∪ (Set.range f' ∪ Set.range f₁')) ∪
    ⋃ w ∈ homogeneous_elimination_estimate n₀ n₁, Set.range (e w) ∪ Set.range fun j => X.D (e w j)
  have hW : W.Finite := ((Set.finite_singleton _).union ((Set.finite_range _).union (Set.finite_range _))).union
    ((homogeneous_elimination_estimate n₀ n₁).finite_toSet.biUnion fun w _ => (Set.finite_range _).union (Set.finite_range _))
  have int_109 := ((Set.finite_range b).union ((Set.finite_range fun x : Fin r × Fin s => u x.1 x.2).union
    (Set.finite_range fun x : Fin r × Fin (dim g 2) => exi_114 X b (u x.1) (e 2 x.2)))).union
    (((fin L).union ((fin L').union (fin L₁))).image2 (fun P φ => P.val φ) hW)
  refine ⟨int_109.toFinset, fun T hT A q c M M' M₁ σ σ' σ₁ f f₁ Q Q' Q₁ hq hc D hD h_loc_10103 => ?_⟩
  subst hD
  simp only [Set.Finite.mem_toFinset] at hT
  obtain ⟨g1, g2, lift_compatibility_of_intertwining⟩ : Set.range Q = eq_zero_of_grid_vanishing X b L ∧ Set.range Q' = eq_zero_of_grid_vanishing X b L' ∧ Set.range Q₁ = eq_zero_of_grid_vanishing X b L₁ := h_loc_10103.eq_zero_of_grid_vanishing
  have v1 (j φ) (h : φ ∈ W) : (Q j).val φ ∈ T := hT _ (.inr ⟨_, .inl (g1 ▸ ⟨j, rfl⟩), φ, h, rfl⟩)
  have v2 (j φ) (h : φ ∈ W) : (Q' j).val φ ∈ T := hT _ (.inr ⟨_, .inr (.inl (g2 ▸ ⟨j, rfl⟩)), φ, h, rfl⟩)
  have v3 (j φ) (h : φ ∈ W) : (Q₁ j).val φ ∈ T := hT _ (.inr ⟨_, .inr (.inr (lift_compatibility_of_intertwining ▸ ⟨j, rfl⟩)), φ, h, rfl⟩)
  have t1 (i j) : derivation_bound_of_polynomial_system Q' f' i j ∈ T := v2 j _ (.inl (.inr (.inl ⟨i, rfl⟩)))
  have t2 (i j) : derivation_bound_of_polynomial_system Q₁ f₁' i j ∈ T := v3 j _ (.inl (.inr (.inr ⟨i, rfl⟩)))
  have hx : X.x ∈ W := .inl (.inl rfl)
  have matrix_submodule_bound_combined (ν w) (hw : w ∈ homogeneous_elimination_estimate n₀ n₁) (i j) : derivation_bound_of_polynomial_system Q (fun i => ∑ j, c ν w i j • e w j) i j ∈ T ∧
      derivation_bound_of_polynomial_system Q (fun i => X.D (∑ j, c ν w i j • e w j)) i j ∈ T := by
    have hp := elimination_weight_bounds hf.low.2.1 hf.low.2.2 hw
    obtain ⟨p1, p2⟩ := (chart_linear_comp_eq_transition k K X s b hf.branch L w M Q _ (e w) (by omega) (hf.exists_integral_tuple_of_valuation_bound.1.mono hp.2) g1
      (Dua_100.pow_mul_mem_of_span_mul_le (hf.basis w hw).1)).2.1 _ (c ν w)
    rw [p1, p2, Matrix.mul_apply, Matrix.mul_apply]
    exact ⟨sum_mem fun l _ => mul_mem (hc ν w i l) (v1 j _ (.inr (Set.mem_biUnion hw (.inl ⟨l, rfl⟩)))),
      sum_mem fun l _ => mul_mem (hc ν w i l) (v1 j _ (.inr (Set.mem_biUnion hw (.inr ⟨l, rfl⟩))))⟩
  obtain ⟨tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient, h_le_6298⟩ := elimination_indices_mem n₀ n₁
  refine ⟨⟨fun i => hT _ (.inl (.inl ⟨i, rfl⟩)), fun a i => hT _ (.inl (.inr (.inl ⟨(a, i), rfl⟩))),
    fun j => v1 j _ hx, fun j => v2 j _ hx, fun j => v3 j _ hx,
    ((no k K X s b hf.branch L' m M' Q' _ f' (by omega) hL' g2 (Dua_100.pow_mul_mem_of_span_mul_le h') h').2 σ' f h_loc_10103.basis.1
      h_loc_10103.unit.1).2.2 T t1,
    ((no k K X s b hf.branch L₁ 1 M₁ Q₁ _ f₁' one_pos hL₁ lift_compatibility_of_intertwining (Dua_100.pow_mul_mem_of_span_mul_le h₁') h₁').2 σ₁ f₁ h_loc_10103.basis.2
      h_loc_10103.unit.2).2.2 T t2,
    fun ν => ⟨hq ν, fun i j => (matrix_submodule_bound_combined ν _ tez_100 i j).1, matrix_submodule_bound_combined ν _ twm_100, fun i j => (matrix_submodule_bound_combined ν _ analytic_tensor_entry i j).1,
      fun i j => (matrix_submodule_bound_combined ν _ invariant_period_coefficient i j).1, fun i j => (matrix_submodule_bound_combined ν _ h_le_6298 i j).1, fun a i => ?_⟩⟩, t1, t2⟩
  obtain ⟨ξ, hξ⟩ := (exists_integral_regular_representation k K X s b hf.branch).1 (u a)
  have hm (j) : e 2 j ∈ X.R 2 0 := Dua_100.pow_mul_mem_of_span_mul_le (hf.basis 2 tez_100).1 j
  show exi_114 X b (u a) (∑ j, c ν 2 i j • e 2 j) ∈ T
  rw [← hξ _ (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hm j)), map_sum]
  refine sum_mem fun j _ => ?_
  rw [map_smul, hξ _ (hm j)]
  exact mul_mem (hc ν 2 i j) (hT _ (.inl (.inr (.inr ⟨(a, j), rfl⟩))))

end w_arith.ValuedFieldExtensions_5.Data_1
