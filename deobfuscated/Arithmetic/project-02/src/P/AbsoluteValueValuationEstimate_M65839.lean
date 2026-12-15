import P.EquivariantRadialContraction_M76444

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.RingExpr

open Filter Module DynamicalSetting_1
open scoped Classical

theorem absolute_value_valuation_estimate_3 : absolute_value_domination_condition := by
  intro P I U K _ _ _ φ κ _ a hφ _ S T hS hT f hf
  obtain ⟨s, hsS, hs0⟩ := hS
  obtain ⟨t, htT, exc_101⟩ := hT
  filter_upwards [eventually_field_hom_transfer hφ hf, hφ.local_factor_congruence hs0, hφ.local_factor_congruence exc_101] with i hi hsi hti
  intro E _ _ _ T' combine_arithmetic_bounds
  have hS := (P.sum E T' S (fun x : S => φ i x) fun x => combine_arithmetic_bounds x (Finset.mem_union_left _ x.2)).1
    fun h => hsi (congrFun h ⟨s, hsS⟩)
  have hT := (P.sum E T' T (fun x : T => φ i x) fun x => combine_arithmetic_bounds x (Finset.mem_union_right _ x.2)).1
    fun h => hti (congrFun h ⟨t, htT⟩)
  have hfe : (fun v => f ⟨base_field, φ i, v⟩) =
      fun v => Real.log (⨆ x : S, v (φ i x)) - Real.log (⨆ x : T, v (φ i x)) := funext hi
  refine ⟨?_, ?_⟩
  · refine (hS.1.union hT.1).subset fun v wed_100 => ?_
    rw [Function.mem_support, hi] at wed_100
    exact Function.support_sub (fun v => Real.log (⨆ x : S, T'.fin v (φ i x)))
      (fun v => Real.log (⨆ x : T, T'.fin v (φ i x))) wed_100
  · rw [hfe]
    have hsum : ∀ g h : AbsoluteValue base_field ℝ → ℝ, (Function.support fun v => g (T'.fin v)).Finite →
        (Function.support fun v => h (T'.fin v)).Finite →
        T'.lie_word_functional_of_graph_condition (fun v => g v - h v) = T'.lie_word_functional_of_graph_condition g - T'.lie_word_functional_of_graph_condition h := by
      intro g h hg hh
      simp only [Ext.lie_word_functional_of_graph_condition, mul_sub, Finset.sum_sub_distrib, finsum_sub_distrib hg hh]
      ring
    rw [hsum _ _ hS.1 hT.1, hS.2, hT.2]
    simp only [power_series_lift_of_generators]
    ring

end w_arith.ValuedFieldExtensions_5.RingExpr
