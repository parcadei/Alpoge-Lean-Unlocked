import P.EquivariantRadialContraction_M86133

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds

open IntermediateFieldIndependence_2 IntermediateField Filter

namespace IntermediateFieldIntegers_1

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def derivation_constant_field_3 (D : Derivation k K K) : IntermediateField k K where
  carrier := {a | D a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' c := D.map_algebraMap c
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz_inv, ha, smul_zero]

def local_coordinate_choice (hL : Bou_101) [IsCurveFunctionField k K] (x : K) (hx : ∀ c : k, x ≠ algebraMap k K c) : Frame k K :=
  ⟨x, Classical.choose (hL.continuous_polynomial_eq k K x hx), Classical.choose_spec (hL.continuous_polynomial_eq k K x hx)⟩

theorem nonempty_frame_of_bounded_interpolation (hL : Bou_101) [IsCurveFunctionField k K] : Nonempty (Frame k K) := by
  obtain ⟨x, hx, -⟩ := (inferInstance : IsCurveFunctionField k K).group_scheme_of_fiber_conditions
  refine ⟨local_coordinate_choice hL x fun c hc => hx ?_⟩
  rw [hc]
  exact isAlgebraic_algebraMap c

end IntermediateFieldIntegers_1

open IntermediateFieldIntegers_1 in
theorem field_point_height_estimate : number_field_valuation_comparison_2 := by
  intro hL hD I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ h_loc_23776 X₀
  have hfr : ∀ i, Nonempty (Frame k (F i)) := fun i => nonempty_frame_of_bounded_interpolation hL
  have key : ∀ᶠ i in U, ∀ c : k, Φ i X₀.x ≠ algebraMap k (F i) c := by
    by_contra eva_108
    rw [← Ultrafilter.eventually_not] at eva_108
    let Y : ∀ i, Frame k (F i) := fun i => (hfr i).some
    obtain ⟨z, hz⟩ := h_loc_23776.gen
    have szp_100 : ∀ᶠ i in U, ∀ f ∈ z, (Y i).D (Φ i f) = Φ i (X₀.D f) * (Y i).D (Φ i X₀.x) :=
      (eventually_all_finset z).2 fun f _ => hD I U k₀ F₀ k F φ Φ h_loc_23776 X₀ (fun i => (Y i).D) f
    obtain ⟨i, hi1, norm_inv_two_mul_i_le_one, h_loc_21953⟩ := (eva_108.and (hz.and szp_100)).exists
    push Not at hi1
    obtain ⟨c, hc⟩ := hi1
    have exists_det_difference_representation : adjoin k (Φ i '' (z : Set F₀)) ≤ derivation_constant_field_3 (Y i).D := by
      rw [adjoin_le_iff]
      rintro _ ⟨f, hf, rfl⟩
      show (Y i).D (Φ i f) = 0
      rw [h_loc_21953 f hf, hc, Derivation.map_algebraMap, mul_zero]
    rw [norm_inv_two_mul_i_le_one] at exists_det_difference_representation
    have h0 : (Y i).D (Y i).x = 0 := exists_det_difference_representation (mem_top (x := (Y i).x))
    rw [(Y i).hD] at h0
    exact one_ne_zero h0
  classical
  refine ⟨fun i => if h : ∀ c : k, Φ i X₀.x ≠ algebraMap k (F i) c then local_coordinate_choice hL (Φ i X₀.x) h
    else (hfr i).some, ?_⟩
  filter_upwards [key] with i hi
  simp only [hi, ne_eq, not_false_eq_true, implies_true, ↓reduceDIte, local_coordinate_choice]

end w_arith.ValuedFieldExtensions_5.IntegralZeroSetBounds
