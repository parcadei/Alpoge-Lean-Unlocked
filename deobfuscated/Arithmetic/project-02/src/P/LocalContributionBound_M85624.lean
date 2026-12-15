import P.Core_M30414

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Val.FunctionFieldGenerators

open IntermediateFieldIndependence_2
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K]

def frame_derivation_1 (X : Frame k K) (a : Derivation ℤ K K) (z : K) : Derivation ℤ K K :=
  a - (a z / X.D z) • X.D.restrictScalars ℤ

variable (L : Bou_101)
include L

theorem local_coeff_zero (P : Place_1 k K) {z : K} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1) (j : ℤ) : P.exists_nonzero_coeff_expansion z j 0 = 0 := by
  have h := L.finite_field_data_2 k K P z 0 0 j (j + 1) (fun _ => 0) hz (Or.inl rfl) (by omega)
    (by simp)
  exact h.2 j (by simp)

theorem expansion_coeff_commutes_with_derivation (X : Frame k K) (P : Place_1 k K) {z : K} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1)
    (d : Derivation ℤ k k) (a : Derivation ℤ K K) (hl : CompatibleReductionLift d a) (f : K) (i : ℤ) :
    P.exists_nonzero_coeff_expansion z i (frame_derivation_1 X a z f) = d (P.exists_nonzero_coeff_expansion z i f) := by
  have hDz := X.deriv_ne_zero_of_order_one_1 L.field_algebra_condition L.continuous_polynomial_eq L.field_algebra_condition_10 P hz
  have h_loc_8439 : frame_derivation_1 X a z z = 0 := by
    simp only [frame_derivation_1, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul]
    rw [div_mul_cancel₀ _ hDz, sub_self]
  have hlift : ∀ c : k, frame_derivation_1 X a z (algebraMap k K c) = algebraMap k K (d c) := by
    intro c
    simp only [frame_derivation_1, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul, Derivation.map_algebraMap, mul_zero, sub_zero]
    exact hl c
  obtain ⟨-, h⟩ := L.field_finset_condition k K P z (frame_derivation_1 X a z) d hz hlift
  rw [h f i, h_loc_8439]
  rw [Finset.sum_eq_zero fun j _ => by rw [local_coeff_zero L P hz, zero_mul, zero_mul], add_zero]

theorem frame_transform_order_bound (X : Frame k K) (P : Place_1 k K) {z : K} (hz : P.valuation_pow_degree_le_of_total_degree_le z = 1)
    (d : Derivation ℤ k k) (a : Derivation ℤ K K) (hl : CompatibleReductionLift d a) {n : ℤ} {f : K}
    (hf : P.finrank_le_sum_local_contributions n f) : P.finrank_le_sum_local_contributions n (frame_derivation_1 X a z f) := by
  by_cases h0 : frame_derivation_1 X a z f = 0
  · exact Or.inl h0
  refine Or.inr ?_
  by_contra hlt
  replace hlt := not_le.mp hlt
  have eva_108 := (L.field_algebra_condition_21 k K P z _ hz h0).2
  rw [expansion_coeff_commutes_with_derivation L X P hz d a hl] at eva_108
  apply eva_108
  rcases hf with hf | hf
  · rw [hf, local_coeff_zero L P hz, map_zero]
  · have eq_zero_of_rat_mul_integral : f ≠ 0 := by
      rintro rfl
      exact h0 (map_zero _)
    rw [(L.field_algebra_condition_21 k K P z f hz eq_zero_of_rat_mul_integral).1 _ (by omega), map_zero]

theorem local_contribution_bound_1 (X : Frame k K) (P : Place_1 k K) (d : Derivation ℤ k k) (a : Derivation ℤ K K)
    (hl : CompatibleReductionLift d a) (hx : a X.x = 0) {c : k} (ht : P.finrank_le_sum_local_contributions (X.K P + 1) (X.x - algebraMap k K c))
    {η : K} (hη : P.finrank_le_sum_local_contributions (-(2 * X.K P)) η) :
    X.exists_residue_specialization P (η * a P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) = -(d c * X.exists_residue_specialization P η) := by
  have hz := P.rec_101 L.algebraic_extension_condition_3
  set z := P.exists_bounded_homogeneous_reduction
  set q := a z / X.D z
  have h_le_7004 : frame_derivation_1 X a z (X.x - algebraMap k K c) = -algebraMap k K (d c) - q := by
    simp only [frame_derivation_1, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul, map_sub, Derivation.map_algebraMap, hx, hl c, X.hD, mul_one, q]
    ring
  have hg := frame_transform_order_bound L X P hz d a hl ht
  rw [h_le_7004] at hg
  have height_bound_prod : P.finrank_le_sum_local_contributions (-(X.K P)) (-(η * (-algebraMap k K (d c) - q))) :=
    P.local_bound_neg L.intermediate_field_polynomial_condition_holds_6 (P.place_order_antitone (by omega) (P.place_bound_const_mul L.intermediate_field_polynomial_condition_holds_6 hη hg))
  have heq : η * a z / X.D z =
      -(η * (-algebraMap k K (d c) - q)) + algebraMap k K (-d c) * η := by
    simp only [q, map_neg]
    ring
  rw [heq, (L.field_algebra_condition_23 k K X P _ _ 0).1, L.polynomial_algebra_condition_6 k K X P _ height_bound_prod,
    (L.field_algebra_condition_23 k K X P η η (-d c)).2]
  ring

theorem residue_specialization_of_order_bound (X : Frame k K) (P : Place_1 k K) (d : Derivation ℤ k k) (a : Derivation ℤ K K)
    (hl : CompatibleReductionLift d a) (hx : a X.x = 0) (hK : X.K P = -2) (h_loc_11950 : P.finrank_le_sum_local_contributions (-1) X.x)
    {η : K} (hη : P.finrank_le_sum_local_contributions (-(2 * X.K P)) η) : X.exists_residue_specialization P (η * a P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) = 0 := by
  have hz := P.rec_101 L.algebraic_extension_condition_3
  set z := P.exists_bounded_homogeneous_reduction
  set q := a z / X.D z
  have h_le_7004 : frame_derivation_1 X a z X.x = -q := by
    simp only [frame_derivation_1, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul, hx, X.hD, mul_one, zero_sub, q]
  have hg := frame_transform_order_bound L X P hz d a hl h_loc_11950
  rw [h_le_7004] at hg
  have hq := P.local_bound_neg L.intermediate_field_polynomial_condition_holds_6 hg
  rw [neg_neg] at hq
  have height_bound_prod : P.finrank_le_sum_local_contributions (-(X.K P)) (η * q) := P.place_order_antitone (by omega) (P.place_bound_const_mul L.intermediate_field_polynomial_condition_holds_6 hη hq)
  rw [mul_div_assoc]
  exact L.polynomial_algebra_condition_6 k K X P _ height_bound_prod

end w_arith.ValuedFieldExtensions_5.Val.FunctionFieldGenerators

namespace w_arith.ValuedFieldExtensions_5.Val

open IntermediateFieldIndependence_2
open scoped Classical

theorem finsupp_absolute_value_bound : vanishing_bound_valuation_comparison := by
  intro L hO k K _ _ _ _ X s b hb d a hl hx η hη
  obtain ⟨trace_bound_of_entry_bounds, -, -, hfin, hy⟩ := hO k K X s b hb
  have h_mem_193 : ∀ P : Place_1 k K, P.finrank_le_sum_local_contributions (-(2 * X.K P)) η := by
    intro P
    have h := (L.algebraic_extension_condition_1 k K _ η).1 hη P
    simpa [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using h
  have hxc : ∀ c : k, X.x - algebraMap k K c ≠ 0 := fun c h =>
    trace_bound_of_entry_bounds (sub_eq_zero.mp h ▸ isAlgebraic_algebraMap c)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ P : Place_1 k K, X.exists_residue_specialization P (η * a P.exists_bounded_homogeneous_reduction / X.D P.exists_bounded_homogeneous_reduction) =
      ∑ i, if P.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K (b i)) then -(d (b i) * X.exists_residue_specialization P η) else 0 := by
    intro P
    by_cases h0 : P.finrank_le_sum_local_contributions 0 X.x
    · have h1 : P.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K (P.val X.x)) := L.field_extension_condition_31 k K P _ h0
      obtain ⟨-, -, polynomial_height_condition_holds_8, h_loc_21352, h_exists_14⟩ := (hy P).2 _ h1
      have ht : P.finrank_le_sum_local_contributions (X.K P + 1) (X.x - algebraMap k K (P.val X.x)) :=
        Or.inr (by rw [polynomial_height_condition_holds_8]; omega)
      rw [FunctionFieldGenerators.local_contribution_bound_1 L X P d a hl hx ht (h_mem_193 P)]
      by_cases hc : P.val X.x ∈ Set.range b
      · obtain ⟨i0, mul_vec_mem_kernel⟩ := hc
        rw [Finset.sum_eq_single i0]
        · simp only [mul_vec_mem_kernel, h1, ↓reduceIte]
        · intro j _ hj
          refine ite_eq_right_iff.mpr fun has_independent_restrictions => ?_
          exfalso
          have hbj : b j ≠ P.val X.x := by
            rw [← mul_vec_mem_kernel]
            exact fun h => hj (hb.inj h)
          have h_loc_23187 := h_exists_14 (b j) hbj
          rcases has_independent_restrictions with h | h
          · exact hxc _ h
          · omega
        · simp
      · have hK0 := h_loc_21352 hc
        have hr : X.exists_residue_specialization P η = 0 := L.polynomial_algebra_condition_6 k K X P η (by simpa [hK0] using h_mem_193 P)
        rw [hr, mul_zero, neg_zero]
        refine (Finset.sum_eq_zero fun i _ => ?_).symm
        simp
    · have h_loc_23654 := ((hy P).1 h0)
      have hx0 : P.valuation_pow_degree_le_of_total_degree_le X.x = -1 := by simpa using h_loc_23654.2 0
      rw [FunctionFieldGenerators.residue_specialization_of_order_bound L X P d a hl hx h_loc_23654.1 (Or.inr hx0.ge) (h_mem_193 P)]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      exact ite_eq_right_iff.mpr fun h => absurd ((hy P).2 _ h).1 h0
  have hsupp : ∀ i, (Function.support fun P : Place_1 k K =>
      if P.finrank_le_sum_local_contributions 1 (X.x - algebraMap k K (b i)) then -(d (b i) * X.exists_residue_specialization P η) else 0).Finite := by
    intro i
    refine (hfin (b i)).subset fun P hP => ?_
    by_contra h
    exact hP (ite_eq_right_iff.mpr fun h' => absurd h' h)
  unfold translated_coordinate_estimate
  rw [finsum_congr exists_ad_nilpotent_eigenvector_of_row_pairings, finsum_sum_comm _ _ fun i _ => hsupp i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold derivation_residue_set
  simp only [finsum_eq_if]
  rw [neg_mul_eq_neg_mul, mul_finsum]
  refine finsum_congr fun P => ?_
  split_ifs <;> ring

end w_arith.ValuedFieldExtensions_5.Val
