import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem mem_place_submodule_of_finite_support (S : Finset (Place_1 k F)) (α : Place_1 k F → F)
    (hα : ∀ P ∉ S, α P = 0) : α ∈ place_function_submodule k F := by
  apply Submodule.subset_span
  refine (S.finite_toSet).subset fun P hP => ?_
  by_contra hS
  exact hP (by rw [hα P hS]; exact P.local_contribution_bound_zero 0)

private theorem section_order_lower_bound (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero)
    {E : CartierDivisor k F} {α : Place_1 k F → F} (hα : α ∈ divisor_section_space E) (P : Place_1 k F) :
    P.finrank_le_sum_local_contributions (-(E P)) (α P) := by
  induction hα using Submodule.span_induction with
  | mem x hx => exact hx P
  | zero => exact P.local_contribution_bound_zero _
  | add x y _ _ hx hy => exact hA k F P _ _ _ hx hy
  | smul c x _ hx =>
    have h := P.place_bound_const_mul hM (P.constant_regular_at_place hC c) hx
    rw [zero_add, ← Algebra.smul_def] at h
    exact h

private theorem mem_twisted_frame_iff (hI : intermediate_field_polynomial_property) (Φ : Frame k F) (E : CartierDivisor k F) (q : F) :
    q ∈ Φ.R 1 (-E) ↔ ∀ P : Place_1 k F, P.finrank_le_sum_local_contributions (E P - Φ.K P) q := by
  unfold Frame.R
  rw [hI k F]
  refine forall_congr' fun P => ?_
  have : -(((1 : ℤ) • Φ.K + -E) P) = E P - Φ.K P := by
    simp only [one_smul, Finsupp.add_apply, Finsupp.neg_apply]
    ring
  rw [this]

private theorem exists_uniformizer_derivative_ne_zero (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hP : polynomial_extension_condition_13)
    (hV : intermediate_polynomial_condition_4) (Φ : Frame k F) (P : Place_1 k F) : ∃ z : F, P.valuation_pow_degree_le_of_total_degree_le z = 1 ∧ Φ.D z ≠ 0 := by
  by_cases h0 : Φ.D P.exists_bounded_homogeneous_reduction ≠ 0
  · exact ⟨P.exists_bounded_homogeneous_reduction, P.rec_101 hP, h0⟩
  push Not at h0
  obtain ⟨y, hy1, hlo_117⟩ : ∃ y : F, P.finrank_le_sum_local_contributions 1 y ∧ Φ.D y ≠ 0 := by
    by_cases hx : P.finrank_le_sum_local_contributions 0 Φ.x
    · refine ⟨Φ.x - algebraMap k F (P.val Φ.x), P.sub_residue_mem_next hV hx, ?_⟩
      rw [map_sub, Derivation.map_algebraMap, Φ.hD, sub_zero]
      exact one_ne_zero
    · have hx0 : Φ.x ≠ 0 := fun h => hx (by rw [h]; exact P.local_contribution_bound_zero 0)
      have h_loc_11950 : P.valuation_pow_degree_le_of_total_degree_le Φ.x < 0 := by
        by_contra hle
        exact hx (Or.inr (by omega))
      refine ⟨Φ.x⁻¹, Or.inr (by rw [P.valuation_exponent_inv_3 hM hx0]; omega), fun hD0 => ?_⟩
      have h1 := Φ.D.leibniz Φ.x Φ.x⁻¹
      rw [mul_inv_cancel₀ hx0, Derivation.map_one_eq_zero, hD0, Φ.hD, smul_zero, zero_add,
        smul_eq_mul, mul_one] at h1
      exact inv_ne_zero hx0 h1.symm
  have hy0 : y ≠ 0 := fun h => hlo_117 (by rw [h, map_zero])
  have h_le_2454 : 1 ≤ P.valuation_pow_degree_le_of_total_degree_le y := (P.filtration_iff_le_valuation hy0).mp hy1
  have hu0 : (1 : F) + y ≠ 0 := by
    intro h
    have : y = -1 := by linear_combination h
    rw [this, P.order_neg_one hM] at h_le_2454
    omega
  have hu : P.valuation_pow_degree_le_of_total_degree_le (1 + y) = 0 := by
    have has_independent_restrictions : P.finrank_le_sum_local_contributions 0 (1 + y) :=
      hA k F P 0 1 y (Or.inr (by rw [P.neighborhood_condition_prod hM])) (P.place_order_antitone (by norm_num) hy1)
    have h_le_5494 : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le (1 + y) := (P.filtration_iff_le_valuation hu0).mp has_independent_restrictions
    by_contra eva_108
    have h1 : P.finrank_le_sum_local_contributions 1 (1 + y) := Or.inr (by omega)
    have h2 := P.local_bound_sub hM hA h1 hy1
    rw [add_sub_cancel_right] at h2
    rcases h2 with h2 | h2
    · exact one_ne_zero h2
    · rw [P.neighborhood_condition_prod hM] at h2
      omega
  have h_loc_8439 : P.exists_bounded_homogeneous_reduction ≠ 0 := P.homogeneous_reduction_ne_zero hP
  refine ⟨P.exists_bounded_homogeneous_reduction * (1 + y), ?_, ?_⟩
  · rw [hM k F P _ _ h_loc_8439 hu0, P.rec_101 hP, hu, add_zero]
  · rw [Derivation.leibniz, h0, smul_zero, add_zero, map_add, Derivation.map_one_eq_zero,
      zero_add, smul_eq_mul]
    exact mul_ne_zero h_loc_8439 hlo_117

private theorem residue_specialization_ne_zero (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hP : polynomial_extension_condition_13) (hV : intermediate_polynomial_condition_4)
    (hK : interpolation_polynomial_descent_condition) (hS : polynomial_extension_condition_7) (Φ : Frame k F) (P : Place_1 k F) {g : F} (hg : g ≠ 0)
    (h_loc_11950 : P.valuation_pow_degree_le_of_total_degree_le g = -(Φ.K P) - 1) : Φ.exists_residue_specialization P g ≠ 0 := by
  obtain ⟨z, hz, hDz⟩ := exists_uniformizer_derivative_ne_zero hM hA hP hV Φ P
  have h_loc_8439 : z ≠ 0 := fun h => hDz (by rw [h, map_zero])
  rw [hS k F Φ P z g hz (Or.inr (by omega))]
  have hKP := hK k F Φ P z hz
  have ha0 : g * z / Φ.D z ≠ 0 := div_ne_zero (mul_ne_zero hg h_loc_8439) hDz
  have h_loc_19105 : P.valuation_pow_degree_le_of_total_degree_le (g * z / Φ.D z) = 0 := by
    rw [P.ord_div hM (mul_ne_zero hg h_loc_8439) hDz, hM k F P g z hg h_loc_8439, h_loc_11950, hz]
    omega
  intro com_102
  have h1 := P.sub_residue_mem_next hV (Or.inr (by omega) : P.finrank_le_sum_local_contributions 0 (g * z / Φ.D z))
  rw [com_102, map_zero, sub_zero] at h1
  rcases h1 with h1 | h1
  · exact ha0 h1
  · omega

private noncomputable def single_place_function (P : Place_1 k F) (g : F) : Place_1 k F → F :=
  fun Q => if Q = P then g else 0

private theorem single_mem_place_submodule (P : Place_1 k F) (g : F) : single_place_function P g ∈ place_function_submodule k F :=
  mem_place_submodule_of_finite_support {P} _ fun Q hQ => by
    rw [Finset.mem_singleton] at hQ
    simp [single_place_function, hQ]

private theorem residue_functional_single (Φ : Frame k F) (lam : (Place_1 k F → F) →ₗ[k] k)
    (homogeneous_pred : ∀ α ∈ place_function_submodule k F, ∀ S : Finset (Place_1 k F), (∀ P ∉ S, P.finrank_le_sum_local_contributions (-(Φ.K P)) (α P)) →
      lam α = ∑ P ∈ S, Φ.exists_residue_specialization P (α P)) (P : Place_1 k F) (g : F) :
    lam (single_place_function P g) = Φ.exists_residue_specialization P g := by
  rw [homogeneous_pred _ (single_mem_place_submodule P g) {P} fun Q hQ => by
    rw [Finset.mem_singleton] at hQ
    simp only [single_place_function, hQ, ↓reduceIte]
    exact Q.local_contribution_bound_zero _]
  simp [single_place_function]

theorem valuation_extension_bound_17 : valuation_extension_hypothesis_12 := by
  intro hW h_loc_13004 _ h_loc_8440 h_loc_4634 hRS hK hI _ _ hM hA hC _ hP hV k F _ _ _ _ Φ E S h
  obtain ⟨lam, homogeneous_pred, hdiag⟩ := h_loc_13004 k F Φ
  constructor
  · rintro ⟨f, bracket_cartan_lowering, h_arg_13261⟩ q hq
    rw [mem_twisted_frame_iff hI] at hq
    have hfq : ∀ P ∉ S, P.finrank_le_sum_local_contributions (-(Φ.K P)) (f * q) := fun P h_loc_14536 => by
      have := P.place_bound_const_mul hM (h_arg_13261 P h_loc_14536) (hq P)
      rwa [show -(E P) + (E P - Φ.K P) = -(Φ.K P) by ring] at this
    have hmem : (fun _ : Place_1 k F => f * q) ∈ place_function_submodule k F := by
      apply Submodule.subset_span
      refine ((S ∪ Φ.K.support).finite_toSet).subset fun P hP => ?_
      by_contra h_loc_14536
      simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, not_or,
        Finsupp.mem_support_iff, not_not] at h_loc_14536
      have := hfq P h_loc_14536.1
      rw [h_loc_14536.2, neg_zero] at this
      exact hP this
    have hsum : ∑ P ∈ S, Φ.exists_residue_specialization P (f * q) = 0 := by
      rw [← homogeneous_pred _ hmem S hfq]
      exact hdiag _ ⟨f * q, rfl⟩
    rw [← hsum]
    refine Finset.sum_congr rfl fun P h_loc_14536 => ?_
    have hsplit : h P * q = (h P - f) * q + f * q := by ring
    rw [hsplit, (h_loc_8440 k F Φ P _ _ 1).1]
    have hreg : P.finrank_le_sum_local_contributions (-(Φ.K P)) ((h P - f) * q) := by
      have h1 : P.finrank_le_sum_local_contributions (-(E P)) (h P - f) := by
        have := P.local_bound_neg hM (bracket_cartan_lowering P h_loc_14536)
        rwa [neg_sub] at this
      have := P.place_bound_const_mul hM h1 (hq P)
      rwa [show -(E P) + (E P - Φ.K P) = -(Φ.K P) by ring] at this
    rw [h_loc_4634 k F Φ P _ hreg, zero_add]
  · intro h_loc_7251
    by_contra hno
    set β : Place_1 k F → F := fun P => if P ∈ S then h P else 0 with hβ
    set W := divisor_section_space E ⊔ exists_rational_shift_diagonal k F with h_loc_14994
    have h_loc_467 : β ∉ W := by
      intro hmem
      obtain ⟨a, ha, d, hd, eventually_det_norm_controls_sum⟩ := Submodule.mem_sup.mp hmem
      obtain ⟨g, rfl⟩ := hd
      apply hno
      refine ⟨g, fun P h_loc_14536 => ?_, fun P h_loc_14536 => ?_⟩
      · have hPa := congrFun eventually_det_norm_controls_sum P
        simp only [hβ, h_loc_14536, ↓reduceIte, Pi.add_apply, LinearMap.pi_apply, LinearMap.id_apply] at hPa
        have : g - h P = -(a P) := by rw [← hPa]; ring
        rw [this]
        exact P.local_bound_neg hM (section_order_lower_bound hM hA hC ha P)
      · have hPa := congrFun eventually_det_norm_controls_sum P
        simp only [hβ, h_loc_14536, ↓reduceIte, Pi.add_apply, LinearMap.pi_apply, LinearMap.id_apply] at hPa
        have : g = -(a P) := by linear_combination hPa
        rw [this]
        exact P.local_bound_neg hM (section_order_lower_bound hM hA hC ha P)
    obtain ⟨μ, h_loc_7493, hμβ⟩ : ∃ μ : (Place_1 k F → F) →ₗ[k] k, (∀ α ∈ W, μ α = 0) ∧ μ β ≠ 0 := by
      have hq : W.mkQ β ≠ 0 := by
        rwa [Submodule.mkQ_apply, Ne, Submodule.Quotient.mk_eq_zero]
      have := mt (Module.forall_dual_apply_eq_zero_iff k (W.mkQ β)).mp hq
      push Not at this
      obtain ⟨φ, hφ⟩ := this
      refine ⟨φ ∘ₗ W.mkQ, fun α hα => ?_, hφ⟩
      simp [(Submodule.Quotient.mk_eq_zero W).mpr hα]
    have h_ne_zero_1056 : β ≠ 0 := fun h0 => hμβ (by rw [h0, map_zero])
    obtain ⟨P0, -⟩ := Function.ne_iff.mp h_ne_zero_1056
    have h_mem_936 : ∀ α ∈ divisor_section_space Φ.K ⊔ exists_rational_shift_diagonal k F, lam α = 0 := by
      intro α hα
      have hle : divisor_section_space Φ.K ⊔ exists_rational_shift_diagonal k F ≤ LinearMap.ker lam := by
        refine sup_le (Submodule.span_le.mpr fun x hx => ?_) fun x hx => hdiag x hx
        have hxa : x ∈ place_function_submodule k F := by
          apply Submodule.subset_span
          refine (Φ.K.support.finite_toSet).subset fun P hP => ?_
          by_contra hPK
          simp only [Finset.mem_coe, Finsupp.mem_support_iff, not_not] at hPK
          have := hx P
          rw [hPK, neg_zero] at this
          exact hP this
        change lam x = 0
        rw [homogeneous_pred x hxa ∅ fun P _ => hx P, Finset.sum_empty]
      exact hle hα
    have h_exists_160 : ∃ α ∈ place_function_submodule k F, lam α ≠ 0 := by
      obtain ⟨z, hz, hDz⟩ := exists_uniformizer_derivative_ne_zero hM hA hP hV Φ P0
      have h_loc_8439 : z ≠ 0 := fun h0 => hDz (by rw [h0, map_zero])
      refine ⟨single_place_function P0 (z ^ (-(Φ.K P0) - 1)), single_mem_place_submodule _ _, ?_⟩
      rw [residue_functional_single Φ lam homogeneous_pred]
      refine residue_specialization_ne_zero hM hA hP hV hK hRS Φ P0 (zpow_ne_zero _ h_loc_8439) ?_
      rw [P0.valuation_exponent_zpow_1 hM h_loc_8439, hz, mul_one]
    obtain ⟨f, hf⟩ := hW k F lam μ Φ.K E h_mem_936 h_loc_7493 h_exists_160
    have hfR : f ∈ Φ.R 1 (-E) := by
      rw [mem_twisted_frame_iff hI]
      intro P
      by_contra has_independent_restrictions
      have eq_zero_of_rat_mul_integral : f ≠ 0 := fun h0 => has_independent_restrictions (Or.inl h0)
      have hlt : P.valuation_pow_degree_le_of_total_degree_le f < E P - Φ.K P := by
        by_contra hle
        exact has_independent_restrictions (Or.inr (by omega))
      obtain ⟨z, hz, hDz⟩ := exists_uniformizer_derivative_ne_zero hM hA hP hV Φ P
      have h_loc_8439 : z ≠ 0 := fun h0 => hDz (by rw [h0, map_zero])
      set v : F := z ^ (-(P.valuation_pow_degree_le_of_total_degree_le f) - Φ.K P - 1) with wed_100
      have height_cons_one_le_sum : v ≠ 0 := zpow_ne_zero _ h_loc_8439
      have h_loc_22222 : P.valuation_pow_degree_le_of_total_degree_le v = -(P.valuation_pow_degree_le_of_total_degree_le f) - Φ.K P - 1 := by
        rw [wed_100, P.valuation_exponent_zpow_1 hM h_loc_8439, hz, mul_one]
      have h_mem_75 : single_place_function P v ∈ divisor_section_space E := by
        apply Submodule.subset_span
        intro Q
        by_cases hQ : Q = P
        · simp only [single_place_function, hQ, ↓reduceIte]
          exact Or.inr (by omega)
        · simp only [single_place_function, hQ, ↓reduceIte]
          exact Q.local_contribution_bound_zero _
      have h1 : μ (single_place_function P v) = 0 := h_loc_7493 _ (Submodule.mem_sup_left h_mem_75)
      rw [hf _ (single_mem_place_submodule P v)] at h1
      have hloc : (fun Q => f * single_place_function P v Q) = single_place_function P (f * v) := by
        funext Q
        simp only [single_place_function]
        split_ifs <;> simp
      rw [hloc, residue_functional_single Φ lam homogeneous_pred] at h1
      refine residue_specialization_ne_zero hM hA hP hV hK hRS Φ P (mul_ne_zero eq_zero_of_rat_mul_integral height_cons_one_le_sum) ?_ h1
      rw [hM k F P f v eq_zero_of_rat_mul_integral height_cons_one_le_sum, h_loc_22222]
      ring
    apply hμβ
    have h_mem_1336 : β ∈ place_function_submodule k F := mem_place_submodule_of_finite_support S β fun P hP => by simp [hβ, hP]
    have h_loc_9267 : (fun P => f * β P) ∈ place_function_submodule k F :=
      mem_place_submodule_of_finite_support S _ fun P hP => by simp [hβ, hP]
    rw [hf β h_mem_1336, homogeneous_pred _ h_loc_9267 S fun P hP => by
      simp only [hβ, hP, ↓reduceIte, mul_zero]
      exact P.local_contribution_bound_zero _]
    rw [← h_loc_7251 f hfR]
    refine Finset.sum_congr rfl fun P hP => ?_
    simp only [hβ, hP, ↓reduceIte, mul_comm]

end w_arith.IntermediateFieldIndependence_2
