import P.MemMovedSetIff_M46157
import P.ExistsFiniteFiberOffExceptionalSet_M85140

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open scoped Classical

theorem place_extension_condition_holds_1 : place_extension_condition_1 := by
  intro G K L Ω F _ _ _ _ _ _ t hB X b S M hM E c C I sp p hE h_loc_2340 h_arg_5704
  have intermediate_field_matrix_2 := G.has_100
  have hMul := intermediate_field_matrix_2.intermediate_field_polynomial_condition_holds_6
  have hK := intermediate_field_matrix_2.field_algebra_condition
  have h_loc_8599 : ∀ e : E, S.adj_100 e.1 ∉ E := fun e => (hE e.1 e.2).2
  have h_loc_15725 : ∀ β : S.monodromy_comparison_condition, S.adj_100 β ∈ S.filtration_data_of_injective_cast → β ∈ S.filtration_data_of_injective_cast := fun β hb =>
    (mem_moved_set_iff S β).2 (fun h3 => ((mem_moved_set_iff S _).1 hb) (by rw [S.pointwise_refl_eq_1, h3]))
  have h_ne_zero_293 : ∀ β ∈ S.filtration_data_of_injective_cast, M.par β ≠ 0 := by
    intro β hn h0
    obtain ⟨c0, hc0, -, h1⟩ := (hM.par β).2.2 hn
    rw [h0, zero_mul] at h1
    exact hc0 ((map_eq_zero_iff _ (algebraMap Ω F).injective).mp h1.symm)
  have v1 : ∀ β : S.monodromy_comparison_condition, M.v β.1 (M.par β) = 1 := by
    intro β
    refine (hM.toCompatibleValuationReductions.valuation_eq_one_iff_red_ne_zero (hM.par β).1.2.1).2 fun h0 => ?_
    have := (hM.par β).2.1
    rw [h0, Place_1.valuation_eq_exp_neg_order] at this
    exact zero_ne_one this
  have hc : ∀ e : E, c e.1 ≠ 0 := by
    intro e h0
    have := (h_loc_2340 e).inv_product_pos_and_le_inv_mul_pow.2 (hE _ e.2).1
    rw [h0, map_zero] at this
    simp at this
  have h_loc_24499 : ∀ e : E, algebraMap Ω F (c e.1) ≠ 0 := fun e =>
    (map_ne_zero_iff _ (algebraMap Ω F).injective).mpr (hc e)
  have h_le_8158 : ∀ e : E, (C e).m (C e).z = 1 := fun e => by
    rw [(h_loc_2340 e).coord]
    exact (h_loc_2340 e).mid.1.valuation_eq_one_of_presentation
  have h_loc_559 : ∀ e : E, (C e).red (C e).z = (C e).X.x := fun e => ((h_loc_2340 e).verts.frame ()).2
  have coordinate_ne_of_ne_or_neg : ∀ e : E, (C e).X.x ≠ 0 := by
    intro e h0
    have := (C e).line.inf 0
    rw [map_zero, sub_zero, h0, Place_1.valuation_eq_exp_neg_order] at this
    simp at this
  have exists_uniform_lattice_bound_1 : ∀ (e : E) (c0 : Ω), M.par e.1 * M.par (S.adj_100 e.1) = algebraMap Ω F c0 → b.1 (c0 / c e.1) < 1 := by
    intro e c0 h0
    have analytic_polynomial_condition_of_special_linear : b.1 (c e.1) ≠ 0 := (map_ne_zero _).mpr (hc e)
    have h1 : b.1 c0 = M.v (S.adj_100 e.1).1 (M.par e.1) * M.v (S.adj_100 e.1).1 (M.par (S.adj_100 e.1)) := by
      rw [← hM.ext (S.adj_100 e.1).1 c0, ← h0, map_mul]
    have h2 : M.v (S.adj_100 e.1).1 (M.par (S.adj_100 e.1)) ≤ 1 := (hM.par (S.adj_100 e.1)).1.2.1
    have h3 := (h_loc_2340 e).inv_product_pos_and_le_inv_mul_pow.2 (hE _ e.2).1
    have h4 : b.1 c0 < b.1 (c e.1) := by
      rw [h1]
      calc _ ≤ M.v (S.adj_100 e.1).1 (M.par e.1) * 1 := by gcongr
        _ = _ := mul_one _
        _ < _ := h3
    rw [map_div₀]
    exact (div_lt_one (pos_iff_ne_zero.mpr analytic_polynomial_condition_of_special_linear)).mpr h4
  intro β'
  rcases h_arg_5704.cases β' with ⟨β, rfl⟩ | ⟨e, l, rfl⟩
  · have hpo : p (S.padic_complex_valuation_partial_deriv C β) = M.par β := h_arg_5704.padic_complex_valuation_partial_deriv β
    by_cases h : β ∈ E
    · let e : E := ⟨β, h⟩
      have key : I.induced_field_family.adj_100 (S.padic_complex_valuation_partial_deriv C β) = S.field_ring_property_of_local_comparison C e none := I.head e
      have hs : ∀ x, (M.section_of_specialization I sp p).Over x (S.padic_complex_valuation_partial_deriv C β) → M.Over x β := by
        intro x hx
        have h2 : (M.section_of_specialization I sp p).Over x (S.field_ring_property_of_local_comparison C e none) := by
          rw [← key]
          rcases hx with h3 | h3
          · exact Or.inr (h3.trans (I.induced_field_family.pointwise_refl_eq_1 _).symm)
          · exact Or.inl h3
        exact ((h_arg_5704.cut e none x).1 h2).1
      refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
      · show x.finrank_le_sum_local_contributions 0 (p (S.padic_complex_valuation_partial_deriv C β))
        rw [hpo]
        exact (hM.par β).1.1 x (hs x hx)
      · show M.v β.1 (p (S.padic_complex_valuation_partial_deriv C β)) ≤ 1
        rw [hpo]
        exact (hM.par β).1.2.1
      · rw [key]
        show (C e).m (p (S.padic_complex_valuation_partial_deriv C β)) ≤ 1
        rw [hpo]
        exact (h_loc_2340 e).mid.2 _ (hM.par β).1
      · show β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (p (S.padic_complex_valuation_partial_deriv C β))) = 1
        rw [hpo]
        exact (hM.par β).2.1
      · refine ⟨c β, hc e, (h_loc_2340 e).inv_product_pos_and_le_inv_mul_pow.1, ?_⟩
        rw [key]
        show p (S.padic_complex_valuation_partial_deriv C β) * p (S.field_ring_property_of_local_comparison C e none) = _
        rw [hpo, h_arg_5704.inf e, (h_loc_2340 e).coord]
        show M.par β * (M.par β / algebraMap Ω F (c β))⁻¹ = algebraMap Ω F (c β)
        have := h_ne_zero_293 β (hE β h).1
        have : algebraMap Ω F (c β) ≠ 0 := h_loc_24499 e
        field_simp
    · by_cases h' : S.adj_100 β ∈ E
      · let e : E := ⟨S.adj_100 β, h'⟩
        have key : I.induced_field_family.adj_100 (S.padic_complex_valuation_partial_deriv C β) = S.field_ring_property_of_local_comparison C e (some 0) := by
          have t := I.tail e
          simp only [e, S.pointwise_refl_eq_1] at t
          exact t
        have hs : ∀ x, (M.section_of_specialization I sp p).Over x (S.padic_complex_valuation_partial_deriv C β) → M.Over x β := by
          intro x hx
          have h2 : (M.section_of_specialization I sp p).Over x (S.field_ring_property_of_local_comparison C e (some 0)) := by
            rw [← key]
            rcases hx with h3 | h3
            · exact Or.inr (h3.trans (I.induced_field_family.pointwise_refl_eq_1 _).symm)
            · exact Or.inl h3
          exact M.over_transform_iff.mp ((h_arg_5704.cut e (some 0) x).1 h2).1
        have hn : β ∈ S.filtration_data_of_injective_cast := h_loc_15725 β (hE _ h').1
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
        · show x.finrank_le_sum_local_contributions 0 (p (S.padic_complex_valuation_partial_deriv C β))
          rw [hpo]
          exact (hM.par β).1.1 x (hs x hx)
        · show M.v β.1 (p (S.padic_complex_valuation_partial_deriv C β)) ≤ 1
          rw [hpo]
          exact (hM.par β).1.2.1
        · rw [key]
          show (C e).m (p (S.padic_complex_valuation_partial_deriv C β)) ≤ 1
          rw [hpo]
          exact (h_loc_2340 e).mid.2 _ (by rw [M.atlas_invariant_under_adjoint]; exact (hM.par β).1)
        · show β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (p (S.padic_complex_valuation_partial_deriv C β))) = 1
          rw [hpo]
          exact (hM.par β).2.1
        · obtain ⟨c0, hc0, -, h0⟩ := (hM.par β).2.2 hn
          have h_loc_23187 : M.par e.1 * M.par (S.adj_100 e.1) = algebraMap Ω F c0 := by
            show M.par (S.adj_100 β) * M.par (S.adj_100 (S.adj_100 β)) = _
            rw [S.pointwise_refl_eq_1, mul_comm]
            exact h0
          refine ⟨c0 / c e.1, div_ne_zero hc0 (hc e), exists_uniform_lattice_bound_1 e c0 h_loc_23187, ?_⟩
          rw [key]
          show p (S.padic_complex_valuation_partial_deriv C β) * p (S.field_ring_property_of_local_comparison C e (some 0)) = _
          rw [hpo, h_arg_5704.fin e 0, map_zero, map_zero, sub_zero, (h_loc_2340 e).coord, map_div₀, ← mul_div_assoc]
          show M.par β * M.par (S.adj_100 β) / _ = _
          rw [h0]
      · have key : I.induced_field_family.adj_100 (S.padic_complex_valuation_partial_deriv C β) = S.padic_complex_valuation_partial_deriv C (S.adj_100 β) := I.keep β h h'
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun hn => ?_⟩
        · show x.finrank_le_sum_local_contributions 0 (p (S.padic_complex_valuation_partial_deriv C β))
          rw [hpo]
          exact (hM.par β).1.1 x ((h_arg_5704.keep β h h' x).1 hx)
        · show M.v β.1 (p (S.padic_complex_valuation_partial_deriv C β)) ≤ 1
          rw [hpo]
          exact (hM.par β).1.2.1
        · rw [key]
          show M.v (S.adj_100 β).1 (p (S.padic_complex_valuation_partial_deriv C β)) ≤ 1
          rw [hpo]
          exact (hM.par β).1.2.2
        · show β.2.valuation_pow_degree_le_of_total_degree_le (M.red β.1 (p (S.padic_complex_valuation_partial_deriv C β))) = 1
          rw [hpo]
          exact (hM.par β).2.1
        · obtain ⟨c0, hc0, analytic_polynomial_condition_of_special_linear, h0⟩ := (hM.par β).2.2 ((h_arg_5704.nodes.1 β).1 hn)
          refine ⟨c0, hc0, analytic_polynomial_condition_of_special_linear, ?_⟩
          rw [key]
          show p (S.padic_complex_valuation_partial_deriv C β) * p (S.padic_complex_valuation_partial_deriv C (S.adj_100 β)) = _
          rw [hpo, h_arg_5704.padic_complex_valuation_partial_deriv]
          exact h0
  ·
    have hn := (hE _ e.2).1
    have h_loc_3456 : ∀ l' : L, (C e).m ((C e).z - algebraMap Ω F (algebraMap L Ω l')) ≤ 1 := by
      intro l'
      rw [(h_loc_2340 e).coord, ((h_loc_2340 e).mid.1 _).2]
      exact max_le le_rfl (b.valuation_algebra_map_le_one l')
    have h_loc_15647 : ∀ x, M.Over x e.1 → x.finrank_le_sum_local_contributions 0 (C e).z := by
      intro x hx
      have h1 : (C e).z = algebraMap Ω F (c e.1)⁻¹ * M.par e.1 := by
        rw [(h_loc_2340 e).coord, div_eq_mul_inv, ← map_inv₀, mul_comm]
      rw [h1]
      have := x.place_bound_const_mul hMul (x.constant_regular_at_place hK (c e.1)⁻¹) ((hM.par e.1).1.1 x hx)
      rwa [zero_add] at this
    rcases l with _ | l'
    ·
      have key : I.induced_field_family.adj_100 (S.field_ring_property_of_local_comparison C e none) = S.padic_complex_valuation_partial_deriv C e.1 := by
        show I.adj_100 (S.field_ring_property_of_local_comparison C e none) = S.padic_complex_valuation_partial_deriv C e.1
        rw [← I.head e, I.pointwise_refl_eq_1]
      have hpn : p (S.field_ring_property_of_local_comparison C e none) = (C e).z⁻¹ := h_arg_5704.inf e
      have trace_dual_frame_bound : (C e).z⁻¹ = algebraMap Ω F (c e.1) * (M.par e.1)⁻¹ := by
        rw [(h_loc_2340 e).coord, inv_div, div_eq_mul_inv]
      refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
      · show x.finrank_le_sum_local_contributions 0 (p (S.field_ring_property_of_local_comparison C e none))
        obtain ⟨hx1, hx2⟩ := (h_arg_5704.cut e none x).1 hx
        have hout := ((h_loc_2340 e).out x hx1).1 hx2
        have has_independent_restrictions := (hM.par e.1).1.1 x hx1
        have height_cons_one_le_sum : x.val (M.par e.1) ≠ 0 := by
          intro h0
          rw [h0, map_zero] at hout
          simp at hout
        have ho := (x.value_ne_zero_iff_order_eq_zero intermediate_field_matrix_2 (h_ne_zero_293 _ hn) has_independent_restrictions).1 height_cons_one_le_sum
        rw [hpn, trace_dual_frame_bound]
        have := x.place_bound_const_mul hMul (x.constant_regular_at_place hK (c e.1)) (x.inverse_local_contribution intermediate_field_matrix_2 (h_ne_zero_293 _ hn) ho)
        rwa [zero_add] at this
      · show (C e).m (p (S.field_ring_property_of_local_comparison C e none)) ≤ 1
        rw [hpn, map_inv₀, h_le_8158, inv_one]
      · rw [key]
        show M.v e.1.1 (p (S.field_ring_property_of_local_comparison C e none)) ≤ 1
        rw [hpn, trace_dual_frame_bound, map_mul, map_inv₀, v1, inv_one, mul_one, hM.ext]
        exact (h_loc_2340 e).inv_product_pos_and_le_inv_mul_pow.1.le
      · show ((C e).pt none).valuation_pow_degree_le_of_total_degree_le ((C e).red (p (S.field_ring_property_of_local_comparison C e none))) = 1
        rw [hpn]
        have := (h_loc_2340 e).verts.red_inv_of_valuation_one (i := ()) (h_le_8158 e)
        change (C e).red (C e).z⁻¹ = ((C e).red (C e).z)⁻¹ at this
        rw [this, h_loc_559, Place_1.valuation_exponent_inv_3 _ hMul (coordinate_ne_of_ne_or_neg e)]
        have h1 := (C e).line.inf 0
        rw [map_zero, sub_zero] at h1
        rw [h1]
        rfl
      · refine ⟨c e.1, hc e, (h_loc_2340 e).inv_product_pos_and_le_inv_mul_pow.1, ?_⟩
        rw [key]
        show p (S.field_ring_property_of_local_comparison C e none) * p (S.padic_complex_valuation_partial_deriv C e.1) = _
        rw [hpn, h_arg_5704.padic_complex_valuation_partial_deriv, (h_loc_2340 e).coord]
        have := h_ne_zero_293 _ hn
        have := h_loc_24499 e
        field_simp
    · by_cases hl : l' = 0
      · subst hl
        have key : I.induced_field_family.adj_100 (S.field_ring_property_of_local_comparison C e (some 0)) = S.padic_complex_valuation_partial_deriv C (S.adj_100 e.1) := by
          show I.adj_100 (S.field_ring_property_of_local_comparison C e (some 0)) = S.padic_complex_valuation_partial_deriv C (S.adj_100 e.1)
          rw [← I.tail e, I.pointwise_refl_eq_1]
        have hpn : p (S.field_ring_property_of_local_comparison C e (some 0)) = (C e).z := by
          rw [h_arg_5704.fin e 0, map_zero, map_zero, sub_zero]
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun _ => ?_⟩
        · show x.finrank_le_sum_local_contributions 0 (p (S.field_ring_property_of_local_comparison C e (some 0)))
          rw [hpn]
          exact h_loc_15647 x ((h_arg_5704.cut e (some 0) x).1 hx).1
        · show (C e).m (p (S.field_ring_property_of_local_comparison C e (some 0))) ≤ 1
          rw [hpn, h_le_8158]
        · rw [key]
          show M.v (S.adj_100 e.1).1 (p (S.field_ring_property_of_local_comparison C e (some 0))) ≤ 1
          rw [hpn, (h_loc_2340 e).coord, map_div₀, hM.ext]
          have analytic_polynomial_condition_of_special_linear : b.1 (c e.1) ≠ 0 := (map_ne_zero _).mpr (hc e)
          exact ((div_lt_one (pos_iff_ne_zero.mpr analytic_polynomial_condition_of_special_linear)).mpr ((h_loc_2340 e).inv_product_pos_and_le_inv_mul_pow.2 hn)).le
        · show ((C e).pt (some 0)).valuation_pow_degree_le_of_total_degree_le ((C e).red (p (S.field_ring_property_of_local_comparison C e (some 0)))) = 1
          rw [hpn, h_loc_559]
          have h1 := (C e).line.fin 0 0
          rw [map_zero, sub_zero, if_pos rfl] at h1
          exact h1
        · obtain ⟨c0, hc0, -, h0⟩ := (hM.par e.1).2.2 hn
          refine ⟨c0 / c e.1, div_ne_zero hc0 (hc e), exists_uniform_lattice_bound_1 e c0 h0, ?_⟩
          rw [key]
          show p (S.field_ring_property_of_local_comparison C e (some 0)) * p (S.padic_complex_valuation_partial_deriv C (S.adj_100 e.1)) = _
          rw [hpn, h_arg_5704.padic_complex_valuation_partial_deriv, (h_loc_2340 e).coord, map_div₀, div_mul_eq_mul_div, h0]
      · have hnn : S.field_ring_property_of_local_comparison C e (some l') ∉ I.induced_field_family.filtration_data_of_injective_cast := fun hn' => by
          rcases (h_arg_5704.nodes.2 e (some l')).1 hn' with h3 | h3 <;> simp_all
        have hpn : p (S.field_ring_property_of_local_comparison C e (some l')) = (C e).z - algebraMap Ω F (algebraMap L Ω l') := h_arg_5704.fin e l'
        have key : I.induced_field_family.adj_100 (S.field_ring_property_of_local_comparison C e (some l')) = S.field_ring_property_of_local_comparison C e (some l') := I.free e l' hl
        refine ⟨⟨fun x hx => ?_, ?_, ?_⟩, ?_, fun hn' => absurd hn' hnn⟩
        · show x.finrank_le_sum_local_contributions 0 (p (S.field_ring_property_of_local_comparison C e (some l')))
          rw [hpn]
          exact x.local_bound_sub hMul intermediate_field_matrix_2.to_add_valuation_1 (h_loc_15647 x ((h_arg_5704.cut e (some l') x).1 hx).1)
            (x.constant_regular_at_place hK (algebraMap L Ω l'))
        · show (C e).m (p (S.field_ring_property_of_local_comparison C e (some l'))) ≤ 1
          rw [hpn]
          exact h_loc_3456 l'
        · rw [key]
          show (C e).m (p (S.field_ring_property_of_local_comparison C e (some l'))) ≤ 1
          rw [hpn]
          exact h_loc_3456 l'
        · show ((C e).pt (some l')).valuation_pow_degree_le_of_total_degree_le ((C e).red (p (S.field_ring_property_of_local_comparison C e (some l')))) = 1
          have hc1 : (C e).m (algebraMap Ω F (algebraMap L Ω l')) ≤ 1 := by
            rw [(h_loc_2340 e).verts.ext () _]
            exact b.valuation_algebra_map_le_one l'
          have := (h_loc_2340 e).verts.red_sub (i := ()) (h_le_8158 e).le hc1
          change (C e).red ((C e).z - _) = (C e).red (C e).z - (C e).red _ at this
          rw [hpn, this, h_loc_559]
          have h2 := (h_loc_2340 e).verts.map_algebra_map_eq_algebra_map_residue () l'
          change (C e).red _ = _ at h2
          rw [h2]
          have h1 := (C e).line.fin l' l'
          rw [if_pos rfl] at h1
          exact h1

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
