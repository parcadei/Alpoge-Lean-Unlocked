import P.PolynomialParameterBoundOfPowLe_M82316

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem arithmetic_scheme_condition_holds_1 : separated_basis_arithmetic_scheme_condition := by
  intro hC intermediate_field_matrix_2 hCe h_loc_189 hNO h_loc_23519 h_finite_128 h_arg_10664
  intro L Ω F _ _ _ _ _ _ b S V hb hV f hN
  have hf := hN.full
  have hCK : V.IntegralValuationGenerator b f := intermediate_field_matrix_2 L Ω F b S V hb hV f hf
  obtain ⟨l, hN'⟩ := h_finite_128 L Ω F b S V hb hV f hN
  obtain ⟨hf', h_loc_386, -⟩ := h_loc_189 L Ω F b S V hb hV f l hf
  obtain ⟨u, hu⟩ : ∃ u : Ω, u = algebraMap L Ω l := ⟨_, rfl⟩
  have hcst : algebraic_relation_of_cofinite_specializations Ω l = algebraMap Ω F u := by rw [hu]
  set g : F := (f - algebraic_relation_of_cofinite_specializations Ω l)⁻¹ with hg
  have h_loc_8154 : V.IntegralValuationGenerator b g := intermediate_field_matrix_2 L Ω F b S V hb hV g hf'
  have hbu : b u ≤ 1 := by
    rw [hu]
    exact hb.pol_103 l
  have eq_zero_of_rat_mul_integral : f ≠ 0 := fun h => hCK.valuation_section_criterion 0 (by simp [h])
  have h_ne_zero_458 : f - algebraMap Ω F u ≠ 0 := fun h => hCK.valuation_section_criterion u (sub_eq_zero.1 h)
  have h_loc_16209 : g * (f - algebraMap Ω F u) = 1 := by rw [hg, hcst, inv_mul_cancel₀ h_ne_zero_458]
  have h_loc_19299 : ∀ β, β ∉ S.filtration_data_of_injective_cast → S.adj_100 β = β := by
    intro β hβ
    by_contra h
    apply hβ
    unfold FiniteFieldFamily.filtration_data_of_injective_cast
    rw [Set.Finite.mem_toFinset]
    exact h
  have h_loc_1676 : ∀ {h : F}, V.TranscendentalPlaceData b h → ∀ β, V.EquivariantDomainMap h β → V.ReciprocalAffineCharts Ω h β (S.adj_100 β) := by
    intro h hlo_162 β hr
    by_cases hβ : β ∈ S.filtration_data_of_injective_cast
    · exact hlo_162.glue β hβ
    · rw [h_loc_19299 β hβ]
      exact reciprocal_charts_of_equivariant_map V hr
  have hr1 : ∀ x : Place_1 Ω F, x.finrank_le_sum_local_contributions 0 f → b (x.val f) ≤ 1 → x.finrank_le_sum_local_contributions 0 g → 1 ≤ b (x.val g) := by
    intro x hx1 hx2 hx3
    have hfr : x.finrank_le_sum_local_contributions 0 (f - algebraMap Ω F u) :=
      x.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hx1 (x.constant_regular_at_place hC.field_algebra_condition u)
    have hv1 : x.val (f - algebraMap Ω F u) = x.val f - u := by
      apply x.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31
      have e : f - algebraMap Ω F u - algebraMap Ω F (x.val f - u) = f - algebraMap Ω F (x.val f) := by
        rw [map_sub]
        ring
      rw [e]
      exact x.sub_residue_mem_next hC.field_extension_condition_31 hx1
    have polynomial_span_condition_holds : x.val g * (x.val f - u) = 1 := by
      rw [← hv1, ← x.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 hx3 hfr, h_loc_16209,
        ← map_one (algebraMap Ω F), x.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31]
    have h_le_6051 : b (x.val g) * b (x.val f - u) = 1 := by rw [← map_mul, polynomial_span_condition_holds, map_one]
    have h_le_755 : b (x.val f - u) ≤ 1 := b.map_sub_le hx2 hbu
    by_contra h
    rw [not_le] at h
    have h5 : b (x.val g) * b (x.val f - u) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left h_le_755 (by positivity)) (by rwa [mul_one])
    rw [h_le_6051] at h5
    exact lt_irrefl _ h5
  have rea_104 : ∀ x : Place_1 Ω F, ¬(x.finrank_le_sum_local_contributions 0 f ∧ b (x.val f) ≤ 1) → x.finrank_le_sum_local_contributions 0 g ∧ b (x.val g) < 1 := by
    intro x hx
    by_cases hx1 : x.finrank_le_sum_local_contributions 0 f
    · have hx2 : 1 < b (x.val f) := not_le.1 (fun h => hx ⟨hx1, h⟩)
      have hvu : b (x.val f - u) = b (x.val f) := b.map_sub_eq_of_lt_left (lt_of_le_of_lt hbu hx2)
      have hv1 : x.val (f - algebraMap Ω F u) = x.val f - u := by
        apply x.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31
        have e : f - algebraMap Ω F u - algebraMap Ω F (x.val f - u) = f - algebraMap Ω F (x.val f) := by
          rw [map_sub]
          ring
        rw [e]
        exact x.sub_residue_mem_next hC.field_extension_condition_31 hx1
      have h_ne_zero_545 : x.val f - u ≠ 0 := by
        intro h
        rw [h, map_zero] at hvu
        rw [← hvu] at hx2
        exact absurd hx2 (not_lt.2 zero_le_one)
      have hfr : x.finrank_le_sum_local_contributions 0 (f - algebraMap Ω F u) :=
        x.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hx1 (x.constant_regular_at_place hC.field_algebra_condition u)
      have h_loc_11950 : x.valuation_pow_degree_le_of_total_degree_le (f - algebraMap Ω F u) = 0 := by
        rcases hfr with h | h
        · exact absurd h h_ne_zero_458
        · by_contra eva_108
          have h1 : x.finrank_le_sum_local_contributions 1 (f - algebraMap Ω F u - algebraMap Ω F 0) := by
            rw [map_zero, sub_zero]
            right
            omega
          exact h_ne_zero_545 (hv1 ▸ x.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 h1)
      have hgr : x.finrank_le_sum_local_contributions 0 g := by
        right
        rw [hg, hcst, x.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 h_ne_zero_458, h_loc_11950]
        omega
      refine ⟨hgr, ?_⟩
      have polynomial_span_condition_holds : x.val g * (x.val f - u) = 1 := by
        rw [← hv1, ← x.residue_congr_mul hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 hgr hfr, h_loc_16209,
          ← map_one (algebraMap Ω F), x.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31]
      have h_le_6051 : b (x.val g) * b (x.val f) = 1 := by rw [← hvu, ← map_mul, polynomial_span_condition_holds, map_one]
      by_contra h
      rw [not_lt] at h
      have h5 : b (x.val f) ≤ b (x.val g) * b (x.val f) := le_mul_of_one_le_left (by positivity) h
      rw [h_le_6051] at h5
      exact absurd hx2 (not_lt.2 h5)
    · have h_loc_3325 := not_or.1 hx1
      have hneg : x.valuation_pow_degree_le_of_total_degree_le f < 0 := by
        have h := h_loc_3325.2
        omega
      have h_loc_11950 : x.valuation_pow_degree_le_of_total_degree_le (f - algebraMap Ω F u) = x.valuation_pow_degree_le_of_total_degree_le f := by
        have h1 : x.finrank_le_sum_local_contributions (x.valuation_pow_degree_le_of_total_degree_le f) (f - algebraMap Ω F u) :=
          x.local_bound_sub hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 (Or.inr le_rfl) (x.place_order_antitone hneg.le (x.constant_regular_at_place hC.field_algebra_condition u))
        rcases h1 with h | h
        · exact absurd h h_ne_zero_458
        · refine le_antisymm ?_ h
          by_contra hlt
          rw [not_le] at hlt
          have h2 : x.finrank_le_sum_local_contributions (x.valuation_pow_degree_le_of_total_degree_le f + 1) ((f - algebraMap Ω F u) + algebraMap Ω F u) :=
            hC.to_add_valuation_1 Ω F x _ _ _ (Or.inr (by omega)) (x.place_order_antitone (by omega) (x.constant_regular_at_place hC.field_algebra_condition u))
          rw [sub_add_cancel] at h2
          rcases h2 with h2 | h2
          · exact eq_zero_of_rat_mul_integral h2
          · omega
      have hgp : 1 ≤ x.valuation_pow_degree_le_of_total_degree_le g := by
        rw [hg, hcst, x.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 h_ne_zero_458, h_loc_11950]
        omega
      refine ⟨Or.inr (by omega), ?_⟩
      have wed_100 : x.val g = 0 := x.transfer_of_surjective_reindexing hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31
        (by rw [map_zero, sub_zero]; exact Or.inr hgp)
      rw [wed_100, map_zero]
      exact zero_lt_one
  haveI : Nonempty S.monodromy_comparison_condition := by
    obtain ⟨i⟩ := S.pos
    haveI := hC.algebraic_field_condition_1 L (S.K i)
    obtain ⟨P⟩ := (inferInstance : Nonempty (Place_1 L (S.K i)))
    exact ⟨⟨i, P⟩⟩
  obtain ⟨sp, h_arg_12376⟩ : ∃ sp : Place_1 Ω F → S.monodromy_comparison_condition, ∀ x, sp x = if x.finrank_le_sum_local_contributions 0 f ∧ b (x.val f) ≤ 1 then
      Classical.epsilon (fun β => V.SubspaceDivisorData b f β x) else Classical.epsilon (fun β => V.SubspaceDivisorData b g β x) :=
    ⟨_, fun _ => rfl⟩
  have h_loc_5017 := hCe L Ω F b S V hb hV f hf
  have h_loc_9728 := hCe L Ω F b S V hb hV g hf'
  have h_le_2303 : ∀ x, x.finrank_le_sum_local_contributions 0 f → b (x.val f) ≤ 1 → V.SubspaceDivisorData b f (sp x) x := by
    intro x h1 h2
    rw [h_arg_12376, if_pos ⟨h1, h2⟩]
    exact Classical.epsilon_spec (h_loc_5017.1 x h1 h2)
  have h_loc_4963 : ∀ x, ¬(x.finrank_le_sum_local_contributions 0 f ∧ b (x.val f) ≤ 1) → V.SubspaceDivisorData b g (sp x) x := by
    intro x h
    rw [h_arg_12376, if_neg h]
    obtain ⟨h1, h2⟩ := rea_104 x h
    exact Classical.epsilon_spec (h_loc_9728.1 x h1 h2.le)
  have h_loc_5497 : ∀ γ x, ¬(x.finrank_le_sum_local_contributions 0 f ∧ b (x.val f) ≤ 1) → V.SubspaceDivisorData b g γ x → V.ev γ g = 0 := by
    intro γ x hx hc
    have h1 := hc.2.2 g h_loc_8154.self
    have h2 : b (x.val g - algebraMap L Ω 0) < 1 := by
      rw [map_zero, sub_zero]
      exact (rea_104 x hx).2
    exact hb.eq_of_square_corner_bounds h1 h2
  obtain ⟨-, -, h_arg_10079⟩ := hNO L Ω F b S V hb hV f hN
  obtain ⟨-, -, h_arg_2595⟩ := hNO L Ω F b S V hb hV g hN'
  have hA1 : ∀ β, V.EquivariantDomainMap f β → ∀ x, (sp x = β ∨ sp x = S.adj_100 β) ↔ V.SubspaceDivisorData b f β x := by
    intro β hr x
    constructor
    · intro hs
      by_cases hx : x.finrank_le_sum_local_contributions 0 f ∧ b (x.val f) ≤ 1
      · have hc := h_le_2303 x hx.1 hx.2
        rcases hs with h | h
        · rw [h] at hc
          exact hc
        · rw [h] at hc
          exact (hCK.saturation_of_divisor_data _ _ x hc).2 (reciprocal_affine_charts_symm (h_loc_1676 hN β hr))
      · exfalso
        have hc := h_loc_4963 x hx
        have h_loc_21209 : V.EquivariantDomainMap f (sp x) := by
          rcases hs with h | h
          · rw [h]
            exact hr
          · rw [h]
            exact (h_loc_1676 hN β hr).2.1
        exact ((h_loc_386 (sp x)).2.2 ⟨hc.1, h_loc_5497 _ x hx hc⟩) h_loc_21209
    · intro hc
      have hx1 : x.finrank_le_sum_local_contributions 0 f := hc.2.1
      have hx2 : b (x.val f) ≤ 1 := hb.dir_103 (hc.2.2 f hCK.self)
      exact (h_arg_10079 β (sp x) hr).1 ((hCK.saturation_of_divisor_data β (sp x) x hc).1 (h_le_2303 x hx1 hx2))
  have hA2 : ∀ β, ¬V.EquivariantDomainMap f β → ∀ x, (sp x = β ∨ sp x = S.adj_100 β) ↔ V.SubspaceDivisorData b g β x := by
    intro β hr x
    have hr' : V.EquivariantDomainMap g β := ((h_loc_386 β).2.1 hr).1
    have exi_115 : V.ev β g = 0 := ((h_loc_386 β).2.1 hr).2
    constructor
    · intro hs
      by_cases hx : x.finrank_le_sum_local_contributions 0 f ∧ b (x.val f) ≤ 1
      · exfalso
        have hc := h_le_2303 x hx.1 hx.2
        rcases hs with h | h
        · rw [h] at hc
          exact hr hc.1
        · rw [h] at hc
          have h2 := (h_loc_1676 hN _ hc.1).2.1
          rw [S.pointwise_refl_eq_1] at h2
          exact hr h2
      · have hc := h_loc_4963 x hx
        rcases hs with h | h
        · rw [h] at hc
          exact hc
        · rw [h] at hc
          exact (h_loc_8154.saturation_of_divisor_data _ _ x hc).2 (reciprocal_affine_charts_symm (h_loc_1676 hN' β hr'))
    · intro hc
      have hx : ¬(x.finrank_le_sum_local_contributions 0 f ∧ b (x.val f) ≤ 1) := by
        rintro ⟨h1, h2⟩
        have h3 := hr1 x h1 h2 hc.2.1
        have h4 := hc.2.2 g h_loc_8154.self
        rw [exi_115, map_zero, sub_zero] at h4
        exact absurd h3 (not_le.2 h4)
      exact (h_arg_2595 β (sp x) hr').1 ((h_loc_8154.saturation_of_divisor_data β (sp x) x hc).1 (h_loc_4963 x hx))
  have number_field_polynomial_4 : ∀ β, V.EquivariantDomainMap f β → (fun x => sp x = β ∨ sp x = S.adj_100 β) = V.SubspaceDivisorData b f β :=
    fun β hr => funext fun x => propext (hA1 β hr x)
  have double_block_equiv_1 : ∀ β, ¬V.EquivariantDomainMap f β → (fun x => sp x = β ∨ sp x = S.adj_100 β) = V.SubspaceDivisorData b g β :=
    fun β hr => funext fun x => propext (hA2 β hr x)
  refine ⟨sp, fun β => ?_, fun β hβ x => hA1 β (hN.glue β hβ).1 x, fun w hw => ?_⟩
  · by_cases hr : V.EquivariantDomainMap f β
    · rw [number_field_polynomial_4 β hr]
      exact h_loc_23519 L Ω F b S V hb hV f β hN hr
    · rw [double_block_equiv_1 β hr]
      exact h_loc_23519 L Ω F b S V hb hV g β hN' ((h_loc_386 β).2.1 hr).1
  · by_cases hwf : w f ≤ 1
    · obtain ⟨β, hr, -, hloc⟩ := h_arg_10664 L Ω F b S V hb hV f w hN hw hwf
      exact ⟨β, by rw [number_field_polynomial_4 β hr]; exact hloc⟩
    · have hwu : w (algebraMap Ω F u) ≤ 1 := by
        rw [hw]
        exact hbu
      have h_lt_1227 : 1 < w f := not_le.1 hwf
      have h_loc_7995 : w g < 1 := by
        rw [hg, hcst, map_inv₀, w.map_sub_eq_of_lt_left (lt_of_le_of_lt hwu h_lt_1227)]
        exact inv_lt_one_of_one_lt₀ h_lt_1227
      obtain ⟨β, hr, exi_115, hloc⟩ := h_arg_10664 L Ω F b S V hb hV g w hN' hw h_loc_7995.le
      have hnr : ¬V.EquivariantDomainMap f β := (h_loc_386 β).2.2 ⟨hr, exi_115 h_loc_7995⟩
      exact ⟨β, by rw [double_block_equiv_1 β hnr]; exact hloc⟩

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
