import P.PolynomialParameterBoundOfPowLe_M82316

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem polynomial_place_transfer : valued_extension_requirement := by
  intro hC h_mem_1697 h_loc_4808 hRK hDA hNO h_loc_86 h_loc_3699
  intro L Ω F _ _ _ _ _ _ b S V hb hV
  intro f X hN h_le_1422
  have hK : V.NormalLevelSubgroup b := hRK L Ω F b S V hb hV
  obtain ⟨sp, h_loc_18476, nonvanishing_on_closed_ball_of_frequently, center_eq_comap_1⟩ := h_loc_3699 L Ω F b S V hb hV f hN
  obtain ⟨h_loc_18314, -, -⟩ := hNO L Ω F b S V hb hV f hN
  have h_loc_17319 : ∀ β : S.monodromy_comparison_condition, (fun x => sp x = S.adj_100 β ∨ sp x = S.adj_100 (S.adj_100 β)) =
      fun x => sp x = β ∨ sp x = S.adj_100 β := fun β => by
    funext x
    rw [S.pointwise_refl_eq_1]
    exact propext or_comm
  have ind_103 : ∀ β ∈ S.filtration_data_of_injective_cast, S.adj_100 β ≠ β := by
    intro β hβ
    unfold FiniteFieldFamily.filtration_data_of_injective_cast at hβ
    rw [Set.Finite.mem_toFinset] at hβ
    exact hβ
  have h_mem_1822 : ∀ β ∈ S.filtration_data_of_injective_cast, S.adj_100 β ∈ S.filtration_data_of_injective_cast := by
    intro β hβ
    unfold FiniteFieldFamily.filtration_data_of_injective_cast
    rw [Set.Finite.mem_toFinset]
    show S.adj_100 (S.adj_100 β) ≠ S.adj_100 β
    rw [S.pointwise_refl_eq_1]
    exact fun h => ind_103 β hβ h.symm
  have to_homogeneous_elimination_data : ∀ β ∈ S.filtration_data_of_injective_cast, ∃ x ∈ V.Loc β (fun x => sp x = β ∨ sp x = S.adj_100 β),
      ∃ y ∈ V.Loc β (fun x => sp x = β ∨ sp x = S.adj_100 β), β.2.valuation_pow_degree_le_of_total_degree_le (V.red β.1 x) = 1 ∧
      (S.adj_100 β).2.valuation_pow_degree_le_of_total_degree_le (V.red (S.adj_100 β).1 y) = 1 ∧ ∃ c, c ≠ 0 ∧ b c < 1 ∧ x * y = algebraMap Ω F c := by
    intro β hβ
    obtain ⟨t, ht⟩ := h_le_1422 β hβ
    have hC' : (fun x => sp x = β ∨ sp x = S.adj_100 β) = V.SubspaceDivisorData b f β := funext fun x => propext (nonvanishing_on_closed_ball_of_frequently β hβ x)
    have hg2 : V.Germ b (S.adj_100 β) (fun x => sp x = β ∨ sp x = S.adj_100 β) := by
      rw [← h_loc_17319 β]
      exact h_loc_18476 (S.adj_100 β)
    exact h_loc_86 L Ω F b S V hb hV β hβ _ t (h_loc_18476 β) hg2 (by rw [hC']; exact ht)
  have hlift : ∀ β : S.monodromy_comparison_condition, ∃ a ∈ V.Loc β (fun x => sp x = β ∨ sp x = S.adj_100 β),
      β.2.valuation_pow_degree_le_of_total_degree_le (V.red β.1 a) = 1 := by
    intro β
    have hp := β.2.rec_101 hC.algebraic_extension_condition_3
    obtain ⟨a, ha, hr, -⟩ := (h_loc_18476 β).lift β.2.exists_bounded_homogeneous_reduction (Or.inr (by rw [hp]; norm_num))
    exact ⟨a, ha, by rw [hr]; exact hp⟩
  choose P hP1 hP2 using hlift
  choose! base_point_free_map_condition hX1 transform_point h_le_6454 hX2 h_le_5311 hc using to_homogeneous_elimination_data
  let o := Fintype.equivFin S.ι
  obtain ⟨par, hpd⟩ : ∃ par : S.monodromy_comparison_condition → F, ∀ β, par β = if β ∈ S.filtration_data_of_injective_cast then
      (if o β.1 < o (S.adj_100 β).1 then base_point_free_map_condition β else transform_point (S.adj_100 β)) else P β := ⟨_, fun _ => rfl⟩
  refine ⟨sp, par,
    { toCompatibleValuationReductions := hV
      group := fun i a => (hK.valuation_condition_9 i).2 a
      aev_100 := ?_
      exists_strip_exp_power := fun β => (h_loc_18476 β).exists_strip_exp_power
      value := fun β a ha => (h_loc_18476 β).value a ha
      lift := fun β y hy => (h_loc_18476 β).lift y hy
      slope := ?_
      par := ?_
      centre := center_eq_comap_1
      count := h_loc_18314
      dim := hDA L Ω F b S V hb hV }⟩
  · intro i a h1 h2 g
    have hz := hK.integral_valuation_presentation i
    have hnc := ((h_mem_1697 L Ω F b hb (V.v i) (V.z i)).2 hz).2.2.1
    exact h_loc_4808 L Ω F b hb (V.v i) (V.z i) a hz (hC.divisor_degree_1 Ω F (V.z i) hnc).1 h1 h2 g
  · intro β a c c' h1 h2
    have ha : a ≠ 0 := by
      rintro rfl
      simp at h1
    refine Eq.trans ((h_loc_18476 β).slope a ha) ?_
    dsimp only
    rw [hK.eq_dehomogenization_of_homogeneous_iff β a c h1]
    split_ifs with hβ
    · rw [hK.eq_dehomogenization_of_homogeneous_iff (S.adj_100 β) a c' h2]
    · rfl
  · intro β
    dsimp only
    by_cases hβ : β ∈ S.filtration_data_of_injective_cast
    · have hβ' := h_mem_1822 β hβ
      have eva_108 : β.1 ≠ (S.adj_100 β).1 := (S.other β (ind_103 β hβ)).symm
      have hne' : o β.1 ≠ o (S.adj_100 β).1 := fun h => eva_108 (o.injective h)
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have e1 : par β = base_point_free_map_condition β := by rw [hpd, if_pos hβ, if_pos hlt]
        have e2 : par (S.adj_100 β) = transform_point β := by
          rw [hpd, if_pos hβ', S.pointwise_refl_eq_1,  if_neg (not_lt.2 hlt.le)]
        obtain ⟨c, hc0, hc1, hxy⟩ := hc    β hβ
        refine ⟨?_, ?_, fun _ => ⟨c, hc0,  hc1, ?_⟩⟩
        · rw [e1]
          exact hX1 β hβ
        · rw [e1]
          exact hX2 β hβ
        · rw [e1, e2]
          exact hxy
      · have e1 : par β = transform_point (S.adj_100 β) := by rw [hpd, if_pos hβ, if_neg (not_lt.2 hlt.le)]
        have e2 : par (S.adj_100 β) = base_point_free_map_condition (S.adj_100 β) := by
          rw [hpd, if_pos hβ', S.pointwise_refl_eq_1, if_pos       hlt]
        obtain ⟨c, hc0, hc1, hxy⟩ := hc (S.adj_100     β) hβ'
        refine ⟨?_, ?_, fun _ => ⟨c, hc0, hc1,         ?_⟩⟩
        · rw [e1]
          have h := h_le_6454 (S.adj_100 β) hβ'
          rw [h_loc_17319 β, localization_adjoint_eq] at h
          exact h
        · rw [e1]
          have h := h_le_5311 (S.adj_100 β) hβ'
          rw [S.pointwise_refl_eq_1] at h
          exact h
        · rw [e1, e2, mul_comm]
          exact hxy
    · have e1 : par β = P β := by rw [hpd, if_neg hβ]
      refine ⟨?_, ?_, fun h => absurd h hβ⟩
      · rw [e1]
        exact hP1 β
      · rw [e1]
        exact hP2 β

end w_arith.IntermediateFieldIndependence_2.TranscendentalPlaceData
