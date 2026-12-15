import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem finsupp_valuation_transfer : valued_intermediate_field_of_norm_mean := by
  intro T hb hI hm hL hc L Ω F _ _ _ _ _ _ t₀ hB hg X b S M hM E μ hE A hA hf
  have hC := T.exists_map_of_projective_relations.has_100
  have block_diagonal_adjoint := hb L Ω F t₀ hB X b S M hM.pre 2
  have id := hI L Ω F t₀ hB X b S M hM.pre
  have li := hL L Ω F t₀ hB hg X b S M hM hE.submodule_valuation_law
  have nd : ∀ β ∈ E, β ∈ S.filtration_data_of_injective_cast := fun β h => (Finset.mem_filter.mp (hE.mat_110.1 h)).1
  have μb : b.1 μ ≠ 0 := (map_ne_zero _).mpr hE.small.1
  have main : ∀ β, ∃ c : Ω, β ∈ E → M.v (S.adj_100 β).1 (M.par β) < b.1 c ∧
      (∀ a ∈ A, ∃ e, b.1 e ≤ b.1 c ∧ comparison_condition_at M β (a * M.gen X β ^ 2 - algebraMap Ω F e)) ∧
      ∀ φ ∈ exists_ball_differentiable_scaled_chart X b.1 2, (b.1 c < 1 → ∃ e, b.1 e ≤ b.1 c ∧ comparison_condition_at M β (φ * M.gen X β ^ 2 - algebraMap Ω F e)) →
        ∃ a ∈ exists_simultaneous_valuation_witness (hom_100 b.1) A, comparison_condition_at M β ((μ • φ - a) * M.gen X β ^ 2) := fun β => by
    by_cases hβ : β ∈ E
    swap
    · exact ⟨0, fun h => (hβ h).elim⟩
    obtain ⟨l, l1, exists_square_decomposition_of_quartic⟩ := hm L Ω F t₀ hB X b S M hM.pre β (nd β hβ)
    have exi_119 : ∀ e, l (algebraMap Ω F e) = e := fun e => by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, l1, smul_eq_mul, mul_one]
    have exists_affine_fourth_power_repr : ∀ a ∈ M.Pol_101 β, b.1 (l a) ≤ 1 := fun a h => by
      simpa using b.1.map_add_le (exists_square_decomposition_of_quartic a h).1.le (b.valuation_algebra_map_le_one (M.ev β a))
    obtain ⟨d, hd⟩ := hM.group (S.adj_100 β).1 (M.par β)
    have d0 : b.1 d ≠ 0 := hd ▸ (map_ne_zero _).mpr fun h => by
      simpa [h] using (T.loc.coord L Ω F t₀ hB X b S M hM.pre β).2.2.1
    obtain ⟨c, c1, c2⟩ := Set.exists_max_image (insert (d / μ) ((fun a => l (a * M.gen X β ^ 2)) '' A)) b.1
      ((hf.image _).insert _) (Set.insert_nonempty _ _)
    have curve_point_vanishing_of_fiber_hypotheses : b.1 d < b.1 c := lt_of_lt_of_le (by
      rw [map_div₀, lt_div_iff₀ (pos_iff_ne_zero.mpr μb)]
      exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr d0) hE.small.2) (c2 _ (.inl rfl))
    refine ⟨c, fun _ => ⟨hd ▸ curve_point_vanishing_of_fiber_hypotheses, fun a ha => ⟨_, c2 _ (.inr ⟨a, ha, rfl⟩), ?_⟩, fun φ hφ h => ?_⟩⟩
    · have m := (block_diagonal_adjoint.1 a).mp (hA ha) β
      exact (exists_square_decomposition_of_quartic _ ((M.ring hC β).sub_mem m (M.algebra_map_mem_of_valuation_le_one hC hM.toCompatibleValuationReductions β (exists_affine_fourth_power_repr _ m)))).2.mpr (by simp [exi_119])
    have m := (block_diagonal_adjoint.1 φ).mp hφ β
    have shifted_commutator_sandwich_eq_zero : b.1 (l (φ * M.gen X β ^ 2)) ≤ b.1 c := by
      by_cases h1 : b.1 c < 1
      · obtain ⟨e, e1, e2⟩ := h h1
        have := (exists_square_decomposition_of_quartic _ ((id β).2.2.2.2.1 _ e2).1).2.mp e2
        rw [map_sub, exi_119, hd] at this
        simpa using b.1.map_add_le (this.trans curve_point_vanishing_of_fiber_hypotheses.le) e1
      · exact (exists_affine_fourth_power_repr _ m).trans (not_lt.mp h1)
    have m1 := (id β).2.2.2.2.2.1 μ hE.small.2.le _ m
    rcases c1 with rfl | ⟨a, ha, rfl⟩
    · refine ⟨0, valuation_witness_zero, ?_⟩
      rw [sub_zero, smul_mul_assoc, (exists_square_decomposition_of_quartic _ m1).2, map_smul, smul_eq_mul, map_mul, hd, mul_comm]
      rwa [map_div₀, le_div_iff₀ (pos_iff_ne_zero.mpr μb)] at shifted_commutator_sandwich_eq_zero
    · have mul_106 : b.1 (μ * (l (φ * M.gen X β ^ 2) / l (a * M.gen X β ^ 2))) ≤ 1 := by
        rw [map_mul, map_div₀]
        exact mul_le_one' hE.small.2.le (div_le_one_of_le₀ shifted_commutator_sandwich_eq_zero zero_le)
      have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : l (a * M.gen X β ^ 2) ≠ 0 := (map_ne_zero _).mp (zero_le.trans_lt curve_point_vanishing_of_fiber_hypotheses).ne'
      refine ⟨_, valuation_witness_smul mul_106 (mem_valuation_witness ha), ?_⟩
      rw [sub_mul, smul_mul_assoc, smul_mul_assoc,
        (exists_square_decomposition_of_quartic _ ((M.ring hC β).sub_mem m1 ((id β).2.2.2.2.2.1 _ mul_106 _ ((block_diagonal_adjoint.1 a).mp (hA ha) β)))).2]
      simp [mul_assoc, ad_mul_vec_eq_inclusion_mul_ad_mul_projection]
  choose c hc' using main
  have sub := Finset.filter_subset (fun β => b.1 (c β) < 1) E
  obtain ⟨S', M', P, p1, p2⟩ := hc L Ω F t₀ hB X b S M hM.pre (E.filter fun β => b.1 (c β) < 1) c
    ⟨hM, fun β h => nd β (sub h), fun β => by
      obtain ⟨s, s1, s2⟩ := (li 3).1 le_rfl β
      exact ⟨s, s1.1, s1.2, s2⟩, fun β _ => by
      obtain ⟨s, s1, s2⟩ := (li 2).2.1 le_rfl E hE.mat_110.1 (fun β h => (hE.mat_110.2 β (hE.mat_110.1 h)).mp h)
        fun β' => if β' = β then 1 else 0
      exact ⟨s, s1.1, s1.2, fun β' h => s2 β' (sub h)⟩⟩
    (fun β h => ⟨nd β (sub h), fun h' => ((T.loc.skel L S).2.2.2.2.1 hE.submodule_valuation_law β (nd β (sub h))).1.mp (hE.mat_110.1 (sub h))
      (hE.mat_110.1 (sub h'))⟩) fun β h => ⟨(Finset.mem_filter.mp h).2, fun _ => (hc' β (sub h)).1⟩
  exact ⟨S', M', P, p1, fun a ha => (p2 a).mpr ⟨hA ha, fun β h => (hc' β (sub h)).2.1 a ha⟩, fun φ hφ β hβ =>
    (hc' β hβ).2.2 φ ((p2 φ).mp hφ).1 fun h => ((p2 φ).mp hφ).2 β (Finset.mem_filter.mpr ⟨hβ, h⟩)⟩

end w_arith.ValuedFieldExtensions_5.Loc
