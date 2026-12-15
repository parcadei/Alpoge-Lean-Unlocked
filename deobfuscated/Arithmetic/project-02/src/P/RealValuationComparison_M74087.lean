import P.GradedOperatorExpansion_M36065
import P.ExistsPeriodEndomorphism_M49711

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights

open Module
open scoped NNReal Classical

theorem real_valuation_comparison : restricted_place_condition := by
  intro G K hT L Ω F _ _ _ _ _ _ t hB X b S M hM β hβ h2 eva_108
  have hC := G.has_100
  have hV := hM.toCompatibleValuationReductions
  obtain ⟨f1, f2, -, lie_bracket_matrix_intertwine⟩ := (K.skel L S).2.2.2.1 β hβ h2
  have tt := (lie_bracket_matrix_intertwine _ (S.adjoint_mem_iff.mpr f1)).mpr (.inr rfl)
  unfold AnalyticLocalSection.value_direct_sum_ge_log_card
  generalize S.nonproportional_of_distinct_unit_residues β = φ at *
  obtain ⟨c₁, rational_representation_exists, -, e1⟩ := (hM.par β).2.2 hβ
  obtain ⟨c₂, h_loc_21176, -, e2⟩ := (hM.par φ).2.2 f1
  have half_support_integral : ∀ γ, M.v γ.1 (M.par γ) = 1 := fun γ => (K.coord L Ω F t hB X b S M hM γ).2.2.1
  have nz : ∀ γ, M.par γ ≠ 0 := fun γ h => by simpa [h] using half_support_integral γ
  have paired_coordinate_map_2 : ∀ γ c, M.par γ * M.par (S.adj_100 γ) = algebraMap Ω F c →
      M.v (S.adj_100 γ).1 (M.par γ) = b.1 c ∧ M.v γ.1 (M.par (S.adj_100 γ)) = b.1 c := fun γ c h =>
    ⟨by rw [← hV.ext (S.adj_100 γ).1, ← h, map_mul, half_support_integral, mul_one], by rw [← hV.ext γ.1, ← h, map_mul, half_support_integral, one_mul]⟩
  have def_101 := S.other β (S.mem_moved_set_iff_1.mp hβ)
  have ist_100 := S.other φ (S.mem_moved_set_iff_1.mp f1)
  let s : S.ι → Ω := fun i => if i = β.1 then 1 else if i = (S.adj_100 β).1 then c₁⁻¹ else (c₁ * c₂)⁻¹
  have s0 : ∀ i, s i ≠ 0 := fun i => by
    simp only [s]
    split_ifs
    exacts [one_ne_zero, inv_ne_zero rational_representation_exists, inv_ne_zero (mul_ne_zero rational_representation_exists h_loc_21176)]
  have s1 : s β.1 = 1 := if_pos rfl
  have s2 : s (S.adj_100 β).1 = c₁⁻¹ := (if_neg def_101).trans (if_pos rfl)
  have mul_vec_eq_zero_of_det_ne_zero : s (S.adj_100 φ).1 = c₁⁻¹ := tt ▸ s2
  have determinant_product_equations_of_pos : s φ.1 = (c₁ * c₂)⁻¹ := (if_neg eva_108).trans (if_neg (tt ▸ ist_100.symm))
  have a1 : M.v β.1 (M.par β)⁻¹ = b.1 (s β.1) := by rw [s1, map_inv₀, half_support_integral, inv_one, map_one]
  have a2 : M.v (S.adj_100 β).1 (M.par β)⁻¹ = b.1 (s (S.adj_100 β).1) := by rw [s2, map_inv₀, map_inv₀, (paired_coordinate_map_2 β _ e1).1]
  have a3 : M.v (S.adj_100 φ).1 (c₁ • M.par (S.adj_100 φ))⁻¹ = b.1 (s (S.adj_100 φ).1) := by
    rw [mul_vec_eq_zero_of_det_ne_zero, map_inv₀, map_inv₀, hV.valuation_smul, half_support_integral, mul_one]
  have le_one_sub_inv_mul : M.v φ.1 (c₁ • M.par (S.adj_100 φ))⁻¹ = b.1 (s φ.1) := by
    rw [determinant_product_equations_of_pos, map_inv₀, map_inv₀, hV.valuation_smul, (paired_coordinate_map_2 φ _ e2).2, map_mul]
  have ex : ∀ γ ∈ S.filtration_data_of_injective_cast, ∃ g : F, (M.v γ.1 g = b.1 (s γ.1) ∧ M.v (S.adj_100 γ).1 g = b.1 (s (S.adj_100 γ).1)) ∧
      (γ = β ∨ γ = S.adj_100 β → g = (M.par β)⁻¹) ∧ (γ = φ ∨ γ = S.adj_100 φ → g = (c₁ • M.par (S.adj_100 φ))⁻¹) := by
    intro γ hγ
    by_cases p1 : γ = β ∨ γ = S.adj_100 β
    · refine ⟨_, ?_, fun _ => rfl, fun p2 => False.elim ?_⟩
      · rcases p1 with rfl | rfl
        exacts [⟨a1, a2⟩, ⟨a2, by rwa [S.pointwise_refl_eq_1]⟩]
      · rcases p1 with rfl | rfl <;> rcases p2 with h | h
        exacts [f2 h.symm, def_101 (tt.symm.trans (congrArg _ h.symm)), ist_100 (tt.trans (congrArg _ h)),
          f2 (S.adjoint_relation_injective_1 h).symm]
    by_cases p2 : γ = φ ∨ γ = S.adj_100 φ
    · refine ⟨_, ?_, fun h => (p1 h).elim, fun _ => rfl⟩
      rcases p2 with rfl | rfl
      exacts [⟨le_one_sub_inv_mul, a3⟩, ⟨a3, by rwa [S.pointwise_refl_eq_1]⟩]
    · obtain ⟨g, hg⟩ := (hT L Ω F t hB X b S M hM γ hγ).2 _ _ (s0 γ.1) (s0 (S.adj_100 γ).1)
      exact ⟨g, hg, fun h => (p1 h).elim, fun h => (p2 h).elim⟩
  choose! g g1 g2 lift_compatibility_of_intertwining using ex
  obtain ⟨r, -, r1, -⟩ := exists_involution_transversal S.adj_100 S.filtration_data_of_injective_cast (fun _ => S.adjoint_mem_iff.mpr) (fun γ _ => S.pointwise_refl_eq_1 γ)
    (fun _ => S.mem_moved_set_iff_1.mp) (fun _ => True) fun _ _ => .inl trivial
  let H : S.monodromy_comparison_condition → F := fun γ => if γ ∈ r then g γ else g (S.adj_100 γ)
  have H0 : ∀ γ ∈ S.filtration_data_of_injective_cast, H (S.adj_100 γ) = H γ ∧ M.v γ.1 (H γ) = b.1 (s γ.1) := fun γ hγ => by
    by_cases h : γ ∈ r
    · simp only [H, if_pos h, if_neg ((r1 γ hγ).mp h), S.pointwise_refl_eq_1]
      exact ⟨trivial, (g1 γ hγ).1⟩
    · simp only [H, if_neg h, if_pos (not_not.mp ((r1 γ hγ).not.mp h))]
      exact ⟨trivial, by simpa only [S.pointwise_refl_eq_1] using (g1 _ (S.adjoint_mem_iff.mpr hγ)).2⟩
  have H1 : H β = (M.par β)⁻¹ := by
    simp only [H, g2 β hβ (.inl rfl), g2 _ (S.adjoint_mem_iff.mpr hβ) (.inr rfl), ite_self]
  have H2 : H φ = (c₁ • M.par (S.adj_100 φ))⁻¹ := by
    simp only [H, lift_compatibility_of_intertwining φ f1 (.inl rfl), lift_compatibility_of_intertwining _ (S.adjoint_mem_iff.mpr f1) (.inr rfl), ite_self]
  have inv : ∀ γ : S.monodromy_comparison_condition, γ.2.valuation_pow_degree_le_of_total_degree_le (M.red γ.1 (M.par γ)⁻¹) = -1 := fun γ => by
    rw [hV.red_inv_of_valuation_one (half_support_integral γ), γ.2.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 ((hV.valuation_eq_one_iff_red_ne_zero (half_support_integral γ).le).mp (half_support_integral γ)), (hM.par γ).2.1]
  have cF : algebraMap Ω F c₁ ≠ 0 := (map_ne_zero _).mpr rational_representation_exists
  refine ⟨s, H, s0, s1, ?_, H0, fun x => ⟨fun hx => ?_, fun hx => ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [determinant_product_equations_of_pos, map_inv₀, val_102, map_mul, val_131 ((map_ne_zero _).mpr rational_representation_exists) ((map_ne_zero _).mpr h_loc_21176), AnalyticLocalSection.sum_nat_abs_coeff_le,
      AnalyticLocalSection.sum_nat_abs_coeff_le, (paired_coordinate_map_2 β _ e1).1, (paired_coordinate_map_2 φ _ e2).1]
  · rw [H1, x.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 (nz β), (K.clear L Ω F t hB X b S M hM β).2.1 hβ x hx, neg_zero]
  · rw [H2, x.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 (smul_ne_zero rational_representation_exists (nz _)), Algebra.smul_def,
      x.valuation_mul_constant hC.intermediate_field_polynomial_condition_holds_6 hC.field_algebra_condition rational_representation_exists,
      (K.clear L Ω F t hB X b S M hM _).2.1 (S.adjoint_mem_iff.mpr f1) x (M.over_transform_iff.mpr hx), neg_zero]
  · rw [AnalyticLocalSection.disjoint_average_norm_dist_bounds, s1, H1, inv_one, one_smul, inv]
  · rw [AnalyticLocalSection.disjoint_average_norm_dist_bounds, s2, (H0 β hβ).1, H1, inv_inv, Algebra.smul_def, ← e1, mul_comm, inv_mul_cancel_left₀ (nz β),
      (hM.par _).2.1]
  · rw [AnalyticLocalSection.disjoint_average_norm_dist_bounds, mul_vec_eq_zero_of_det_ne_zero, (H0 φ f1).1, H2, inv_inv, smul_inv₀, smul_inv_smul₀ rational_representation_exists, inv]
  · rw [AnalyticLocalSection.disjoint_average_norm_dist_bounds, determinant_product_equations_of_pos, H2, inv_inv, smul_inv₀, mul_comm, mul_smul, smul_inv_smul₀ rational_representation_exists, Algebra.smul_def, ← e2,
      mul_inv_cancel_right₀ (nz _), (hM.par _).2.1]

end w_arith.IntermediateFieldIndependence_2.FiniteValuationWeights
