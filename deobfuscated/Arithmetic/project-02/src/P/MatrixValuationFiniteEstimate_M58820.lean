import P.RationalUltrascale_M62789

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Loc

open Module IntermediateFieldIndependence_2 Val
open scoped NNReal Classical

theorem matrix_valuation_finite_estimate : matrix_integrality_hypothesis := by
  intro T L Ω F _ _ _ _ _ _ t hB X b S M hM hS μ mu_ne_zero μ1 hμ
  have sk := T.loc.skel L S
  have en : ∀ {β}, β ∈ S.level_seven_fiber_relations ↔ β ∈ S.filtration_data_of_injective_cast ∧ 0 < S.d β.1 := Finset.mem_filter
  have fa : ∀ β ∈ S.level_seven_fiber_relations, S.val (S.adj_100 β).1 = 2 ∧ S.nonproportional_of_distinct_unit_residues β ∈ S.level_seven_fiber_relations := fun β h => (sk.2.2.2.2.1 hS β (en.1 h).1).2 h
  have fb := fun β h => sk.2.2.2.1 β (en.1 h).1 (fa β h).1
  have d0 : ∀ β ∈ S.level_seven_fiber_relations, S.d (S.adj_100 β).1 = 0 := fun β h =>
    (hS.2 _ (S.adjoint_mem_iff.mpr (en.1 h).1)).mpr (by rw [S.pointwise_refl_eq_1]; exact (en.1 h).2)
  have ne : ∀ β ∈ S.level_seven_fiber_relations, S.adj_100 β ∉ S.level_seven_fiber_relations := fun β h h' => by
    have := (en.1 h').2
    rw [d0 β h] at this
    exact lt_irrefl _ this
  obtain ⟨E, decode_assignment, E2, -, -⟩ := exists_involution_transversal S.nonproportional_of_distinct_unit_residues S.level_seven_fiber_relations (fun β h => (fa β h).2) (fun β h => (fb β h).2.2.1)
    (fun β h => (fb β h).2.1) (fun _ => True) fun _ _ => .inl trivial
  have hE : S.admissible_finite_set E := fun β h => ⟨(en.1 (decode_assignment h)).1, fun h' => ne β (decode_assignment h) (decode_assignment h')⟩
  have μb : b.1 μ ≠ 0 := (map_ne_zero _).mpr mu_ne_zero
  have mid : ∀ β ∈ E, M.AdjointInvariantProjector b.1 β μ := fun β h => ⟨μ1, fun hn => by
    have x1 := (T.loc.coord L Ω F t hB X b S M hM β).2.2.1
    have x0 : M.v (S.adj_100 β).1 (M.par β) ≠ 0 := (map_ne_zero _).mpr fun h => by simp [h] at x1
    exact not_le.mp fun h' => (hμ β hn).not_ge ((multiplier_le_iff x0 μb).mpr h')⟩
  obtain ⟨S₁, M₁, e, new, h₁, R, hm⟩ := T.exists_map_of_projective_relations.insert L Ω F t hB X b S M hM E (fun _ => μ) hE mid
  obtain ⟨r1, -, r2⟩ := T.exists_map_of_projective_relations.refined L Ω F S S₁ M M₁ e E new hE R
  have s1 := T.loc.skel L S₁
  let U : Set S₁.ι := e.ι '' {i | S.d i = 0}
  have dedekind_valuation_condition_1 : ∀ β : S.monodromy_comparison_condition, (e.up β).1 ∈ U ↔ S.d β.1 = 0 := fun β => by
    rw [e.fst]
    exact e.ι.injective.mem_set_image
  have matrix_inv_and_det_derivative_formulas : ∀ β ∈ E, new β ∉ U := fun β h ⟨i, _, hi⟩ => (R.scaled_box_comparison β h).1 i hi
  have exists_continuous_polynomial_divided_difference : ∀ β : S.monodromy_comparison_condition, S₁.d (e.up β).1 = S.d β.1 := fun β => by rw [e.fst, r1]
  have complex_submonoid : ∀ β ∈ S.level_seven_fiber_relations, (e.up β).1 ∉ U := fun β h h' => (en.1 h).2.ne' ((dedekind_valuation_condition_1 β).1 h')
  have shifted_commutator_sandwich_eq_zero : ∀ β ∈ S.level_seven_fiber_relations, β ∉ E → S₁.adj_100 (e.up β) = e.up (S.adj_100 β) := fun β h h' =>
    R.keep β h' fun h'' => ne β h (decode_assignment h'')
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ β ∈ S.level_seven_fiber_relations, β ∉ E → S₁.nonproportional_of_distinct_unit_residues (e.up β) = S₁.adj_100 (e.up (S.adj_100 (S.nonproportional_of_distinct_unit_residues β))) ∧
      S₁.nonproportional_of_distinct_unit_residues (S₁.adj_100 (e.up (S.adj_100 (S.nonproportional_of_distinct_unit_residues β)))) = e.up β := fun β h h' => by
    obtain ⟨f1, f2, -, lie_bracket_matrix_intertwine⟩ := fb β h
    have tt := (lie_bracket_matrix_intertwine _ (S.adjoint_mem_iff.mpr f1)).mpr (.inr rfl)
    have twm_100 : S₁.val (S₁.adj_100 (e.up β)).1 = 2 := by rw [shifted_commutator_sandwich_eq_zero β h h', e.fst, R.val, (fa β h).1]
    obtain ⟨-, -, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := s1.2.2.2.1 _ ((R.nodes β).mpr (en.1 h).1) twm_100
    have : S₁.nonproportional_of_distinct_unit_residues (e.up β) = S₁.adj_100 (e.up (S.adj_100 (S.nonproportional_of_distinct_unit_residues β))) := by
      rcases (level_subgroup_of_matrix_and_polynomial _ ((R.nodes _).mpr (S.adjoint_mem_iff.mpr f1))).mp (by rw [shifted_commutator_sandwich_eq_zero β h h', e.fst, e.fst, tt]) with h2 | h2
      · exact (f2 (S.adjoint_relation_injective_1 (e.up.injective (h2.trans (shifted_commutator_sandwich_eq_zero β h h'))))).elim
      · rw [h2, S₁.pointwise_refl_eq_1]
    exact ⟨this, this ▸ lift_compatibility_of_intertwining⟩
  have even_coordinate_form : ∀ β ∈ S.level_seven_fiber_relations, β ∉ E → S.nonproportional_of_distinct_unit_residues β ∈ E := fun β h h' => by
    by_contra h2
    exact h' ((E2 β h).mpr h2)
  have cs : ∀ γ ∈ S₁.filtration_data_of_injective_cast, γ.1 ∉ U → (∃ β ∈ S.level_seven_fiber_relations, γ = e.up β) ∨
      ∃ β ∈ E, γ.1 = new β ∧ (γ = S₁.adj_100 (e.up β) ∨ γ = S₁.adj_100 (e.up (S.adj_100 β))) := fun γ hγ h => by
    rcases R.all γ.1 with ⟨i, hi⟩ | ⟨β, hβ, hi⟩
    · obtain ⟨β, rfl⟩ := e.exists_theta_mem_mul_with_smul_identity γ i hi.symm
      exact .inl ⟨β, en.2 ⟨(R.nodes β).mp hγ, (hS.1 _).1.lt_of_ne' fun h' => h ((dedekind_valuation_condition_1 β).2 h')⟩, rfl⟩
    · exact .inr ⟨β, hβ, hi.symm, ((r2 β hβ).2 γ hγ).mp hi.symm⟩
  have two : ∀ i ∈ U, prime_matrix_condition_of_siegel_geometry L (S₁.K i) = 0 ∧ S₁.val i = 2 := by
    rintro _ ⟨i, hi, rfl⟩
    have symmetric_shear_conjugation := (hS.1 i).2 hi
    have := sk.1 i
    rw [hi, symmetric_shear_conjugation] at this
    rw [e.prime_matrix_condition_of_siegel_geometry, R.val]
    exact ⟨symmetric_shear_conjugation, by omega⟩
  have alt : ∀ γ ∈ S₁.filtration_data_of_injective_cast, γ.1 ∉ U → (S₁.d γ.1 = 0 ↔ 0 < S₁.d (S₁.next U γ).1) := fun γ hγ h => by
    rcases cs γ hγ h with ⟨β, hβ, rfl⟩ | ⟨β, hβ, hi, rfl | rfl⟩
    · refine iff_of_false (by rw [exists_continuous_polynomial_divided_difference]; exact (en.1 hβ).2.ne') (not_lt.mpr (le_of_eq ?_))
      by_cases h' : β ∈ E
      · rw [FiniteFieldFamily.next, if_neg (by rw [(R.cut β h').1]; exact matrix_inv_and_det_derivative_formulas β h'), (R.cut β h').1, (r2 β h').1]
      · rw [FiniteFieldFamily.next, if_pos (by rw [shifted_commutator_sandwich_eq_zero β hβ h']; exact (dedekind_valuation_condition_1 _).2 (d0 β hβ)), (ad_mul_vec_eq_inclusion_mul_ad_mul_projection β hβ h').1,
          (R.cut _ (even_coordinate_form β hβ h')).2, (r2 _ (even_coordinate_form β hβ h')).1]
    · refine iff_of_true (by rw [hi, (r2 β hβ).1]) ?_
      rw [FiniteFieldFamily.next, S₁.pointwise_refl_eq_1, if_neg (complex_submonoid β (decode_assignment hβ)), exists_continuous_polynomial_divided_difference]
      exact (en.1 (decode_assignment hβ)).2
    · refine iff_of_true (by rw [hi, (r2 β hβ).1]) ?_
      have := (ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ (fa β (decode_assignment hβ)).2 ((E2 β (decode_assignment hβ)).mp hβ)).2
      rw [(fb β (decode_assignment hβ)).2.2.1] at this
      rw [FiniteFieldFamily.next, S₁.pointwise_refl_eq_1, if_pos ((dedekind_valuation_condition_1 _).2 (d0 β (decode_assignment hβ))), this, exists_continuous_polynomial_divided_difference]
      exact (en.1 (fa β (decode_assignment hβ)).2).2
  have map_aeval_eq_aeval_map_of_compatible : S₁.degree_nonneg_and_genus_zero_of_degree_zero := fun i => by
    rcases R.all i with ⟨j, rfl⟩ | ⟨β, hβ, rfl⟩
    · rw [r1, e.prime_matrix_condition_of_siegel_geometry]
      exact hS.1 j
    · exact ⟨(r2 β hβ).1.ge, fun _ => (R.scaled_box_comparison β hβ).2.1⟩
  have ap : S₁.quadruple_pair_condition U := by
    rintro γ hγ ⟨i, hi, hi'⟩
    obtain ⟨β, rfl⟩ := e.exists_theta_mem_mul_with_smul_identity γ i hi'.symm
    have n1 := (R.nodes β).mp hγ
    have def_101 : S.adj_100 β ∈ S.level_seven_fiber_relations := en.2 ⟨S.adjoint_mem_iff.mpr n1, (hS.2 β n1).mp ((dedekind_valuation_condition_1 β).1 ⟨i, hi, hi'⟩)⟩
    by_cases h' : S.adj_100 β ∈ E
    · have := (R.cut _ h').2
      rw [S.pointwise_refl_eq_1] at this
      rw [this]
      exact matrix_inv_and_det_derivative_formulas _ h'
    · have := shifted_commutator_sandwich_eq_zero _ def_101 h'
      rw [S.pointwise_refl_eq_1] at this
      rw [← this, S₁.pointwise_refl_eq_1]
      exact complex_submonoid _ def_101
  refine ⟨S₁, M₁, U, h₁, ⟨fun i h => ⟨(two i h).1, .inr (two i h).2⟩, ap, fun γ hγ h _ h' => ?_⟩,
    fun i h => (two i h).2, map_aeval_eq_aeval_map_of_compatible, alt, fun γ hγ γ' hγ' eva_108 h1 h2 h3 => ?_, fun γ hγ => ?_⟩
  · have := alt γ hγ fun h2 => ap γ hγ h2 h
    rw [FiniteFieldFamily.next, if_pos h, h'] at this
    rcases (map_aeval_eq_aeval_map_of_compatible γ.1).1.lt_or_eq with h3 | h3
    · exact h3.ne' (this.mpr h3)
    · exact (this.mp h3.symm).ne h3
  · rcases cs γ hγ h2 with ⟨β, hβ, rfl⟩ | ⟨β, hβ, hi, h4⟩
    · exact ((en.1 hβ).2.ne' (exists_continuous_polynomial_divided_difference β ▸ h3)).elim
    · have a1 := complex_submonoid β (decode_assignment hβ)
      have a2 := (dedekind_valuation_condition_1 _).2 (d0 β (decode_assignment hβ))
      rcases ((r2 β hβ).2 γ' hγ').mp (h1 ▸ hi) with h5 | h5 <;> rcases h4 with h4 | h4
      · exact (eva_108 (h4.trans h5.symm)).elim
      · rw [h4, h5, S₁.pointwise_refl_eq_1, S₁.pointwise_refl_eq_1]
        exact iff_of_true a2 a1
      · rw [h4, h5, S₁.pointwise_refl_eq_1, S₁.pointwise_refl_eq_1]
        exact iff_of_false a1 (not_not.mpr a2)
      · exact (eva_108 (h4.trans h5.symm)).elim
  · obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := Finset.mem_filter.mp hγ
    have hU : γ.1 ∉ U := by
      rintro ⟨i, hi, hi'⟩
      rw [← hi', r1, hi] at power_growth_estimate_of_le_pow
      exact lt_irrefl _ power_growth_estimate_of_le_pow
    rcases cs γ n1 hU with ⟨β, hβ, rfl⟩ | ⟨β, hβ, hi, -⟩
    · by_cases h' : β ∈ E
      · rw [if_neg (by rw [(R.cut β h').1]; exact matrix_inv_and_det_derivative_formulas β h'), AnalyticLocalSection.sum_nat_abs_coeff_le, (R.cut β h').1, R.par]
        have := (hm β h').1.valuation_sub_eq_max mu_ne_zero 0
        rw [map_zero, sub_zero, map_zero] at this
        rw [this, max_eq_left zero_le]
      · rw [if_pos (by rw [shifted_commutator_sandwich_eq_zero β hβ h']; exact (dedekind_valuation_condition_1 _).2 (d0 β hβ)), AnalyticLocalSection.sum_nat_abs_coeff_le, shifted_commutator_sandwich_eq_zero β hβ h', e.fst, e.v, R.par]
        exact hμ β (en.1 hβ).1
    · rw [hi, (r2 β hβ).1] at power_growth_estimate_of_le_pow
      exact (lt_irrefl _ power_growth_estimate_of_le_pow).elim

end w_arith.ValuedFieldExtensions_5.Loc
