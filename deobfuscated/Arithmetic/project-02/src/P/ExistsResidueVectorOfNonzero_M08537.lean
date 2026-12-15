import P.TendstoOfFlatValuationTransfer_M36406

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Inter

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

namespace projective_valuation_matrix_condition

variable {L Ω F ι : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] {t : Ω}

theorem regular_linear_combination {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (hC : Bou_101) (x : Place_1 k F)
    (A : Finset ι) (c : ι → k) (a : ι → F) (ha : ∀ i, x.finrank_le_sum_local_contributions 0 (a i)) :
    x.finrank_le_sum_local_contributions 0 (∑ i ∈ A, algebraMap k F (c i) * a i) ∧
      x.val (∑ i ∈ A, algebraMap k F (c i) * a i) = ∑ i ∈ A, c i * x.val (a i) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨Or.inl rfl, by simpa using x.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 0⟩
  | insert j A hj ih =>
    have h1 : x.finrank_le_sum_local_contributions 0 (algebraMap k F (c j) * a j) := by
      simpa using x.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (x.constant_regular_at_place hC.field_algebra_condition (c j)) (ha j)
    rw [Finset.sum_insert hj, Finset.sum_insert hj, x.has_value_at_add hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 h1 ih.1,
      ih.2, ← Algebra.smul_def, x.exists_integral_fraction_of_valuation_le_one hC _ (ha j), Algebra.smul_def]
    exact ⟨hC.to_add_valuation_1 k F x 0 _ _ h1 ih.1, rfl⟩

theorem exists_residue_vector_of_nonzero [IsCurveFunctionField Ω F] (k : NormalLevelSubgroup) (hF : Inv_100) (ht : TrivialPolynomialReduction L t) {s : ι → F} (hs : s ≠ 0) (y : Place_1 Ω F) :
    ∃ z : ι → L, z ≠ 0 ∧ ∀ l, l ⬝ᵥ z ≠ 0 → filtered_span_power_bound Ω s l ≠ 0 ∧ homogeneous_pullback_vanishing Ω s (filtered_span_power_bound Ω s l) y = 0 := by
  have hC := k.has_100
  obtain ⟨f1, f2, ⟨i, hi, map_ring_bifiltration_exp_mul_exp⟩, -⟩ := (hF L Ω F t ht ι s hs).1 y
  have hr : ∀ e, y.finrank_le_sum_local_contributions 0 (s e / s i) := fun e => by
    have := y.place_bound_const_mul hC.intermediate_field_polynomial_condition_holds_6 (f2 e) (b := (s i)⁻¹) (m := -low s y) (Or.inr (by rw [y.valuation_exponent_inv_3 hC.intermediate_field_polynomial_condition_holds_6 hi, map_ring_bifiltration_exp_mul_exp]))
    rwa [add_neg_cancel, ← div_eq_mul_inv] at this
  obtain ⟨μ, hμ⟩ := Module.Projective.exists_dual_ne_zero L (one_ne_zero : (1 : Ω) ≠ 0)
  refine ⟨fun e => μ (y.val (s e / s i)), Function.ne_iff.2 ⟨i, by rwa [div_self hi, y.val_100 hC]⟩, fun l hl => ?_⟩
  obtain ⟨h1, h2⟩ := regular_linear_combination hC y Finset.univ (fun e => algebraMap L Ω (l e)) _ hr
  have e : ∑ e, algebraMap Ω F (algebraMap L Ω (l e)) * (s e / s i) = filtered_span_power_bound Ω s l / s i := by
    simp only [filtered_span_power_bound, Finset.sum_div, mul_div_assoc]
  rw [e] at h1 h2
  have h3 : y.val (filtered_span_power_bound Ω s l / s i) ≠ 0 := fun h => hl (by
    have := congrArg μ (h2.symm.trans h)
    simpa only [map_sum, ← Algebra.smul_def, map_smul, map_zero, dotProduct, smul_eq_mul (α := L)] using this)
  have h4 : filtered_span_power_bound Ω s l ≠ 0 := fun h => h3 (by
    simpa [h] using y.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 0)
  have h5 := (y.value_ne_zero_iff_order_eq_zero hC (div_ne_zero h4 hi) h1).1 h3
  rw [y.ord_div hC.intermediate_field_polynomial_condition_holds_6 h4 hi, map_ring_bifiltration_exp_mul_exp] at h5
  exact ⟨h4, by rw [homogeneous_pullback_vanishing, Finsupp.add_apply, holomorphic_order_eq_valuation_exponent hC.algebraic_relation h4, f1, ← sub_eq_add_neg, h5]⟩

end projective_valuation_matrix_condition

theorem projective_ideal_property : polynomial_valuation_condition_31 := by
  intro k transcendence_basis_specialization_step hF hG L Ω F _ _ _ _ _ _ t ht ι _ s hs0 Φ Y hs
  have hC := k.has_100
  obtain ⟨X⟩ := k.linear_independent_of_local_matrix (Ω := Ω) (F := F)
  obtain ⟨𝒜, hM, hΦ, -, Z, int_109⟩ := transcendence_basis_specialization_step.atlas L Ω F t ht X Φ
  choose z map_zeta_ratio_inv_action determinant_product_equations_of_fintype using projective_valuation_matrix_condition.exists_residue_vector_of_nonzero k hF ht hs0
  obtain ⟨y₀⟩ := (hC.algebraic_field_condition_1 Ω F).nonempty
  refine ⟨((insert y₀ Y).image z ∪ (Z ×ˢ Finset.univ).image fun p e => p.1 (s e / s p.2)).erase 0,
    Finset.notMem_erase _ _, fun l hl => ?_⟩
  have h1 := fun y hy => determinant_product_equations_of_fintype y l (hl _ (Finset.mem_erase.2 ⟨map_zeta_ratio_inv_action y, Finset.mem_union_left _
    (Finset.mem_image_of_mem z (a := y) hy)⟩))
  refine ⟨⟨(h1 y₀ (Finset.mem_insert_self _ _)).1, (hF L Ω F t ht ι s hs0).2.2.1 l, fun b => ?_⟩,
    fun y hy => (h1 y (Finset.mem_insert_of_mem hy)).2⟩
  obtain ⟨g1, -, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, -⟩ := hG L Ω F t ht X b _ _ (hM b) ι s Φ hs (hΦ b)
  obtain ⟨-, ist_100, matrix_criterion_of_valuation_reduction, -⟩ := transcendence_basis_specialization_step.one L Ω F t ht X b _ _ (hM b) _ g1
  rcases int_109 b with h | ⟨R, r1, -, r2⟩
  · obtain ⟨i⟩ := (𝒜.S b).pos
    refine ⟨_, _, (𝒜.M b).v i (filtered_span_power_bound Ω s l) / coordinate_value_sup (𝒜.M b) (local_section_value (𝒜.M b) s) i, hM b, hΦ b, fun i' => ?_⟩
    rw [Subsingleton.elim i' i, ← (level_subgroup_of_matrix_and_polynomial i).2, div_mul_cancel₀ _ (matrix_criterion_of_valuation_reduction i)]
  refine ⟨_, _, 1, hM b, hΦ b, fun i => ?_⟩
  obtain ⟨β, hβ, rfl⟩ := r1 i
  obtain ⟨ζ, hζ, add_le_mul_add_div⟩ := r2 β hβ
  obtain ⟨⟨a, ha⟩, polynomial_bound_of_joint_filtration⟩ := lift_compatibility_of_intertwining β
  have ha0 : s a ≠ 0 := ha ▸ g1.ne β
  rw [← ha] at polynomial_bound_of_joint_filtration
  have hV := (hM b).toCompatibleValuationReductions
  have hc : ∀ e, (𝒜.M b).v β.1 (algebraic_relation_of_cofinite_specializations Ω (l e)) ≤ 1 := fun e => by rw [hV.ext]; exact b.valuation_algebra_map_le_one _
  obtain ⟨e1, e2⟩ := hV.residue_sum_smul_2 (i := β.1) Finset.univ (fun e => algebraic_relation_of_cofinite_specializations Ω (l e) * (s e / s a))
    fun e _ => hV.valuation_mul_le_one_1 (hc e) (polynomial_bound_of_joint_filtration e).2.1
  have e : ∑ e, algebraic_relation_of_cofinite_specializations Ω (l e) * (s e / s a) = filtered_span_power_bound Ω s l / s a := by simp only [filtered_span_power_bound, Finset.sum_div, mul_div_assoc]
  rw [e] at e1 e2
  simp only [fun e => hV.reduce_prime_pow_mul β.1 _ _ (hc e) (polynomial_bound_of_joint_filtration e).2.1, hV.map_algebra_map_eq_algebra_map_residue] at e1
  have spe_100 := (projective_valuation_matrix_condition.regular_linear_combination hC β.2 Finset.univ l _ fun e => ((k.relation_height_data ht X (hM b)).value β _ (polynomial_bound_of_joint_filtration e)).1).2
  have finite_prime_condition_of_max_valuation_diff : l ⬝ᵥ (fun e => ζ (s e / s a)) ≠ 0 := hl _ (Finset.mem_erase.2 ⟨Function.ne_iff.2 ⟨a, by
    rw [← add_le_mul_add_div _ (hs.2 a a), div_self ha0, ResidueValuationFamily.ev, hV.pow_succ_le_sup, β.2.val_100 hC]
    exact one_ne_zero⟩, Finset.mem_union_right _ (Finset.mem_image.2 ⟨(ζ, a), by simpa using hζ, rfl⟩)⟩)
  have integral_polynomial_hypothesis_of_aux_conditions := (hV.valuation_eq_one_iff_red_ne_zero e2).2 fun h => finite_prime_condition_of_max_valuation_diff (by
    rw [← e1, h] at spe_100
    simp only [dotProduct, fun e => (add_le_mul_add_div _ (hs.2 e a)).symm, ResidueValuationFamily.ev, ← spe_100]
    simpa using β.2.constant_mem_and_eval hC.intermediate_field_polynomial_condition_holds_6 hC.to_add_valuation_1 hC.field_algebra_condition hC.field_extension_condition_31 0)
  rw [map_div₀, div_eq_one_iff_eq ((map_ne_zero _).2 ha0)] at integral_polynomial_hypothesis_of_aux_conditions
  rw [one_mul, ← (level_subgroup_of_matrix_and_polynomial _).2, (ist_100 β).2.2.1, integral_polynomial_hypothesis_of_aux_conditions, ha]

end w_arith.ValuedFieldExtensions_5.Inter
