import P.ExistsFiniteEvalExpansion_M19701
import P.DegreeBoundOfPolynomialSubstitution_M70009

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false in
theorem scale_reduction_of_atlas (o : ReductionAndAtlasHypotheses) (hN : intermediate_field_valuation_condition_17) : interpolation_operator fun L Ω K _ _ _ _ _ t x r ν P G D CompatibleTorsionAction DefinableFormula => ∀ B z G' D',
    SymmetricIntersectionLaws L t x B → ScaleSeparationBounds_1 L t B (D' + DefinableFormula) CompatibleTorsionAction DefinableFormula z → bilinear_form_condition L Ω B D' → Sub L Ω G G' D D' → ∀ ε e M, ε.det ≠ 0 →
    germ_basis_matrix_condition ε e → ArithmeticHypotheses L Ω G e M → B CompatibleTorsionAction (M (.last _) - D) = B CompatibleTorsionAction CompatibleTorsionAction ∧
      B (exi_113 K t) (M (.last _) - D) = B (exi_113 K t) CompatibleTorsionAction ∧ (∀ i : Fin (r + 1),
        B CompatibleTorsionAction (M i.castSucc - D) = con_101 (Ω := Ω) ν ε i * B (exi_113 K t) CompatibleTorsionAction ∧ B (exi_113 K t) (M i.castSucc - D) = 0) ∧
      ∀ a, projective_valuation_matrix_condition ν P a ε → (∀ b : AbsoluteValueExtensionPoint L t, b.1 a = 1 → ∀ V, PolynomialTraceRealization b.1 V → GeneralPosition_1 DefinableFormula V 1) →
        B CompatibleTorsionAction CompatibleTorsionAction - 2 * z ≤ ∑ i, B (M i - D) (M i - D) := by
  intro L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D CompatibleTorsionAction DefinableFormula h B z G' D' hI hn n1 hsub ε e M hε he hM
  obtain ⟨k, transcendence_basis_specialization_step, admissible_polynomial_family_estimate, hT, hB, hG⟩ : NormalLevelSubgroup ∧ DiscriminantErrorHypotheses ∧ finite_fiber_dedekind_condition ∧ diagonal_valuation_formula ∧ intermediate_field_valuation_extension_condition_1 ∧ general_position_of_diagonal_entries :=
    ⟨o.k, o.transcendence_basis_specialization_step, o.gen, o.exi_200, o.valuation_atlas, o.intermediate_field_matrix⟩
  have := hK.closed
  have exi_136 := k.valuation_matrix_of_block_normal_form hb
  obtain ⟨⟨m, hm⟩, -, hm'⟩ := hT L Ω t hb _ ν h.valuation_group_data ε hε
  have hg := hG L Ω K t x hb hK A A' hA r κ ν P G D CompatibleTorsionAction DefinableFormula h ε e m M he hm hM
  have hf : bilinear_form_condition L Ω B (exi_113 K t) := by
    rw [exi_113, exists_multiple_of_eigenvalue_mem, dif_pos ⟨1, by simp, one_ne_zero⟩]
    exact hI.valued_matrix_criterion_1 _
  have top : ∀ N, B N (M (.last _) - D) = B N (CompatibleTorsionAction - DefinableFormula) := fun N =>
    (transcendence_basis_specialization_step.sta_101 L Ω K t x hb hK B hI N _).1 _ 1 one_ne_zero fun V hV => by
      obtain ⟨b, hV⟩ := (transcendence_basis_specialization_step.under L Ω t hb K V).1.1 hV
      obtain ⟨u, hu⟩ := (admissible_polynomial_family_estimate K V).1 (CompatibleTorsionAction - DefinableFormula)
      exact ⟨u, ((hg b V hV).1 u).2 hu, by rwa [one_mul]⟩
  have two : ∀ (i : Fin (r + 1)) N, bilinear_form_condition L Ω B N → con_101 (Ω := Ω) ν ε i * B N (exi_113 K t) ≤ B N (M i.castSucc - D) ∧
      B N (M i.castSucc - D) ≤ con_101 (Ω := Ω) ν ε i * B N (exi_113 K t) + B N DefinableFormula := fun i N hN => by
    obtain ⟨h0, h1, h2⟩ := hm' m hm i
    have e1 : (fun b => -eta_100 (b.1 (m b i i)⁻¹)) = (-1 : ℝ) • fun b : AbsoluteValueExtensionPoint L t => -eta_100 (b.1 (m b i i)) :=
      funext fun b => by simp [val_102]
    have p1 := hB L Ω K t x hb hK B N _ (fun b => m b i i) hN h0 h1 fun b V hV u hu => ((hg b V hV).2.1 i u).1 hu
    have p2 := hB L Ω K t x hb hK B N _ (fun b => (m b i i)⁻¹) hN (fun b => inv_ne_zero (h0 b))
      (e1 ▸ exi_136.map₂ (fun u _ => (-1 : ℝ) * u) _ _ (by simp) h1 h1) fun b V hV u hu => ((hg b V hV).2.1 i u).2 hu
    rw [e1, exi_136.valuation_extension_condition_77.smul _ _ h1, map_sub] at p2
    rw [h2] at p1 p2
    exact ⟨p1, by linarith⟩
  have valuation_cutoff_1 : ∀ i : Fin (r + 1), B (exi_113 K t) (M i.castSucc - D) = 0 := fun i => by
    have := two i _ hf
    rw [hn.admissible_weight_valuation_bound_1, hn.arithmetic_parameter_bound_3] at this
    linarith [this.1, this.2]
  refine ⟨by rw [top, map_sub, hn.bounded_affine_hypersurface_realization, sub_zero], by rw [top, map_sub, hn.arithmetic_parameter_bound_3, sub_zero], fun i => ⟨?_, valuation_cutoff_1 i⟩,
    fun a ha ha' => ?_⟩
  · have := two i _ hn.torsion_action_independence
    rw [hn.bounded_affine_hypersurface_realization, hI.symm CompatibleTorsionAction (exi_113 K t)] at this
    linarith [this.1, this.2]
  have low : ∀ i : Fin r, B (M i.castSucc.castSucc - D) (M i.castSucc.castSucc - D) = 0 := fun i => by
    rw [(transcendence_basis_specialization_step.sta_101 L Ω K t x hb hK B hI _ _).2 _ (hm' m hm i.castSucc).2.1 fun b =>
      ⟨_, (neg_neg _).symm, fun V hV => (hg b V hV).2.2 a ha (fun e => ha' b e V hV) i⟩, hI.symm, valuation_cutoff_1, mul_zero]
  have power_growth_estimate_of_le_pow := (hN L Ω K t x hb hK B hI).2 r G G' D D' ε e M hsub he hM
  have t1 : B (M (.last _) - D) (M (.last _) - D) = B CompatibleTorsionAction CompatibleTorsionAction + B DefinableFormula DefinableFormula := by
    rw [top, hI.symm, top]
    simp only [map_sub, LinearMap.sub_apply, hn.bounded_affine_hypersurface_realization, hI.symm DefinableFormula CompatibleTorsionAction]
    ring
  have t2 := hn.FieldPredicateClosure
  have a2 := (two (.last r) _ power_growth_estimate_of_le_pow).1
  have a1 := (two (.last r) _ n1).2
  rw [LinearMap.map_add₂, LinearMap.map_add₂, hI.symm _ (exi_113 K t), valuation_cutoff_1, zero_add] at a2
  rw [LinearMap.map_add₂] at t2
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Finset.sum_eq_zero fun i _ => low i, t1]
  linarith [hn.assemble_coefficient_data]

theorem degree_bound_of_polynomial_substitution : shifted_hom_congruence_condition := by
  intro o matrix_transform_bound_mono_1 m768693 hS L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D CompatibleTorsionAction DefinableFormula h B z G' D' hI hn n1 hsub hst
  obtain ⟨hT, hG, hN, hF⟩ : diagonal_valuation_formula ∧ exists_nonsingular_matrix ∧ complex_realization_from_interpolation ∧ restricted_valuation_condition_1 := ⟨o.exi_200, o.projective_valuation_criterion, o.thin, o.flag⟩
  have hS := scale_reduction_of_atlas o hS L Ω K t x hb hK A A' hA r κ ν P G D CompatibleTorsionAction DefinableFormula h B z G' D' hI hn n1 hsub
  obtain ⟨a, ha0, ha⟩ := h.flat
  obtain ⟨ε, hε, hg⟩ := hG L Ω t hb r ν P a h.valuation_group_data ha0
  obtain ⟨commuting_matrix_polynomial_relation, hfl⟩ := hF L Ω K t x hb hK A A' hA r κ ν P G D CompatibleTorsionAction DefinableFormula h
  obtain ⟨e, he⟩ := hfl ε hε
  obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := hfl 1 (by simp)
  obtain ⟨M, hM⟩ := matrix_transform_bound_mono_1 L Ω K t x hb hK _ _ G e commuting_matrix_polynomial_relation
  obtain ⟨M', hM'⟩ := matrix_transform_bound_mono_1 L Ω K t x hb hK _ _ G e' commuting_matrix_polynomial_relation
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := hS ε e M hε he hM
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, -⟩ := hS 1 e' M' (by simp) lie_bracket_eq_zero_of_ne hM'
  have s1 := (hT L Ω t hb _ ν h.valuation_group_data ε hε).2.1
  have s2 := (hT L Ω t hb _ ν h.valuation_group_data 1 (by simp)).2.1
  set δ := weighted_subspace_height ν (⊤ : Submodule Ω (Fin (r + 1) → Ω))
  have hδ : 0 ≤ δ := s2 ▸ Finset.sum_nonneg fun i _ => hst i
  have hf : bilinear_form_condition L Ω B (exi_113 K t) := projection_condition_of_ne_zero hI (Function.ne_iff.2 ⟨0, by simp⟩)
  have fL := hn.fL
  have galois_double_theta_translate := hn.galois_double_theta_translate
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨q, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := exists_rat_btwn (lt_add_of_pos_right δ (div_pos hη fL))
  have tan_101 : (0 : ℝ) < q := hδ.trans_lt tangent_size_one_of_height_axioms
  have ev : ∀ N, B (CompatibleTorsionAction + q • exi_113 K t) N = B CompatibleTorsionAction N + q * B (exi_113 K t) N := fun N => by
    simp [Rat.smul_def]
  have HH : B (CompatibleTorsionAction + q • exi_113 K t) (CompatibleTorsionAction + q • exi_113 K t) = B CompatibleTorsionAction CompatibleTorsionAction + 2 * q * B (exi_113 K t) CompatibleTorsionAction := by
    rw [ev, hI.symm CompatibleTorsionAction, hI.symm (exi_113 K t) (_ + _), ev, ev, hn.admissible_weight_valuation_bound_1, hI.symm CompatibleTorsionAction (exi_113 K t)]
    ring
  have Hc : B (CompatibleTorsionAction + q • exi_113 K t) (∑ i, (M i - D)) = B CompatibleTorsionAction CompatibleTorsionAction + (q + δ) * B (exi_113 K t) CompatibleTorsionAction := by
    rw [map_sum, Fin.sum_univ_castSucc, ev, p1, p2, ← s1, add_mul, Finset.sum_mul,
      Finset.sum_congr rfl fun i _ => by rw [ev, (projection_eq_of_bracket_eq_zero i).1, (projection_eq_of_bracket_eq_zero i).2, mul_zero, add_zero]]
    ring
  have hH : 0 < B CompatibleTorsionAction CompatibleTorsionAction + 2 * q * B (exi_113 K t) CompatibleTorsionAction := by positivity
  have key := m768693 L Ω K t x hb hK B hI _ _ G e e' M M' D (CompatibleTorsionAction + q • exi_113 K t) hM hM'.1 (fun i => ?_) (fun N hN' => ?_)
    (HH ▸ hH) (hN L Ω K t x hb hK A A' hA r κ ν P G D CompatibleTorsionAction DefinableFormula h)
  · rw [HH, Hc] at key
    have shifted_commutator_sandwich_eq_zero : (B CompatibleTorsionAction CompatibleTorsionAction + (q + δ) * B (exi_113 K t) CompatibleTorsionAction) ^ 2 ≤ (B CompatibleTorsionAction CompatibleTorsionAction + 2 * q * B (exi_113 K t) CompatibleTorsionAction) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have mul_106 := transpose_mul_form_eq_form_mul a hg ha
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 3 * ∑ i, B (M i - D) (M i - D) ≤ B CompatibleTorsionAction CompatibleTorsionAction + 2 * q * B (exi_113 K t) CompatibleTorsionAction :=
      le_of_mul_le_mul_right (by nlinarith) hH
    have scaled_product_le_scaled_sq := mul_lt_mul_of_pos_right rat_norm_inv_two_le_one fL
    rw [add_mul, div_mul_cancel₀ _ fL.ne'] at scaled_product_le_scaled_sq
    linarith
  · rw [ev]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [bracket_quadratic_form_le, definable_formula_exists_arrays]
      positivity
    · rw [(eva_104 i).1, (eva_104 i).2, mul_zero, add_zero]
      exact mul_nonneg (hst i) fL.le
  · rw [ev]
    exact add_nonneg (hn.torsion_action_independence N hN') (mul_nonneg tan_101.le (hf N hN'))

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale
