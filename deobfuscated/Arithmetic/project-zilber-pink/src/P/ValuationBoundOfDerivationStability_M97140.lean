import P.ExistsUniqueAdicVariableLift_M83764
import P.ExistsBoundedAnnihilatorOfAeval_M83045

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.SelfAdjointLieProjection
open Matrix Filter finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l m p : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {R S : Type} [CommRing R] [CommRing S] {η : R →+* S}

theorem valuation_bound_of_derivation_stability : polynomial_atlas_analytic_regularity := fun p _ _ _ _ _ _ _ _ _ V _ hp pa P coordinate_condition_comp group_action_of_lie_data _ exists_unique_adic_variable_lift n d u =>
  have := pa.2
  analytic_coordinate_estimate hp pa.1 P (fun c => coordinate_condition_comp.ne (by simpa using (V.valuation_eq_one_iff _).1 c)) group_action_of_lie_data exists_unique_adic_variable_lift n d u
theorem valuation_transform_descends (G : PairedRepresentationBounds H μ S) (i : Function.Injective η) {g : transform_compatible n R} (a : valuation_transform_condition H Λ (g.map η)) : valuation_transform_condition H Λ g := by
  refine ⟨⟨(isUnit_iff_isUnit_det _).2 (.of_mul_eq_one g.det (i ?_)), fun x => Matrix.map_injective i ?_⟩,
    fun r c e => a.2 r c ((map_ne_zero_iff _ i).2 e)⟩
  · have := congrArg (fun M => (M * g.map η).det) (transpose_mul_form_eq_form_mul_inv a)
    simp only [nonsing_inv_mul_cancel_right _ _ (analytic_at_det_of_entries a), det_mul, det_transpose] at this
    rw [map_mul, map_one, RingHom.map_det, RingHom.mapMatrix_apply]
    exact G.k.mul_left_cancel (by linear_combination this)
  · simpa only [Matrix.map_mul, ← map_matrix_ad, ← map_mul_vec_comp_eq_comp_mul_vec] using a.1.2 (η ∘ x)
theorem differential_family_bound_of_map (G : PairedRepresentationBounds H μ S) (r : IsRegular (p : S)) (sat : ∀ z, (p : S) ∣ η z → (p : R) ∣ z) (i : Function.Injective η)
    {M : transform_compatible n R} (a : differential_family_bound p H μ Λ (M.map η)) : differential_family_bound p H μ Λ M := by
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := a
  choose g hg using fun i j => mem_ideal_power_of_constant_mul_mem r sat _ (M i j) ⟨k i j, (congrFun₂ mul_106 i j).trans (diagonal_mul _ k i j)⟩
  have e : M = bounded_bilinear_relation_complexity p H μ R * of g := Matrix.ext fun i j => by rw [bounded_bilinear_relation_complexity, diagonal_mul]; exact hg i j
  rw [e, Matrix.map_mul, map_canonical_polynomial] at mul_106
  exact ⟨_, valuation_transform_descends G i (bilinear_left_cancel r mul_106 ▸ shifted_commutator_sandwich_eq_zero), e⟩
theorem extension_of_matrix_hypotheses : intermediate_field_matrix_condition_4 := fun _ _ H s => by
  obtain ⟨c, c0, g⟩ := lie_word_functional_of_index_bounds s
  obtain ⟨c', -, g'⟩ := projection_inverse_identities _ _ H s
  refine ⟨c + c', by omega, fun Λ p μ hp l w m R S _ _ a b η o translated_coordinate_estimate r h permuted_coordinate_valuation_gap lc e => ?_⟩
  have o' := local_condition_of_mem_1 permuted_coordinate_valuation_gap
  have := o.pad.2
  have := o'.pad.2
  have := Fact.mk hp
  obtain ⟨projection_eq_of_bracket_eq_zero, G⟩ := g p μ hp (by omega) w
  replace G := G S _ o'.pad.2 (Ideal.mem_span_singleton_self _)
  have p2 : p ≠ 2 := by omega
  have T := theta_law_of_regular_odd_prime hp p2 o.pad.1
  have T' := theta_law_of_regular_odd_prime hp p2 o'.pad.1
  obtain ⟨P, -, -, -, -, galois_valuation_estimate⟩ := integral_ideal_criterion_1 p m R a.t hp r
  obtain ⟨r', inj, -⟩ := galois_valuation_estimate S η h lc
  have pS := Ideal.mem_span_singleton_self (p : S)
  have hd : ∀ i f, b.d i (η f) = η (a.d i f) := fun i f => (o.value_direct_sum_ge_log_card pS (b.d i) f).trans (by simp [(e _).1, o'.dt])
  have hB : ∀ i, ad H.L S (b.A i) = (ad H.L R (a.A i)).map η := fun i => (congrArg _ (funext (e i).2).symm).trans (map_matrix_ad η _)
  have hj : ∀ u, o'.common_zero_iff_of_span_eq.exists_glued_residue_data u = (o.common_zero_iff_of_span_eq.exists_glued_residue_data u).map η := fun u => by
    induction u with
    | nil => exact (Matrix.map_one _ (map_zero η) (map_one η)).symm
    | cons i u ih =>
      rw [PeriodGrowthBounds.exists_glued_residue_data, PeriodGrowthBounds.exists_glued_residue_data, ih, Matrix.map_add _ (map_add η), Matrix.map_mul]
      exact congrArg₂ _ (Matrix.ext fun _ _ => hd _ _) (congrArg _ (hB i))
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := permuted_coordinate_valuation_gap.wn
  have pow_100 : ∀ E, 0 < E → ∀ j, o.common_zero_iff_of_span_eq.recursive_degree_bound_1 p j (8 * E + j / E) := fun E inverse_matrix_relations j I y u v =>
    (inv_product_pos_and_le_inv_mul_pow T' o'.common_zero_iff_of_span_eq o'.exists_unique_adic_variable_lift o'.dt (fun f => Ideal.mem_span_singleton.1 (permuted_coordinate_valuation_gap.pad.2 f)) (fun i => o'.value_direct_sum_ge_log_card pS (b.d i))
      (fun i => (permuted_coordinate_valuation_gap.flat i).trans (congrArg (· * b.G) (ad_linear_combination_map _))) (G' := k⁻¹ * bounded_bilinear_relation_complexity p H (-μ) S) (by
        have := G.exi_106.opposite_weight_product_eq_prime_sq_smul (p := p)
        rw [neg_neg] at this
        rw [mul_106, mul_assoc, ← mul_assoc _ _ k, this, smul_mul_assoc, one_mul, mul_smul_comm, nonsing_inv_mul _ (analytic_at_det_of_entries shifted_commutator_sandwich_eq_zero),
          ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]) E inverse_matrix_relations j I y u v).elim fun Q q => bounded_generated_family_transfer hp o'.pad.1 lc.2.2.1
      (Finset.prod_ne_zero_iff.2 fun i _ => (I i).factorial_ne_zero) (by rw [← q, hj, map_nsmul]; rfl)
  refine ⟨fun E inverse_matrix_relations => ⟨8 * E, fun I => ?_⟩, fun a1 a2 φ affine_lie_morphism_of_torsion_fixed => ?_⟩
  · choose Q q using pow_100 E inverse_matrix_relations _ I rfl
    exact ⟨of Q, o.residue_coordinate_eq _ ▸ Matrix.ext q⟩
  obtain ⟨φ', h_loc_24047, cm⟩ := exists_compatible_lift hp r' o.exists_unique_adic_variable_lift r'.exists_unique_adic_variable_lift affine_lie_morphism_of_torsion_fixed
  have valuation_le_of_map_le : ∀ f, φ' (η f) = η (φ f) := DFunLike.congr_fun cm
  obtain ⟨⟨G', h_loc_14024, -⟩, f2⟩ := g' Λ p μ hp (by omega) w m S b permuted_coordinate_valuation_gap S φ' (.id S) o'.pad h_loc_24047
  obtain ⟨wn, fl, -⟩ := f2 G' h_loc_14024
  replace fl : ∀ i, G'.map (b.d i) + G' * ad H.L S (b.A i) =
      ad H.L S (∑ j, b.d i (η (φ (a.t j))) • fun c => η.comp φ (a.A j c)) * G' := fun i => by
    have := fl (b.d i)
    simp only [differential_transform_compatible, RingHom.id_apply, o'.dt, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at this
    simpa only [RingHom.comp_apply, RingHom.id_apply, ← valuation_le_of_map_le, (e _).1, (e _).2] using this
  have : IsAddTorsionFree R := ⟨fun k z x y t => (T.aeval_mem_span_of_quotient_span k z).1 (by simpa only [nsmul_eq_mul] using t)⟩
  have option_equiv_left_rename_some : ∀ y, NaturalScalarFamilyCondition η y → algebraic_valuation_subring p η y := fun y ⟨_, q0, q⟩ =>
    valuation_denominator_estimate P o'.pad.1 lc.2.2.1 inj prime_power_separation.1 (lc.eval_ne_zero_iff_eventually P) lc.2.1 lc.2.2.2 q0 q
  have pd := bounded_matrix_comparison_of_odd_prime hp p2 o'.pad
  obtain ⟨-, _, f, gradient_eq_fderiv_sum, exists_common_period_mod_ideal⟩ := id r
  obtain ⟨_, _, -, al⟩ := quotient_is_noetherian_of_generators gradient_eq_fderiv_sum exists_common_period_mod_ideal
  have mem_of_compatible_ring_lift : ∀ i j, algebraic_valuation_subring p η (G' i j) := by
    obtain ⟨Y, y, rfl⟩ := h_loc_14024
    obtain ⟨v, evr_100, blm_100, -⟩ := o.commutator_of_weight_vector hp pd (x := η.comp φ) (x' := b.φ.comp η) (frobenius_lifts_congruent permuted_coordinate_valuation_gap.pad.2 affine_lie_morphism_of_torsion_fixed)
    simp only [RingHom.comp_apply, (e _).1] at evr_100
    rw [((o'.addition_formula_derivatives hp pd y.1 (u := -v) fun i => show φ' (b.t i) = b.φ (b.t i) + p * -v i by
      rw [evr_100, ← (e i).1, valuation_le_of_map_le]; ring).2 _).1 y, ← (exists_residue_specialization o.common_zero_iff_of_span_eq o'.common_zero_iff_of_span_eq o.dt hd hB _ _ _).2,
      show ((RingHom.id S).comp b.φ).comp η = _ from blm_100.symm]
    exact odd_prime_matrix_lift hp p2 P (bounded_comparison_of_total_degree hp pd) rfl (fun _ _ => mem_pp_iff.1) o.common_zero_iff_of_span_eq φ (fun i => algebraic_valuation_subring.hol_100 P o'.pad.1 lc.2.2.1 (evr_100 i ▸ option_equiv_left_rename_some _ (a1 i)))
      fun i j => option_equiv_left_rename_some _ (a2 i j)
  choose G₀ hG using exists_ring_hom_extension_of_integral_2 hp o'.pad.1 lc.2.2.1 P dist_le_of_observable_family_close.T.mem_base_of_mem_dvr_localizations al (lc.eval_ne_zero_iff_eventually P) lc.2.1 lc.2.2.2 mem_of_compatible_ring_lift (exists_open_root_multiplicity_bound T T' o.common_zero_iff_of_span_eq o'.common_zero_iff_of_span_eq o.exists_unique_adic_variable_lift r'.exists_unique_adic_variable_lift o.dt
    hd hB (fun f => Ideal.mem_span_singleton.1 (affine_lie_morphism_of_torsion_fixed f)) (fun i => o.value_direct_sum_ge_log_card (Ideal.mem_span_singleton_self _) (a.d i))
    (fun i => (fl i).trans (congrArg (· * G') (ad_linear_combination_map _))) pow_100)
  obtain rfl : (of G₀).map η = G' := Matrix.ext hG
  refine ⟨of G₀, φ', ⟨⟨o.pad, affine_lie_morphism_of_torsion_fixed⟩, o.exists_unique_adic_variable_lift, o.dt, o.sub, o.is_algebraic_of_forall_valuation_subrings, translated_coordinate_estimate, fun i => Matrix.map_injective inj ?_,
    differential_family_bound_of_map G o'.pad.1 lc.2.2.1 inj wn⟩, h_loc_24047, cm, h_loc_14024⟩
  beta_reduce
  rw [Matrix.map_add _ (map_add η), Matrix.map_mul, Matrix.map_mul, ← hB, ← map_matrix_ad]
  refine Eq.trans (congrArg (· + _) (Matrix.ext fun _ _ => (hd _ _).symm)) ((fl i).trans ?_)
  congr 2; ext; simp [hd]

end finite_scale_index.SelfAdjointLieProjection
