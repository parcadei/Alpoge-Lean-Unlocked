import P.ExistsFiniteEvalExpansion_M19701
import P.MultilinearMapListSum_M71955
import P.WeightedMomentMemMono_M24179
import P.ConstantMemAndEval_M50589
import P.ValuationDerivationMulLe_M62884

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

open tower_valuation_condition in
theorem finite_submodule_condition_holds_1 : phased_congruence_of_interpolation := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE j hj b b' n N d d' y hm ⟨hF, z, μ, 𝒱, h2, h3⟩
  have hD : ∀ f, E.X.D (j.σ f) = j.σ (E.X.D f) := (o.k.form.submodule_valuation_condition_1 Ω F E.X j hj.x).1
  have h : ∀ a, b'.1 a = b.1 (j.τ a) := hm
  have hT : ∀ (a : F) w, germ_additive_operator j ρ (a • w) = (j.σ : F →+* F) a • germ_additive_operator j ρ w := fun a w => by ext <;> simp [germ_additive_operator]
  have hu : ∀ e, germ_additive_operator j ρ (up F e) = up F (j.τ ∘ e) := fun e => by simpa using semilinear_map_smul_vector (j := j) 1 e
  obtain ⟨μ', submodule_sets, projection_eq_of_bracket_eq_zero, -⟩ := o.valuation_support L Ω F t hb hg ρ r E η ξ hE j hj b b' n d μ 𝒱 _ hm h3
  have fl : ∀ e : Finset (ValuedLinearData Ω F ρ), AdmissibleIntegralTuple d e → AdmissibleIntegralTuple (d.image (ValuedLinearData.aeval_preserves_congruence j)) (e.image (ValuedLinearData.aeval_preserves_congruence j)) := by
    intro e he V hV _ hi' v
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    have := tensor_map_of_pure_tensor_formula (j.σ : F →+* F) (fun _ h => h) _ hT (U := exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent (e.image (ValuedLinearData.aeval_preserves_congruence j))) V)
      (fun s hs => Submodule.subset_span (by rw [integral_family_map_eq_image]; exact ⟨s, hs, rfl⟩))
      (he (V.comap (j.σ : F →+* F)) (fun a => by
        rw [ValuationSubring.mem_comap, RingEquiv.coe_toRingHom, j.comm]
        exact hV _) i hi (j.τ.symm ∘ v))
    rwa [semilinear_map_smul_vector, show j.τ ∘ j.τ.symm ∘ v = v from funext fun _ => by simp] at this
  refine ⟨⟨small_range_sequence_image hj hF.adm, ⟨fl _ hF.fill.1, fl _ hF.fill.2⟩, fun V hV => ?_, ?_⟩, z, μ', submodule_sets, translated_frame_preserves_bound hj hm h2, projection_eq_of_bracket_eq_zero⟩
  · obtain ⟨u, x, z, m, _, l, hu0, hx, hvu, heq, hp, ⟨c, p₀, hp₀, rfl⟩, hl⟩ := hF.exists_integral_tuple_of_valuation_bound _ (trace_realization_comap h hV)
    refine ⟨1 * j.σ u, j.σ x, j.σ z, j.σ m, j.τ ∘ (c • p₀), germ_additive_operator j ρ l, by simpa using hu0, by simpa using hx,
      by rw [one_mul, ← valuation_comap_apply, hvu, matrix_extension_value_map], ?_, (mem_chart_reindex_iff h d _).2 hp,
      ⟨j.τ c, j.τ ∘ p₀, by rw [← Finset.mem_coe, basis_values_map_eq_image]; exact ⟨p₀, hp₀, rfl⟩, by ext; simp⟩, ?_⟩
    · have := congrArg (comap_value_group_map j.σ V) heq
      rwa [value_group_map_mul, value_group_map_mul, value_group_map_pow, value_group_map_pow, valuation_comap_apply, ← multilinear_map_list_sum hj, ← valuation_sup_comap hj, ← theta_data_image, map_mul,
        ← one_mul (j.σ u)] at this
    · rw [← hu]
      refine hl.map (j.σ : F →+* F) (fun _ h => h) _ hT (fun _ => rfl) (adjoint_representation_transport hj) 1 ?_ ?_
        (fun g hg => by rw [exists_small_principal_multiple, ← integral_family_map_eq_image]; exact Submodule.subset_span hg) (by rw [exists_small_principal_multiple, integral_family_map_eq_image])
      · rintro _ ⟨e, he, rfl⟩
        exact ⟨_, (mem_chart_reindex_iff h d _).2 he, (hu e).symm⟩
      · rintro _ ⟨i, hi, rfl⟩
        exact ⟨_, Finset.mem_image_of_mem _ hi, by simpa [pair_morphism, ValuedLinearData.aeval_preserves_congruence, Prod.map] using coordinate_derivative_smul_equivariant hj hD 1 i.φ⟩
  · obtain ⟨c, hc⟩ := hF.valuation_matrix_eq
    refine ⟨c, ?_⟩
    rw [chart_eq_image_of_valuation_comp h]
    rintro _ ⟨v, wed_100, rfl⟩
    have := hc v wed_100
    rwa [h, map_mul, map_sub, hj.base, hj.const, ← dot_product_map_of_fixed j.τ _ _ hj.κ] at this

theorem exists_nonzero_weighted_fiber {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {ρ r n : ℕ} {E : Ext Ω F ρ r}
    {d : Finset (ValuedLinearData Ω F ρ)} (h : SmallRangeSequence E n d) (V : ValuationSubring F) : ∃ i ∈ d, exists_injective_matrix_extension d V = V.valuation i.s :=
  Finset.exists_mem_eq_sup d (h.base.1.imp fun _ h => h.1) _

theorem AdmissibleIntegralTuple.le {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] {ρ r n : ℕ} {E : Ext Ω F ρ r}
    {d d' : Finset (ValuedLinearData Ω F ρ)} (hf : AdmissibleIntegralTuple d d') (h : SmallRangeSequence E n d) {V : ValuationSubring F}
    (hV : ∀ a, algebraMap Ω F a ∈ V) {s : F} (hs : V.valuation s ≤ exists_injective_matrix_extension d V) (e : Fin ρ → Ω) :
    s • up F e ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d') V := by
  obtain ⟨i, hi, e1⟩ := exists_nonzero_weighted_fiber h V
  by_cases h0 : i.s = 0
  · rw [e1, h0, map_zero, le_zero_iff, map_eq_zero] at hs
    simp [hs]
  · exact smul_mem_of_div_mem h0 ((valuation_aeval_le_pow V h0).1 (e1 ▸ hs)) (hf V hV i hi e)

open ValuedSubspaces.MonotoneSubadditiveFunctional in
theorem polynomial_degree_bound_of_valuation_laws : valuation_extension_condition_3 := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE b n N d d' e e' y ⟨hF, z, μ, 𝒱, h2, h3⟩ hs hs' hd hd'
  have fl : ∀ f f' : Finset (ValuedLinearData Ω F ρ), f ⊆ f' → AdmissibleIntegralTuple d f → AdmissibleIntegralTuple e f' := fun f f' hf h V hV i hi v =>
    Submodule.span_mono (integral_residue_family_mono hf) (h.le hF.adm hV
      (trace_extension_congr hs hd (fun a _ => hV a) ▸ Finset.le_sup (f := fun i => V.valuation i.s) hi) v)
  refine ⟨⟨small_range_sequence_mono hs hd E n hF.adm, ⟨fl _ _ hs hF.fill.1, fl _ _ hs' hF.fill.2⟩, fun V hV => ?_,
    chart_eq_image_of_valuation_comp hs hd ▸ hF.valuation_matrix_eq⟩, z, μ, 𝒱, valued_linear_bound_mono hs hd E h2, count_mono_of_bounded_extension hs hd E n o.k.has_100 t h3⟩
  obtain ⟨u, x, z, m, p, l, hu0, hx, hvu, heq, hp, ⟨c, p₀, hp₀, e1⟩, hl⟩ := hF.exists_integral_tuple_of_valuation_bound _ hV
  refine ⟨1 * u, x, z, m, p, l, by simpa using hu0, hx, by rw [one_mul, hvu, trace_extension_congr hs hd hV],
    by rw [one_mul, normalized_frame_valuation_bound hs hd hV, heq], chart_eq_image_of_valuation_comp hs hd ▸ hp, ⟨c, p₀, basis_values_mono hs hp₀, e1⟩,
    hl.map (RingHom.id F) (fun _ h => h) (AddMonoidHom.id _) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) 1
      (fun _ h => chart_eq_image_of_valuation_comp hs hd ▸ h) (fun _ ⟨i, hi, h⟩ => ⟨i, hs hi, h⟩) (fun g hg => ?_) ?_⟩
  · simpa [exists_small_principal_multiple, ← germ_span_eq_of_trace hs hd hV] using Submodule.subset_span hg
  · simp only [exists_small_principal_multiple, AddMonoidHom.id_apply, Set.image_id']
    refine le_antisymm (Submodule.span_le.2 fun g hg => ?_) (Submodule.span_mono (integral_residue_family_mono hs'))
    obtain ⟨i, hi, rfl⟩ := exists_representative_of_mem_germ_image hg
    exact hd' i hi V hV

open ValuedSubspaces.RationalUltrascale in
theorem scheme_valuation_criterion : ultrascale_valuation_submodule_condition := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE b n N d d' y c hc ⟨hF, z, μ, 𝒱, h2, h3⟩
  have hc' : algebraMap Ω F c ≠ 0 := by simpa using hc
  have fl : ∀ e : Finset (ValuedLinearData Ω F ρ), AdmissibleIntegralTuple d e → AdmissibleIntegralTuple (d.image (ValuedLinearData.cont_diff_at_smul_fderiv_apply c)) (e.image (ValuedLinearData.cont_diff_at_smul_fderiv_apply c)) := by
    intro e he V hV _ hi' v
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    rw [exists_kernel_vector_or_bounded_multiplier, integral_family_smul_eq_image, mem_span_smul_image_iff hc', show (i.cont_diff_at_smul_fderiv_apply c).s = _ from Algebra.smul_def c i.s, mul_smul,
      inv_smul_smul₀ hc']
    exact he V hV i hi v
  refine ⟨⟨small_range_sequence_scale hc hF.adm, ⟨fl _ hF.fill.1, fl _ hF.fill.2⟩, fun V hV => ?_,
    (chart_scalar_invariant (d := d) b.1 hc).symm ▸ hF.valuation_matrix_eq⟩, z, μ, 𝒱, valued_linear_bound_scale hc h2, count_scale o.k.has_100.intermediate_field_polynomial_condition_holds_6 o.k.has_100.field_algebra_condition hc h3⟩
  obtain ⟨u, x, z, m, p, l, hu0, hx, hvu, heq, hp, ⟨c₀, p₀, hp₀, e1⟩, hl⟩ := hF.exists_integral_tuple_of_valuation_bound _ hV
  refine ⟨algebraMap Ω F c * u, x, z, m, p, l, mul_ne_zero hc' hu0, hx, by rw [map_mul, hvu, extension_valuation_smul], ?_,
    (chart_scalar_invariant (d := d) b.1 hc).symm ▸ hp, ⟨c₀ / c, c • p₀, by rw [← Finset.mem_coe, basis_values_smul_eq_image]; exact ⟨p₀, hp₀, rfl⟩,
      by rw [smul_smul, div_mul_cancel₀ _ hc, e1]⟩,
    hl.map (RingHom.id F) (fun _ h => h) (AddMonoidHom.id _) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) _
      (fun _ h => (chart_scalar_invariant (d := d) b.1 hc).symm ▸ h) (fun _ ⟨i, hi, h⟩ => ⟨_, Finset.mem_image_of_mem _ hi, h⟩)
      (fun g hg => ?_) (by simp [map_aeval_eq_zero_of_ker_le, integral_family_smul_eq_image])⟩
  · rw [theta_value_smul, mul_pow, mul_assoc, heq, mul_left_comm x, map_mul _ _ (x * u), mul_pow, mul_assoc]
  · rw [integral_family_smul_eq_image] at hg
    exact Submodule.subset_span (by simpa using hg)

open ValuedSubspaces.IntegralSymplecticAffineMap in
theorem valued_subfield_comparison : integral_symplectic_affine_map_of_normal_level := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE m hm n N b d d' y ⟨hF, z, μ, 𝒱, h2, h3⟩
  let T : GermExpressionBound F ρ →ₗ[F] GermExpressionBound F ρ := (m.map (algebraMap Ω F)).vecMulLinear.prodMap LinearMap.id
  have hg' : ∀ e : Finset (ValuedLinearData Ω F ρ), (integral_and_residue_independent (e.image (ValuedLinearData.exi_103 m)) : Set (GermExpressionBound F ρ)) = T '' integral_and_residue_independent e := fun e => by
    rw [germ_family_matrix_image, Finset.coe_image]
    rfl
  have hu : ∀ e, T (up F e) = up F (e ᵥ* m) := fun e => by
    ext <;> simp [T, up, Matrix.vecMul, dotProduct]
  have fl : ∀ e : Finset (ValuedLinearData Ω F ρ), AdmissibleIntegralTuple d e → AdmissibleIntegralTuple (d.image (ValuedLinearData.exi_103 m)) (e.image (ValuedLinearData.exi_103 m)) := by
    intro e he V hV _ hi' v
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    obtain ⟨v, rfl⟩ := (matrix_linear_equiv m hm).surjective v
    have := linear_mem_lifts_of_bounded T (U := exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent (e.image (ValuedLinearData.exi_103 m))) V)
      (fun s hs => Submodule.subset_span (by rw [hg']; exact ⟨s, hs, rfl⟩)) (he V hV i hi v)
    rwa [map_smul, hu] at this
  refine ⟨⟨small_range_sequence_matrix_mul E m hm n d hF.adm, ⟨fl _ hF.fill.1, fl _ hF.fill.2⟩, fun V hV => ?_,
    exists_center_of_matrix_bound t E m hm _ d hF.valuation_matrix_eq⟩, z, μ, 𝒱, valued_linear_bound_matrix_mul E m hm _ d z y h2, count_matrix_mul t E m n _ d μ 𝒱 _ h3⟩
  obtain ⟨u, x, z, m', p, l, hu0, hx, hvu, heq, hp, ⟨c₀, p₀, hp₀, e1⟩, hl⟩ := hF.exists_integral_tuple_of_valuation_bound _ hV
  refine ⟨1 * u, x, z, m', p ᵥ* m, T l, by simpa using hu0, hx, by rw [one_mul, hvu, extension_matrix_invariant],
    by rw [one_mul, theta_data_matrix_invariant]; exact heq, by rw [chart_matrix_image _ m hm]; exact ⟨p, hp, rfl⟩,
    ⟨c₀, p₀ ᵥ* m, by rw [basis_values_matrix_image]; exact Finset.mem_image_of_mem _ hp₀, by rw [e1, Matrix.smul_vecMul]⟩, ?_⟩
  rw [← hu]
  refine hl.map (RingHom.id F) (fun _ h => h) T.toAddMonoidHom T.map_smul (fun _ => rfl) (adjoint_pairing_matrix_mul E.κ m) 1 ?_
    (fun _ ⟨i, hi, h⟩ => ⟨_, Finset.mem_image_of_mem _ hi, h⟩)
    (fun g hg => by rw [exists_small_principal_multiple]; exact Submodule.subset_span (hg' d ▸ hg)) (by rw [exists_small_principal_multiple, hg']; rfl)
  rintro _ ⟨e, he, rfl⟩
  exact ⟨_, by rw [chart_matrix_image _ m hm]; exact ⟨e, he, rfl⟩, (hu e).symm⟩

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale
