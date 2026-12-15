import P.ExistsNonzeroWeightedFiber_M00355
import P.UpZero_M75838
import P.IdealHeightConditionHolds_M43870

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

theorem InvariantPairApproximation.fg_adjoin_and_is_transcendence_basis {Ω F W : Type} [Field Ω] [Field F] [Algebra Ω F] [AddCommGroup W] [Module F W] {ρ r N : ℕ} {t : Ω}
    {E : Ext Ω F ρ r} {b : Valuation Ω ℝ≥0} {d d' : Finset (ValuedLinearData Ω F ρ)} {V : ValuationSubring F}
    (hF : InvariantPairApproximation t E N b d d' V) (T : GermExpressionBound F ρ →ₗ[F] W) {U : Submodule V W}
    (h : ∀ s, V.valuation s ≤ exists_injective_matrix_extension d V → ∀ e : Fin ρ → Ω, s • T (up F e) ∈ U) {i : ValuedLinearData Ω F ρ} (hi : i ∈ d') :
    T i.g ∈ U := by
  obtain ⟨u, x, z, m, p, l, -, -, hu, -, -, -, hl⟩ := hF
  obtain ⟨y, hy, y', hy', e⟩ := Submodule.mem_sup.1 (hl.sub _ (Finset.mem_image_of_mem ValuedLinearData.g hi))
  rw [← e, map_add]
  refine U.add_mem (map_mem_of_scaled_generators T ?_ hy) (map_mem_of_scaled_generators T ?_ hy')
  · rintro _ rfl
    exact h u hu.le p
  · rintro _ ⟨e, -, rfl⟩
    rw [mul_comm, mul_smul]
    exact smul_mem_integral_differential_span hl.hermitian_pairing_eq_twice_norm_sq (h u hu.le e)

open ValuedSubspaces.Bounded_1 in
theorem ideal_height_condition_holds_1 : ideal_height_condition_10 := by
  intro o L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ b₀ b₁ n N d d' e e' hd he
  have hG := fun i (hi : i ∈ e') => o.transcendence_basis_specialization_step.eventually_transfer_to_alg_closed_fields Ω F (GermExpressionBound F ρ) (integral_and_residue_independent d') i.g fun V hV =>
    (he.exists_integral_tuple_of_valuation_bound V fun a _ => hV a).fg_adjoin_and_is_transcendence_basis LinearMap.id (fun s hs => hd.fill.2.le hd.adm hV
      (hs.trans_eq (eq_of_cube_eq V ((he.adm.sec V hV).1.trans (hd.adm.sec V hV).1.symm)))) hi
  choose! A hA using hG
  refine ⟨e'.biUnion A, fun b c c' hc h_loc_15872 hA' i hi V hV => ?_⟩
  have hbc : 0 < b.1 c := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hc)
  have h := hA i hi V _ (hV (c' / c) (by rwa [map_div₀, div_le_one₀ hbc])) fun a ha => by
    rw [← map_mul]
    refine hV _ ?_
    rw [div_mul_eq_mul_div, map_div₀, div_le_one₀ hbc]
    exact hA' a (Finset.mem_biUnion.2 ⟨i, hi, ha⟩)
  rw [algebraMap_smul] at h
  have h2 := independent_image_criterion c h
  rwa [smul_smul, mul_div_cancel₀ _ hc] at h2

open ValuedSubspaces.Int_103 in
theorem valued_matrix_estimate : absolute_height_comparison := by
  intro o L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b₀ n N d d' hN hF
  have exi_136 : ValuationActionHypotheses L t := o.k.valuation_matrix_of_block_normal_form hB
  have hd : d.Nonempty := hF.adm.base.1.imp fun _ h => h.1
  have exists_integral_tuple_of_valuation_bound := fun V (hV : ∀ a, algebraMap Ω F a ∈ V) => hF.exists_integral_tuple_of_valuation_bound V fun a _ => hV a
  have hA := uniform_extension_finset exi_136 d fun i hi => uniform_extension_finset exi_136 Finset.univ fun j _ =>
    uniform_extension_of_embedding exi_136 o.transcendence_basis_specialization_step.eventually_transfer_to_alg_closed_fields _ _ fun V hV => hF.fill.1 V hV i hi (Pi.single j 1)
  have hM := uniform_extension_finset exi_136 d fun i hi => uniform_extension_finset exi_136 d fun i' hi' => uniform_extension_finset exi_136 Finset.univ fun j _ =>
    uniform_extension_of_embedding exi_136 o.transcendence_basis_specialization_step.eventually_transfer_to_alg_closed_fields (prods_1 d) (i'.g.2 * i.g.1 j - i.g.2 * i'.g.1 j) fun V hV => by
      rw [mem_lattice_iff_valuation_le, sup_valuation_factorization V hd, show i'.g.2 * i.g.1 j - i.g.2 * i'.g.1 j =
        i'.g.2 * (i.g.1 j - i.g.2 * E.transfer_derivation_bounds V j) - i.g.2 * (i'.g.1 j - i'.g.2 * E.transfer_derivation_bounds V j) by ring]
      refine Valuation.map_sub_le _ ?_ ?_ <;> rw [map_mul] <;>
        exact mul_le_mul' (Finset.le_sup (f := fun i : ValuedLinearData Ω F ρ => V.valuation i.g.2) ‹_›)
          ((hF.adm.sec V hV).2.2 _ ‹_› j)
  have hL := uniform_extension_finset exi_136 d fun i hi => uniform_extension_of_embedding exi_136 o.transcendence_basis_specialization_step.eventually_transfer_to_alg_closed_fields (exists_valuation_unit_family E d) (lie_representation_of_adjoint_generation E.κ i.g) fun V hV => by
    obtain ⟨u, x, z, m, p, l, hu0, -, hu, -, -, -, hl⟩ := exists_integral_tuple_of_valuation_bound V hV
    obtain ⟨i₀, hi₀, e⟩ := exists_nonzero_weighted_fiber hF.adm V
    have h0 : i₀.s ≠ 0 := fun h => hu0 (by simpa [e, h] using hu)
    refine chart_bound_le_of_column_choice ?_ (hl.log _ (Finset.mem_image_of_mem ValuedLinearData.g hi))
    rintro _ ⟨i', hi', rfl⟩
    refine smul_mem_of_div_mem h0 ?_ (Submodule.subset_span (by rw [finite_derivative_family]; exact ⟨i₀, hi₀, i', hi', rfl⟩))
    rw [mul_div_right_comm]
    exact V.mul_mem _ _ ((valuation_aeval_le_pow V h0).1 (hu.trans e).le) hl.hermitian_pairing_eq_twice_norm_sq
  have hS := uniform_extension_finset exi_136 d' fun i hi => uniform_extension_finset exi_136 Finset.univ fun j _ =>
    uniform_extension_of_embedding exi_136 o.transcendence_basis_specialization_step.eventually_transfer_to_alg_closed_fields (d.image ValuedLinearData.s) (i.g.1 j) fun V hV =>
      (exists_integral_tuple_of_valuation_bound V hV).fg_adjoin_and_is_transcendence_basis (LinearMap.proj j ∘ₗ LinearMap.fst F _ _) (fun s hs e => by
        rw [smul_eq_mul, mul_comm]
        exact smul_mem_integral_differential_span (hV (e j)) ((mem_lattice_iff_valuation_le V _ _).2 (by rwa [Finset.sup_image]))) hi
  have h0 : ∀ i ∈ d', i.g.2 = 0 := fun i hi =>
    (exists_integral_tuple_of_valuation_bound ⊤ fun _ => trivial).fg_adjoin_and_is_transcendence_basis (LinearMap.snd F _ _) (U := ⊥) (fun s _ e => by simp [up]) hi
  refine uniform_extension_mono (exi_136.both _ _ (o.valuation_extension_data L Ω F t hB hg ρ r E η ξ hE n d hF.adm)
    (exi_136.both _ _ hA (exi_136.both _ _ hM (exi_136.both _ _ hL hS)))) ?_
  rintro b ⟨⟨hball, -, hκ, -, hs⟩, ha, hm, hl, wed_100⟩
  have lE : ∃ c : L, ∀ v ∈ exists_ball_differentiable_scaled_chart b.1 d, b.1 (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1 :=
    ⟨0, fun v wed_100 => by simpa using hκ v wed_100⟩
  refine ⟨⟨hF.adm, hF.fill, fun V hV => ?_, lE⟩, hF.adm, fun V hV => valuation_matrix_extension_bound hV hd hball (hs V hV).1 (hs V hV).2.1
    (hs V hV).2.2 (fun i hi j => ha i hi j (by simp) V hV) fun i hi i' hi' j => hm i hi i' hi' j (by simp) V hV,
    fun V hV i hi => finite_derivative_family E d ▸ hl i hi V hV, lE⟩
  obtain ⟨finite_family_of_valuation_bound, hsg, hc⟩ := hs V hV
  obtain ⟨m, h_le_3771, hvu⟩ := exists_nonzero_weighted_fiber hF.adm V
  obtain ⟨m', h_loc_18453, h_loc_4404⟩ : ∃ i ∈ d, exists_combined_theta_data d V = V.valuation i.g.2 := Finset.exists_mem_eq_sup d hd _
  have hu : m.s ≠ 0 := fun h => finite_family_of_valuation_bound (by simp [hvu, h])
  have hσ : m'.g.2 ≠ 0 := fun h => hsg (by simp [h_loc_4404, h])
  have one : ∀ v : Fin ρ → F, (∀ j, v j / m.s ∈ V) → ((v, 0) : GermExpressionBound F ρ) ∈ map_aeval_eq_zero_of_ker_le V (m.s * 1) (up F '' exists_ball_differentiable_scaled_chart b.1 d) :=
    horizontal_pair_mem_of_ratio_mem (Ω := Ω) hu fun j => by
      rw [mul_one, hball]
      exact exists_finite_eval_expansion _ (Set.mem_image_of_mem _ fun i => by by_cases h : i = j <;> simp [h])
  refine ⟨m.s, 1, 0, 1, 0, m'.g.2⁻¹ • m'.g, hu, one_ne_zero, hvu.symm, by rw [one_mul, ← hvu, hc], by simp [hball],
    ⟨0, m.e, Finset.mem_image_of_mem _ h_le_3771, by simp⟩, V.one_mem, by simp [hN.ne'], by simp, by simp [hσ],
    fun g hg => ?_, fun g hg => ?_, by simp [up_zero, ← adjoint_generation_eq], fun g hg => ?_, by simp [up_zero]⟩ <;>
    obtain ⟨i, hi, rfl⟩ := MonotoneSubadditiveFunctional.exists_representative_of_mem_germ_image hg
  · refine germ_bound_of_dvd (Set.subset_insert _ _) ?_
    convert one (fun j => (m'.g.2 * i.g.1 j - i.g.2 * m'.g.1 j) / m'.g.2) fun j => ?_ using 1
    · ext <;> simp [hσ]
      field_simp
    · have := (mem_lattice_iff_valuation_le V _ _).1 (hm i hi m' h_loc_18453 j (by simp) V hV)
      rw [sup_valuation_factorization V hd, hvu, h_loc_4404, ← map_mul] at this
      rw [div_div]
      exact (valuation_aeval_le_pow V (mul_ne_zero hσ hu)).1 this
  · refine Submodule.span_le.2 ?_ (hl i hi V hV)
    rw [finite_derivative_family, mul_one]
    rintro _ ⟨i', hi', i'', hi'', rfl⟩
    exact smul_mem_scaled_chart_1 hu ((valuation_aeval_le_pow V hu).1 (hvu ▸ Finset.le_sup (f := fun i => V.valuation i.s) hi')) ⟨i'', hi'', rfl⟩
  · refine Submodule.mem_sup_right ?_
    convert one i.g.1 fun j => (valuation_aeval_le_pow V hu).1 ?_ using 1
    · exact Prod.ext rfl (h0 i hi)
    · have := (mem_lattice_iff_valuation_le V _ _).1 (wed_100 i hi j (by simp) V hV)
      rwa [Finset.sup_image, show d.sup (V.valuation ∘ ValuedLinearData.s) = _ from hvu] at this

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale
