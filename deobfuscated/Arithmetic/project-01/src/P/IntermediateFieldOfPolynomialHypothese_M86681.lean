import P.FieldRangeLeOfRatiosGenerate_M86899
import P.FgAdjoinAndIsTranscendenceBasis_M51036

set_option autoImplicit false
namespace UniformPoints_1.RecursiveDegreeBounds
open MvPolynomial IntermediateField Set
open Filter hiding map
theorem intermediate_field_of_polynomial_hypotheses (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (exi_138 : UniformBounds_1.eventual_linear_change_height_criterion) (intermediate_polynomial_of_extension : UniformPoints_1.branched_fibers_and_lang_failure) (uniform_submodule_of_bounds : UniformPoints_1.general_type_eq_bot_of_lang_specialization) (height_data_reindex : UniformPoints_1.valuation_conditions_comap_iff) (exists_finite_coefficients_of_mem_adjoin : UniformPoints_1.eventual_chain_matrix_conditions_after_map) (algebraic_bound_of_polynomial_bound : UniformPoints_1.intermediate_field_polynomial_condition_3) : UniformPoints_1.exists_recursive_index_condition := by
  intro E R kl m C N s r κ e ξ η f ⟨tendsto_inv_pow_at_top_zero, m0, pair_eq_code_of_equality, hη, hf⟩
  by_contra no
  replace no := not_exists.1 no
  obtain ⟨Ω, F, L, _, _, _, _, _, _, _, _, _, _, φ, e, κ, ξ, rfl, rfl, rfl, cartan_sum_bracket_generators, estimate_of_bounded_index, h_mem_445⟩ := tow κ e ξ
  obtain ⟨W, χ, η, f, rfl, rfl, h_loc_13048, hχ⟩ := exists_generators_and_derivations φ κ ξ (fun o => (hη o).2) hf
  have h1 : ∀ c, φ.comp (algebraMap F L) c = χ (algebraMap F W c) := fun c => by rw [hχ]; rfl
  have cf : ∀ (σ : Type) [Fintype σ] (Q : MvPolynomial σ F), ∀ᶠ n in atTop, ChainMatrixConditions n (Sum.elim (φ ∘ algebraMap F L ∘ κ) (pre (φ ∘ algebraMap F L ∘ algebraMap Ω F ∘ e) n))
      (map (φ.comp (algebraMap F L)) Q) := fun σ _ => ((exists_finite_coefficients_of_mem_adjoin F L φ _ κ).2 σ).2 _ estimate_of_bounded_index
  have lang : Lang_1 Ω E := by_contra fun q => by
    obtain ⟨b, hb⟩ := (intermediate_polynomial_of_extension E Ω ℂ ((φ.comp (algebraMap F L)).comp (algebraMap Ω F)) e).2 cartan_sum_bracket_generators q
    obtain ⟨n, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power⟩ := (hb.and ((kl.2 b).2.and (eventually_ge_atTop b))).exists
    exact no n (.inr (.inr (.inr ⟨b, polynomial_bound_by_sixth_power, by omega, by rw [power_growth_estimate_of_le_pow]; exact n1⟩)))
  have ind : AlgebraicIndependent F fun i => f (some i) / f none := algebraicIndependent_iff.2 fun A q => by_contra fun u => (cf _ A).exists.elim fun n c =>
    no n (.inl ⟨_, fun z => u (MvPolynomial.map_injective _ (RingHom.injective _) (z.trans (map_zero _).symm)), c, (eval_jacobian_minor χ h1 _ (fun i => (map_div₀ χ _ _).symm) A).2 q⟩)
  have gt : GT.GeneralType_1 F W := algebraic_over_adjoined_coordinates exists_homogeneous_of_bounded_polynomial exi_138 h_loc_13048 (fun o => hypersurface_bound_of_jacobian χ (Sum.forall.2 ⟨fun i => ⟨algebraMap F _ (κ i), (h1 _).symm⟩, fun i => ⟨⟨_, subset_adjoin F _ ⟨i, rfl⟩⟩, rfl⟩⟩) (hη o).1)
    ((_root_.map_ne_zero χ).1 pair_eq_code_of_equality) ind m0 fun fg D exists_valuation_comparison_family o => by_contra fun q => by
      obtain ⟨n, hn⟩ := (algebraic_bound_of_polynomial_bound F W χ _ κ s r η m (f o) _ h_loc_13048 estimate_of_bounded_index (height_data_reindex F W fg _ _ D exists_valuation_comparison_family inferInstance m m0 _ q)).exists
      subst hχ
      exact no n (.inr (.inl ⟨o, hn⟩))
  have base_bound_of_witness : ∀ i j, field_range_le_of_ratios_generate N (φ ∘ algebraMap F L ∘ κ) (φ ∘ algebraMap F L ∘ algebraMap Ω F ∘ e) i j = φ.comp (algebraMap F L) (field_range_le_of_ratios_generate N κ (algebraMap Ω F ∘ e) i j) := fun i j => by
    simp only [field_range_le_of_ratios_generate, map_sum, map_mul]
    rfl
  have e1 := fun i => eval_jacobian_minor (k := F) (φ.comp (algebraMap F L)) (ψ := φ.comp (algebraMap F L)) (fun _ => rfl) _ (base_bound_of_witness i)
  have e2 := eval_jacobian_minor φ (ψ := φ.comp (algebraMap F L)) (fun _ => rfl) ξ (z := φ ∘ ξ) fun _ => rfl
  have w := uniform_submodule_of_bounds E Ω F L inferInstance lang (Submodule.span Ω (range κ)) (Submodule.fg_span (finite_range κ)) _ ξ h_mem_445 (fun P p => by
    obtain ⟨n, c⟩ := (cf _ P).exists
    obtain ⟨i, hi⟩ : ∃ i, ¬ aeval (field_range_le_of_ratios_generate N κ (algebraMap Ω F ∘ e) i) P = 0 := not_forall.1 fun q => no n (.inr (.inr (.inl ⟨_, c, .inr ⟨mt (e2 P).1 p, fun i _ => (e1 i P).2 (q i)⟩⟩)))
    refine ⟨_, fun j => Submodule.sum_mem _ fun l _ => ?_, fun Q q => by_contra fun u => ?_, hi⟩
    · rw [mul_comm, Function.comp_apply, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    · obtain ⟨n, c, l⟩ := ((cf _ Q).and (eventually_ge_atTop i)).exists
      exact no n (.inr (.inr (.inl ⟨_, c, .inl ⟨(e2 Q).2 q, i, l, mt (e1 i Q).1 u⟩⟩)))) W gt
  obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 (w.le (f (some ⟨0, tendsto_inv_pow_at_top_zero⟩) / f none).2)
  have : algebraMap F W c = f (some ⟨0, tendsto_inv_pow_at_top_zero⟩) / f none := Subtype.ext hc
  exact ind.transcendental ⟨0, tendsto_inv_pow_at_top_zero⟩ (this ▸ isAlgebraic_algebraMap c : IsAlgebraic F (f (some ⟨0, tendsto_inv_pow_at_top_zero⟩) / f none))
end UniformPoints_1.RecursiveDegreeBounds
