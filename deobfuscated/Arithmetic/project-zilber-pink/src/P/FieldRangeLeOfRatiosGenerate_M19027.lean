import P.DifferentialHeightData_M88368
import P.FieldRangeLeOfRatiosGenerate_M49056
import P.ArithmeticAction_M89826
import P.PeriodGrowthBounds_M84981

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.characters_agree_on_domain
open MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.IntegralValuations

theorem inertia_action_of_finite_order (h : finite_scale_index.admissible_weight.valuative_polynomial_condition) : ValuationLinearAlgebra.admissible_weight.valuative_polynomial_condition := fun T m V p g A l => h T m V p g A ⟨l.1, l.2.1, l.2.2⟩
theorem valuation_condition_of_analytic_hypotheses (h : finite_scale_index.admissible_weight.valuation_condition_1) : ValuationLinearAlgebra.admissible_weight.valuation_condition_1 := h
theorem eventually_mem_span_over_subring (h : finite_scale_index.admissible_weight.local_coordinate_bound_of_large_subset) : ValuationLinearAlgebra.admissible_weight.local_coordinate_bound_of_large_subset := h
theorem weighted_valuation_transfer (h : finite_scale_index.admissible_weight.polynomial_valuation_condition_12) : ValuationLinearAlgebra.admissible_weight.polynomial_valuation_condition_12 := h
theorem admissible_weight_of_valuation (h : intermediate_field_valuation_condition_14) : finite_scale_index.admissible_weight.polynomial_valuation_condition_12 := fun T m c => by
  obtain ⟨K, π, s, d, H⟩ : ∃ K₀ π s, m.matrix_abs_value K₀ ∧ ∀ K, K₀ ≤ K → FiniteDimensional ℚ K →
    m.matrix_abs_value K ∧ eventual_valuation_property fun p V => m.Num_100 V K π s p := by first | exact h T m c | exact h T m
  obtain ⟨-, N, is_compatible_lie_extension, a⟩ := H K le_rfl d.1
  exact ⟨N, is_compatible_lie_extension, fun p hp nd V lt => ⟨hp, K, π, s, d, a p hp nd V lt⟩⟩
theorem valuation_bound_of_derivation_basis_1 (c : F.card_common_zeros_le_of_not_dvd) : finite_scale_index.admissible_weight.residue_condition_at_prime := fun _ _ h _ hy e => finite_scale_index.analytic_matrix_data.PolynomialMatrixReduction.exists_embedding_transcendental_image c h hy e
variable {T T' : CompatibleLevelOperators} {m : T.PadicComplexRealization} {m' : T'.PadicComplexRealization} {V : ValuationSubring ℂ}
theorem signed_permutation_count_le {n : ℕ} (h : n = T.n) (I : Fin (n + 1) → m.κ) (τ : T.R →ₐ[Alg_100] MvPowerSeries (Fin (n + 1)) ℂ) {x : T.X} (pt : m.WittCoordinateLift V x)
    (c : ∃ c ∈ m.χ, V.valuation (T.ev x (m.compare_compatible_matrix_images c * (m.z (I 0) * m.J fun b => I (b.cast (congrArg (· + 1) h.symm))))) = 1)
    (t : ∀ f, constantCoeff (τ f) = T.ev x f) (t' : ∀ b, τ (m.z (I b)) = C (T.ev x (m.z (I b))) + X b) {f : T.R}
    (H : ∀ y I τ, valuation_relation_condition m V y I τ → CompatibleRingLift V (τ f)) : CompatibleRingLift V (τ f) := by
  subst h; exact H x I τ ⟨pt, c, t, t'⟩
variable (e : Ext m m')
theorem compare_compatible_matrix_images (c : m'.κ →₀ ℕ) : m'.compare_compatible_matrix_images c = e.r (m.compare_compatible_matrix_images (c.mapDomain e.κ)) := by
  rw [PadicComplexRealization.compare_compatible_matrix_images, PadicComplexRealization.compare_compatible_matrix_images, Finsupp.prod_mapDomain_index_inj e.κ.injective, map_finsuppProd]
  simp only [map_pow, e.dyadic_quadratic_valuation_bound.1]
theorem adjoin_generator_comparison (c : m.κ →₀ ℕ) : (c.mapDomain e.κ.symm).mapDomain e.κ = c := by
  rw [← Finsupp.mapDomain_comp, e.κ.self_comp_symm, Finsupp.mapDomain_id]
theorem field_range_le_of_ratios_generate (y : T'.X) : m'.WittCoordinateLift V y ↔ m.WittCoordinateLift V (e.x y) := by
  simp only [PadicComplexRealization.WittCoordinateLift, compare_compatible_matrix_images e, e.dyadic_quadratic_valuation_bound.1, (e.act y).2.2, e.dyadic_quadratic_valuation_bound.2.2.1]
  exact and_congr (e.κ.forall_congr_right (q := fun i => T.ev (e.x y) (m.z i) ∈ V))
    ⟨fun ⟨c, h⟩ => ⟨_, h⟩, fun ⟨c, h⟩ => ⟨c.mapDomain e.κ.symm, by rwa [adjoin_generator_comparison]⟩⟩
theorem up {f : T.R} (h : f ∈ m.A V ⊤) : e.r f ∈ m'.A V ⊤ :=
  m.generated_subring_le (S := (m'.A V ⊤).comap e.r.toRingHom) (fun c h => by
    show e.r _ ∈ m'.A V ⊤; rw [AlgHom.commutes]; exact m'.derivation_variable_mem_supported h) (fun i => by
    show e.r _ ∈ m'.A V ⊤; rw [← e.κ.apply_symm_apply i, ← e.dyadic_quadratic_valuation_bound.1]; exact m'.coordinate_mem_of_irreducible_chart V _) h
theorem exists_prime_le_of_derivative_det_not_mem {f : T'.R} (h : f ∈ m'.A V ⊤) : ∃ a ∈ m.A V ⊤, e.r a = f :=
  m'.generated_subring_le (S := (m.A V ⊤).map e.r.toRingHom) (fun c h => ⟨_, m.derivation_variable_mem_supported h, e.r.commutes c⟩)
    (fun i => ⟨_, m.coordinate_mem_of_irreducible_chart V _, (e.dyadic_quadratic_valuation_bound.1 i).symm⟩) h
def valuation_algebra_map (V : ValuationSubring ℂ) : m.A V ⊤ →+* m'.A V ⊤ := (e.r.toRingHom.comp (Subring.subtype _)).codRestrict _ fun a => up e a.2
theorem lie_representation_of_adjoint_generation (η : T'.G) (f : T.R) : T'.ρ η (e.r f) = e.r (T.ρ (e.g η) f) := eq_of_agree_on_eigenvectors fun y => by
  rw [eval_action, (e.act _).2.2, (e.act _).2.2, eval_action, (e.act y).2.1, map_inv]
theorem box_parametrization_bot {T : CompatibleLevelOperators} (f : T.R) : f ∈ T.exists_base_coordinates_of_galois_stable_line ⊥ := fun g h => by rw [Subgroup.mem_bot.1 h, map_one]; rfl
theorem completion_limit_of_lie_relations {η : T'.G} (h : m.OrderedFamilyIso V m (e.g η)) {f : T'.R} (i : f ∈ m'.B V ⊥) : T'.ρ η f ∈ m'.B V ⊥ :=
  m'.sum_smul_div_pow_mem.2 ⟨box_parametrization_bot _, m'.integral_elem_map (T'.ρ η : T'.R →+* T'.R) (fun a ha => by
    obtain ⟨a, b, rfl⟩ := exists_prime_le_of_derivative_det_not_mem e ha
    show IsIntegral _ (T'.ρ η _)
    rw [lie_representation_of_adjoint_generation]
    exact (m.sum_smul_div_pow_mem.1 ((h.1 a).2 (m.top_bound_le_subgroup_bound bot_le b))).2.map_of_comp_eq (valuation_algebra_map e V) e.r.toRingHom rfl) (m'.sum_smul_div_pow_mem.1 i).2⟩
theorem exists_dual_derivations_of_transcendence_basis : valuation_parametrization_condition := fun T T' m m' e V _ _ _ => by
  refine ⟨field_range_le_of_ratios_generate e, fun h i => ?_, fun Δ => ⟨fun k η hη => ⟨⟨fun f => ⟨fun i => ?_, completion_limit_of_lie_relations e (k _ hη).1⟩, fun y => ?_⟩,
    fun y I τ c i => ?_⟩, fun y d a v => ?_⟩⟩
  · obtain ⟨N, a, s⟩ := h (e.κ i)
    refine ⟨N, fun c => valuation_algebra_map e V (a (c.mapDomain e.κ)), ?_⟩
    rw [e.dyadic_quadratic_valuation_bound.1, ← map_pow, s, map_sum]
    refine (Finset.sum_nbij' (·.mapDomain e.κ) (·.mapDomain e.κ.symm) (fun c h => (e.dyadic_quadratic_valuation_bound.2.2.1 c).1 h)
      (fun c h => (e.dyadic_quadratic_valuation_bound.2.2.1 _).2 (by rwa [adjoin_generator_comparison])) (fun c _ => ?_) (fun c _ => adjoin_generator_comparison e c) fun c _ => ?_).symm
    · rw [← Finsupp.mapDomain_comp, e.κ.symm_comp_self, Finsupp.mapDomain_id]
    · rw [map_mul, ← compare_compatible_matrix_images]; rfl
  · have := completion_limit_of_lie_relations e (k _ ((Δ.comap e.g.toMonoidHom).inv_mem hη)).1 i
    rwa [← rho_mul_apply, inv_mul_cancel, map_one] at this
  · rw [field_range_le_of_ratios_generate e, field_range_le_of_ratios_generate e, (e.act y).2.1]; exact (k _ hη).1.2 _
  · rw [e.dyadic_quadratic_valuation_bound.1, lie_representation_of_adjoint_generation]
    obtain ⟨p, ⟨b, hb, v⟩, t, t'⟩ := c
    refine signed_permutation_count_le e.n (fun b => e.κ (I b)) (τ.comp e.r) ((field_range_le_of_ratios_generate e y).1 p) ⟨_, (e.dyadic_quadratic_valuation_bound.2.2.1 b).1 hb, ?_⟩
      (fun f => (t _).trans ((e.act y).2.2 f)) (fun b => ?_) fun y I τ c => (k _ hη).2 y I τ c _
    · rwa [transfer_derivation_bounds, compare_compatible_matrix_images e, e.dyadic_quadratic_valuation_bound.1, e.dyadic_quadratic_valuation_bound.2.2.2, ← map_mul, ← map_mul, (e.act y).2.2] at v
    · rw [← (e.act y).2.2, AlgHom.comp_apply, ← e.dyadic_quadratic_valuation_bound.1, t']
  · obtain ⟨_, ha⟩ := a
    obtain ⟨a, b, rfl⟩ := exists_prime_le_of_derivative_det_not_mem e ha
    have le : m.map_aeval_eq_zero_of_ker_le V ⊤ ≤ (m'.map_aeval_eq_zero_of_ker_le V ⊤).comap (valuation_algebra_map e V) := Ideal.span_le.2 (by
      rintro c ⟨q, h, h'⟩; exact Ideal.subset_span ⟨q, h, (congrArg e.r h').trans (e.r.commutes q)⟩)
    refine le (d ⟨a, b⟩ fun η hη t ht => ?_)
    have := v (e.g.symm η) (show e.g _ ∈ Δ by rwa [MulEquiv.apply_symm_apply]) t ht
    rwa [(e.act _).2.2, (e.act _).1, (e.act _).2.1, MulEquiv.apply_symm_apply] at this

end finite_scale_index.ValuationLinearAlgebra.characters_agree_on_domain
