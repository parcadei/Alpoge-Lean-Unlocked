import P.IsIntegralOfPrimeLocalTests_M62199
import P.AevalPderivPolynomialAeval_M74258
set_option autoImplicit false

noncomputable section

open Filter Topology Asymptotics
open scoped ContDiff

namespace ProjectiveVarieties_1.centralizes_rational_vector

namespace polynomial_differential_condition_18
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {B : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]

def row (j : Fin n) : (E n →L[ℝ] E n) →L[ℂ] E n →L[ℝ] ℂ where
  toFun X := derivation_eq_on_transcendence_basis j ∘L X
  map_add' _ _ := ContinuousLinearMap.ext fun _ => rfl
  map_smul' _ _ := ContinuousLinearMap.ext fun _ => rfl
  cont := continuous_const.clm_comp continuous_id

theorem integral_of_derivation_valuation_bounds (G : ExteriorOperatorData n V) {A : B → E n →L[ℝ] E n} {s : B} (h : DifferentiableAt ℂ A s) :
    DifferentiableAt ℂ (fun t => G.Γ (A t) G.top) s := by
  rw [ExteriorOperatorData.top, List.ofFn_eq_map]
  induction List.finRange n with
  | nil => simp [G.fixed_point_1]
  | cons j l ih =>
    have := ((G.e.comp (row j)).differentiableAt.comp s h).clm_apply ih
    refine this.congr_of_eventuallyEq (.of_forall fun t => ?_)
    rw [List.map_cons, List.prod_cons]
    exact DFunLike.congr_fun (G.gamma_intertwines (A t) (derivation_eq_on_transcendence_basis j)) _

theorem flat_bound_of_surjective_tests [FiniteDimensional ℂ V] [FiniteDimensional ℂ B] (d2 : chart_representation_and_extension_laws) (h_loc_15802 : ValuedSubspaceAxioms) {G : ExteriorOperatorData n V} {Z : CompactChartedSpace n}
    (K : ProjectiveImageCriterion G Z) (σ : B → K.S) (s : B) (loc : ∀ x : Z.M, ∃ (D : Set (E n × B)) (c : AnalyticLocalSection n Z.M) (R : E n × B → V),
      IsOpen D ∧ is_regular_section c ∧ x ∈ c.source ∧ (c x, s) ∈ D ∧ ContDiffOn ℝ ∞ R D ∧
        (∀ q ∈ D, DifferentiableAt ℂ (fun t => R (q.1, t)) q.2) ∧ ∀ q ∈ D, G.rep (K.ι (σ q.2)) c q.1 = R q) :
    DifferentiableAt ℂ σ s := by
  choose D c R hD cont_diff_at_smul_fderiv_apply xs witt_polynomial_substitution maximal_valuation_difference has_prescribed_valuation_weights_1 has_prime_valuation_power_bound using loc
  have cd : ∀ x, ∀ q ∈ D x, ContDiffAt ℝ ∞ (R x) q := fun x q h => (maximal_valuation_difference x).contDiffAt ((hD x).mem_nhds h)
  have mab_100 : ∀ x y, (y, s) ∈ D x → ∀ᶠ t in 𝓝 s, (y, t) ∈ D x := fun x y h =>
    ((by fun_prop : Continuous fun t : B => (y, t)).tendsto s).eventually ((hD x).eventually_mem h)
  have valuation_aeval_lt_one_iff_specialize : ∀ x, ∀ᶠ y in 𝓝 (c x x), (y, s) ∈ D x := fun x =>
    ((by fun_prop : Continuous fun y : E n => (y, s)).tendsto _).eventually ((hD x).eventually_mem (witt_polynomial_substitution x))
  have abs_val_form_le : ∀ x, DifferentiableAt ℂ (fun t => K.ι (σ t) x) s := fun x =>
    ((G.Γ (section_linearization (c x) (c x x))).differentiableAt.comp s (has_prescribed_valuation_weights_1 x _ (witt_polynomial_substitution x))).congr_of_eventuallyEq
      ((mab_100 x _ (witt_polynomial_substitution x)).mono fun t h =>
        (((d2 n V G Z).1 (K.ι (σ t)) x).2 _ (cont_diff_at_smul_fderiv_apply x) (xs x)).1.trans (congrArg _ (has_prime_valuation_power_bound x _ h)))
  have exists_uniform_power_eq : ∀ x v y, (y, s) ∈ D x →
      G.rep (fun z => fderiv ℂ (fun t => K.ι (σ t) z) s v) (c x) y = fderiv ℝ (R x) (y, s) (0, v) := fun x v y h => by
    have h2 : HasFDerivAt (fun t => R x (y, t)) _ s :=
      ((G.Γ (toP (c x) y)).hasFDerivAt.comp s (abs_val_form_le ((c x).symm y)).hasFDerivAt).congr_of_eventuallyEq
        ((mab_100 x y h).mono fun t m => (has_prime_valuation_power_bound x _ m).symm)
    rw [← weighted_sum_on_count_fibre (cd x _ h) (has_prescribed_valuation_weights_1 x _ h), h2.fderiv]
    rfl
  choose L hL using fun v => (K.range fun z => fderiv ℂ (fun t => K.ι (σ t) z) s v).2 ((d2 n V G Z).2.1 _ fun x =>
    ⟨c x, cont_diff_at_smul_fderiv_apply x, xs x, ((aev_100 (cd x _ (witt_polynomial_substitution x))).clm_apply contDiffAt_const).congr_of_eventuallyEq ((valuation_aeval_lt_one_iff_specialize x).mono (exists_uniform_power_eq x v))⟩)
  let L' : B →ₗ[ℂ] K.S :=
    { toFun := L
      map_add' := fun a b => K.inj (by
        rw [map_add, hL, hL, hL]
        exact funext fun x => map_add _ _ _)
      map_smul' := fun a b => K.inj (by
        rw [map_smul, hL, hL]
        exact funext fun x => map_smul _ _ _) }
  have o := ((h_loc_15802 n V G Z K).2.2.2.2 B (𝓝 s) (fun t => ‖t - s‖) fun _ => norm_nonneg _).2 (fun t => σ t - σ s - L (t - s))
    fun x => ⟨c x, cont_diff_at_smul_fderiv_apply x, xs x, fun ε e => by
      rw [← nhds_prod_eq]
      filter_upwards [pairing_bound_of_geometric_decay (cd x _ (witt_polynomial_substitution x)) e, (hD x).eventually_mem (witt_polynomial_substitution x),
        (continuous_fst.tendsto (c x x, s)).eventually (valuation_aeval_lt_one_iff_specialize x)] with q a b d
      rw [← has_prime_valuation_power_bound x _ b, ← has_prime_valuation_power_bound x _ d, ← exists_uniform_power_eq x _ _ d, ← hL] at a
      simpa only [ExteriorOperatorData.rep, map_sub, Pi.sub_apply] using a⟩
  exact (HasFDerivAt.of_isLittleO (f' := LinearMap.toContinuousLinearMap L') o.of_norm_right).differentiableAt

end polynomial_differential_condition_18

theorem differential_of_extended_hypotheses : ExtendedDifferentialHypotheses → smooth_coordinate_condition_1 := by
  intro H n V _ _ _ G Z₀ K₀ B _ _ _ O Z K Φ μ 𝓢 e e' local_congruence_of_intertwining pl Ω h_mem_2487 s hs
  refine (polynomial_differential_condition_18.flat_bound_of_surjective_tests H.D2 H.MeasureContinuity_1 K₀ _ s fun x => ?_).differentiableWithinAt
  obtain ⟨D, c₀, c, φ, L, xs, witt_polynomial_substitution⟩ := local_congruence_of_intertwining.loc x s hs
  obtain ⟨F, constraint_indicator_product, joint_observable_filtration, binary_cubic_value_1⟩ := L.top Ω h_mem_2487
  obtain ⟨A1, A2⟩ := H.vanish_of_mul_vec_eq_zero n B D φ L.isOpen L.smooth L.holo
  have cont_diff_at_smul_fderiv_apply := ((H.D1 n Z₀).1 c₀ L.differential_at_center).1
  refine ⟨D, c₀, fun q => F q • G.Γ (fderiv ℝ (fun y => φ (y, q.2)) q.1) G.top, L.isOpen, cont_diff_at_smul_fderiv_apply, xs, witt_polynomial_substitution,
    constraint_indicator_product.smul ((((ContinuousLinearMap.apply ℂ V G.top).contDiff.restrict_scalars ℝ).comp (H.G2 n V G).2.2.1).comp_contDiffOn A1),
    fun q m => (joint_observable_filtration q m).smul (polynomial_differential_condition_18.integral_of_derivation_valuation_bounds G (A2 q m).1), ?_⟩
  rintro ⟨y, t⟩ m
  obtain ⟨matrix_condition_of_principal_part, h_mem_716⟩ := L.sub m
  obtain ⟨t, rfl⟩ : ∃ t' : O, t'.1 = t := ⟨⟨t, h_mem_716⟩, rfl⟩
  obtain ⟨e1, e2⟩ := L.eq t y m
  have cs := ((H.D1 n (Z t)).1 _ (L.integral_of_derivation_valuation_bounds t)).1
  have bs := ((H.scaled_corrections_mem_valuation_subring n Z₀ (Z t) (Φ t)).1 (H.half_support_integral n Z₀ B O Z Φ μ 𝓢 local_congruence_of_intertwining t).1).2 _ cs
  have tg : φ (y, t) ∈ (c t).target := e2 ▸ (c t).map_source e1
  have evr_100 : adjoin_generator_comparison (Φ t) (c t) (c₀.symm y) = φ (y, t) := e2
  have blm_100 : trdeg_of_independent_coordinate_polynomials c₀ (adjoin_generator_comparison (Φ t) (c t)) y = fderiv ℝ (fun y => φ (y, t)) y := EventuallyEq.fderiv_eq
    ((((by fun_prop : Continuous fun y : E n => (y, t.1)).tendsto y).eventually (L.isOpen.eventually_mem m)).mono
      fun y' h => (L.eq t y' h).2)
  have r1 := (((H.D2 n V G Z₀).1 (K₀.ι (e t ((K t).top (Ω t)))) (c₀.symm y)).2 c₀ cont_diff_at_smul_fderiv_apply (c₀.map_target matrix_condition_of_principal_part)).2 _ bs (by
    rw [adjoin_generator_comparison, OpenPartialHomeomorph.trans_source]
    exact ⟨Set.mem_univ _, e1⟩)
  rw [c₀.right_inv (show y ∈ c₀.target from matrix_condition_of_principal_part), evr_100, blm_100, (pl t).1 _ cs _ _ tg, (H.DifferentiableMaps_2 n V G (Z t) (K t) (Ω t) (local_congruence_of_intertwining.top Ω h_mem_2487 t t.2)).1,
    ((H.number_field_extension_property n V G (Z t)).2.2.1 _ (L.integral_of_derivation_valuation_bounds t) _ tg).2.2.2.2.2.2.2.2, binary_cubic_value_1 t y m, map_smul] at r1
  exact r1

end ProjectiveVarieties_1.centralizes_rational_vector
