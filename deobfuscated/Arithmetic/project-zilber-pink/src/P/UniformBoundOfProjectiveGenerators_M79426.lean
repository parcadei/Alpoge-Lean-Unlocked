import P.AnalyticAtChartPullback_M87714
import P.DropNonposOfZeroDirection_M64389

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.E
open Matrix Complex MvPolynomial finite_scale_index.IsHypersurfacePresentation Filter Topology
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial finite_place_sum ClosedProjectiveEmbedding ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1)
open SiegelGeometry.weighted_degree_sequence_condition (Pol_100 complexify_polynomial_1 difference_eq_sum_self_pairings bounded_weighted_family_estimate rename_option_variables complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition IsFractionFieldImage exists_residue_specialization exi_101 reindex_fin_succ_apply)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials act_on_analytic_coordinates GermExpressionBound invariant_forms_submodule)
open SiegelGeometry.weighted_degree_sequence_condition.R (algebraic_independent_iff_monomials_1 map_mem_divisor_section tendsto_imaginary_ray tendsto_zero_of_positive_growth drop_nonpos_of_zero_direction eventually_matrix_compatible)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {m n m₀ l Y Y' : ℕ} {ζ : ℂ} {I : PairedCoordinateIndices C m} {g : TranslatedThresholdFamily} {R : IntegralFieldRealization D g}

theorem normalized_product_le_theta_height {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} {T : Finset κ} (h : T ∈ 𝒯)
    (y : complex_coordinate_condition D.n ℝ) {s : ℂ} (s0 : s ≠ 0) : ∏ c ∈ T, ‖s * θ y c‖ / ‖s • θ y‖ ≤ theta_family_height D θ 𝒯 y := by
  simp only [norm_mul, norm_smul, mul_div_mul_left _ _ (norm_ne_zero_iff.2 s0)]
  exact Finset.single_le_sum (f := fun T => ∏ c ∈ T, ‖θ y c‖ / ‖θ y‖) (fun _ _ => by positivity) h

variable {L : Type} [Field L] [CharZero L] {T : Fin (n + 1) → L} {ξ : Fin m → L} {J : MvPolynomial (Fin (n + 1)) ℤ}
  {S : Set (cross_ratios_in_subfield g n m)} {Γ : Subgroup (GermExpressionBound g)} (hX : RationalBoxApproximation.analytic_differential_condition_7) (h : AuxiliaryPolynomialBounds I ζ T ξ Y J R S Γ) {r : ℝ} {y : Fin n → ℂ}
  {β : ℂ → EquivariantFiltrationFamily g (Fin m)} (B : PolynomialIdentityWitness S r y β)
include h B

theorem complex_neighborhood_snd_apply (i : Fin m) : complex_neighborhood_condition r y fun u => (β u).2 i := algebraic_independent_iff_monomials_1.2
  ⟨fun u hu => analyticAt_pi_iff.1 (analyticAt_snd.comp (B.1 u hu)) i, fun u hu => by
    obtain ⟨-, φ, a, b⟩ := h.homogeneous_system_of_integral_extension _ (B.2 u hu)
    rw [show difference_eq_sum_self_pairings r y u = _ from a, show (β u).2 i = _ from b i]
    exact SiegelGeometry.scalar_extension_condition_1.mem_iff_forall_valuation_subrings.2 fun O k k' => SiegelGeometry.scalar_extension_condition_1.mem_iff_forall_valuation_subrings.1 (map_mem_divisor_section φ (h.bas.2 i)) O
      (fun c => by simpa only [reindex_fin_succ_apply] using k (finSuccEquiv n c)) k'⟩
include hX
theorem local_coordinate_neighborhood_condition (Λ : iterated_ratio_closure C ζ m₀ l Y') (j : Bool) (a : Λ.A) : complex_neighborhood_condition r y fun u => Λ.U I.c₀ (R.pt j (β u).1) a := by
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := Λ.small I.c₀
  have k := fun u hu => (h.homogeneous_system_of_integral_extension _ (B.2 u hu)).1.2 j
  exact algebraic_independent_iff_monomials_1.2 ⟨fun u hu => AnalyticAt.comp (g := fun v => Λ.U I.c₀ (R.pt j v) a) (analytic_at_theta_ratio hX R (snd_fst_mem_domain h (B.2 u hu)) Λ
    (k u hu).2.1 a) (analyticAt_fst.comp (B.1 u hu)), fun u hu => SiegelGeometry.scalar_extension_condition_1.mem_integral_closure_of_monic_root (bracket_quadratic_form_le.1.map (eval_int_mv_polynomial _)) (fun c => by
      rw [Polynomial.coeff_map]
      exact SiegelGeometry.scalar_extension_condition_1.aeval_mem_of_integral_coeffs _ (fun c => (k u hu).2.2 c ▸ (algebraic_independent_iff_monomials_1.1 (complex_neighborhood_snd_apply h B _)).2 u hu) _)
    ((Polynomial.eval_map _ _).trans (definable_formula_exists_arrays _ (k u hu).1 (k u hu).2.1 a))⟩
theorem tendsto_along_imaginary_ray {j : Bool} {b : complex_coordinate_condition D.n ℝ} (hb : TwoPointTestFunction D (fun u => R.pt j (β u).1) b) {f : complex_coordinate_condition D.n ℝ → ℂ} (hf : f ∈ D.affine_pullback_mem) :
    Tendsto (fun t : ℝ => f (R.pt j (β (t * Complex.I)).1)) atTop (𝓝 (f b)) :=
  (((hX D).2.1 f hf.1).1 b hb.1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hb.2, (drop_nonpos_of_zero_direction.eventually eventually_matrix_compatible).mono fun _ u =>
    ((h.homogeneous_system_of_integral_extension _ (B.2 _ u)).1.2 j).1⟩)
omit h B

theorem uniform_bound_of_projective_generators (scaled_det_eq_of_mem_span : signed_level_action_growth_bounds) (pu : SiegelGeometry.weighted_degree_sequence_condition.valued_intermediate_field_condition_1) : paired_orbit_test_and_nontriviality := by
  refine fun D C ζ _ m n _ => ⟨0, fun L _ _ _ I T ξ X Y J g R 𝒮 Γ r y k β eve_101 M ⟨⟨T₀, hT, A, _, exists_preimage_of_mem_degree_zero, h1⟩, h2, h3⟩ h P i =>
    ⟨complex_neighborhood_snd_apply h (P.exists_integral_commutator_expansion i) _, fun ⟨s, hs, hz⟩ => ?_⟩⟩
  choose a ha using fun j => tendsto_imaginary_ray pu (complex_neighborhood_snd_apply h (P.exists_integral_commutator_expansion i) j)
  have z0 : a I.z = 0 := tendsto_nhds_unique (ha _) (tendsto_zero_of_positive_growth hz hs)
  have pt := (drop_nonpos_of_zero_direction.eventually eventually_matrix_compatible).mono fun x u => h.homogeneous_system_of_integral_extension _ ((P.exists_integral_commutator_expansion i).2 _ u)
  have bounded_relation_complexity_of_section_coordinate : ∀ f f' : MvPolynomial (Fin m) ℤ, aeval ξ f = aeval ξ f' → aeval a f = aeval a f' := fun f f' e =>
    have c : ∀ f : MvPolynomial (Fin m) ℤ, Continuous fun x : Fin m → ℂ => aeval x f := fun f =>
      (continuous_eval (map (algebraMap ℤ ℂ) f)).congr fun _ => eval_map _ _ _
    tendsto_nhds_unique_of_eventuallyEq (((c f).tendsto a).comp (tendsto_pi_nhds.2 ha))
      (((c f').tendsto a).comp (tendsto_pi_nhds.2 ha)) (pt.mono fun x ⟨_, φ, _, b⟩ => by
        have := congrArg (val φ) e
        rwa [SiegelGeometry.scalar_extension_condition_1.place_aeval φ h.bas.2, SiegelGeometry.scalar_extension_condition_1.place_aeval φ h.bas.2, ← funext b] at this)
  have r1 : ∀ j b, TwoPointTestFunction D (fun u => R.pt j (β i u).1) b → C.θ 3 b I.c₀ ≠ 0 ∧ exists_intermediate_field_with_indep_generators (C.θ 3) I.c₀ b = a ∘ I.u j := fun j b hb => by
    have e : ∀ c, C.θ 3 b c = a (I.u j c) * C.θ 3 b I.c₀ := fun c => tendsto_nhds_unique_of_eventuallyEq
      (tendsto_along_imaginary_ray hX h (P.exists_integral_commutator_expansion i) hb ((polynomial_sum_range_bound C).integral_of_derivation_valuation_bounds c)) ((ha _).mul (tendsto_along_imaginary_ray hX h (P.exists_integral_commutator_expansion i) hb ((polynomial_sum_range_bound C).integral_of_derivation_valuation_bounds _)))
      (pt.mono fun t u => (div_eq_iff (u.1.2 j).2.1).1 ((u.1.2 j).2.2 c).symm)
    have z : C.θ 3 b I.c₀ ≠ 0 := fun z => (polynomial_sum_range_bound C).model.ne b hb.1 (funext fun c => (e c).trans (z ▸ mul_zero _))
    exact ⟨z, funext fun c => (div_eq_iff z).2 (e c)⟩
  refine ⟨fun t => ?_, fun t e => ?_⟩
  · obtain ⟨c, hc⟩ := scaled_det_eq_of_mem_span D C
    have : ∀ j, ∃ b, TwoPointTestFunction D (fun u => R.pt j (β i u).1) b := fun j => P.lim i j (P.polynomial_filtration_condition_holds i j (by
      have e := bounded_relation_complexity_of_section_coordinate (.X (I.χ j) * ∏ c ∈ T₀, .X (I.u j c)) 1 (by simpa [exists_preimage_of_mem_degree_zero t] using h1 j)
      have n0 : ∀ c ∈ T₀, 0 < ‖a (I.u j c)‖ ∧ 0 < ‖a ∘ I.u j‖ := fun c b =>
        have := norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul_eq_one (show a (I.χ j) *
          ∏ c ∈ T₀, a (I.u j c) = 1 by simpa using e)) c b)
        ⟨this, this.trans_le (norm_le_pi_norm (a ∘ I.u j) c)⟩
      have p := Finset.prod_pos fun c b => div_pos (n0 c b).1 (n0 c b).2
      refine ⟨_, ((pt.and ((tendsto_finset_prod T₀ fun c b => (ha (I.u j c)).norm.div (tendsto_pi_nhds.2 fun c =>
        ha (I.u j c)).norm (n0 c b).2.ne').eventually_const_le (half_lt_self p))).mono fun x ⟨u, w⟩ => hc _ (u.1.2 j).1 _
          (abs_nonneg (Real.log _)) ((Real.exp_le_exp.2 (neg_abs_le _)).trans ((Real.exp_log (half_pos p)).trans_le
            (w.trans (le_of_eq_of_le ?_ (normalized_product_le_theta_height hT _ (inv_ne_zero (u.1.2 j).2.1))))))).frequently⟩
      have e := fun c => ((u.1.2 j).2.2 c).trans (div_eq_inv_mul _ _)
      exact Finset.prod_congr rfl fun c _ => congrArg₂ (‖·‖ / ‖·‖) (e c) (funext e)))
    choose b hb using this
    obtain ⟨κ, e⟩ := div_eq_of_sub_lt_inv_sq (hb false).1 (hb true).1 (r1 _ _ (hb _)).1 (r1 _ _ (hb _)).1 ((r1 _ _ (hb _)).2.trans
      (.trans (funext fun c => by simpa [z0, sub_eq_zero] using (bounded_relation_complexity_of_section_coordinate (.X (I.u false c) - .X (I.u true c))
        (.X I.z * .X (I.ρ c)) (by simpa using (h2 t).2 c))) (r1 _ _ (hb _)).2.symm))
    exact ⟨κ, _, (r1 _ _ (hb _)).1, hb false, e ▸ hb true⟩
  obtain ⟨b, hb⟩ := P.lim i false e
  obtain ⟨T₁, a1, a2⟩ := (polynomial_sum_range_bound C).model.exists_bounded_eliminant_of_invariant_family b hb.1
  obtain ⟨c, a3, le_one_sub_inv_mul⟩ := Finset.prod_eq_zero_iff.1 (show ∏ c ∈ T₁, a (I.u false c) = 0 by
    simpa only [map_prod, map_mul, aeval_X, z0, zero_mul] using bounded_relation_complexity_of_section_coordinate (∏ c ∈ T₁, .X (I.u false c)) (.X I.z * .X (I.μ T₁))
      (by simpa using h3 t T₁ a1))
  exact div_ne_zero (Finset.prod_ne_zero_iff.1 a2 c a3) (r1 _ _ hb).1 ((congrFun (r1 _ _ hb).2 c).trans le_one_sub_inv_mul)

end finite_scale_index.H.E
