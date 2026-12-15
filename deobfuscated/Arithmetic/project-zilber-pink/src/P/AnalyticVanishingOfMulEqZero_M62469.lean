import P.ActionMulApply_M39542
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.level_subgroup
open Matrix Complex SiegelGeometry Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials act_on_analytic_coordinates)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
open SiegelGeometry.weighted_degree_sequence_condition (IntegralLieBracketBasis map_aeval_eq_zero_of_ker_le not_mem_of_residue_relations finite_witness_condition Isr_100 has_normalized_inverse_data Pol_100 complexify_polynomial_1 rename_option_variables bounded_weighted_family_estimate bounded_orbit_condition PolynomialIdentityWitness difference_eq_sum_self_pairings IsFractionFieldImage exists_residue_specialization complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition reindex_fin_succ_apply mem_of_nat_mul_mem)
variable {g r M m n : ℕ}
open SiegelGeometry.weighted_degree_sequence_condition.Int_100 MvPolynomial

section
variable {G : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (conjugate_point_condition G d e)} {Γ : Subgroup (GermExpressionBound G)}
theorem analytic_vanishing_of_mul_eq_zero (hC : holds_for_admissible_forms.differential_subfield_condition) (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (hc : InvariantPrincipalOpenData h S Γ) (hS : IsConnected S) : IsDomain (analytic_on_complex_ball S) := by
  obtain ⟨p₀, hp₀⟩ := hS.nonempty
  haveI : Nontrivial (analytic_on_complex_ball S) := (eval_mv_power_series ⟨p₀, hp₀⟩).domain_nontrivial
  haveI : NoZeroDivisors (analytic_on_complex_ball S) := ⟨fun {a b} hab => by
    obtain ⟨F, hF, upper_half_plane_twist⟩ := a.2
    obtain ⟨G', hG, h_loc_16674⟩ := b.2
    refine or_iff_not_imp_left.2 fun ha => analytic_ext fun q => (h_loc_16674 q).trans ?_
    obtain ⟨p, hp⟩ : ∃ p : S, F p ≠ 0 := by
      by_contra hn
      push Not at hn
      exact ha (analytic_ext fun p => (upper_half_plane_twist p).trans (hn p))
    obtain ⟨r, hr, 𝓑, -, evr_100, blm_100⟩ := hc.loc p.1.1 (hc.mem _ p.2).1
    obtain ⟨γ, hγ, s, hs', e⟩ := blm_100 _ p.2 (mem_ball_self hr)
    have c0 : ContinuousAt s p.1.1 := ((evr_100 s hs').1 _ (mem_ball_self hr)).continuousAt
    have c1 : ContinuousAt (fun w => exists_rational_matrix_polynomials γ (s w)) p.1.1 :=
      (ContinuousAt.comp (g := act_on_analytic_coordinates γ) (f := fun w => (s w).1)
        ((h_le_2310 G _).2 γ ((hc.mem _ ((evr_100 s hs').2 _ (mem_ball_self hr))).2 γ hγ)).1.continuousAt c0.fst).prodMk c0.snd
    have c2 : Tendsto (fun w => (w, exists_rational_matrix_polynomials γ (s w))) (𝓝 p.1.1) (𝓝 p.1) := by
      have := continuousAt_id.prodMk c1
      rwa [ContinuousAt, ← e] at this
    refine hC G d _ h S Γ hc hS.isPreconnected G' (fun p hp => (hG p hp).restrictScalars) ⟨_, _, c1, ?_⟩ q q.2
    filter_upwards [ball_mem_nhds _ hr, c2.eventually ((hF _ p.2).continuousAt.eventually_ne hp)] with w h1 h2
    have hm := hc.der_100 γ hγ _ ((evr_100 s hs').2 w h1)
    have := congrArg (eval_mv_power_series ⟨_, hm⟩) hab
    rw [map_mul, map_zero] at this
    exact ⟨hm, (h_loc_16674 ⟨_, hm⟩).symm.trans ((mul_eq_zero.1 this).resolve_left fun h0 => h2 ((upper_half_plane_twist ⟨_, hm⟩).symm.trans h0))⟩⟩
  exact NoZeroDivisors.to_isDomain _

theorem exists_zero_series_of_countable_cover (hC : holds_for_admissible_forms.differential_subfield_condition) (hc : InvariantPrincipalOpenData h S Γ) (hS : IsConnected S) {ι : Type} [Countable ι] (F : ι → analytic_on_complex_ball S)
    (hF : ∀ p : S, ∃ i, eval_mv_power_series p (F i) = 0) : ∃ i, F i = 0 := by
  obtain ⟨p, hp⟩ := hS.nonempty
  obtain ⟨r, hr, 𝓑, -, evr_100, blm_100⟩ := hc.loc p.1 (hc.mem _ hp).1
  obtain ⟨-, -, s, hs, -⟩ := blm_100 _ hp (mem_ball_self hr)
  obtain ⟨s1, s2⟩ := evr_100 s hs
  choose F' a1 a2 using fun i => (F i).2
  have sub : closedBall p.1 (r / 2) ⊆ ball p.1 r := closedBall_subset_ball (half_lt_self hr)
  have exi_145 := dense_iUnion_interior_of_closed (f := fun o : Option ι => o.elim (ball p.1 (r / 2))ᶜ fun i =>
      closedBall p.1 (r / 2) ∩ (fun w => F' i (w, s w)) ⁻¹' {0}) (by
    rintro (_ | i)
    · exact isOpen_ball.isClosed_compl
    · exact ContinuousOn.preimage_isClosed_of_isClosed (fun w hw => (ContinuousAt.comp (g := F' i)
        (f := fun w => (w, s w)) (a1 i _ (s2 w (sub hw))).continuousAt
        (continuousAt_id.prodMk (s1 w (sub hw)).continuousAt)).continuousWithinAt) isClosed_closedBall isClosed_singleton)
    (Set.eq_univ_of_forall fun w => Set.mem_iUnion.2 (by
      by_cases hw : w ∈ ball p.1 (r / 2)
      · obtain ⟨i, hi⟩ := hF ⟨_, s2 w (sub (ball_subset_closedBall hw))⟩
        exact ⟨some i, ball_subset_closedBall hw, (a2 i _).symm.trans hi⟩
      · exact ⟨none, hw⟩))
  obtain ⟨w, h1, h2⟩ := exi_145.exists_mem_open isOpen_ball (nonempty_ball.2 (half_pos hr) : (ball p.1 (r / 2)).Nonempty)
  obtain ⟨_ | i, h3⟩ := Set.mem_iUnion.1 h1
  · exact (interior_subset h3 h2).elim
  refine ⟨i, analytic_ext fun q => (a2 i q).trans (hC G d _ h S Γ hc hS.isPreconnected (F' i)
    (fun p hp => (a1 i p hp).restrictScalars) ⟨w, s, (s1 w (sub (ball_subset_closedBall h2))).continuousAt, ?_⟩ q q.2)⟩
  filter_upwards [mem_interior_iff_mem_nhds.1 h3] with w' h4 using ⟨s2 w' (sub h4.1), h4.2⟩
end

section
variable {𝕃 : Type} [Field 𝕃] [CharZero 𝕃] [IsAlgClosed 𝕃] {I : ExtendedLieSubalgebraData g r M m} {c₀ : FiniteRelationWitnesses g M} {T : Fin (n + 1) → 𝕃}
  {ξ : Fin m → 𝕃} {c Y : ℕ} {LieBracketRetractConditions : MvPolynomial (Fin (n + 1)) ℤ} {𝒮 : Set (TM g r n m)} {Γ : Subgroup (GermExpressionBound (configuration_permutation_subgroup g r))}
  {ρ : Bool → Γ →* GermExpressionBound (g + r)}
theorem auxiliary_polynomial_differential_bound (polynomial_differential_condition_4 : zilber_pink_height_bound_1) (hP1 : F.scaled_corrections_mem_valuation_subring) (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (scaled_det_eq_of_mem_span : analytic_continuation_condition_4) (evr_100 : vector_submodule_of_matrix) (hA : coefficient_transformation_condition) (lw : Lw g M)
    (hT : IsTranscendenceBasis ℚ T) (hξ : ∀ i, ξ i ∈ divisor_section_space_1 T) (local_orbit_comparison : ExtendedAuxiliaryPolynomialBounds I c₀ T ξ c Y LieBracketRetractConditions 𝒮 Γ ρ) (G : PlaneCurveParametrizationData g r 𝕃) {l e : ℕ}
    (hl : 0 < l) (hU : ∀ a, PolarizedPeriodData l a → T 0 ^ e * G.U l a ∈ divisor_section_space_1 T ∧ T 0 ^ e * G.U' l a ∈ divisor_section_space_1 T)
    (root : ∀ k, G.j (G.ζ l k) = not_mem_of_residue_relations (2 * l) k) (commuting_matrix_polynomial_relation : ∀ p ∈ 𝒮, ∃ φ : divisor_section_space_1 T →+* ℂ, PeriodIsogenyData G c₀ e l T ξ (val φ) p ∧
      ∀ a, IsAlgebraic ℚ a → val φ a = G.j a) (s : 𝕃 ≃ₐ[matrix_submodule T] 𝕃) (hs : ∀ a, IsAlgebraic ℚ a → s a = a) :
    ∃ p ∈ 𝒮, PeriodIsogenyData G c₀ e l T ξ (fun a => G.j (s a)) p := by
  classical
  have hM := level_pos lw
  haveI : NeZero (32 * l ^ 2 * M ^ 2) := ⟨by positivity⟩
  let x : Fin m ⊕ Bool × {a : IntegralLieBracketBasis (g + r) // PolarizedPeriodData l a} → 𝕃 := Sum.elim ξ fun k => T 0 ^ e * cond k.1 (G.U' l k.2) (G.U l k.2)
  let f : ℂ → EquivariantFiltrationFamily (configuration_permutation_subgroup g r) (Fin m) → Fin m ⊕ Bool × {a : IntegralLieBracketBasis (g + r) // PolarizedPeriodData l a} → ℂ := fun w q =>
    Sum.elim q.2 fun k => w ^ e * lattice_span_locus_mono l c₀ (affine_row_derivative k.1 q.1) k.2
  have hx : ∀ k, x k ∈ divisor_section_space_1 T := by
    rintro (i | ⟨_ | _, a⟩)
    exacts [hξ i, (hU a a.2).1, (hU a a.2).2]
  let cls : Γ → Bool → upper_half_plane_relation (g + r) (ZMod (32 * l ^ 2 * M ^ 2)) := fun γ b => (ρ b γ).1.map Int.cast
  have h_mem_1036 : ∀ γ δ : Γ, cls γ = cls δ → ∀ w, ∀ p ∈ 𝒮, f w (exists_rational_matrix_polynomials γ.1 p.2) = f w (exists_rational_matrix_polynomials δ.1 p.2) := by
    intro γ δ e' w p hp
    funext k
    rcases k with i | ⟨b, a⟩
    · simp only [f, Sum.elim_inl, exists_rational_matrix_polynomials]
    · have hq := local_orbit_comparison.commuting_span_involution_bound.local_orbit_comparison.der_100 δ.1 δ.2 p hp
      have hp' := frame_representative_eq local_orbit_comparison b hq
      obtain ⟨-, -, _, h1⟩ := hA g r M lw c₀ (ρ b (γ * δ⁻¹)) (local_orbit_comparison.st b _).1 (representation_congruent_one local_orbit_comparison b _)
      have h2 := (h1 _ hp'.1 hp'.2.1 l hl).2 (by rw [map_mul, map_inv]; exact congruent_mul_inv_of_map_eq (congrFun e' b))
      have h3 := action_mul_apply h_le_2310 local_orbit_comparison (γ * δ⁻¹) δ hp
      rw [inv_mul_cancel_right] at h3
      show w ^ e * lattice_span_locus_mono l c₀ (affine_row_derivative b (exists_rational_matrix_polynomials γ.1 p.2).1) a = w ^ e * lattice_span_locus_mono l c₀ (affine_row_derivative b (exists_rational_matrix_polynomials δ.1 p.2).1) a
      rw [h3, affine_derivative_equivariant h_le_2310 scaled_det_eq_of_mem_span local_orbit_comparison (γ * δ⁻¹) hq b, h2]
  have exi_115 : ∀ w : Fin (n + 1) → ℂ, eval w (rename (finSuccEquiv n).symm (complexify_polynomial_1 (rename_option_variables LieBracketRetractConditions))) =
      eval (bounded_weighted_family_estimate w) (complexify_polynomial_1 (rename_option_variables LieBracketRetractConditions)) := fun w => eval_rename _ _ _
  have h_loc_8932 : ∀ w : Option (Fin n) → ℂ, bounded_weighted_family_estimate (fun i => w (finSuccEquiv n i)) = w := fun w =>
    (option_reindex_eq_iff.2 fun _ => rfl).symm
  let φ' : divisor_section_space_1 T →+* ℂ := (G.j.comp (s : 𝕃 →+* 𝕃)).comp (divisor_section_space_1 T).subtype
  have wed_100 : ∀ a ∈ divisor_section_space_1 T, val φ' a = G.j (s a) := fun a ha => scalar_extension_condition_1.val_of_cross_mul φ' ha
  obtain ⟨q, hq, e'⟩ := differential_bound_of_height_bound polynomial_differential_condition_4 hP1 x hx G.j (rename (finSuccEquiv n).symm (complexify_polynomial_1 (rename_option_variables LieBracketRetractConditions)))
    {a | ∃ q, (bounded_weighted_family_estimate a.1, q) ∈ 𝒮 ∧ a.2 = f (a.1 0) q}
    (by
      obtain ⟨p, hp⟩ := local_orbit_comparison.commuting_span_involution_bound.conn.nonempty
      exact ⟨(fun i => p.1 (finSuccEquiv n i), f _ p.2), p.2, by rwa [h_loc_8932], rfl⟩)
    (fun a ⟨q, hq, _⟩ => by rw [exi_115]; exact (local_orbit_comparison.commuting_span_involution_bound.local_orbit_comparison.mem _ hq).1)
    (fun wei_121 h0 => by
      rw [exi_115] at h0
      obtain ⟨r', hr, 𝓑, exi_122, h_loc_22413, blm_100⟩ := local_orbit_comparison.commuting_span_involution_bound.local_orbit_comparison.loc _ h0
      refine ⟨r', hr, Set.image2 (fun c t w => f (w 0) (exists_rational_matrix_polynomials (Function.invFun cls c).1 (t (bounded_weighted_family_estimate w)))) Set.univ 𝓑,
        Set.finite_univ.image2 _ exi_122, ?_, ?_⟩
      · rintro _ ⟨c, -, t, ht, rfl⟩
        have hm := fun w hw => (h_loc_22413 t ht).2 (bounded_weighted_family_estimate w) (projection_mem_ball hr hw)
        have hm' := fun w hw => local_orbit_comparison.commuting_span_involution_bound.local_orbit_comparison.der_100 _ (Function.invFun cls c).2 _ (hm w hw)
        refine ⟨fun k w hw => DifferentiableAt.differentiableWithinAt ?_, fun w hw => ⟨_, hm' w hw, rfl⟩⟩
        have d0 : DifferentiableAt ℂ (bounded_weighted_family_estimate (n := n)) w := differentiableAt_pi.2 fun o => differentiableAt_apply _ _
        have d1 : DifferentiableAt ℂ (fun w => t (bounded_weighted_family_estimate w)) w :=
          ((h_loc_22413 t ht).1 _ (projection_mem_ball hr hw)).differentiableAt.comp w d0
        have d2 : DifferentiableAt ℂ (fun w => act_on_analytic_coordinates (Function.invFun cls c).1 (t (bounded_weighted_family_estimate w)).1) w :=
          DifferentiableAt.comp (g := act_on_analytic_coordinates (Function.invFun cls c).1) (f := fun w => (t (bounded_weighted_family_estimate w)).1) w
            ((h_le_2310 _ _).2 _ ((local_orbit_comparison.commuting_span_involution_bound.local_orbit_comparison.mem _ (hm w hw)).2 _ (Function.invFun cls c).2)).1.differentiableAt d1.fst
        rcases k with i | ⟨b, a⟩
        · exact differentiableAt_pi.1 d1.snd i
        · have d3 : DifferentiableAt ℂ (fun w => lattice_span_locus_mono l c₀ (affine_row_derivative b (act_on_analytic_coordinates (Function.invFun cls c).1 (t (bounded_weighted_family_estimate w)).1)) a) w :=
            DifferentiableAt.comp (g := fun v => lattice_span_locus_mono l c₀ (affine_row_derivative b v) a)
              (f := fun w => act_on_analytic_coordinates (Function.invFun cls c).1 (t (bounded_weighted_family_estimate w)).1) w
              (analytic_at_period_transform evr_100 b (frame_representative_eq local_orbit_comparison b (hm' w hw)).1 (frame_representative_eq local_orbit_comparison b (hm' w hw)).2.1 l a).differentiableAt d2
          have analytic_complexity_bound : DifferentiableAt ℂ (fun w : Fin (n + 1) → ℂ => w 0 ^ e) w := by fun_prop
          simp only [f, Sum.elim_inr, exists_rational_matrix_polynomials]
          exact analytic_complexity_bound.fun_mul d3
      · rintro a ⟨q, hq, e⟩ ha
        obtain ⟨γ, hγ, t, ht, e'⟩ := blm_100 _ hq (projection_mem_ball hr ha)
        refine ⟨_, ⟨cls ⟨γ, hγ⟩, trivial, t, ht, rfl⟩, ?_⟩
        rw [e, show q = exists_rational_matrix_polynomials γ (t (bounded_weighted_family_estimate a.1)) from e']
        exact h_mem_1036 ⟨γ, hγ⟩ (Function.invFun cls (cls ⟨γ, hγ⟩))
          (Function.invFun_eq (f := cls) ⟨⟨γ, hγ⟩, rfl⟩).symm _ (bounded_weighted_family_estimate a.1, t (bounded_weighted_family_estimate a.1)) ((h_loc_22413 t ht).2 _ (projection_mem_ball hr ha)))
    (fun a ⟨q, hq, e⟩ => by
      obtain ⟨φ, ⟨u1, mem_subfield_of_algebraic_sequence, -, u4⟩, hφ⟩ := commuting_matrix_polynomial_relation _ hq
      have e0 : ∀ i, a.1 i = val φ (T i) := fun i => (option_reindex_eq_iff.1 (rfl : bounded_weighted_family_estimate a.1 = bounded_weighted_family_estimate a.1) i).trans (option_reindex_eq_iff.1 u1 i).symm
      refine ⟨φ, hφ, Prod.ext (funext e0) (e.trans (funext ?_))⟩
      rw [e0]
      rintro (i | ⟨_ | _, b⟩)
      exacts [mem_subfield_of_algebraic_sequence i, (u4 b b.2).1.symm, (u4 b b.2).2.symm])
    φ' (fun b hb => by rw [wed_100 b (algebraic_mem_section_space hb), hs b hb])
    (by
      have e1 : (eval (bounded_weighted_family_estimate fun i => val φ' (T i))).comp ((MvPolynomial.map (Int.castRingHom ℂ)).comp
          (rename (_root_.finSuccEquiv n) : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] _).toRingHom) = G.j.comp (eval_int_mv_polynomial T) :=
        ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [bounded_weighted_family_estimate, eval_int_mv_polynomial, wed_100 _ (scalar_extension_condition_1.coordinate_mem_generated T i), scalar_extension_condition_1.alg_equiv_fix_generator]
      rw [exi_115]
      have h_loc_16021 : LieBracketRetractConditions ≠ 0 := fun h_loc_16021 => local_orbit_comparison.nd (by rw [h_loc_16021]; exact dvd_zero _)
      refine fun h0 => mul_ne_zero (X_ne_zero (0 : Fin (n + 1))) h_loc_16021 ?_
      refine scalar_extension_condition_1.eval_int_mv_polynomial_injective hT.1 (G.j.injective ?_)
      rw [map_zero, map_zero]
      exact (DFunLike.congr_fun e1 (X 0 * LieBracketRetractConditions)).symm.trans h0)
  have hz : ∀ k, IsAlgebraic ℚ (G.ζ l k) := fun k => (isAlgebraic_algHom_iff G.j.toRatAlgHom G.j.injective).1 (by
    show IsAlgebraic ℚ (G.j (G.ζ l k))
    rw [root]; exact algebraic_of_positive_order (by omega) k)
  have e0 := wed_100 _ (scalar_extension_condition_1.coordinate_mem_generated T 0)
  refine ⟨_, hq, congrArg bounded_weighted_family_estimate (funext fun i => wed_100 _ (scalar_extension_condition_1.coordinate_mem_generated T i)), fun i => ?_, fun k => ?_, fun a ha => ⟨?_, ?_⟩⟩
  · exact (congrFun e' (.inl i)).symm.trans (wed_100 _ (hξ i))
  · show G.j (s (G.ζ l k)) = _
    rw [hs _ (hz k), root]
  · exact (wed_100 _ (hU a ha).1).symm.trans ((congrFun e' (.inr (false, ⟨a, ha⟩))).trans (congrArg (· ^ e * _) e0))
  · exact (wed_100 _ (hU a ha).2).symm.trans ((congrFun e' (.inr (true, ⟨a, ha⟩))).trans (congrArg (· ^ e * _) e0))
end

theorem field_algebra_of_valuation_group (hC : holds_for_admissible_forms.differential_subfield_condition) (h_le_2310 : holds_for_admissible_forms.analytic_coordinate_action_laws) (hE : scalar_extension_condition_1.intermediate_field_matrix_condition_4) (polynomial_differential_condition_4 : zilber_pink_height_bound_1) (hP1 : F.scaled_corrections_mem_valuation_subring) (scaled_det_eq_of_mem_span : analytic_continuation_condition_4) (evr_100 : vector_submodule_of_matrix) (hA : coefficient_transformation_condition)
    (hi : lattice_span_valuation_bound) : period_isogeny_automorphism_correspondence := by
  intro g r M m n lw 𝕃 _ _ _ I c₀ C' t S X₀ Z T ξ ev N c Y LieBracketRetractConditions 𝒮 Γ ρ D local_orbit_comparison p₀ hp₀ hind
  classical
  haveI := analytic_vanishing_of_mul_eq_zero hC h_le_2310 local_orbit_comparison.commuting_span_involution_bound.local_orbit_comparison local_orbit_comparison.commuting_span_involution_bound.conn
  have hT := D.mod.basis
  have hξ := coordinate_mem_divisor_section_space_1 D
  obtain ⟨e₀, he₀⟩ := sum_abs_tail_le hi lw D local_orbit_comparison
  let W : Fin (n + 1) → analytic_on_complex_ball 𝒮 := fun i => analytic_chart_of_analytic_at (fun p => p.1 (finSuccEquiv n i)) fun p _ =>
    ((ContinuousLinearMap.proj (finSuccEquiv n i)).comp (ContinuousLinearMap.fst ℂ _ _)).analyticAt p
  let augmented_inverse_family : MvPolynomial (Fin (n + 1)) ℚ →+* analytic_on_complex_ball 𝒮 := eval₂Hom ((algebraic_relation_of_cofinite_specializations 𝒮).comp (algebraMap ℚ ℂ)) W
  have h_loc_11716 : ∀ p : 𝒮, (eval_mv_power_series p).comp augmented_inverse_family = rational_polynomial_eval fun i => p.1.1 (finSuccEquiv n i) := fun p => lift_unique_1 fun i => by
    rw [rational_polynomial_eval_var, RingHom.comp_apply, eval₂Hom_X']; rfl
  have int : ∀ b : analytic_on_complex_ball 𝒮, (∀ p : 𝒮, eval_mv_power_series p b ∈ divisor_section_space_1 p.1.1) → augmented_inverse_family.IsIntegralElem b := fun b hb => by
    have c1 : Countable (MvPolynomial (Fin (n + 1)) ℚ) := Cardinal.mk_le_aleph0_iff.1
      (MvPolynomial.cardinalMk_le_max.trans (by simp))
    have c2 : Countable (Polynomial (MvPolynomial (Fin (n + 1)) ℚ)) := Cardinal.mk_le_aleph0_iff.1
      (Polynomial.cardinalMk_le_max.trans (by simp))
    obtain ⟨P, hP⟩ := exists_zero_series_of_countable_cover hC local_orbit_comparison.commuting_span_involution_bound.local_orbit_comparison local_orbit_comparison.commuting_span_involution_bound.conn (ι := {P : Polynomial (MvPolynomial (Fin (n + 1)) ℚ) // P.Monic})
      (fun P => P.1.eval₂ augmented_inverse_family b) fun p => by
        obtain ⟨P, h1, h2⟩ := mem_section_space_iff_integral.1 (scalar_extension_condition_1.mem_iff_forall_valuation_subrings.2 fun O h1 h2 => scalar_extension_condition_1.mem_iff_forall_valuation_subrings.1 (hb p) O
          (fun o => by simpa using h1 ((finSuccEquiv n).symm o)) h2 : eval_mv_power_series p b ∈ divisor_section_space_1 fun i => p.1.1 (finSuccEquiv n i))
        exact ⟨⟨P, h1⟩, by rw [Polynomial.hom_eval₂, h_loc_11716, h2]⟩
    exact ⟨P.1, P.2, hP⟩
  have coefficient_hom : ∀ i, augmented_inverse_family.IsIntegralElem (W i) := fun i => int _ fun p => scalar_extension_condition_1.coordinate_mem_generated p.1.1 _
  have iC : ∀ z, IsAlgebraic ℚ z → augmented_inverse_family.IsIntegralElem (algebraic_relation_of_cofinite_specializations 𝒮 z) := fun z hz => int _ fun _ => algebraic_mem_section_space hz
  let invariant_form_matrix : Fin m → analytic_on_complex_ball 𝒮 := fun i => analytic_chart_of_analytic_at (fun p => p.2.2 i) fun p _ =>
    ((ContinuousLinearMap.proj i).comp ((ContinuousLinearMap.snd ℂ _ _).comp
      (ContinuousLinearMap.snd ℂ _ _))).analyticAt p
  have iX : ∀ i, augmented_inverse_family.IsIntegralElem (invariant_form_matrix i) := fun i => int _ fun p => (exists_divisor_section_obstruction D local_orbit_comparison p.2).2.1 i
  let U : Bool → ℕ → IntegralLieBracketBasis (g + r) → analytic_on_complex_ball 𝒮 := fun b L a => analytic_chart_of_analytic_at (fun p => lattice_span_locus_mono L c₀ (affine_row_derivative b p.2.1) a) fun p hp =>
    AnalyticAt.comp (g := fun v => lattice_span_locus_mono L c₀ (affine_row_derivative b v) a) (f := fun p : TM g r n m => p.2.1)
      (analytic_at_period_transform evr_100 b (frame_representative_eq local_orbit_comparison b hp).1 (frame_representative_eq local_orbit_comparison b hp).2.1 L a) (analyticAt_fst.comp analyticAt_snd)
  have log_104 : ∀ b L a E (p : 𝒮), eval_mv_power_series p (W 0 ^ E * U b L a) = p.1.1 (finSuccEquiv n 0) ^ E * lattice_span_locus_mono L c₀ (affine_row_derivative b p.1.2.1) a :=
    fun b L a E p => by rw [map_mul, map_pow]; rfl
  have iU : ∀ b (L k E : ℕ) (a : IntegralLieBracketBasis (g + r)), 0 < L → ∑ i, |a (.inr (Fin.natAdd g i))| ≤ 4 * L * k → e₀ k ≤ E →
      augmented_inverse_family.IsIntegralElem (W 0 ^ E * U b L a) := fun b L k E a h1 h2 h3 => int _ fun p => by
    rw [log_104, finSuccEquiv_zero]; exact he₀ p p.2 b L k E a h1 h2 (.inr h3)
  obtain ⟨h_loc_14065, φ₀, e1, e2⟩ := local_orbit_comparison.homogeneous_system_of_integral_extension p₀ hp₀
  have h_inj_21 : AlgebraicIndependent ℚ fun i => p₀.1 (finSuccEquiv n i) := hind.comp _ (finSuccEquiv n).injective
  obtain ⟨j, hj⟩ := exists_extrema_of_bounded_zpow hT φ₀ (by rw [funext (option_reindex_eq_iff.1 e1)]; exact h_inj_21)
  have h_loc_10535 : ∀ i, j (T i) = p₀.1 (finSuccEquiv n i) := fun i => (hj _ (scalar_extension_condition_1.coordinate_mem_generated T i)).trans (option_reindex_eq_iff.1 e1 i)
  have h_loc_8329 : ∀ i, j (ξ i) = p₀.2.2 i := fun i => (hj _ (hξ i)).trans (e2 i).symm
  obtain ⟨h1, h2⟩ := augmented_inverse_integrality hE hT.1 augmented_inverse_family (eval_mv_power_series ⟨p₀, hp₀⟩) j (by
    rw [h_loc_11716]; exact lift_unique_1 fun i => by rw [rational_polynomial_eval_var, RingHom.comp_apply, rational_polynomial_eval_var, h_loc_10535])
  have wei_121 : p₀.1 (finSuccEquiv n 0) ≠ 0 := by rw [finSuccEquiv_zero]; exact leading_coordinate_ne_zero local_orbit_comparison hp₀
  have definable_bounded_integer_exists : ∀ (L : ℕ) k, ∃ z : 𝕃, 0 < L → z ∈ divisor_section_space_1 T ∧ j z = not_mem_of_residue_relations (2 * L) k := fun L k => by
    by_cases hL : 0 < L
    · obtain ⟨z, hz⟩ := h1 _ (iC _ (algebraic_of_positive_order (by omega : 0 < 2 * L) k))
      exact ⟨z, fun _ => hz⟩
    · exact ⟨0, fun h => (hL h).elim⟩
  have mem_of_determinant_product_equations : ∀ b (L : ℕ) a, ∃ z : 𝕃, 0 < L → j z = lattice_span_locus_mono L c₀ (affine_row_derivative b p₀.2.1) a := fun b L a => by
    by_cases hL : 0 < L
    · have nn : 0 ≤ ∑ i, |a (.inr (Fin.natAdd g i))| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      obtain ⟨z, -, hz⟩ := h1 _ (iU b L (∑ i, |a (.inr (Fin.natAdd g i))|).toNat _ a hL (by
        rw [Int.toNat_of_nonneg nn]; exact le_mul_of_one_le_left nn (by omega)) le_rfl)
      exact ⟨z / T 0 ^ _, fun _ => by rw [map_div₀, hz, log_104, map_pow, h_loc_10535, mul_div_cancel_left₀ _ (pow_ne_zero _ wei_121)]⟩
    · exact ⟨0, fun h => (hL h).elim⟩
  choose complex_valuation_condition map_zeta_ratio_inv_action using definable_bounded_integer_exists
  choose V v1 using mem_of_determinant_product_equations
  let G : PlaneCurveParametrizationData g r 𝕃 := ⟨complex_valuation_condition, V false, V true, j, affine_row_derivative false p₀.2.1, affine_row_derivative true p₀.2.1⟩
  refine ⟨G, e₀ r, ⟨by rw [show (fun i => G.j (ξ i)) = p₀.2.2 from funext h_loc_8329]; exact h_loc_14065,
    fun L hL => ⟨fun k => (map_zeta_ratio_inv_action L k hL.pos).2, fun a => ⟨v1 false L a hL.pos, v1 true L a hL.pos⟩⟩⟩, rfl, rfl,
    option_reindex_eq_iff.2 h_loc_10535, fun L hL e he => ?_⟩
  have relation_coefficients : ∀ b a, j (T 0 ^ e * V b L a) = eval_mv_power_series ⟨p₀, hp₀⟩ (W 0 ^ e * U b L a) := fun b a => by
    rw [log_104, map_mul, map_pow, h_loc_10535, v1 b L a hL.pos]
  have tuple_closure_hom := fun b a (ha : PolarizedPeriodData L a) => iU b L r e a hL.pos (sum_abs_period_tail_le ha) he
  have weighted_basis_element : ∀ b a, PolarizedPeriodData L a → T 0 ^ e * V b L a ∈ divisor_section_space_1 T := fun b a ha => by
    obtain ⟨z, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := h1 _ (tuple_closure_hom b a ha)
    rwa [← j.injective (definable_formula_exists_arrays.trans (relation_coefficients b a).symm)]
  have h3 : ∀ p ∈ 𝒮, ∃ φ : divisor_section_space_1 T →+* ℂ, PeriodIsogenyData G c₀ e L T ξ (val φ) p ∧ ∀ a, IsAlgebraic ℚ a → val φ a = G.j a := by
    intro p hp
    obtain ⟨ψ, hψ⟩ := h2 (eval_mv_power_series ⟨p, hp⟩)
    have k : ∀ b a, PolarizedPeriodData L a → val ψ (T 0 ^ e * V b L a) = val ψ (T 0) ^ e * lattice_span_locus_mono L c₀ (affine_row_derivative b p.2.1) a := fun b a ha => by
      rw [hψ _ (tuple_closure_hom b a ha) _ (relation_coefficients b a), log_104, hψ _ (coefficient_hom 0) _ (h_loc_10535 0)]; rfl
    exact ⟨ψ, ⟨option_reindex_eq_iff.2 fun i => hψ _ (coefficient_hom i) _ (h_loc_10535 i), fun i => (hψ _ (iX i) _ (h_loc_8329 i)).symm,
      fun k => hψ _ (iC _ (algebraic_of_positive_order (by have := hL.pos; omega) k)) _ (map_zeta_ratio_inv_action L k hL.pos).2,
      fun a ha => ⟨k false a ha, k true a ha⟩⟩, fun a ha => hψ _ (iC (j a) (ha.algHom j.toRatAlgHom)) a rfl⟩
  refine ⟨fun p hp => (h3 p hp).imp fun _ h => h.1, fun p hp e' => ?_, auxiliary_polynomial_differential_bound polynomial_differential_condition_4 hP1 h_le_2310 scaled_det_eq_of_mem_span evr_100 hA lw hT hξ local_orbit_comparison G hL.pos
    (fun a ha => ⟨weighted_basis_element false a ha, weighted_basis_element true a ha⟩) (fun k => (map_zeta_ratio_inv_action L k hL.pos).2) h3⟩
  obtain ⟨ψ, ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩, ha⟩ := h3 p hp
  obtain ⟨j', hj'⟩ := exists_extrema_of_bounded_zpow hT ψ (by rw [funext (option_reindex_eq_iff.1 u1), e']; exact h_inj_21)
  obtain ⟨s, hs⟩ := exists_action_comp_embedding hT j j' fun i => by rw [hj' _ (scalar_extension_condition_1.coordinate_mem_generated T i), option_reindex_eq_iff.1 u1 i, e', h_loc_10535]
  have k : ∀ a ∈ divisor_section_space_1 T, j (s a) = val ψ a := fun a h => (hs a).trans (hj' a h)
  have com_109 := (k _ (scalar_extension_condition_1.coordinate_mem_generated T 0)).symm
  exact ⟨s, fun a h => j.injective ((k a (algebraic_mem_section_space h)).trans (ha a h)),
    option_reindex_eq_iff.2 fun i => (k _ (scalar_extension_condition_1.coordinate_mem_generated T i)).trans (option_reindex_eq_iff.1 u1 i), fun i => (mem_subfield_of_algebraic_sequence i).trans (k _ (hξ i)).symm,
    fun i => (k _ (map_zeta_ratio_inv_action L i hL.pos).1).trans (triple_sub_one_mul_eq_zero i),
    fun a h => ⟨(k _ (weighted_basis_element false a h)).trans ((u4 a h).1.trans (congrArg (· ^ e * _) com_109)),
      (k _ (weighted_basis_element true a h)).trans ((u4 a h).2.trans (congrArg (· ^ e * _) com_109))⟩⟩
end is_admissible_matrix.galois_equivariant_correspondence_growth.level_subgroup
