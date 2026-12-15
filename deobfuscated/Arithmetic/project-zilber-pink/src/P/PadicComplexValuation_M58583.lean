import P.AdditionFormulaDerivatives_M18963
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials act_on_analytic_coordinates)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)

section
variable {g M m n : ℕ} {L : Type} [Field L] [CharZero L] (G : GeneralPosition_1 g L) (T : Fin (n + 1) → L) (ξ : Fin m → L)
def PadicComplexValuation (O : ValuationSubring L) (ι : G.K T ξ →ₐ[matrix_submodule T] L) : ValuationSubring (G.K T ξ) := O.comap (ι : G.K T ξ →+* L)

theorem valuation_coordinate_lt_one_iff (hP : valuation_conditions_comap_iff) (I : PairedCoordinateIndices g M m) (O : ValuationSubring L) (σ : L ≃ₐ[matrix_submodule T] L) (l : ℕ) (v v' : HomogeneousDerivationPolynomial g ℤ)
    (t : SelfAdjointLieProjection g M) : ((PadicComplexValuation G T ξ O (exists_residue_specialization _ σ)).valuation (G.x T ξ I.z) < 1 ↔ O.valuation (σ (ξ I.z)) < 1) ∧
    (uni_109 (G.x T ξ I.ζ) (G.a T ξ) (G.b T ξ) (PadicComplexValuation G T ξ O (exists_residue_specialization _ σ)) ↔ uni_109 (ξ I.ζ) G.U G.U' (exi_101 O σ)) ∧
    (int_102 l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (PadicComplexValuation G T ξ O (exists_residue_specialization _ σ)) t ↔
      int_102 l v v' (ξ I.ζ) (ξ I.z) G.U G.U' (exi_101 O σ) t) :=
  ⟨(hP g M _ _ (exists_residue_specialization (G.K T ξ) σ : G.K T ξ →+* L) O l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) t).1,
    (hP g M _ _ (algebraMap (G.K T ξ) L) (exi_101 O σ) l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) t).2⟩

theorem paired_derivation_identity (hP : valuation_conditions_comap_iff) (I : PairedCoordinateIndices g M m) (O : ValuationSubring ℂ) {σ : L ≃ₐ[matrix_submodule T] L} {l : ℕ} {c₀ : FiniteRelationWitnesses g M}
    {p : cross_ratios_in_subfield g n m} (h : cross_ratio_specialization G c₀ l T ξ (fun a => G.j (σ a)) p) (v v' : HomogeneousDerivationPolynomial g ℤ) (t : SelfAdjointLieProjection g M) :
    ((PadicComplexValuation G T ξ (O.comap G.j) (exists_residue_specialization _ σ)).valuation (G.x T ξ I.z) < 1 ↔ O.valuation (p.2.2 I.z) < 1) ∧
    (uni_109 (G.x T ξ I.ζ) (G.a T ξ) (G.b T ξ) (PadicComplexValuation G T ξ (O.comap G.j) (exists_residue_specialization _ σ)) ↔
      uni_109 (p.2.2 I.ζ) (bounded_doubled_coordinates l c₀ (affine_height_le_of_pullback_vanishes p.2)) (bounded_doubled_coordinates l c₀ (homogeneous_quotient_span_eq_iff p.2)) O) ∧
    (int_102 l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (PadicComplexValuation G T ξ (O.comap G.j) (exists_residue_specialization _ σ)) t ↔
      int_102 l v v' (p.2.2 I.ζ) (p.2.2 I.z) (bounded_doubled_coordinates l c₀ (affine_height_le_of_pullback_vanishes p.2)) (bounded_doubled_coordinates l c₀ (homogeneous_quotient_span_eq_iff p.2)) O t) := by
  have e1 : bounded_doubled_coordinates l c₀ (affine_height_le_of_pullback_vanishes p.2) = fun a => G.j (σ (G.U a)) := funext fun a => (h.2.2.2 a).1.symm
  have e2 : bounded_doubled_coordinates l c₀ (homogeneous_quotient_span_eq_iff p.2) = fun a => G.j (σ (G.U' a)) := funext fun a => (h.2.2.2 a).2.symm
  rw [e1, e2, h.2.1 I.z, h.2.1 I.ζ]
  exact hP g M _ _ (G.j.comp (exists_residue_specialization (G.K T ξ) σ : G.K T ξ →+* L)) O l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ)
    (G.b T ξ) t
end

theorem exists_finite_matrix_presentation {α : Type} [Finite α] (P : α → Prop) : ∃ B : Finset α, ∀ a, a ∈ B ↔ P a :=
  ⟨(Set.toFinite {a | P a}).toFinset, fun _ => Set.Finite.mem_toFinset _⟩

set_option maxHeartbeats 800000 in
theorem valuation_polynomial_estimate_of_field_hypotheses : number_field_valuation_condition_169 := by
  intro h_arg_12863 h_arg_8865 h_arg_4838 h_arg_9249 h_arg_407 admissible_group_condition h_arg_4945 h_arg_10668 h_arg_3062 finite_index_condition_56 h_arg_14824 h_arg_2905 differential_data h_loc_3168 h_le_6095 h_loc_10865 h_arg_9902 h_arg_8393 hJ2 h_le_5412 analytic_continuity_24 g M m n lv
  classical
  have M0 : 0 < M := lv.2.1.choose_spec.1.1
  obtain ⟨c1, h_arg_8865⟩ := h_arg_8865 g M m n lv
  obtain ⟨c2, h_arg_4838⟩ := h_arg_4838 g M m n lv
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, h_arg_12863⟩ := h_arg_12863 g c2 (Fin n)
  obtain ⟨_, h_arg_9249⟩ := h_arg_9249 g M m n lv.1 M0
  obtain ⟨_, finite_index_condition_56⟩ := finite_index_condition_56 g M m n lv
  refine ⟨(c1 + 1) * curve_point_vanishing_of_fiber_hypotheses + 1 + (c1 + 1) + M + curve_point_vanishing_of_fiber_hypotheses, ?_⟩
  intro L _ _ _ I c₀ t τ τ' S X Z T ξ ev N 𝔥 N₀ v K hD int_109 eventually_det_norm_controls_sum wed_100 hN
  have log_product_ratio_le_matrix_bound := hD.two
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨LieBracketRetractConditions, 𝒮, Γ, ρ, hC, s, hs, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := h_arg_8865 L I c₀ t τ τ' S X Z T ξ ev N hD ((exists_uniform_valuation_bound_of_is_algebraic (by omega)).trans int_109)
  replace hC := hC.mono (exists_uniform_valuation_bound_of_is_algebraic (Nat.le_add_right c1 1))
  have h_le_4436 : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨r, y, k, β, eve_101, R, hP, hG⟩ := h_arg_12863 (Fin m) (X ^ (c1 + 1) : ℕ) (rename_option_variables LieBracketRetractConditions) 𝒮 Γ ρ (by exact_mod_cast log_product_ratio_le_matrix_bound.trans h_le_4436)
    hC.size ⟨MvPolynomial.rename (finSuccEquiv n) LieBracketRetractConditions, by simp [rename_option_variables]⟩ hC.local_orbit_comparison hC.hs hC.conn hC.eval_sum_elim_eq_algebra_map_mul hC.four hC.finite_set_condition_6
    (h_arg_4838 L I c₀ S X Z T ξ ev N _ LieBracketRetractConditions 𝒮 Γ ρ hD.mod log_product_ratio_le_matrix_bound h_le_4436 hC)
  have hL := differential_data g M m n lv L I c₀ t τ τ' S X Z T ξ ev N _ LieBracketRetractConditions 𝒮 Γ ρ r y k β eve_101 R hD hC hP
  have hκ : ∀ i, ∃ κ : GermExpressionBound g, (∃ s, 0 < s ∧ rational_growth_condition (fun u => (β i u).2 I.z) s) → t.isLeft → κ ∈ trace_span_of_paired_scalars g M ∧ congruent_at_prime 32 κ.1 1 ∧
      ∃ b, number_field_evaluation_estimate M (sym b) c₀ ≠ 0 ∧ TwoPointTestFunction (fun u => invariant_form_block false (β i u).1) b ∧
        TwoPointTestFunction (fun u => invariant_form_block true (β i u).1) (act_on_analytic_coordinates κ b) := fun i => by
    by_cases h : (∃ s, 0 < s ∧ rational_growth_condition (fun u => (β i u).2 I.z) s) ∧ t.isLeft
    · obtain ⟨κ, h1, h2⟩ := (hL i h.1).1 h.2
      exact ⟨κ, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose κ hκ using hκ
  have hb := hD.mod.basis
  have definable_of_reindexed_polynomials : ∀ i, ξ i ∈ divisor_section_space_1 T := fun i => mem_of_nat_mul_mem hD.mod.pos (hD.mod.hs i).1
  have S0 : S I.z ≠ 0 := fun e => by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have : s.1 none = 0 := by
      have := reindex_fin_succ_apply (fun i => val ev (T i)) 0
      rw [finSuccEquiv_zero, ← s1] at this
      rw [this, hQ, scalar_extension_condition_1.residue_congr_mul ev (definable_of_reindexed_polynomials _) (scalar_extension_condition_1.aeval_mem_of_integral_coeffs _ definable_of_reindexed_polynomials Q), hD.mod.eval_eq_quadratic_remainder, e, zero_mul]
    exact (hC.local_orbit_comparison.mem s hs).1 (by simp [complexify_polynomial_1, rename_option_variables, this])
  have x0 : ξ I.z ≠ 0 := fun e => S0 (by rw [← hD.mod.eval_eq_quadratic_remainder, e, scalar_extension_condition_1.place_val_zero])
  have hN' : (N₀ : ℝ) ≤ Real.exp (X ^ (c1 + 1) : ℕ) := by
    have a : (N₀ : ℝ) ≤ 2 ^ (X ^ (c1 + 1)) := by exact_mod_cast hN.trans (Nat.pow_le_pow_right (by norm_num) h_le_4436)
    rw [← mul_one ((X ^ (c1 + 1) : ℕ) : ℝ), Real.exp_nat_mul]
    exact a.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  have s2' : sym (invariant_form_block false s.2.1) = τ := s2
  rcases hG s hs 𝔥 N₀ v K κ (s2' ▸ eventually_det_norm_controls_sum) wed_100 hN' with eval2_smul_of_is_homogeneous | ⟨ScaleDominates, h_arg_3187, h_arg_12344, hl⟩
  · left
    rw [s2'] at eval2_smul_of_is_homogeneous
    obtain ⟨𝔫, a, h1, h2, h3, h4, h5⟩ := eval2_smul_of_is_homogeneous
    refine ⟨𝔫, a, h1, h2, h3, h4, h5.trans ?_⟩
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  refine Or.inr ⟨LieBracketRetractConditions, ScaleDominates, hC.nd, hC.deg.trans (exists_uniform_valuation_bound_of_is_algebraic (by omega)), h_arg_3187, (scale_le_double_power log_product_ratio_le_matrix_bound h_arg_12344).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun l lp height_one_prime_weight prime_level => ?_⟩
  have SplittingSizeWitness : M < l := lt_trans (lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < X)) (exists_uniform_valuation_bound_of_is_algebraic (by omega))) prime_level
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 lv.1; omega)
  have hF : ∀ i v', (∃ s, 0 < s ∧ rational_growth_condition (fun u => (β i u).2 I.z) s) →
      IsFractionFieldImage K curve_point_vanishing_of_fiber_hypotheses fun γ : Γ => lam ρ l v v' (κ i) (R i) γ t := by
    intro i v' h
    rcases t with ⟨adjoint_relation_of_local_coordinates, c₁⟩ | t
    · obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, b, -, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := hκ i h rfl
      refine (hl l lp height_one_prime_weight i).1 ⟨b, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ (fun e => S0 ?_) v'
      have h_mem_2425 : invariant_form_block false s.2.1 ∈ holds_for_admissible_forms.weight_submonoid g := (hC.homogeneous_system_of_integral_extension s hs).1.1
      have e2 : τ' = arithmeticAction_1 (κ i).1 τ := by
        rw [← mul_vec_eq_zero_of_det_ne_zero, ← s2', homogeneous_quotient_span_eq_iff, e]
        exact ((h_le_5412 g _).2 _ ((hJ2 g).2.2.2 _ _ h_mem_2425).1).2.1
      obtain ⟨-, _, hk⟩ := h_loc_10865 g M lv c₀ (κ i) shifted_commutator_sandwich_eq_zero fun a b => dvd_trans (by norm_num) (mul_106 a b)
      rw [← hD.mod.eval_eq_quadratic_remainder, hD.ty.2.2.2.1, scalar_extension_condition_1.val_sub_1 ev (definable_of_reindexed_polynomials _) (definable_of_reindexed_polynomials _), hD.mod.eval_eq_quadratic_remainder, hD.mod.eval_eq_quadratic_remainder,
        (hD.loc.2.2.2.2.2 c₁).1, (hD.loc.2.2.2.2.2 c₁).2, e2, (hk τ hD.loc.1 hD.loc.2.2.1).2.1, sub_self]
    · exact (hl l lp height_one_prime_weight i).2 ((hL i h).2 rfl)
  obtain ⟨u₀, small_range_measure_transfer, graded_family_principle, hO, h_loc_5865⟩ := h_arg_3062 n r y hP.pos hP.ind
  have uH := h_loc_5865.1
  obtain ⟨q₀, hq₀⟩ := analytic_continuity_24 _ _ _ _ 𝒮 Γ hC.local_orbit_comparison hC.conn.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, ok, span_prime_eq_under_maximal_ideal, hφ, hσ⟩ := h_arg_407 g M m n lv L I c₀ T ξ _ LieBracketRetractConditions 𝒮 Γ ρ l hb definable_of_reindexed_polynomials hC lo _ hq₀ small_range_measure_transfer
  obtain ⟨eval_sum_eq_zero_map, e1, -⟩ := hφ s hs
  have eT : (fun j => val eval_sum_eq_zero_map (T j)) = fun j => val ev (T j) := funext fun j =>
    (reindex_fin_succ_apply (fun j => val eval_sum_eq_zero_map (T j)) j).symm.trans (by rw [← e1.1, s1, reindex_fin_succ_apply])
  haveI := (finite_index_condition_56 L I c₀ S X Z T ξ ev N l G hD.mod log_product_ratio_le_matrix_bound lp.pos ok).1
  have HomogeneousIsogenyWitness : ∀ a, G.U a ∈ divisor_section_space_1 T ∧ G.U' a ∈ divisor_section_space_1 T := fun a => by
    have := (h_arg_9249 L I c₀ S X Z T ξ ev N l G hD.mod log_product_ratio_le_matrix_bound lo ok).2.1 a
    have p0 : 0 < 2 ^ g * N := mul_pos (by positivity) hD.mod.pos
    exact ⟨mem_of_nat_mul_mem p0 (by push_cast; exact this.1), mem_of_nat_mul_mem p0 (by push_cast; exact this.2)⟩
  have exists_invariant_of_bounded_degree : scalar_extension_condition_1.Over (eval_int_mv_polynomial T) (MvPolynomial.X 0) (graded_family_principle.comap G.j) := fun x => by
    have e : G.j (eval_int_mv_polynomial T x) = eval_int_mv_polynomial (fun i => difference_eq_sum_self_pairings r y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (eval_int_mv_polynomial T) = eval_int_mv_polynomial fun i => difference_eq_sum_self_pairings r y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun span_prime_eq_under_maximal_ideal.1 (finSuccEquiv n i)
        rw [reindex_fin_succ_apply] at this
        simpa [eval_int_mv_polynomial] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (hO x).1), ?_⟩
    rw [(h_arg_9902 g M L ℂ G.j graded_family_principle l v v 0 (eval_int_mv_polynomial T x) G.U G.U' t).1, e]
    exact (hO x).2
  have mem : ∀ i (γ : Γ), (difference_eq_sum_self_pairings r y u₀, exists_rational_matrix_polynomials γ.1 (β i u₀)) ∈ 𝒮 := fun i γ =>
    hC.local_orbit_comparison.der_100 _ γ.2 _ ((hP.exists_integral_commutator_expansion i).2 u₀ uH)
  choose σ σa h_arg_5305 using fun i (γ : Γ) => hσ _ (mem i γ) rfl
  have mul : ∀ i (x a : Γ), exists_rational_matrix_polynomials (x * a).1 (β i u₀) = exists_rational_matrix_polynomials x.1 (exists_rational_matrix_polynomials a.1 (β i u₀)) := fun i x a =>
    Prod.ext (((hJ2 _).2.2.2 a.1 _ (hC.hs _ ((hP.exists_integral_commutator_expansion i).2 u₀ uH))).2.2.2 x.1) rfl
  have eqv : ∀ i i' (a b x : Γ), exists_residue_specialization (G.K T ξ) (σ i a) = exists_residue_specialization (G.K T ξ) (σ i' b) →
      exists_residue_specialization (G.K T ξ) (σ i (x * a)) = exists_residue_specialization (G.K T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [specialization_eq_of_relations G T ξ (h_arg_5305 _ _) (h_arg_5305 _ _)] at e ⊢
    have pa := (hC.homogeneous_system_of_integral_extension _ (mem i a)).1
    have pb := (hC.homogeneous_system_of_integral_extension _ (mem i' b)).1
    simp only [addition_formula_derivatives, Prod.mk.injEq] at e ⊢
    rw [mul, mul, (hC.modular_action_equivariance x _ (mem i a)).1, (hC.modular_action_equivariance x _ (mem i a)).2, (hC.modular_action_equivariance x _ (mem i' b)).1,
      (hC.modular_action_equivariance x _ (mem i' b)).2]
    exact ⟨e.1, evaluation_transfer_of_complex_tuple h_loc_10865 lv (hC.st _ _) lp.pos pa.1 pa.2.2.1 pb.1 pb.2.2.1 e.2.1,
      evaluation_transfer_of_complex_tuple h_loc_10865 lv (hC.st _ _) lp.pos pa.2.1 pa.2.2.2.1 pb.2.1 pb.2.2.2.1 e.2.2⟩
  obtain ⟨H, H1, H2, binary_cubic_covariant⟩ := exists_normal_finite_index_congruence_subgroup ρ (32 * l ^ 2 * M ^ 2) (by have := lp.pos; positivity)
  have h_loc_24484 : ∀ i (a : Γ), ∀ h ∈ H, exists_residue_specialization (G.K T ξ) (σ i (h * a)) = exists_residue_specialization (G.K T ξ) (σ i a) := fun i a h hh => by
    rw [specialization_eq_of_relations G T ξ (h_arg_5305 _ _) (h_arg_5305 _ _)]
    have pa := (hC.homogeneous_system_of_integral_extension _ (mem i a)).1
    simp only [addition_formula_derivatives, Prod.mk.injEq]
    rw [mul, (hC.modular_action_equivariance h _ (mem i a)).1, (hC.modular_action_equivariance h _ (mem i a)).2]
    obtain ⟨-, _, a1⟩ := h_loc_10865 g M lv c₀ _ (hC.st false h).1 (hC.st false h).2
    obtain ⟨-, _, a2⟩ := h_loc_10865 g M lv c₀ _ (hC.st true h).1 (hC.st true h).2
    exact ⟨rfl, ((a1 _ pa.1 pa.2.2.1).2.2 l lp.pos).2 (binary_cubic_covariant h hh _), ((a2 _ pa.2.1 pa.2.2.2.1).2.2 l lp.pos).2 (binary_cubic_covariant h hh _)⟩
  obtain ⟨I₀, hI⟩ := exists_finite_matrix_presentation fun ι : G.K T ξ →ₐ[matrix_submodule T] L =>
    ∃ σ : L ≃ₐ[matrix_submodule T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = exists_residue_specialization _ σ
  have hI' : (⋃ i, Set.range fun γ => exists_residue_specialization (G.K T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨⟨w, q⟩, hp, up⟩ := admissible_group_condition g M m n lv L I c₀ T ξ _ LieBracketRetractConditions 𝒮 Γ ρ l G hb definable_of_reindexed_polynomials HomogeneousIsogenyWitness hC lp.pos ok hφ s' h1
      obtain rfl : difference_eq_sum_self_pairings r y u₀ = w := span_prime_eq_under_maximal_ideal.1.trans (by simpa only [scalar_extension_condition_1.alg_equiv_fix_generator] using up.1.symm)
      obtain ⟨β', evr_100, rfl⟩ := hP.intertwining_operator_comparison u₀ uH q hp
      obtain ⟨i, γ, hγ, e⟩ := hP.all β' evr_100
      exact ⟨i, ⟨γ, hγ⟩, (specialization_eq_of_relations G T ξ (h_arg_5305 _ _) up).2 (by rw [e u₀ uH])⟩
  obtain ⟨constraint_indicator_product, joint_observable_filtration⟩ := h_arg_4945 n L T hb (G.K T ξ) _ I₀ exists_invariant_of_bounded_degree hI
  have z0 : ∀ i, (β i u₀).2 I.z ≠ 0 := fun i => by
    have : (β i u₀).2 I.z = _ := (h_arg_5305 i 1).2.1 I.z
    rw [this]; simpa using x0
  have iterate_diff_tendsto_in_measure : ∀ i, graded_family_principle.valuation ((β i u₀).2 I.z) < 1 → ∃ s, 0 < s ∧ rational_growth_condition (fun u => (β i u).2 I.z) s := fun i h => by
    have definable_formula_forall_of_reindex := (h_arg_2905 g M m n lv L I c₀ T ξ _ LieBracketRetractConditions 𝒮 Γ ρ r y (β i) hb definable_of_reindexed_polynomials hC (hP.exists_integral_commutator_expansion i)).1 I.z
    obtain ⟨s, -, h2⟩ := h_arg_10668 _ r y _ definable_formula_forall_of_reindex ⟨u₀, uH, z0 i⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (h_loc_5865.2.2 _ _ _ _ (one_analytic_and_order_zero r y).1 definable_formula_forall_of_reindex (one_analytic_and_order_zero r y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this)
  have prime_field_condition_of_nondegenerate := fun i (γ : Γ) v' (h : graded_family_principle.valuation ((β i u₀).2 I.z) < 1) =>
    h_arg_8393 g M m n lv L I c₀ t X T ξ _ LieBracketRetractConditions 𝒮 Γ ρ r y (β i) (eve_101 i) l (R i) γ (κ i) u₀ graded_family_principle v v' hb definable_of_reindexed_polynomials hD.ty x0 hC (hP.exists_integral_commutator_expansion i)
      h_loc_5865 (z0 i) lp SplittingSizeWitness (hP.eve_101 i).1 (hP.eve_101 i).2.2 (hP.exists_universal_support_polynomial i false).1 (hP.exists_universal_support_polynomial i false).2 (hκ i (iterate_diff_tendsto_in_measure i h))
  refine ⟨G, eval_sum_eq_zero_map, graded_family_principle.comap G.j, { hD with mod := { hD.mod with
      eval_eq_quadratic_remainder := fun i => by rw [← e1.2.1 i, determinant_product_equations_of_pos]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, by rw [← s2, ← mul_vec_eq_zero_of_det_ne_zero]; exact e1.2.2,
    h_arg_14824 g M m n lv L I c₀ t τ τ' S X Z T ξ ev N _ LieBracketRetractConditions 𝒮 Γ ρ l G hD hC lp lo ok, exists_invariant_of_bounded_degree, fun tendsto_coeff_sum_smul s' h => ?_, fun v' => ?_⟩
  · obtain ⟨ι, h1, h2⟩ := constraint_indicator_product (exists_residue_specialization _ s')
    have e : PadicComplexValuation G T ξ (graded_family_principle.comap G.j) (exists_residue_specialization _ s') = PadicComplexValuation G T ξ (graded_family_principle.comap G.j) ι := ValuationSubring.ext _ _ h2
    have a := valuation_coordinate_lt_one_iff G T ξ h_arg_9902 I (graded_family_principle.comap G.j) s' l v v t
    rw [← Finset.mem_coe, ← hI', Set.mem_iUnion] at h1
    obtain ⟨i, γ, rfl⟩ := h1
    have b := paired_derivation_identity G T ξ h_arg_9902 I graded_family_principle (h_arg_5305 i γ) v v t
    rw [e] at a
    exact a.2.1.1 (b.2.1.2 ((prime_field_condition_of_nondegenerate i γ v (b.1.1 (a.1.2 h))).1 tendsto_coeff_sum_smul))
  · obtain ⟨B, hB⟩ := exists_finite_matrix_presentation fun ι : G.K T ξ →ₐ[matrix_submodule T] L =>
      (PadicComplexValuation G T ξ (graded_family_principle.comap G.j) ι).valuation (G.x T ξ I.z) < 1 ∧
        int_102 l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (PadicComplexValuation G T ξ (graded_family_principle.comap G.j) ι) t
    have sat : IsSaturated_1 (graded_family_principle.comap G.j) B := fun ι h ι' h2 => by
      have e : PadicComplexValuation G T ξ (graded_family_principle.comap G.j) ι = PadicComplexValuation G T ξ (graded_family_principle.comap G.j) ι' := ValuationSubring.ext _ _ h2
      rw [hB] at h ⊢
      rwa [← e]
    refine ⟨B, ?_, sat, fun s' h1 h2 => ?_⟩
    · have u := h_le_6095 _ k K curve_point_vanishing_of_fiber_hypotheses (fun i => Set.range fun γ => exists_residue_specialization (G.K T ξ) (σ i γ)) B (fun i i' => ?_) fun i => ?_
      · rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
        have f := joint_observable_filtration B sat
        have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
        refine le_trans (Nat.le_of_mul_le_mul_right ?_ pos) (Nat.mul_le_mul_right _ (by omega : curve_point_vanishing_of_fiber_hypotheses ≤ _))
        calc B.card * K * I₀.card = B.card * I₀.card * K := by ring
          _ = (B ∩ I₀).card * K * Module.finrank (matrix_submodule T) (G.K T ξ) := by rw [f]; ring
          _ ≤ curve_point_vanishing_of_fiber_hypotheses * I₀.card * Module.finrank (matrix_submodule T) (G.K T ξ) := Nat.mul_le_mul_right _ u
          _ = _ := by ring
      · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
        rintro ⟨_, ⟨a, rfl⟩, b, e⟩
        ext ι
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
      · by_cases h : graded_family_principle.valuation ((β i u₀).2 I.z) < 1
        · exact h_loc_3168 Γ _ (fun γ => exists_residue_specialization (G.K T ξ) (σ i γ)) (fun γ => lam ρ l v v' (κ i) (R i) γ t) B K curve_point_vanishing_of_fiber_hypotheses H (eqv i i) (h_loc_24484 i) (fun a ha => (prime_field_condition_of_nondegenerate i a v' h).2
            ((paired_derivation_identity G T ξ h_arg_9902 I graded_family_principle (h_arg_5305 i a) v v' t).2.2.1 ((hB _).1 ha).2)) (hF i v' (iterate_diff_tendsto_in_measure i h))
        · have : ((B : Set _) ∩ Set.range fun γ => exists_residue_specialization (G.K T ξ) (σ i γ)) = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro _ ⟨h1, a, rfl⟩
            exact h ((paired_derivation_identity G T ξ h_arg_9902 I graded_family_principle (h_arg_5305 i a) v v' t).1.1 ((hB _).1 h1).1)
          rw [this]; simp
    · have a := valuation_coordinate_lt_one_iff G T ξ h_arg_9902 I (graded_family_principle.comap G.j) s' l v v' t
      exact (hB _).2 ⟨a.1.2 h1, a.2.2.2 h2⟩
end SiegelGeometry.weighted_degree_sequence_condition
