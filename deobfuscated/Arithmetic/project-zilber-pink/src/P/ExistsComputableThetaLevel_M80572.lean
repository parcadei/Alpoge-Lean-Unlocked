import P.EventuallyNormSubFderivLeSecondVariabl_M66701
import P.SumMulMapSubSum_M53372
import P.AnalyticCoordinatesOfInjectiveDeriv_M16102
import P.EvalAppendRenameRight_M22530
import P.UniformMatrixEstimateOfArithmetic_M83979

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.exponential_coordinate_list
open Matrix Complex finite_scale_index Filter Topology PeriodDomainRepresentation ArithmeticMatrix.L
open SiegelGeometry (WittCoordinateLift HomogeneousEliminationData)
open SiegelGeometry.F (exists_valuation_comparison_family)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open is_admissible_matrix (co exists_nonzero_twisted_power_sum is_semisimple_ad_of_commuting theta_coordinate_value_pow_four_transform)
open is_admissible_matrix.holds_for_admissible_forms (coordinate_locus coe_div_eq_coeff_div)
variable {n g r M : ℕ} {B : PeriodDomainRepresentation g} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ} {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {𝔲 : is_admissible_matrix.Sub r}

theorem exists_polynomial_coordinate_family (a : EmbeddingWeightHypotheses) {𝒯} (combine_algebra_blocks : is_admissible_matrix.ThetaMonodromyCriterion g r M 𝒯) : ∃ E, 0 < E ∧ ∀ β ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M, ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ k,
    co M (SiegelGeometry.arithmeticAction_1 β.1 T) k ^ (2 * E) = (SiegelGeometry.den β.1 T).det ^ E * co M T k ^ (2 * E) := by
  classical
  obtain ⟨e, e0, h⟩ := combine_algebra_blocks.mono
  refine ⟨e * (Fintype.card (SiegelGeometry.FiniteRelationWitnesses g M)).factorial, by positivity, fun β u T m k => ?_⟩
  obtain ⟨π, ζ, z, -, h⟩ := h β (is_admissible_matrix.germ_computable_of_mem a.l u)
  obtain ⟨s, s1, s2⟩ := h T m
  obtain ⟨t, -, t1⟩ := ((combine_algebra_blocks.mem β).1 u).2 T m
  have i : ∀ j : ℕ, (t ^ e) ^ j * co M T (k.1, (π k.1 ^ j) k.2) ^ e = (s ^ e) ^ j * co M T k ^ e := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      have := congrArg (· ^ e) (s2 (k.1, (π k.1 ^ j) k.2))
      simp only [t1, Pi.smul_apply, smul_eq_mul, mul_pow, z, mul_one] at this
      rw [pow_succ' (π k.1), Equiv.Perm.mul_apply, pow_succ, mul_assoc, this, mul_left_comm, ih]
      ring
  replace i := i (Fintype.card (SiegelGeometry.FiniteRelationWitnesses g M)).factorial
  rw [← Fintype.card_perm, pow_card_eq_one, Fintype.card_perm] at i
  by_cases c : co M T k = 0
  · simp [t1, c, e0.ne', Nat.factorial_ne_zero]
  rw [t1, Pi.smul_apply, smul_eq_mul, mul_pow, pow_mul _ e, ← s1, mul_comm 2 (e * _), pow_mul t, pow_mul t,
    mul_right_cancel₀ (pow_ne_zero e c) i]
  ring
theorem lifted_field_basis_transform {γ : matrix_transformation_group n} (h : real_matrix_condition D μ₀ (γ.1.map Int.cast)) {μ F} (m : μ ∈ prime_quotient_substitution_relations D μ₀) : γ.1.map Int.cast *ᵥ μ ∈ prime_quotient_substitution_relations D μ₀ ∧
    (IntegralDifferentialBasis D μ₀ (γ.1.map Int.cast *ᵥ μ) F → IntegralDifferentialBasis D μ₀ μ ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F :)) := by
  have e : exists_nonzero_twisted_power_sum (γ.1.map Int.cast) = γ.1.map Int.cast := Matrix.ext fun _ _ => ofReal_intCast _
  refine ⟨e ▸ S.transform_mem_substitution_relations h m, fun f => ⟨m, ?_, (rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_transpose _
    (isUnit_det_of_right_inverse (finite_scale_index.L.lift_mul_inv_and_inv_mul γ).1))).trans f.2.2⟩⟩
  change _ * ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) = -((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F)
  rw [← Matrix.mul_assoc, ← transpose_mul, ← e, S.lie_automorphism_iff_lift.1 h.2.1, e, transpose_mul, Matrix.mul_assoc, f.2.1, Matrix.mul_neg]
theorem full_rank_is_open {N : ℕ} {T : Type} [TopologicalSpace T] {F : T → Fin n → Fin N → ℂ} {v : T} (c : ContinuousAt F v) (h : (of (F v)).rank = N) :
    ∀ᶠ w in 𝓝 v, (of (F w)).rank = N := by
  obtain ⟨l, e⟩ := (of (F v)).mulVecLin.exists_leftInverse_of_injective (Submodule.finrank_eq_zero.1 (by
    have := (of (F v)).mulVecLin.finrank_range_add_finrank_ker
    rw [← Matrix.rank, h, Module.finrank_fin_fun] at this
    omega))
  replace e : LinearMap.toMatrix' l * of (F v) = 1 := by
    rw [← LinearMap.toMatrix'_toLin' (of (F v)), ← LinearMap.toMatrix'_comp, toLin'_apply', e, LinearMap.toMatrix'_id]
  exact (((continuous_const.matrix_mul continuous_id).matrix_det.continuousAt.comp c).eventually_ne
    ((congrArg det e).trans_ne (by simp))).mono fun w i => le_antisymm (rank_le_width _)
      ((((rank_of_isUnit _ ((isUnit_iff_isUnit_det _).2 (Ne.isUnit i))).trans (Fintype.card_fin N)).ge).trans (rank_mul_le_right _ _))

section
variable (fx : intermediate_field_valuation_condition_20) (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D) {e : TaggedMatrixPreservation D μ₀ r B 𝔲} {Λ : Subgroup (matrix_transformation_group n)} {k q : ℕ} {s : Finset (complex_coordinate_condition n ℚ)} {f : complex_coordinate_condition n ℚ → DifferentialGeneratingSystem D μ₀ → ℂ}
  (hf : ∀ χ ∈ s, IsForm_1 D μ₀ Λ k χ (f χ)) {σ} {ψ : B.P r → ℂ}
  (p : ∀ μ F, IntegralDifferentialBasis D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * sum_mul_map_sub_sum σ (of F) ^ k)
include fx h₀ hf p
theorem analytic_at_comp_of_eventually_mem {ι : Type} [Fintype ι] {Φ : (ι → ℂ) → B.P r} {v} (h : AnalyticAt ℂ (fun v => smooth_transition_chain_rule (Φ v)) v)
    (w : ∀ᶠ v in 𝓝 v, Φ v ∈ e.σ '' prime_quotient_substitution_relations D μ₀) : AnalyticAt ℂ (fun v => ψ (Φ v)) v := by
  obtain ⟨μ, m, e1⟩ := w.self_of_nhds
  obtain ⟨L, f1, f2⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ m).2
  let F := fun w i j => MvPolynomial.eval (smooth_transition_chain_rule (Φ w)) (L i j)
  have ana_103 : AnalyticAt ℂ F v := analyticAt_pi_iff.2 fun _ => analyticAt_pi_iff.2 fun _ => is_admissible_matrix.holds_for_admissible_forms.P.analytic_at_mv_polynomial_eval_of_coords h _
  rw [e1] at f1
  have ev : {w | ∃ μ, e.σ μ = Φ w ∧ IntegralDifferentialBasis D μ₀ μ (F w)} ∈ 𝓝 v := (w.and (full_rank_is_open ana_103.continuousAt f1.2.2)).mono
    fun w ⟨⟨μ, m, e1⟩, t⟩ => ⟨μ, e1, m, by have := f2 μ m; rwa [e1] at this, t⟩
  have a1 : ∀ χ ∈ s, AnalyticAt ℂ (fun w => f χ (F w)) v := fun χ t => analyticWithinAt_univ.1 ((((hf χ t).holo (F v) ⟨_, f1⟩).comp
    (ana_103.analyticWithinAt (s := {w | ∃ μ, e.σ μ = Φ w ∧ IntegralDifferentialBasis D μ₀ μ (F w)})) fun w t => t.imp fun _ => And.right).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds ev))
  have a2 : AnalyticAt ℂ (fun w => sum_mul_map_sub_sum σ (of (F w))) v := is_admissible_matrix.holds_for_admissible_forms.P.analytic_at_mv_polynomial_eval_of_coords (ξ := fun w (x : _ × _) => F w x.1 x.2)
    (analyticAt_pi_iff.2 fun x => is_admissible_matrix.holds_for_admissible_forms.P.analytic_at_mv_polynomial_eval_of_coords h _) σ
  exact (((Finset.analyticAt_fun_sum s a1).fun_pow q).fun_mul (a2.fun_pow k)).congr
    (mem_of_superset ev fun w ⟨μ, e1, t⟩ => (p _ _ t).symm.trans (congrArg ψ e1))
theorem exponential_coordinate_comparison (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (im : polynomial_relation_condition_15) {z : ℂ → B.P r} (hz : ∀ u ∈ matrix_point_compatibility, z u ∈ e.σ '' prime_quotient_substitution_relations D μ₀)
    (t1 : is_analytic_over (ex optional_place_transition) fun u => (is_admissible_matrix.transfer_invariant_valuation_predicate (z u).1, block_mem_lie_algebra_iff (z u).2)) (t2 : ∀ i j, (fun u => (Real.exp |(is_semisimple_ad_of_commuting (z u).1 i j).im| : ℂ)) ∈ ex optional_place_transition) :
    (fun u => ψ (z u)) ∈ ex optional_place_transition := by
  have m₀ : μ₀ ∈ prime_quotient_substitution_relations D μ₀ := mem_connectedComponentIn h₀
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨F, f1⟩ : ∃ F, IntegralDifferentialBasis D μ₀ μ₀ F := let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ m₀).2; ⟨_, l⟩
  choose! ν n1 power_growth_estimate_of_le_pow using hz
  choose! A t a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack using fun u (m : u ∈ matrix_point_compatibility) => (hi _ (n1 u m)).2
  obtain ⟨g1, g2, -⟩ := weighted_projectors_mul_inverse n D μ₀ h₀
  obtain ⟨-, -, C', N, g2⟩ := g2 μ₀ m₀
  have x1 : ∀ (c : ℝ) (φ : ℂ → ℂ), (∀ u ∈ matrix_point_compatibility, ‖φ u‖ ≤ Real.exp (c * ‖t u‖)) → φ ∈ ex optional_place_transition := fun c φ h => by
    refine ex_le_exp_mul (pow_mem ((ex optional_place_transition).smul_mem (prod_mem fun i (_ : i ∈ Finset.univ) => prod_mem fun j (_ : j ∈ Finset.univ) => t2 i j)
      (Real.exp 1 : ℝ)) ⌈|c| * C⌉₊) fun u _ m => (h u m).trans ?_
    simp only [Pi.pow_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul, ← ofReal_prod, ← ofReal_mul, ← Real.exp_sum, ← Real.exp_add,
      ← ofReal_pow, ← Real.exp_nat_mul, norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp, ← power_growth_estimate_of_le_pow u m]
    exact ((mul_le_mul (le_abs_self c) (le_one_sub_inv_mul u m) (norm_nonneg _) (abs_nonneg c)).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  have deformed_anticommutator : is_analytic_over (ex optional_place_transition) fun u => I • block_mem_lie_algebra_iff (t u) := .smul (.wei_100 fun i => .reindex_bounded_family (x1 1 _ fun u _ => ((norm_real _).trans_le
    (norm_le_pi_norm _ i)).trans (by linarith [Real.add_one_le_exp (1 * ‖t u‖)]))) I
  have cubic_parameter_bound : is_analytic_over (ex optional_place_transition) fun u => (A u).map ofReal *ᵥ μ₀ := ((t1.polynomial_expression_bound_map_of_monomials l).fg_adjoin_and_is_transcendence_basis deformed_anticommutator).eventually_common_zero_condition fun u m => by
    rw [← power_growth_estimate_of_le_pow u m, ← (hi _ (n1 u m)).1]; exact eq_sub_of_add_eq (a3 u m).symm
  replace cubic_parameter_bound : (fun u => (‖(A u).map ofReal *ᵥ μ₀‖ : ℂ)) ∈ ex optional_place_transition := norm_mem_iff_coordinates_mem.2 fun i => cubic_parameter_bound (LinearMap.proj i)
  replace cubic_parameter_bound : (fun u => ((C' * (1 + ‖(A u).map ofReal *ᵥ μ₀‖) ^ N : ℝ) : ℂ)) ∈ ex optional_place_transition := by
    simp only [ofReal_mul, ofReal_pow, ofReal_add, ofReal_one]
    exact (ex optional_place_transition).smul_mem (pow_mem (add_mem (one_mem _) cubic_parameter_bound) N) (C' : ℂ)
  have delta_le_initial_mul_pow_two : is_analytic_over (ex optional_place_transition) fun u => (A u)⁻¹.map ofReal := .exists_invertible_matrix_of_embeddings fun i j => mem_of_norm_le cubic_parameter_bound fun u _ m =>
    (norm_real ((A u)⁻¹ i j)).trans_le ((le_add_of_nonneg_left (abs_nonneg _)).trans (g2 _ (a1 u m) i j))
  have differential_criterion_of_chordal_bounds : is_analytic_over (ex optional_place_transition) fun u => ad D.L ℂ (-(I • block_mem_lie_algebra_iff (t u))) := deformed_anticommutator.polynomial_expression_bound_map_of_monomials (finite_scale_index.L.matrix_to_derivation_polynomial D.L ℂ ∘ₗ (-LinearMap.id))
  obtain ⟨F', e', index_le_threshold⟩ : ∃ F' : ℂ → DifferentialGeneratingSystem D μ₀, (∀ u, F' u = ((1 + ad D.L ℂ (-(I • block_mem_lie_algebra_iff (t u))))ᵀ * (((A u)⁻¹.map ofReal)ᵀ * of F) :)) ∧
      ∀ i j, (fun u => F' u i j) ∈ ex optional_place_transition := ⟨_, fun _ => rfl, (((is_analytic_over.const 1).add differential_criterion_of_chordal_bounds).trdeg_of_independent_coordinate_polynomials.mul (delta_le_initial_mul_pow_two.trdeg_of_independent_coordinate_polynomials.mul (.const (of F)))).exists_uniform_residue_bound⟩
  have scaled_height_le_dyadic_bound : (fun u => sum_mul_map_sub_sum σ (of (F' u))) ∈ ex optional_place_transition := polynomial_evaluation_closed (a := fun u (x : _ × _) => F' u x.1 x.2) (fun x => index_le_threshold x.1 x.2) σ
  have scaled_sq_le_base_constant : ∀ χ, (fun u => is_admissible_matrix.eval_product_coeff_relation (derivation_valuation_bound_mono ℂ χ ⬝ᵥ -(I • block_mem_lie_algebra_iff (t u)))) ∈ ex optional_place_transition := fun χ => x1 (‖2 * Real.pi * I‖ * ∑ i, ‖derivation_valuation_bound_mono ℂ χ i‖) _ fun u _ => by
    refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_mul, mul_assoc ‖_‖, Finset.sum_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (norm_nonneg _)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (by simpa [block_mem_lie_algebra_iff] using norm_le_pi_norm (t u) i) (norm_nonneg _)
  have scaled_product_le_constant : ∀ χ ∈ s, (fun u => f χ (F' u)) ∈ ex optional_place_transition := fun χ c => by
    obtain ⟨c', b'⟩ := (hf χ c).bdd _ _ f1
    refine ex_le_exp_mul ((ex optional_place_transition).smul_mem (scaled_sq_le_base_constant χ) (c' : ℂ)) fun u _ m => ?_
    rw [e', Pi.smul_apply, norm_smul, mul_comm]
    exact ((congrArg norm ((hf χ c).index _ ((S.G D ℂ 2).neg_mem ((S.G D ℂ 2).smul_mem I (S.phase_coefficient_condition (a2 u m)))) _ _ (iterate_two_pow_le_ack u m _ f1).1)).trans
      (norm_mul _ _)).trans_le (mul_le_mul_of_nonneg_left ((b' _ (g1 _ _ (a1 u m) (a1 u m)).2).trans
        ((le_abs_self _).trans_eq (norm_real _).symm)) (norm_nonneg _))
  refine ex_le_exp_mul (mul_mem (pow_mem (sum_mem scaled_product_le_constant) q) (pow_mem scaled_height_le_dyadic_bound k)) fun u _ m => ?_
  rw [← power_growth_estimate_of_le_pow u m, p _ (F' u) (e' u ▸ (iterate_two_pow_le_ack u m _ f1).2), Pi.mul_apply, Pi.pow_apply, Pi.pow_apply, Finset.sum_apply]
end
theorem exists_computable_theta_level {A S d J c c' t : ℂ} {q k E j : ℕ} (d0 : d ≠ 0) (complex_block_matrix : J ≠ 0) (h : c' ^ (2 * E) = d ^ E * c ^ (2 * E)) :
    (A ^ q * (S * d * J ^ q) ^ k) ^ (E * j) * (c'⁻¹ ^ (2 * E * (k * j)) * (J ^ (j * 1) * t)⁻¹ ^ (q * k * E)) =
      (A ^ q * S ^ k) ^ (E * j) * (c⁻¹ ^ (2 * E * (k * j)) * t⁻¹ ^ (q * k * E)) := by
  rw [pow_mul c'⁻¹, pow_mul c⁻¹, inv_pow c', inv_pow c, h, mul_inv, mul_inv]
  generalize (c ^ (2 * E))⁻¹ = x, t⁻¹ = y
  simp only [mul_pow, inv_pow]
  field_simp
  ring
theorem exists_scaled_comparison_maps (a : EmbeddingWeightHypotheses) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (exi_145 : intermediate_field_polynomial_condition_5) (fx : intermediate_field_valuation_condition_20) (im : polynomial_relation_condition_15) (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D) (e : TaggedMatrixPreservation D μ₀ r B 𝔲) {Γ Λ} (gp : e.matrix_subgroup_level_condition M Γ) (le : Λ ≤ Γ)
    (lv : F.CanonicalHeights_1) {h_arg_1246 h_arg_1630} (combine_algebra_blocks : is_admissible_matrix.ThetaMonodromyCriterion g r M h_arg_1246) (b : B.D.Base M θ h_arg_1630) {k : ℕ} {s : Finset (complex_coordinate_condition n ℚ)} {f : complex_coordinate_condition n ℚ → DifferentialGeneratingSystem D μ₀ → ℂ}
    (hf : ∀ χ ∈ s, IsForm_1 D μ₀ Λ k χ (f χ)) (c₀ : is_admissible_matrix.is_admissible_complex_matrix g r M × κ) : ∃ φ : B.P r → ℂ,
    (∀ μ F, IntegralDifferentialBasis D μ₀ μ F → exists_generators_with_coordinate_ratios (co M) θ (e.σ μ) c₀ ≠ 0 → (φ (e.σ μ) = 0 ↔ ∑ χ ∈ s, f χ F = 0)) ∧
    (∃ q N i j σ, (∀ F (u : transform_compatible (mollify_support_and_fderiv D μ₀) ℂ), sum_mul_map_sub_sum σ (F * u) = u.det ^ q * sum_mul_map_sub_sum σ F) ∧ ∀ μ F, IntegralDifferentialBasis D μ₀ μ F → sum_mul_map_sub_sum σ (of F) ≠ 0 ∧ φ (e.σ μ) =
      ((∑ χ ∈ s, f χ F) ^ q * sum_mul_map_sub_sum σ (of F) ^ k) ^ (N : ℕ) * ((co M (e.σ μ).1 c₀.1)⁻¹ ^ (i : ℕ) * (θ (e.σ μ).2 c₀.2)⁻¹ ^ (j : ℕ))) ∧
    (∀ γ ∈ Λ, ∀ μ ∈ prime_quotient_substitution_relations D μ₀, φ (e.σ (γ.1.map Int.cast *ᵥ μ)) = φ (e.σ μ)) ∧ ∀ W G Φ π 𝒰 U, W ⊆ e.σ '' prime_quotient_substitution_relations D μ₀ → ConvexEquivariantParametrization M W G Φ π →
      c₀ ∈ 𝒰 → Loc θ Φ c₀ 𝒰 U → AnalyticOnNhd ℂ (fun v => φ (Φ v)) U.Ω ∧ holds_after_finite_extension.SublatticeShiftAndTailConditions U fun v => φ (Φ v) := by
  obtain ⟨q, σ, q0, d1, d2⟩ := exi_145 n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨E, inverse_matrix_relations, hE⟩ := exists_polynomial_coordinate_family a combine_algebra_blocks
  obtain ⟨j, eventually_eq_of_equal_invariants, hj⟩ := b.full
  choose! F₁ f1 using fun μ m => show ∃ F, IntegralDifferentialBasis D μ₀ μ F from let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ m).2; ⟨_, l⟩
  have X : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, e.σ μ ∈ B.X r := fun μ m => ((e.pt μ _).1 ⟨m, rfl⟩).1
  obtain ⟨ψ, p⟩ : ∃ ψ : B.P r → ℂ, ∀ μ F, IntegralDifferentialBasis D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * sum_mul_map_sub_sum σ (of F) ^ k := by
    refine ⟨fun z => (∑ χ ∈ s, f χ (F₁ (l (is_admissible_matrix.transfer_invariant_valuation_predicate z.1, block_mem_lie_algebra_iff z.2)))) ^ q * sum_mul_map_sub_sum σ (of (F₁ (l (is_admissible_matrix.transfer_invariant_valuation_predicate z.1, block_mem_lie_algebra_iff z.2)))) ^ k, fun μ F h => ?_⟩
    obtain ⟨u, u0, u1⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ h.1).1 _ _ h (f1 μ h.1)
    simp only [← (hi μ h.1).1]
    rw [← Finset.sum_congr rfl fun χ m => (hf χ m).wt μ F h u u0, ← Finset.sum_mul, u1, d1, show F₁ μ = (of F * u :) from u1]
    ring
  refine ⟨fun z => ψ z ^ (E * j) * ((co M z.1 c₀.1)⁻¹ ^ (2 * E * (k * j)) * (θ z.2 c₀.2)⁻¹ ^ (q * k * E)), fun μ F h c => ?_,
    ⟨q, _, _, _, σ, d1, fun μ F h => ⟨(d2 μ F h).1, by rw [← p μ F h]⟩⟩, fun γ u μ m => ?_, fun W G Φ π 𝒰 U w h c o => ?_⟩
  · simp [p μ F h, (d2 μ F h).1, left_ne_zero_of_mul c, right_ne_zero_of_mul c, q0.ne', inverse_matrix_relations.ne', eventually_eq_of_equal_invariants.ne']
  · obtain ⟨β, u1, δ, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := gp.2.1 γ (le u)
    have m' := (lifted_field_basis_transform (F := 0) (gp.1.1 γ (le u)) m).1
    obtain ⟨v0, v⟩ := d2 _ _ (f1 _ m')
    obtain ⟨v1, v2⟩ := v γ β δ (is_admissible_matrix.germ_computable_of_mem a.l u1) (((lv _ M).1 δ).1 mem_subfield_of_algebraic_sequence).1 triple_sub_one_mul_eq_zero u4 μ m rfl
    have t := ((hj 1 fun y => θ y c₀.2).2 ⟨_, MvPolynomial.isHomogeneous_X ℂ c₀.2, fun _ _ => (MvPolynomial.eval_X _).symm⟩).2 δ mem_subfield_of_algebraic_sequence _ (X μ m).2
    rw [← v2, mul_ne_zero_iff, mul_ne_zero_iff, pow_ne_zero_iff q0.ne'] at v0
    simp only [p _ _ (f1 _ m'), p _ _ ((lifted_field_basis_transform (gp.1.1 γ (le u)) m).2 (f1 _ m'))]
    rw [Finset.sum_congr rfl fun χ m => (hf χ m).inv γ u _ _ (f1 _ m'), ← v2, v1, show θ (aeval_preserves_congruence β δ (e.σ μ)).2 c₀.2 = _ from t]
    exact exists_computable_theta_level v0.1.2 v0.2 (hE β u1 _ (X μ m).1 _)
  have w' : ∀ v ∈ U.Ω, Φ v ∈ e.σ '' prime_quotient_substitution_relations D μ₀ := fun v m => w (h.im.1.le ⟨v, (o.om.le m).1, rfl⟩)
  have c' := fun v (m : v ∈ U.Ω) => mul_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 (o.om.le m).2.2 _ c)
  refine ⟨fun v m => (AnalyticAt.pow ?_ _).mul (((((o.ana_103 v (o.om.le m).1).1 _).inv (c' v m).1).pow _).mul
    ((((o.ana_103 v (o.om.le m).1).2 _).inv (c' v m).2).pow _)), fun β xl => ?_⟩
  · exact analytic_at_comp_of_eventually_mem fx h₀ hf p (h.ana_103 v (o.om.le m).1).1 ((U.isOpen.eventually_mem m).mono w')
  obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := o.reduction_to_complete_local_rings β xl
  exact mem_entire_iff.1 (mul_mem (pow_mem (exponential_coordinate_comparison fx h₀ hf p weighted_projectors_mul_inverse im (fun u m => w' _ (xl.2.1 m)) t1 t2) _) (mul_mem (pow_mem matrix_submodule_bound_combined _) (pow_mem integral_base_of_positive_level _)))

theorem projective_equivalence_symm {κ : Type} {x y : κ → ℂ} (h : HomogeneousEliminationData x y) : HomogeneousEliminationData y x := let ⟨s, a, e⟩ := h; ⟨s⁻¹, inv_ne_zero a, by rw [e, inv_smul_smul₀ a]⟩
theorem homogeneous_elimination_trans_3 {κ : Type} {x y z : κ → ℂ} (h : HomogeneousEliminationData x y) (h' : HomogeneousEliminationData y z) : HomogeneousEliminationData x z :=
  let ⟨s, a, e⟩ := h; let ⟨t, b, e'⟩ := h'; ⟨t * s, mul_ne_zero b a, by rw [e', e, mul_smul]⟩
theorem analytic_action_of_weight_hypotheses (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (analytic_action_of_algebraic_data : AnalyticActionHypotheses) (d : form_zero_locus_characterization) (t : hypersurface_action_compatibility) (lc : analytic_polynomial_condition_11) (local_congruence_of_intertwining : arithmetic_degree_compatibility) (period_lattice_transform : arithmetic_height_compatibility) (al : arithmetic_polynomial_degree_condition_2) (mollify_support_and_fderiv : local_conjugate_weight_compatibility) (weighted_projectors_mul_inverse : zilber_pink_height_bound_13)
    (zero_free_polydisc_iff_ring_bifiltration : analytic_matrix_condition_4) (exi_145 : intermediate_field_polynomial_condition_5) (fx : intermediate_field_valuation_condition_20) (im : polynomial_relation_condition_15) : archimedean_polynomial_condition := fun g => is_admissible_matrix.ThresholdIndexedPath.mono (is_admissible_matrix.ThresholdIndexedPath.eve_100 (is_admissible_matrix.ThresholdIndexedPath.eve_100 (a.b.analytic_number_field_condition g) (local_congruence_of_intertwining g))
      (is_admissible_matrix.ThresholdIndexedPath.eve_100 (period_lattice_transform g) (is_admissible_matrix.ThresholdIndexedPath.eve_100 (al g) (uniform_matrix_estimate_of_arithmetic a d period_lattice_transform al g)))) fun M M0 ⟨⟨⟨c, h_arg_1246, g_of_lefschetz_and_symmetric_operators⟩, local_congruence_of_intertwining⟩, period_lattice_transform, al, a0⟩ r 𝔲 𝒟 lie_word_functional_list B κ _ θ h_arg_1630 b
        n D μ₀ e Γ h₀ gp W cl => by
  have combine_algebra_blocks := a.b.adm_100 g r M c h_arg_1246 g_of_lefschetz_and_symmetric_operators
  obtain ⟨-, local_congruence_of_intertwining⟩ := local_congruence_of_intertwining r 𝔲 𝒟 lie_word_functional_list B κ θ h_arg_1630 b
  obtain ⟨⟨𝒯, dyadic_quadratic_valuation_bound⟩, period_lattice_transform, -⟩ := period_lattice_transform r 𝔲 𝒟 lie_word_functional_list B κ θ h_arg_1630 b
  have top : exists_uniform_specialization_bounds D μ₀ ⊤ = prime_quotient_substitution_relations D μ₀ := Set.ext fun μ => and_iff_left (finite_scale_index.L.mem_rat_span_iff_forall_linear.2 fun _ => trivial)
  obtain ⟨ad, un, weighted_idempotent_presentation⟩ := (mollify_support_and_fderiv n D μ₀ h₀ g r B 𝔲 e).2.2.1 ⊤ (fun _ _ _ _ => trivial) μ₀ (top.ge (mem_connectedComponentIn h₀))
  have galois_valuation_estimate : lie_subspace_compatible (e.root_system_element ⊤) (e.σ μ₀) := ⟨ad.1.exists_spanning_field_generators a.l, finite_scale_index.L.lie_compatible_of_small_range ad.2⟩
  obtain ⟨G, Φ, π, exists_congruent_lift_of_small_coordinates⟩ := exists_iterate_stable_prime_subset a y d t lc analytic_action_of_algebraic_data.deriv_eq_sub_base_value M0 lie_word_functional_list galois_valuation_estimate
  obtain ⟨⟨T₁, s₁, z₁⟩, -⟩ := (al r 𝔲 𝒟 lie_word_functional_list B κ θ h_arg_1630 b _ _ galois_valuation_estimate (un le_top)).1
  have sum_mul_map_sub_sum := (a0 r 𝔲 𝒟 lie_word_functional_list B κ θ h_arg_1630 b _ _ galois_valuation_estimate).1
  rw [weighted_idempotent_presentation, top] at exists_congruent_lift_of_small_coordinates z₁ sum_mul_map_sub_sum
  have X := fun μ m => exists_congruent_lift_of_small_coordinates.im.2 ⟨μ, m, rfl⟩
  have st := (((zero_free_polydisc_iff_ring_bifiltration n D μ₀ h₀ Γ gp.1).1 W).1 cl).2
  obtain ⟨T, s, w⟩ := cl
  have wd : W ⊆ prime_quotient_substitution_relations D μ₀ := fun μ m => (w.le m).1
  have p1 : ∀ x ∈ B.X r, ∀ z ∈ B.X r, z ∈ mem_of_iterate_smul_relation M {x} → HomogeneousEliminationData (exists_generators_with_coordinate_ratios 𝒟.θ θ x) (exists_generators_with_coordinate_ratios 𝒟.θ θ z) := fun x m z m' i => (local_congruence_of_intertwining x m z m').2
    (orbit_locus_mono (W' := analytic_sequence_of_auxiliary_hypotheses _ x) (Set.singleton_subset_iff.2 ⟨is_admissible_matrix.mem_analytic_sequence_of_transform _ m.1, image_mem_iff_of_transform m, by simp⟩) i)
  have p2 : ∀ μ ∈ W, ∀ μ' ∈ prime_quotient_substitution_relations D μ₀, HomogeneousEliminationData (exists_generators_with_coordinate_ratios 𝒟.θ θ (e.σ μ)) (exists_generators_with_coordinate_ratios 𝒟.θ θ (e.σ μ')) → μ' ∈ W := fun μ m μ' m' i =>
    st.le ⟨μ, m, (gp.2.2 μ (wd m) μ' m').2.1 ((local_congruence_of_intertwining _ (X μ (wd m)) _ (X μ' m')).1 i)⟩
  let V := {z ∈ B.X r | ∃ μ ∈ W, HomogeneousEliminationData (exists_generators_with_coordinate_ratios 𝒟.θ θ (e.σ μ)) (exists_generators_with_coordinate_ratios 𝒟.θ θ z)}
  have projection_eq_of_bracket_eq_zero : ∀ z ∈ V, ∃ μ ∈ W, z ∈ mem_of_iterate_smul_relation M {e.σ μ} := fun z ⟨m, μ, i, j⟩ => by
    obtain ⟨γ, u, δ, v, _, ⟨μ', m', rfl⟩, k⟩ := z₁.ge ⟨m, fun f k => (is_admissible_matrix.vanishes_iff_of_homogeneous_elimination (s₁ k) j).2 ((z₁.le (mem_orbit_closure_of_mem ⟨μ, wd i, rfl⟩)).2 f k)⟩
    exact ⟨μ', p2 μ i μ' m' (homogeneous_elimination_trans_3 j (projective_equivalence_symm (p1 _ (X μ' m') z m ⟨γ, u, δ, v, _, rfl, k⟩))), γ, u, δ, v, _, rfl, k⟩
  suffices h : ∀ z ∈ B.X r, (∀ f ∈ {f ∈ exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (co M) θ) | ∀ z ∈ V, f z = 0}, f z = 0) → z ∈ V by
    obtain ⟨T', s', w'⟩ := ((period_lattice_transform ⊤).1 V).2 ⟨⟨_, fun _ m => m.1, Set.ext fun z => ⟨fun m => ⟨m.1, fun f i => i.2 z m⟩, fun m => h z m.1 m.2⟩⟩,
      fun x ⟨m, μ, i, j⟩ z k => ⟨mem_of_auxiliary_hypotheses k, μ, i, homogeneous_elimination_trans_3 j ((local_congruence_of_intertwining x m z (mem_of_auxiliary_hypotheses k)).2 (mem_orbit_closure_of_mem k))⟩⟩
    refine ⟨(· ∘ e.σ) '' T', Set.image_subset_iff.2 fun f m => ?_, Set.ext fun μ => ⟨fun m => ⟨wd m, Set.forall_mem_image.2
      (w'.le ⟨X μ (wd m), μ, m, 1, one_ne_zero, (one_smul _ _).symm⟩).2⟩, fun m => ?_⟩⟩
    · obtain ⟨k, P, i, -, rfl⟩ := s' m
      exact ⟨k, P, i, fun _ => trivial, rfl⟩
    · obtain ⟨-, μ', i, j⟩ := w'.ge ⟨X μ m.1, Set.forall_mem_image.1 m.2⟩
      exact p2 μ' i μ m.1 j
  intro z m h
  obtain ⟨T₀, s₀, z₀⟩ := sum_mul_map_sub_sum.1
  obtain ⟨γ, u, δ, v, _, ⟨p, m', rfl⟩, k⟩ := z₀.ge ⟨m, fun f i => h f ⟨s₀ i, fun z j => let ⟨μ, k, l⟩ := projection_eq_of_bracket_eq_zero z j
    (z₀.le (orbit_locus_mono (Set.singleton_subset_iff.2 (Set.mem_image_of_mem _ (wd k))) l)).2 f i⟩⟩
  replace k : z ∈ mem_of_iterate_smul_relation M {e.σ p} := ⟨γ, u, δ, v, _, rfl, k⟩
  refine ⟨m, p, w.ge ⟨m', fun F h_loc_19442 => ?_⟩, p1 _ (X p m') z m k⟩
  obtain ⟨j, S', f, f1, f2⟩ := s h_loc_19442
  obtain ⟨c₀, 𝒰, c0, chart_linear_comp_eq_transition, un⟩ := eventually_norm_sub_fderiv_le_second_variable a y analytic_action_of_algebraic_data M0 g_of_lefschetz_and_symmetric_operators b dyadic_quadratic_valuation_bound (X p m')
  obtain ⟨U, o⟩ := un _ G Φ π exists_congruent_lift_of_small_coordinates sum_mul_map_sub_sum
  obtain ⟨φ, g1, -, g2, lift_compatibility_of_intertwining⟩ := exists_scaled_comparison_maps a weighted_projectors_mul_inverse exi_145 fx im h₀ e gp le_rfl y.lv combine_algebra_blocks b (fun χ m => (f1 χ m).1) c₀
  replace g1 : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, e.σ μ ∈ coordinate_locus (B.X r) (exists_generators_with_coordinate_ratios (co M) θ) 𝒰 → (φ (e.σ μ) = 0 ↔ F μ = 0) ∧ ∃ v ∈ U.Ω, Φ v = e.σ μ := fun μ m i =>
    let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ m).2
    let ⟨v, l', l''⟩ := exists_congruent_lift_of_small_coordinates.im.1.ge ⟨μ, m, rfl⟩
    ⟨(g1 μ _ l (Finset.prod_ne_zero_iff.1 i.2 _ c0)).trans (f2 μ _ l).symm, v, o.om.ge ⟨l', l''.symm.subst (motive := (· ∈ _)) i⟩, l''⟩
  replace g2 : ∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → φ (Φ v') = φ (Φ v) := fun v m v' m' i => by
    obtain ⟨μ, l, e1⟩ := exists_congruent_lift_of_small_coordinates.im.1.le ⟨v, (o.om.le m).1, rfl⟩
    obtain ⟨μ', l', e2⟩ := exists_congruent_lift_of_small_coordinates.im.1.le ⟨v', (o.om.le m').1, rfl⟩
    obtain ⟨γ, u, s, s0, rfl⟩ := (gp.2.2 μ l μ' l').1.1 (by rw [e1, e2]; exact o.sep v m v' m' i)
    obtain rfl : s = 0 := S.eq_zero_of_dual_vanishes fun φ => (Submodule.mem_bot ℚ).1 (finite_scale_index.L.mem_rat_span_iff_forall_linear.1 s0 φ)
    rw [← e1, ← e2, finite_scale_index.L.ad_zero_2, add_zero, mul_one, g2 γ u μ l]
  obtain ⟨h1, v, m₁, e1⟩ := g1 p m' chart_linear_comp_eq_transition
  obtain ⟨P, zc⟩ := o.analytic_coordinates_of_injective_deriv ⟨v, m₁⟩
  obtain ⟨lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := lift_compatibility_of_intertwining _ G Φ π 𝒰 U subset_rfl exists_congruent_lift_of_small_coordinates c0 o
  obtain ⟨U', -, u1, mem_subfield_of_algebraic_sequence, P', -, triple_sub_one_mul_eq_zero⟩ := holds_after_finite_extension.P.exists_pullback_graph_subgroup a.G.f.siegel_differential_condition G _ U P U.Γ _ zc o.conn le_rfl (by rw [Subgroup.subgroupOf_self]; infer_instance)
    lift_compatibility_of_intertwining (fun γ u v m => g2 v m _ (U.der_100 γ u v m).1 (U.der_100 γ u v m).2.symm) level_subgroup_of_matrix_and_polynomial
  rw [u1, mem_subfield_of_algebraic_sequence] at triple_sub_one_mul_eq_zero
  obtain ⟨v', m₂, e2⟩ := (Set.ext_iff.1 triple_sub_one_mul_eq_zero fun o => Option.elim o 0 (U.x v)).1 <| MvPolynomial.mem_zeroLocus_iff.2 fun R i => by_contra fun c => by
    have ev : ∀ x, MvPolynomial.eval x (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R) =
        MvPolynomial.eval (fun o => Option.elim o 0 x) R := fun x => (is_admissible_matrix.eval_bind_2 _ _ _).trans (congrArg (MvPolynomial.eval · R)
          (funext (Option.rec (map_zero _) fun _ => MvPolynomial.eval_X _)))
    obtain ⟨f, l, l'⟩ := (is_admissible_matrix.holds_for_admissible_forms.analytic_differential_condition_holds_7 _ _ (B.X r) (exists_generators_with_coordinate_ratios (co M) θ) 𝒰 c₀ c0).1
      (MvPolynomial.bind₁ (fun o => Option.elim o 0 MvPolynomial.X) R)
    simp only [ev] at l'
    refine (l' _ (X p m')).2 ⟨chart_linear_comp_eq_transition, by rw [← e1, ← show U.x v = coe_div_eq_coeff_div _ _ _ (Φ v) from congrFun o.x v]; exact c⟩
      ((is_admissible_matrix.vanishes_iff_of_homogeneous_elimination l (exists_homogeneous_elimination_1 y combine_algebra_blocks b (X p m') k).1).1 (h f ⟨l, fun z j => ?_⟩))
    obtain ⟨μ, j, j'⟩ := projection_eq_of_bracket_eq_zero z j
    refine (is_admissible_matrix.vanishes_iff_of_homogeneous_elimination l (exists_homogeneous_elimination_1 y combine_algebra_blocks b (X μ (wd j)) j').1).2 (by_contra fun c => ?_)
    obtain ⟨c, c'⟩ := (l' _ (X μ (wd j))).1 c
    obtain ⟨h2, v', m₂, e2⟩ := g1 μ (wd j) c
    exact c' (MvPolynomial.mem_zeroLocus_iff.1 ((Set.ext_iff.1 triple_sub_one_mul_eq_zero _).2 ⟨v', m₂, congrArg₂ (fun a b o => Option.elim o a b)
      ((congrArg φ e2).trans (h2.2 ((w.le j).2 F h_loc_19442))) ((congrFun o.x v').trans (congrArg _ e2))⟩) R i)
  exact h1.1 (((congrArg φ e1).symm.trans (g2 v' m₂ v m₁ (funext fun j => congrFun e2 (some j)))).trans (congrFun e2 none))
end ArithmeticMatrix.exponential_coordinate_list
