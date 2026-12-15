import P.ExistsComputableThetaLevel_M80572

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace ArithmeticAlgebra.BoundedPolynomialData
open is_admissible_matrix.holds_for_admissible_forms (coordinate_locus coe_div_eq_coeff_div)
open MvPolynomial in
theorem exists_homogeneous_coordinate_polynomial_1 {A κ : Type} (Y : Set A) (θ : A → κ → ℂ) {𝒰 : Finset κ} {c₀} (c0 : c₀ ∈ 𝒰) {f : MvPolynomial (Option κ) ℂ} {c}
    (d : f.totalDegree ≤ c) : ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous ((1 + 𝒰.card) * (c + 1)) ∧ ∀ T ∈ Y,
      (eval (θ T) Q ≠ 0 ↔ T ∈ coordinate_locus Y θ 𝒰 ∧ eval (coe_div_eq_coeff_div θ c₀ 𝒰 T) f ≠ 0) := by
  have p : ∀ j, (X j * ∏ k ∈ 𝒰, (X k : MvPolynomial κ ℂ)).IsHomogeneous (1 + 𝒰.card) := fun j => (isHomogeneous_X ℂ j).mul (by
    simpa using IsHomogeneous.prod 𝒰 (fun i => (X i : MvPolynomial κ ℂ)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ i)
  let q := fun o : Option κ => o.elim (X c₀ ^ (1 + 𝒰.card)) fun j => X j * ∏ k ∈ 𝒰, (X k : MvPolynomial κ ℂ)
  refine ⟨∑ i ∈ .range (f.totalDegree + 1), q (some c₀) ^ (c - i + 1) * aeval q (homogeneousComponent i f), .sum _ _ _ fun i u => ?_,
    fun T m => ?_⟩
  · rw [show c + 1 = c - i + 1 + i by have := Finset.mem_range.1 u; omega, mul_add]
    exact ((p c₀).pow _).mul ((homogeneousComponent_isHomogeneous i f).aeval q (Option.rec (isHomogeneous_X_pow _ _) p))
  by_cases z : ∏ k ∈ 𝒰, θ T k = 0
  · exact iff_of_false (by simp [q, z]) fun u => u.1.2 z
  have n := Finset.prod_ne_zero_iff.1 z _ c0
  have e : (fun o => eval (θ T) (q o)) = eval (θ T) (q (some c₀)) • coe_div_eq_coeff_div θ c₀ 𝒰 T := funext fun o => by
    cases o <;> simp [q, coe_div_eq_coeff_div, SiegelGeometry.F.exists_intermediate_field_with_indep_generators] <;> field_simp
    ring
  rw [and_iff_right ⟨m, z⟩, map_sum, Finset.sum_congr rfl fun i u => show _ = eval (θ T) (q (some c₀)) ^ (c + 1) *
    eval (coe_div_eq_coeff_div θ c₀ 𝒰 T) (homogeneousComponent i f) by
      rw [map_mul, map_pow, aeval_eq_bind₁, is_admissible_matrix.eval_bind_2, e, is_admissible_matrix.homogeneous_ideal_vanishes_smul (homogeneousComponent_isHomogeneous i f), ← mul_assoc, ← pow_add]
      rw [Finset.mem_range] at u
      congr 2; omega, ← Finset.mul_sum, ← map_sum, sum_homogeneousComponent]
  simp [q, n, z]

open Matrix Complex finite_scale_index ArithmeticMatrix Filter Topology ArithmeticMatrix.PeriodDomainRepresentation ArithmeticMatrix.L ArithmeticMatrix.exponential_coordinate_list
open SiegelGeometry.F (exists_valuation_comparison_family)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open is_admissible_matrix (co is_semisimple_ad_of_commuting)
variable {n g r M : ℕ} {B : PeriodDomainRepresentation g} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ} {D : ApproximateRootTranslations n} {μ₀ : complex_coordinate_condition n ℂ} {𝔲 : is_admissible_matrix.Sub r}
  (weighted_projectors_mul_inverse : zilber_pink_height_bound_13) (fx : intermediate_field_valuation_condition_20) (im : polynomial_relation_condition_15) (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D) (e : TaggedMatrixPreservation D μ₀ r B 𝔲)
include weighted_projectors_mul_inverse fx im h₀
theorem exists_exponential_summability : ∃ (F' : complex_coordinate_condition n ℂ → DifferentialGeneratingSystem D μ₀) (η : complex_coordinate_condition n ℚ → complex_coordinate_condition n ℂ → ℝ), (∀ μ ∈ prime_quotient_substitution_relations D μ₀, IntegralDifferentialBasis D μ₀ μ (F' μ)) ∧ 0 ≤ η ∧
    (∀ Λ k χ f, IsForm_1 D μ₀ Λ k χ f → ∃ C : ℝ, ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ‖f (F' μ)‖ ≤ η χ μ * C) ∧ ∀ ν : ℂ → complex_coordinate_condition n ℂ, (∀ u ∈ matrix_point_compatibility, ν u ∈ prime_quotient_substitution_relations D μ₀) →
      (is_analytic_over (ex optional_place_transition) fun u => (is_admissible_matrix.transfer_invariant_valuation_predicate (e.σ (ν u)).1, block_mem_lie_algebra_iff (e.σ (ν u)).2)) → (∀ i j, (fun u => (Real.exp |(is_semisimple_ad_of_commuting (e.σ (ν u)).1 i j).im| : ℂ)) ∈ ex optional_place_transition) →
        (∀ i j, (fun u => F' (ν u) i j) ∈ ex optional_place_transition) ∧ ∀ χ, (fun u => (η χ (ν u) : ℂ)) ∈ ex optional_place_transition := by
  have m₀ : μ₀ ∈ prime_quotient_substitution_relations D μ₀ := mem_connectedComponentIn h₀
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨F, f1⟩ : ∃ F, IntegralDifferentialBasis D μ₀ μ₀ F := let ⟨_, l, _⟩ := (fx n D μ₀ h₀ g r B 𝔲 e _ m₀).2; ⟨_, l⟩
  choose! A t a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack using fun μ m => (hi μ m).2
  obtain ⟨g1, g2, -⟩ := weighted_projectors_mul_inverse n D μ₀ h₀
  obtain ⟨-, -, C', N, g2⟩ := g2 μ₀ m₀
  refine ⟨_, fun χ μ => ‖is_admissible_matrix.eval_product_coeff_relation (derivation_valuation_bound_mono ℂ χ ⬝ᵥ -(I • block_mem_lie_algebra_iff (t μ)))‖, fun μ m => (iterate_two_pow_le_ack μ m _ f1).2, fun _ _ => norm_nonneg _, fun Λ k χ f h =>
    (h.bdd _ _ f1).imp fun c' b' μ m => ((congrArg norm (h.index _ ((S.G D ℂ 2).neg_mem ((S.G D ℂ 2).smul_mem I (S.phase_coefficient_condition (a2 μ m)))) _ _
      (iterate_two_pow_le_ack μ m _ f1).1)).trans (norm_mul _ _)).trans_le (mul_le_mul_of_nonneg_left (b' _ (g1 _ _ (a1 μ m) (a1 μ m)).2) (norm_nonneg _)),
    fun ν n1 t1 t2 => ?_⟩
  have x1 : ∀ (c : ℝ) (φ : ℂ → ℂ), (∀ u ∈ matrix_point_compatibility, ‖φ u‖ ≤ Real.exp (c * ‖t (ν u)‖)) → φ ∈ ex optional_place_transition := fun c φ h => by
    refine ex_le_exp_mul (pow_mem ((ex optional_place_transition).smul_mem (prod_mem fun i (_ : i ∈ Finset.univ) => prod_mem fun j (_ : j ∈ Finset.univ) => t2 i j)
      (Real.exp 1 : ℝ)) ⌈|c| * C⌉₊) fun u _ m => (h u m).trans ?_
    simp only [Pi.pow_apply, Pi.smul_apply, Finset.prod_apply, smul_eq_mul, ← ofReal_prod, ← ofReal_mul, ← Real.exp_sum, ← Real.exp_add,
      ← ofReal_pow, ← Real.exp_nat_mul, norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    exact ((mul_le_mul (le_abs_self c) (le_one_sub_inv_mul _ (n1 u m)) (norm_nonneg _) (abs_nonneg c)).trans_eq (mul_assoc _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  have deformed_anticommutator : is_analytic_over (ex optional_place_transition) fun u => I • block_mem_lie_algebra_iff (t (ν u)) := .smul (.wei_100 fun i => .reindex_bounded_family (x1 1 _ fun u _ => ((norm_real _).trans_le
    (norm_le_pi_norm _ i)).trans (by linarith [Real.add_one_le_exp (1 * ‖t (ν u)‖)]))) I
  have cubic_parameter_bound : is_analytic_over (ex optional_place_transition) fun u => (A (ν u)).map ofReal *ᵥ μ₀ := ((t1.polynomial_expression_bound_map_of_monomials l).fg_adjoin_and_is_transcendence_basis deformed_anticommutator).eventually_common_zero_condition fun u m => by
    rw [← (hi _ (n1 u m)).1]; exact eq_sub_of_add_eq (a3 _ (n1 u m)).symm
  replace cubic_parameter_bound : (fun u => (‖(A (ν u)).map ofReal *ᵥ μ₀‖ : ℂ)) ∈ ex optional_place_transition := norm_mem_iff_coordinates_mem.2 fun i => cubic_parameter_bound (LinearMap.proj i)
  replace cubic_parameter_bound : (fun u => ((C' * (1 + ‖(A (ν u)).map ofReal *ᵥ μ₀‖) ^ N : ℝ) : ℂ)) ∈ ex optional_place_transition := by
    simp only [ofReal_mul, ofReal_pow, ofReal_add, ofReal_one]
    exact (ex optional_place_transition).smul_mem (pow_mem (add_mem (one_mem _) cubic_parameter_bound) N) (C' : ℂ)
  have delta_le_initial_mul_pow_two : is_analytic_over (ex optional_place_transition) fun u => (A (ν u))⁻¹.map ofReal := .exists_invertible_matrix_of_embeddings fun i j => mem_of_norm_le cubic_parameter_bound fun u _ m =>
    (norm_real ((A (ν u))⁻¹ i j)).trans_le ((le_add_of_nonneg_left (abs_nonneg _)).trans (g2 _ (a1 _ (n1 u m)) i j))
  have differential_criterion_of_chordal_bounds : is_analytic_over (ex optional_place_transition) fun u => ad D.L ℂ (-(I • block_mem_lie_algebra_iff (t (ν u)))) := deformed_anticommutator.polynomial_expression_bound_map_of_monomials (finite_scale_index.L.matrix_to_derivation_polynomial D.L ℂ ∘ₗ (-LinearMap.id))
  refine ⟨(((is_analytic_over.const 1).add differential_criterion_of_chordal_bounds).trdeg_of_independent_coordinate_polynomials.mul (delta_le_initial_mul_pow_two.trdeg_of_independent_coordinate_polynomials.mul (.const (of F)))).exists_uniform_residue_bound, fun χ => x1 (‖2 * Real.pi * I‖ * ∑ i, ‖derivation_valuation_bound_mono ℂ χ i‖) _ fun u _ =>
    ((norm_real _).trans (norm_norm _)).trans_le ((norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_))⟩
  rw [norm_mul, mul_assoc ‖_‖, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)) (norm_nonneg _)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (by simpa [block_mem_lie_algebra_iff] using norm_le_pi_norm (t (ν u)) i) (norm_nonneg _)
variable (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (exi_145 : intermediate_field_polynomial_condition_5) {Γ} (gp : e.matrix_subgroup_level_condition M Γ) {c h_arg_1246 h_arg_1630} (g_of_lefschetz_and_symmetric_operators : is_admissible_matrix.Num_100 g M c h_arg_1246) (b : B.D.Base M θ h_arg_1630) (k : ℕ)
  (s : Finset (complex_coordinate_condition n ℚ)) {G : holds_after_finite_extension.TranslatedThresholdFamily} {Φ π} (h : ConvexEquivariantParametrization M (e.σ '' prime_quotient_substitution_relations D μ₀) G Φ π)
include a y exi_145 gp g_of_lefschetz_and_symmetric_operators b h
theorem exists_analytic_form_combination {c₀ : is_admissible_matrix.is_admissible_complex_matrix g r M × κ} {𝒰 : Finset _} {U} (c : c₀ ∈ 𝒰) (o : Loc θ Φ c₀ 𝒰 U) : ∃ Ψ : _ → ℂ, holds_after_finite_extension.SublatticeShiftAndTailConditions U Ψ ∧ ∀ f : complex_coordinate_condition n ℚ → DifferentialGeneratingSystem D μ₀ → ℂ,
    (∀ χ ∈ s, IsForm_1 D μ₀ Γ k χ (f χ)) → ∃ φ : _ → ℂ, (AnalyticOnNhd ℂ φ U.Ω ∧ (∀ v ∈ U.Ω, ∀ v' ∈ U.Ω, U.x v = U.x v' → φ v' = φ v) ∧
      ∃ C : ℝ, ∀ v ∈ U.Ω, ‖φ v‖ ≤ C * ‖Ψ v‖) ∧ ∀ v ∈ U.Ω, ∀ μ F, IntegralDifferentialBasis D μ₀ μ F → Φ v = e.σ μ →
      (φ v = 0 ↔ ∑ χ ∈ s, f χ F = 0) := by
  obtain ⟨q, σ, q0, d1, d2⟩ := exi_145 n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨l, C, hi⟩ := im n D μ₀ h₀ g r B 𝔲 e
  obtain ⟨E, inverse_matrix_relations, hE⟩ := exists_polynomial_coordinate_family a (a.b.adm_100 g r M _ h_arg_1246 g_of_lefschetz_and_symmetric_operators)
  obtain ⟨j, eventually_eq_of_equal_invariants, hj⟩ := b.full
  obtain ⟨F₁, η, f1, eta_pos, f2, map_ring_bifiltration_exp_mul_exp⟩ := exists_exponential_summability weighted_projectors_mul_inverse fx im h₀ e
  have X : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, e.σ μ ∈ B.X r := fun μ m => h.im.2 ⟨μ, m, rfl⟩
  have w' : ∀ v ∈ U.Ω, Φ v ∈ e.σ '' prime_quotient_substitution_relations D μ₀ := fun v m => h.im.1.le ⟨v, (o.om.le m).1, rfl⟩
  choose! ν n1 power_growth_estimate_of_le_pow using id w'
  have c' := fun v (m : v ∈ U.Ω) => mul_ne_zero_iff.1 (Finset.prod_ne_zero_iff.1 (o.om.le m).2.2 _ c)
  refine ⟨fun v => ((∑ χ ∈ s, (η χ (ν v) : ℂ)) ^ q * sum_mul_map_sub_sum σ (of (F₁ (ν v))) ^ k) ^ (E * j) *
    ((co M (Φ v).1 c₀.1)⁻¹ ^ (2 * E * (k * j)) * (θ (Φ v).2 c₀.2)⁻¹ ^ (q * k * E)), fun β xl => ?_, fun f hf => ?_⟩
  · obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := o.reduction_to_complete_local_rings β xl
    obtain ⟨index_le_threshold, scaled_sq_le_base_constant⟩ := map_ring_bifiltration_exp_mul_exp _ (fun u m => n1 _ (xl.2.1 m)) (t1.eventually_common_zero_condition fun u m => by rw [power_growth_estimate_of_le_pow _ (xl.2.1 m)])
      fun i j => ex_le_exp_mul (t2 i j) fun u _ m => by rw [power_growth_estimate_of_le_pow _ (xl.2.1 m)]
    have scaled_product_le_constant := sum_mem fun χ (_ : χ ∈ s) => scaled_sq_le_base_constant χ
    rw [Finset.sum_fn] at scaled_product_le_constant
    exact mem_entire_iff.1 (mul_mem (pow_mem (mul_mem (pow_mem scaled_product_le_constant q) (pow_mem (polynomial_evaluation_closed (a := fun u (x : _ × _) => F₁ (ν (β u)) x.1 x.2)
      (fun x => index_le_threshold x.1 x.2) σ) k)) _) (mul_mem (pow_mem matrix_submodule_bound_combined _) (pow_mem integral_base_of_positive_level _)))
  obtain ⟨ψ, p⟩ : ∃ ψ : B.P r → ℂ, ∀ μ F, IntegralDifferentialBasis D μ₀ μ F → ψ (e.σ μ) = (∑ χ ∈ s, f χ F) ^ q * sum_mul_map_sub_sum σ (of F) ^ k := by
    refine ⟨fun z => (∑ χ ∈ s, f χ (F₁ (l (is_admissible_matrix.transfer_invariant_valuation_predicate z.1, block_mem_lie_algebra_iff z.2)))) ^ q * sum_mul_map_sub_sum σ (of (F₁ (l (is_admissible_matrix.transfer_invariant_valuation_predicate z.1, block_mem_lie_algebra_iff z.2)))) ^ k, fun μ F h => ?_⟩
    obtain ⟨u, u0, u1⟩ := (fx n D μ₀ h₀ g r B 𝔲 e μ h.1).1 _ _ h (f1 μ h.1)
    simp only [← (hi μ h.1).1]
    rw [← Finset.sum_congr rfl fun χ m => (hf χ m).wt μ F h u u0, ← Finset.sum_mul, u1, d1, show F₁ μ = (of F * u :) from u1]
    ring
  choose! t ht using fun χ m => f2 _ _ _ _ (hf χ m)
  refine ⟨fun v => ψ (Φ v) ^ (E * j) * ((co M (Φ v).1 c₀.1)⁻¹ ^ (2 * E * (k * j)) * (θ (Φ v).2 c₀.2)⁻¹ ^ (q * k * E)),
    ⟨fun v m => ((analytic_at_comp_of_eventually_mem fx h₀ hf p (h.ana_103 v (o.om.le m).1).1 ((U.isOpen.eventually_mem m).mono w')).pow _).mul
      (((((o.ana_103 v (o.om.le m).1).1 _).inv (c' v m).1).pow _).mul ((((o.ana_103 v (o.om.le m).1).2 _).inv (c' v m).2).pow _)),
    fun v m v' m' i => ?_, ((∑ χ ∈ s, |t χ|) ^ q) ^ (E * j), fun v m => ?_⟩, fun v m μ F u w => ?_⟩
  · obtain ⟨μ, m₁, e1⟩ := w' v m
    obtain ⟨μ', m₂, e2⟩ := w' v' m'
    obtain ⟨γ, u, z, z0, rfl⟩ := (gp.2.2 μ m₁ μ' m₂).1.1 (by rw [e1, e2]; exact o.sep v m v' m' i)
    obtain rfl : z = 0 := S.eq_zero_of_dual_vanishes fun φ => (Submodule.mem_bot ℚ).1 (finite_scale_index.L.mem_rat_span_iff_forall_linear.1 z0 φ)
    rw [finite_scale_index.L.ad_zero_2, add_zero, mul_one] at m₂ e2
    obtain ⟨β, u1, δ, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := gp.2.1 γ u
    obtain ⟨v0, v⟩ := d2 _ _ (f1 _ m₂)
    obtain ⟨v1, v2⟩ := v γ β δ (is_admissible_matrix.germ_computable_of_mem a.l u1) (((y.lv _ M).1 δ).1 mem_subfield_of_algebraic_sequence).1 triple_sub_one_mul_eq_zero u4 μ m₁ rfl
    have t := ((hj 1 fun y => θ y c₀.2).2 ⟨_, MvPolynomial.isHomogeneous_X ℂ c₀.2, fun _ _ => (MvPolynomial.eval_X _).symm⟩).2 δ mem_subfield_of_algebraic_sequence _ (X μ m₁).2
    rw [← v2, mul_ne_zero_iff, mul_ne_zero_iff, pow_ne_zero_iff q0.ne'] at v0
    simp only [← e1, ← e2, p _ _ (f1 _ m₂), p _ _ ((lifted_field_basis_transform (gp.1.1 γ u) m₁).2 (f1 _ m₂))]
    rw [Finset.sum_congr rfl fun χ m => (hf χ m).inv γ u _ _ (f1 _ m₂), ← v2, v1, show θ (aeval_preserves_congruence β δ (e.σ μ)).2 c₀.2 = _ from t]
    exact exists_computable_theta_level v0.1.2 v0.2 (hE β u1 _ (X μ m₁).1 _)
  · simp only [show ψ (Φ v) = _ from power_growth_estimate_of_le_pow v m ▸ p _ _ (f1 _ (n1 v m)), ← ofReal_sum, norm_mul, norm_pow]
    rw [← mul_assoc (_ ^ (E * j)) (_ ^ (E * j)), ← mul_pow, ← mul_assoc (_ ^ q), ← mul_pow]
    gcongr
    rw [Complex.norm_of_nonneg (Finset.sum_nonneg fun χ _ => eta_pos χ _), Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ u => (ht χ u _ (n1 v m)).trans ((mul_comm _ _).trans_le
      (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (Finset.single_le_sum (fun ψ _ => abs_nonneg (t ψ)) u)) (eta_pos χ _))))
  · simp [show ψ (Φ v) = _ from w ▸ p μ F u, (d2 μ F u).1, (c' v m).1, (c' v m).2, q0.ne', inverse_matrix_relations.ne', eventually_eq_of_equal_invariants.ne']
end ArithmeticAlgebra.BoundedPolynomialData
