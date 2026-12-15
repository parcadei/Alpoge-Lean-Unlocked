import P.LieFactorIsomorphism_M84930
import P.PrimeQuotientEstimate_M01167
import P.ExistsQuarticDuplicationMatrix_M43448
import P.AnalyticIntermediateFieldConditionHold_M08162
import P.AevalPreservesCongruence_M12908
import P.MatrixBoundsOfEntrywiseApprox_M67937
import P.LocalCongruenceOfIntertwining_M77392

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.PolynomialPresentation.AnalyticPolynomial_2
open finite_scale_index MvPolynomial IntegralExtensionTheory IntegralExtensionTheory.DualDerivationBasis PolynomialSpan_4 U.Pol_101 PolynomialMethods.K
open SiegelGeometry (HomogeneousEliminationData)

theorem theta_analytic_estimate {D : IsHypersurfacePresentation} {κ μ : Type} [Fintype κ] [Fintype μ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} (c : holds_after_finite_extension.HomogeneousConePresentation D) (ana_103 : AnalyticOnNhd ℂ (fun v => θ (c.pt v)) c.Ω)
    (li : weighted_adjoint_sum_eq_basis_sum c.Ω fun v => θ (c.pt v)) (scaled_product_le : subfield_analytic_condition c.Ω fun v => θ (c.pt v)) {k R : ℕ} {a₀ : μ → MvPolynomial κ ℂ} (com_109 : 0 < k)
    (h : ∀ m, (a₀ m).IsHomogeneous k) (exists_uniform_adjoint_residual_bound : PositiveTraceInvolution D.X θ fun y => exists_ball_eventually_regular a₀ (θ y)) (b : ContainsSpecialLinear_1 R) (n : Fintype.card κ ≤ R) (n' : Fintype.card μ ≤ R)
    (l : k ≤ R) (y : bounded_automorphy_condition R (· ∈ PeriodGrowthBounds D.X θ)) (y' : bounded_automorphy_condition R (· ∈ PeriodGrowthBounds D.X fun y => exists_ball_eventually_regular a₀ (θ y))) : ∃ a : μ → MvPolynomial κ ℂ,
      (∀ m, (a m).IsHomogeneous k ∧ ZeroFreePolydisc (A 90 R) (a m)) ∧ ∀ y ∈ D.X, HomogeneousEliminationData (exists_ball_eventually_regular a₀ (θ y)) (exists_ball_eventually_regular a (θ y)) := by
  classical
  have translation_operator : PositiveTraceInvolution c.Ω (fun v => θ (c.pt v)) fun v => exists_ball_eventually_regular a₀ (θ (c.pt v)) := fun v m =>
    let ⟨u, t, e, P, p1, p2, projection_eq_of_bracket_eq_zero⟩ := exists_uniform_adjoint_residual_bound _ (c.bij.1 v m).1; ⟨u, t, e, P, p1, p2, fun w o => projection_eq_of_bracket_eq_zero _ (c.bij.1 w o).1⟩
  obtain ⟨g₀, L⟩ := PolynomialEvaluation_6.analytic_intermediate_field_condition_holds _ κ μ c.Ω _ k a₀ c.op.1 ana_103 li com_109 h translation_operator
  rw [period_growth_chart_eq c θ] at y
  rw [period_growth_chart_eq c fun y => exists_ball_eventually_regular a₀ (θ y)] at y'
  have z : 0 ∉ PeriodGrowthBounds c.Ω fun v => exists_ball_eventually_regular a₀ (θ (c.pt v)) := fun ⟨v, m, s, s0, e⟩ => smul_ne_zero s0 (translation_operator v m).1 e.symm
  obtain ⟨a, a1, a2⟩ := small PolynomialMatrix.exists_siegel_transform PolynomialMatrix.torsion_vanishing_of_degree_bound b n n' l y y' z g₀ fun γ d g x m =>
    exists_quartic_duplication_matrix SmoothMap.analytic_matrix_criterion_1 SmoothMap.germ_rigidity_of_local_constancy c.op.1 c.op.2.2.1 ana_103.differentiableOn scaled_product_le com_109 z d g (L _ (g 0 (Metric.mem_ball_self one_pos))) m
  exact ⟨a, a1, fun y m => a2 _ ((period_growth_chart_eq c θ).le (image_mem_period_growth_bounds θ m))⟩
theorem proj_comp_smul_add {B κ ι : Type} [Fintype κ] [Fintype ι] {X : Set B} {η : B → κ → ℂ} {Z : B → ι → ℂ} {R : ℕ} (b : ContainsSpecialLinear_1 R) (n : Fintype.card κ ≤ R)
    (n' : Fintype.card ι ≤ R) (h : bounded_automorphy_condition R (joint_value_condition X η Z)) : bounded_automorphy_condition (A 1 R) (· ∈ PeriodGrowthBounds X η) := by
  have : ScaleDominates (det_102 b) (Fintype.card κ) 0 := ⟨n⟩
  have : ScaleDominates (det_102 b) (Fintype.card ι) 0 := ⟨n'⟩
  have : ScaleDominates (det_102 b) R 0 := ⟨le_rfl⟩
  have h1 := HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 b) h
  have h2 := (HasBoundedRelationComplexity.ex (T := period_point_functional) (S := fun _ x z => joint_value_condition X η Z (x, z)) (h := h1)).symplectic_similitude_restriction (S' := fun _ x => x ∈ PeriodGrowthBounds X η) fun _ x =>
    ⟨fun ⟨y, m, s, s0, e⟩ => ⟨(1 : ℂ) • Z y, y, m, s, 1, s0, one_ne_zero, Prod.ext e rfl⟩,
      fun ⟨_, y, m, s, _, s0, _, e⟩ => ⟨y, m, s, s0, congrArg Prod.fst e⟩⟩
  exact bounded_relation_estimate b (h := h2)
section
variable {n r M R R' : ℕ} {L : IntegralLieBracket n} {J J' : Fin n → ℝ} {θ : Fin r → DifferentialGeneratingSystem L J → ℂ} {Λ : Subgroup (GL (Fin n) ℤ)} {ζ : ℂ}
theorem bounded_form_system_iff : BoundedFormSystem L J θ Λ R ζ ↔ level_set_condition L (prime_quotient_substitution_relations L J) (mollify_support_and_fderiv L J) (fun _ => Λ) θ 0 R ζ :=
  ⟨fun h => ⟨h.card, (let ⟨k, a, b, c, e⟩ := h.form
      ⟨k, a, b, fun i => (prime_quotient_estimate L).1 (c i), fun j f hf => e j f ((prime_quotient_estimate L).2 hf)⟩), h.ne, h.sep, h.alg, h.eqn⟩,
   fun ⟨a, ⟨k, b, c, e, g⟩, p, q, s, t⟩ =>
    ⟨a, ⟨k, b, c, fun i => (prime_quotient_estimate L).2 (e i), fun j f hf => g j f ((prime_quotient_estimate L).1 hf)⟩, p, q, s, t⟩⟩
theorem bounded_form_system_iff_projective_criterion : BoundedFormSystem L J θ (norm_kronecker_eq_mul L J M) R ζ ↔ ProjectiveImageCriterion L J θ M R ζ :=
  ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩, fun h => ⟨h.1, h.2, h.3, h.4, h.5, h.6⟩⟩
theorem bounded_form_system_mono (h : BoundedFormSystem L J θ Λ R ζ) (l : R ≤ R') : BoundedFormSystem L J θ Λ R' ζ :=
  have s : ∀ {σ} {P : MvPolynomial σ ℤ}, PolynomialExpressionBound R P → PolynomialExpressionBound R' P := fun u => ⟨u.1.trans l, fun m => (u.2 m).trans (Nat.cast_le.2 l)⟩
  ⟨h.card.trans l, h.form.imp fun _ u => ⟨u.1, u.2.1.trans l, u.2.2⟩, h.ne, h.sep, h.alg.imp fun _ u => ⟨u.1, s u.2.1, u.2.2⟩,
    h.eqn.imp fun _ u => u.imp fun _ u => ⟨fun P m => s (u.1 P m), u.2⟩⟩
theorem exists_bounded_form_system_same_cone (m : J ∈ prime_quotient_substitution_relations L J') (h : BoundedFormSystem L J θ Λ R ζ) : ∃ θ', BoundedFormSystem L J' θ' Λ R ζ ∧ con_100 L J' θ' = con_100 L J θ := by
  obtain ⟨θ', p, q⟩ : ∃ θ', level_set_condition L (prime_quotient_substitution_relations L J') (mollify_support_and_fderiv L J') (fun _ => Λ) θ' 0 R ζ ∧
      evaluation_image L (prime_quotient_substitution_relations L J') (mollify_support_and_fderiv L J') θ' = evaluation_image L (prime_quotient_substitution_relations L J) (mollify_support_and_fderiv L J) θ := by
    rw [← quotient_relations_eq L m, ← mollify_congr L m]
    exact ⟨θ, bounded_form_system_iff.1 h, rfl⟩
  exact ⟨θ', bounded_form_system_iff.2 p, q⟩
end
theorem exists_common_coordinate_indexing {G : Type} [Group G] {Γ Λ : Subgroup G} {T : Finset G} (h : ∀ γ ∈ Λ, ∃ t ∈ T, t⁻¹ * γ ∈ Γ) :
    Γ.relIndex Λ ≠ 0 ∧ Γ.relIndex Λ ≤ T.card := by
  choose t t1 t2 using fun q : Λ ⧸ Γ.subgroupOf Λ => h _ q.out.2
  have i : Function.Injective fun q => (⟨t q, t1 q⟩ : T) := fun q q' e => by
    have := mul_mem (inv_mem (t2 q)) (t2 q')
    rw [← show t q = t q' from congrArg Subtype.val e, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
    exact (QuotientGroup.out_eq' q).symm.trans (((QuotientGroup.eq (s := Γ.subgroupOf Λ) (a := q.out) (b := q'.out)).2 this).trans (QuotientGroup.out_eq' q'))
  have := Finite.of_injective _ i
  exact ⟨Nat.card_pos.ne', (Nat.card_le_card_of_injective _ i).trans_eq (Nat.card_eq_finsetCard T)⟩
theorem aeval_preserves_congruence {n r : ℕ} {L : IntegralLieBracket n} {J J' : Fin n → ℝ} (m : J' ∈ prime_quotient_substitution_relations L J) (Θ : Fin r → DifferentialGeneratingSystem L J → ℂ) : ∃ scale_eq_1 : Fin r → DifferentialGeneratingSystem L J' → ℂ,
    (∀ Λ R ζ, BoundedFormSystem L J' scale_eq_1 Λ R ζ ↔ BoundedFormSystem L J Θ Λ R ζ) ∧ ∀ Λ M R, LieFactorIsomorphism L J' scale_eq_1 Λ M R → LieFactorIsomorphism L J Θ Λ M R := by
  obtain ⟨scale_eq_1, p, q⟩ : ∃ scale_eq_1, evaluation_image L (prime_quotient_substitution_relations L J') (mollify_support_and_fderiv L J') scale_eq_1 = evaluation_image L (prime_quotient_substitution_relations L J) (mollify_support_and_fderiv L J) Θ ∧ ∀ Λ R ζ,
      level_set_condition L (prime_quotient_substitution_relations L J') (mollify_support_and_fderiv L J') (fun _ => Λ) scale_eq_1 0 R ζ ↔ level_set_condition L (prime_quotient_substitution_relations L J) (mollify_support_and_fderiv L J) (fun _ => Λ) Θ 0 R ζ := by
    rw [quotient_relations_eq L m, mollify_congr L m]
    exact ⟨Θ, rfl, fun _ _ _ => .rfl⟩
  replace p : con_100 L J' scale_eq_1 = con_100 L J Θ := p
  have k := fun Λ R ζ => bounded_form_system_iff.trans ((q Λ R ζ).trans bounded_form_system_iff.symm)
  refine ⟨scale_eq_1, k, fun Λ M R ⟨r, θ, ξ, 𝒬, a, b, c, d⟩ => ?_⟩
  obtain ⟨θ', c1, c2⟩ := exists_bounded_form_system_same_cone m (bounded_form_system_iff_projective_criterion.2 b)
  rw [kronecker_norm_invariant (quotient_relations_eq L m)] at c1
  exact ⟨r, θ', ξ, 𝒬, (k ..).1 a, bounded_form_system_iff_projective_criterion.1 c1, c, fun y u => by rw [← p, c2]; exact d y ((quotient_relations_eq L m).ge u)⟩

end PolynomialMethods.PolynomialPresentation.AnalyticPolynomial_2
