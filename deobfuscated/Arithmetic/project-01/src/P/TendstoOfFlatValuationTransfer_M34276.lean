import P.IsIntegralOfPrimeLocalTests_M62199
import P.AlgebraicRelationOfCofiniteSpecializat_M27690

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties_1.centralizes_rational_vector
open MeasureTheory

theorem MetricMeasureAnalysis.tendsto_of_flat_valuation_transfer (c₀ : DifferentialHypotheses) {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V] {G : ExteriorOperatorData n V}
    {Z : CompactChartedSpace n} (K : ProjectiveImageCriterion G Z) {c : AnalyticLocalSection n Z.M} {A : Set (E n)} {χ κ : E n → ℝ} {ε : ℝ} (cont_diff_at_smul_fderiv_apply : is_regular_section c) (sub : A ⊆ c.target)
    (t : supported_on A χ) (hκ : LipschitzCutoff κ) (ε0 : 0 < ε) : ∃ (T : E n → K.S →L[ℂ] V) (C D : ℝ), 0 ≤ C ∧ 0 ≤ D ∧
      (∀ u y y', ‖T y u - T y' u‖ ≤ C * ‖u‖ * dist y y') ∧ ∀ u (B : ℝ), 0 ≤ B → (∀ y ∈ A, ‖T y u‖ ≤ B) →
        ∃ s, K.ι s = paired_representation_product_bound G c (fun y => χ y • 1) (mollify_at κ ε) (fun y => χ y • 1) (K.ι u) ∧ ‖s‖ ≤ D * B := by
  obtain ⟨-, -, r1, r2⟩ := c₀.D2 n V G Z
  obtain ⟨C₁, p₁, h₁⟩ := (c₀.MeasureContinuity_1 n V G Z K).2.2.1 c A cont_diff_at_smul_fderiv_apply t.1 sub
  obtain ⟨C₂, h₂⟩ := (c₀.E6 n V G κ hκ).2 ε ε0
  obtain ⟨_, h₃⟩ := c₀.integral_polynomial_hypothesis.2 n V G κ hκ
  obtain ⟨M, hM⟩ := t.1.exists_bound_of_continuousOn t.2.1.continuous.continuousOn
  have d := fun u => fun y hy => ((r1 _ ((K.range _).1 ⟨u, rfl⟩)).2 c cont_diff_at_smul_fderiv_apply y hy).1
  have aeval_mem_span_of_quotient_span : ∀ u, supported_on A fun y => χ y • G.rep (K.ι u) c y := fun u =>
    (c₀.intermediate_field_property_2.2 n V A c.target _ t.1 c.open_target sub fun y hy => (d u y hy).contDiffWithinAt).2 ℝ V
      (ContinuousLinearMap.lsmul ℝ ℝ) χ t
  have affine_lie_morphism_of_torsion_fixed : ∀ u, C₂ * exists_square_decomposition_of_quartic (fun y => χ y • G.rep (K.ι u) c y) ≤ |C₂| * Real.sqrt (M ^ 2 * C₁) * ‖u‖ := fun u => by
    rw [mul_assoc]
    exact mul_le_mul (le_abs_self _) (MetricMeasureAnalysis.mat_100 t.1 t.2.2 hM (fun y hy => (d u y (sub hy)).continuousAt.norm.continuousWithinAt)
      (fun _ _ => le_rfl) p₁ (norm_nonneg u) (h₁ u).1) (Real.sqrt_nonneg _) (abs_nonneg _)
  choose T hT using fun y => MetricMeasureAnalysis.parabolic_induction_step (fun u => mollify_at κ ε (fun y => χ y • G.rep (K.ι u) c y) y) (fun a u u' => by
    refine Eq.trans (congrArg (mollify_at κ ε · y) (funext fun z => ?_))
      (congrFun ((h₃ ε ε0 A _ (aeval_mem_span_of_quotient_span u)).2.2.2.2.2.2.2 A _ a (aeval_mem_span_of_quotient_span u')).1 y)
    simp only [ExteriorOperatorData.rep, map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_add, smul_comm (χ z) a])
    fun u => ((h₂ A _ (aeval_mem_span_of_quotient_span u)).2 y).1.trans (affine_lie_morphism_of_torsion_fixed u)
  refine ⟨T, _, C₁ * Real.sqrt (M ^ 2 * volume.real A), mul_nonneg (abs_nonneg C₂) (Real.sqrt_nonneg (M ^ 2 * C₁)),
    mul_nonneg p₁ (Real.sqrt_nonneg _), fun u y y' => ?_, fun u B constantZero_1 hB => ?_⟩
  · rw [hT, hT]
    exact MetricMeasureAnalysis.exists_eval_growth_lipschitz (h₃ ε ε0 A _ (aeval_mem_span_of_quotient_span u)).1.2.1 (fun z => ((h₂ A _ (aeval_mem_span_of_quotient_span u)).2 z).2.trans (affine_lie_morphism_of_torsion_fixed u)) y y'
  · have tg : supported_on A fun y => χ y • mollify_at κ ε (fun y => χ y • G.rep (K.ι u) c y) y :=
      ⟨t.1, t.2.1.smul (h₃ ε ε0 A _ (aeval_mem_span_of_quotient_span u)).1.2.1, fun y hy => by simp only [t.2.2 y hy, zero_smul]⟩
    obtain ⟨s, hs⟩ := (K.range _).2 (r2 c A _ cont_diff_at_smul_fderiv_apply sub tg).1
    refine ⟨s, hs, ((h₁ s).2 _ tg hs).trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (MetricMeasureAnalysis.mat_100 t.1 t.2.2 hM continuousOn_const (fun y hy => (congrArg norm (hT y u)).ge.trans (hB y hy))
      measureReal_nonneg constantZero_1 (MetricMeasureAnalysis.algebraic_relation_of_cofinite_specializations A B)) p₁

theorem finite_measure_condition_17 : DifferentialHypotheses → differential_regularity_condition_3 := by
  intro c₀ n V _ _ _ G Z K m c A χ κ J hp hκ blo_104 k δ δ0
  choose T C D C0 padic_field_derivation exists_eval_growth_lipschitz h using fun l => MetricMeasureAnalysis.tendsto_of_flat_valuation_transfer c₀ K ((c₀.D1 n Z).1 _ (hp.integral_of_derivation_valuation_bounds l)).1 (hp.sub l) (hp.test l) hκ
    (Nat.one_div_pos_of_nat (n := k))
  refine MetricMeasureAnalysis.operator_family_lipschitz_bound (fun l => (hp.test l).1) T C0 exists_eval_growth_lipschitz (p := fun u => ‖J k u‖) (Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => padic_field_derivation l)
    (fun u B constantZero_1 hB => ?_) δ0
  choose s hs b using fun l => h l u B constantZero_1 (hB l)
  have e : J k u = ∑ l, s l := K.inj (by rw [blo_104, map_sum]; exact Finset.sum_congr rfl fun l _ => (hs l).symm)
  rw [e, Finset.sum_mul]
  exact norm_sum_le_of_le _ fun l _ => b l

end ProjectiveVarieties_1.centralizes_rational_vector
