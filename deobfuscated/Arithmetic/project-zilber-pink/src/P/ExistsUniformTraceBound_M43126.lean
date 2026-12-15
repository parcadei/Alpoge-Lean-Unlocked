module

public import P.TwoPointTestFunction_M29647
public import P.AlgebraicIndependentOfAdjoinEqTop_M66885

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators InnerProductSpace
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.LocalIntegration_2
open MetricCone Had_100 EquivariantVectorCovectorFamily IntervalIntegralPositivity
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}
section Rep
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (E : ι → EquivariantVectorCovectorFamily a) (e : ι → H)
inductive SubmoduleLimitModel : EquivariantVectorCovectorFamily a → H → Prop
  | gen (i) : SubmoduleLimitModel (E i) (e i)
  | sum {A B C f g} : ScalarRetractionFamily A B C → SubmoduleLimitModel A f → SubmoduleLimitModel B g → SubmoduleLimitModel C (f + g)
  | diff {A B C f g} : ScalarRetractionFamily A B C → SubmoduleLimitModel A f → SubmoduleLimitModel C g → SubmoduleLimitModel B (g - f)
  | smul {A f} (c : ℝ≥0) : SubmoduleLimitModel A f → SubmoduleLimitModel (c • A) ((c : ℝ) • f)
  | lim {A : ℕ → EquivariantVectorCovectorFamily a} {f : ℕ → H} {B g} : (∀ k, SubmoduleLimitModel (A k) (f k)) → TwoPointTestFunction A B →
      (∀ W, (∀ k, theta_transformation_law (A k) W) → theta_transformation_law B W) → Tendsto f atTop (𝓝 g) → SubmoduleLimitModel B g
variable {E e} {A B W : EquivariantVectorCovectorFamily a} {f g w : H}
theorem SubmoduleLimitModel.local_sections_of_radial_contraction (h : SubmoduleLimitModel E e A f) (hW : ∀ i, theta_transformation_law (E i) W) : theta_transformation_law A W := by
  induction h with
  | gen i => exact hW i
  | sum hs _ _ h₁ h₂ => exact hs.local_sections_of_radial_contraction h₁ h₂
  | diff hs _ _ h₁ h₂ => exact hs.theta_law_of_scalar_retraction_1 h₁ h₂
  | smul c _ h₁ => exact theta_transformation_smul_left h₁ c
  | lim _ _ hB _ h₁ => exact hB W h₁
theorem SubmoduleLimitModel.pairing_eq_inner_of_limit (h : SubmoduleLimitModel E e A f) (hW : ∀ i, theta_transformation_law (E i) W)
    (hw : ∀ i, has_line_deriv_at_pairing (E i) W = ⟪e i, w⟫_ℝ) : has_line_deriv_at_pairing A W = ⟪f, w⟫_ℝ := by
  induction h with
  | gen i => exact hw i
  | sum hs hA hB h₁ h₂ => rw [hs.has_line_deriv_at_pairing (hA.local_sections_of_radial_contraction hW) (hB.local_sections_of_radial_contraction hW), h₁, h₂, inner_add_left]
  | diff hs hA hC h₁ h₂ =>
    rw [inner_sub_left, ← h₁, ← h₂,
      hs.has_line_deriv_at_pairing (hA.local_sections_of_radial_contraction hW) (hs.theta_law_of_scalar_retraction_1 (hA.local_sections_of_radial_contraction hW) (hC.local_sections_of_radial_contraction hW))]
    ring
  | smul c _ h₁ => rw [line_deriv_pairing_smul_left, h₁, real_inner_smul_left]
  | lim _ hl _ hf h₁ =>
    exact tendsto_nhds_unique (hl.has_line_deriv_at_pairing W) ((hf.inner tendsto_const_nhds).congr fun k => (h₁ k).symm)
variable (hc : ∀ i j, theta_transformation_law (E i) (E j)) (he : ∀ i j, has_line_deriv_at_pairing (E i) (E j) = ⟪e i, e j⟫_ℝ)
include hc he
theorem SubmoduleLimitModel.exi_114 (h : SubmoduleLimitModel E e A f) (h' : SubmoduleLimitModel E e B g) : theta_transformation_law A B ∧ has_line_deriv_at_pairing A B = ⟪f, g⟫_ℝ := by
  have hB : ∀ i, theta_transformation_law (E i) B := fun i => (h'.local_sections_of_radial_contraction fun j => hc j i).symm
  refine ⟨h.local_sections_of_radial_contraction hB, h.pairing_eq_inner_of_limit hB fun i => ?_⟩
  rw [pairing_comm_1, h'.pairing_eq_inner_of_limit (fun j => hc j i) (fun j => he j i), real_inner_comm]
theorem SubmoduleLimitModel.galois_family_estimate (h : SubmoduleLimitModel E e A f) (h' : SubmoduleLimitModel E e B g) : dist (A.f 0) (B.f 0) = dist f g := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, sq_distance_eq_pairing_expansion, (h.exi_114 hc he h).2, (h'.exi_114 hc he h').2,
    (h.exi_114 hc he h').2, dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  ring
theorem is_closed_submodule_limits : IsClosed {f | ∃ A, SubmoduleLimitModel E e A f} := by
  refine isClosed_of_closure_subset fun g hg => ?_
  obtain ⟨f, hf, hfg⟩ := mem_closure_iff_seq_limit.1 hg
  choose A hA using hf
  obtain ⟨Y, h₁, h₂, h₃⟩ := exists_ultralimit_functional A (fun m k => ((hA m).exi_114 hc he (hA k)).1) (by
    simpa only [Metric.cauchySeq_iff, fun m k => (hA m).galois_family_estimate hc he (hA k)] using hfg.cauchySeq)
  exact ⟨Y, .lim hA (And.intro h₁ h₂) h₃ hfg⟩
end Rep
variable {n : Measure ℝ}
structure Integral (a : AdmissibleSubobjectAction (residue_linear_subgroup p) M) (n : Measure ℝ) where
  I : (ℝ → ℝ) → EquivariantVectorCovectorFamily a
  compat : ∀ {φ ψ}, SmallRangeSequence n φ → SmallRangeSequence n ψ → theta_transformation_law (I φ) (I ψ)
  matrix_family_bilinear_form : ∀ {φ ψ}, SmallRangeSequence n φ → SmallRangeSequence n ψ → has_line_deriv_at_pairing (I φ) (I ψ) = ∫ x, φ x * ψ x ∂n
theorem real_inner_to_lp_eq_integral {φ ψ : ℝ → ℝ} (hφ : MemLp φ 2 n) (hψ : MemLp ψ 2 n) :
    ⟪hφ.toLp φ, hψ.toLp ψ⟫_ℝ = ∫ x, φ x * ψ x ∂n := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with x h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply', conj_trivial]
theorem exists_integral_of_interval_pairing [IsFiniteMeasure n] (E : ℝ → EquivariantVectorCovectorFamily a) (hc : ∀ s t, theta_transformation_law (E s) (E t))
    (hle : ∀ s t, s ≤ t → Le (E s) (E t)) (hip : ∀ s t, s ≤ t → has_line_deriv_at_pairing (E s) (E t) = n.real (Iic s)) :
    ∃ J : Integral a n, (∀ t, Eqv (J.I ((Iic t).indicator 1)) (E t)) ∧
      ∀ W, (∀ t, theta_transformation_law (E t) W) → ∀ φ, SmallRangeSequence n φ → theta_transformation_law (J.I φ) W := by
  have he : ∀ s t, has_line_deriv_at_pairing (E s) (E t) =
      ⟪algebraic_independent_of_adjoin_eq_top n (measurableSet_Iic (a := s)), algebraic_independent_of_adjoin_eq_top n (measurableSet_Iic (a := t))⟫_ℝ := fun s t => by
      rw [algebraic_independent_of_adjoin_eq_top, algebraic_independent_of_adjoin_eq_top, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, Iic_inter_Iic]
      rcases le_total s t with h | h
      · rw [hip s t h, inf_of_le_left h]
      · rw [pairing_comm_1, hip t s h, inf_of_le_right h]
  have hrep : ∀ φ (hφ : SmallRangeSequence n φ),
      ∃ A, SubmoduleLimitModel E (fun t => algebraic_independent_of_adjoin_eq_top n (measurableSet_Iic (a := t))) A (hφ.1.toLp φ) :=
    fun φ hφ => closed_cone_of_interval_indicators (C := {v | ∃ A, SubmoduleLimitModel E _ A v}) (is_closed_submodule_limits hc he)
      (fun _ ⟨A, hA⟩ _ ⟨B, hB⟩ => ⟨_, .sum (box_scalar_retraction (hA.exi_114 hc he hB).1) hA hB⟩)
      (fun c _ ⟨A, hA⟩ => ⟨_, .smul c hA⟩) (fun s t h => by
        obtain ⟨Y, hY⟩ := hle s t h
        refine ⟨Y, ?_⟩
        convert SubmoduleLimitModel.diff hY (.gen s) (.gen t) using 1
        rw [algebraic_independent_of_adjoin_eq_top, algebraic_independent_of_adjoin_eq_top, algebraic_independent_of_adjoin_eq_top, indicatorConstLp, indicatorConstLp, indicatorConstLp, ← MemLp.toLp_sub]
        exact MemLp.toLp_congr _ _ (.of_forall fun x => by
          rw [← Iic_sdiff_Iic, indicator_sdiff (Iic_subset_Iic.2 h)]))
      (by filter_upwards [hφ.1.coeFn_toLp, hφ.2] with x h₁ h₂; rw [h₁]; exact h₂)
  have : Nonempty (EquivariantVectorCovectorFamily a) := ⟨E 0⟩
  choose! I hI using hrep
  refine ⟨⟨I, fun hφ hψ => ((hI _ hφ).exi_114 hc he (hI _ hψ)).1, fun hφ hψ => ?_⟩, fun t => ?_,
    fun W hW φ hφ => (hI φ hφ).local_sections_of_radial_contraction hW⟩
  · rw [((hI _ hφ).exi_114 hc he (hI _ hψ)).2, real_inner_to_lp_eq_integral]
  have hA : SubmoduleLimitModel E _ (I ((Iic t).indicator 1)) (algebraic_independent_of_adjoin_eq_top n (measurableSet_Iic (a := t))) :=
    hI _ ⟨memLp_indicator_const 2 measurableSet_Iic 1 (.inr (measure_ne_top n _)),
      .of_forall (indicator_nonneg fun _ _ => zero_le_one)⟩
  have hp := hA.exi_114 hc he (.gen t)
  exact equivalent_of_pairing_bound hp.1 (by rw [hp.2, (hA.exi_114 hc he hA).2, he]; linarith)
namespace Integral
variable (J : Integral a n) {φ ψ χ : ℝ → ℝ}
theorem integral_relation_of_ae_add (hφ : SmallRangeSequence n φ) (hψ : SmallRangeSequence n ψ) (hχ : SmallRangeSequence n χ) (h : ∀ᵐ x ∂n, χ x = φ x + ψ x) :
    ScalarRetractionFamily (J.I φ) (J.I ψ) (J.I χ) := by
  have k : ∀ {ρ}, SmallRangeSequence n ρ →
      ∫ x, χ x * ρ x ∂n = ∫ x, φ x * ρ x ∂n + ∫ x, ψ x * ρ x ∂n := fun hρ => by
    rw [← integral_add (hφ.int_101 hρ) (hψ.int_101 hρ)]
    exact integral_congr_ae (h.mono fun x hx => by simp only [hx, add_mul])
  exact scalar_retraction_of_pairing_add (J.compat hφ hψ) (J.compat hφ hχ) (J.compat hψ hχ)
    (by simp only [J.matrix_family_bilinear_form, *, k hφ]) (by simp only [J.matrix_family_bilinear_form, *, k hψ]) (by simp only [J.matrix_family_bilinear_form, *, k hχ])
theorem frame_smul_equiv (c : ℝ≥0) (hφ : SmallRangeSequence n φ) (hψ : SmallRangeSequence n ψ) (h : ∀ᵐ x ∂n, ψ x = c * φ x) :
    Eqv (J.I ψ) (c • J.I φ) := by
  have k : ∀ {ρ}, SmallRangeSequence n ρ → ∫ x, ψ x * ρ x ∂n = c * ∫ x, φ x * ρ x ∂n := fun _ => by
    rw [← integral_const_mul]
    exact integral_congr_ae (h.mono fun x hx => by simp only [hx, mul_assoc])
  refine equivalent_of_pairing_bound (theta_transformation_smul (J.compat hψ hφ) c) ?_
  rw [line_deriv_pairing_smul_left, line_deriv_pairing_smul_right, line_deriv_pairing_smul_right, J.matrix_family_bilinear_form hψ hψ, J.matrix_family_bilinear_form hφ hφ, J.matrix_family_bilinear_form hψ hφ, k hψ,
    k hφ, ← J.matrix_family_bilinear_form hφ hψ, pairing_comm_1, J.matrix_family_bilinear_form hψ hφ, k hφ]
  linarith
theorem map_sub_sum_zsmul (hφ : SmallRangeSequence n φ) (hψ : SmallRangeSequence n ψ) (h : ψ =ᵐ[n] φ) : Eqv (J.I ψ) (J.I φ) := by
  simpa only [EquivariantVectorCovectorFamily.one_smul_family] using J.frame_smul_equiv 1 hφ hψ (h.mono fun x hx => by simp [hx])
end Integral

end Ari_102.PrimeLocalAnalysis.LocalIntegration_2
