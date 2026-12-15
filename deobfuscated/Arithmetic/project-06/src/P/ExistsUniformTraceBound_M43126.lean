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
  | lim _ _ hc _ h₁ => exact hc W h₁
theorem SubmoduleLimitModel.pairing_eq_inner_of_limit (h : SubmoduleLimitModel E e A f) (hW : ∀ i, theta_transformation_law (E i) W) (hw : ∀ i, has_line_deriv_at_pairing (E i) W = ⟪e i, w⟫_ℝ) :
    has_line_deriv_at_pairing A W = ⟪f, w⟫_ℝ := by
  induction h with
  | gen i => exact hw i
  | sum hs r₁ r₂ h₁ h₂ => rw [hs.has_line_deriv_at_pairing (r₁.local_sections_of_radial_contraction hW) (r₂.local_sections_of_radial_contraction hW), h₁, h₂, inner_add_left]
  | diff hs r₁ r₂ h₁ h₂ =>
    have := hs.has_line_deriv_at_pairing (r₁.local_sections_of_radial_contraction hW) (hs.theta_law_of_scalar_retraction_1 (r₁.local_sections_of_radial_contraction hW) (r₂.local_sections_of_radial_contraction hW))
    rw [inner_sub_left]
    linarith
  | smul c _ h₁ => rw [line_deriv_pairing_smul_left, h₁, real_inner_smul_left]
  | lim _ hl _ hf h₁ =>
    exact tendsto_nhds_unique (hl.has_line_deriv_at_pairing W) (by simpa only [h₁] using hf.inner tendsto_const_nhds)
variable (hc : ∀ i j, theta_transformation_law (E i) (E j)) (he : ∀ i j, has_line_deriv_at_pairing (E i) (E j) = ⟪e i, e j⟫_ℝ)
include hc he
theorem SubmoduleLimitModel.exi_114 (h : SubmoduleLimitModel E e A f) (h' : SubmoduleLimitModel E e B g) : theta_transformation_law A B ∧ has_line_deriv_at_pairing A B = ⟪f, g⟫_ℝ := by
  have h₁ : ∀ i, theta_transformation_law (E i) B := fun i => (h'.local_sections_of_radial_contraction fun j => hc j i).symm
  refine ⟨h.local_sections_of_radial_contraction h₁, h.pairing_eq_inner_of_limit h₁ fun i => ?_⟩
  rw [pairing_comm_1, h'.pairing_eq_inner_of_limit (fun j => hc j i) fun j => he j i, real_inner_comm]
theorem SubmoduleLimitModel.galois_family_estimate (h : SubmoduleLimitModel E e A f) (h' : SubmoduleLimitModel E e B g) : dist (A.f 0) (B.f 0) = dist f g := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, sq_distance_eq_pairing_expansion, (h.exi_114 hc he h).2, (h'.exi_114 hc he h').2,
    (h.exi_114 hc he h').2, dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring
theorem is_closed_submodule_limits : IsClosed {f | ∃ A, SubmoduleLimitModel E e A f} := by
  refine IsSeqClosed.isClosed fun f g hf hg => ?_
  choose A hA using hf
  have h_loc_17199 : CauchySeq fun k => (A k).f 0 := by
    have := hg.cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [(hA _).galois_family_estimate hc he (hA _)] using this
  obtain ⟨B, h₁, h₂, h₃⟩ := exists_ultralimit_functional A (fun m k => ((hA m).exi_114 hc he (hA k)).1) h_loc_17199
  exact ⟨B, .lim hA ⟨h₁, h₂⟩ h₃ hg⟩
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
  simp [h₁, h₂, mul_comm]

theorem exists_integral_of_interval_pairing [IsFiniteMeasure n] (E : ℝ → EquivariantVectorCovectorFamily a) (hc : ∀ s t, theta_transformation_law (E s) (E t))
    (hle : ∀ s t, s ≤ t → Le (E s) (E t)) (hip : ∀ s t, s ≤ t → has_line_deriv_at_pairing (E s) (E t) = n.real (Iic s)) :
    ∃ J : Integral a n, (∀ t, Eqv (J.I ((Iic t).indicator 1)) (E t)) ∧
      ∀ W, (∀ t, theta_transformation_law (E t) W) → ∀ φ, SmallRangeSequence n φ → theta_transformation_law (J.I φ) W := by
  let e : ℝ → Lp ℝ 2 n := fun t => algebraic_independent_of_adjoin_eq_top n (measurableSet_Iic (a := t))
  have lie_bracket_eq_zero_of_ne : ∀ s t, s ≤ t → ⟪e s, e t⟫_ℝ = n.real (Iic s) := fun s t hst => by
    simp only [e, algebraic_independent_of_adjoin_eq_top]
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, inter_eq_left.2 (Iic_subset_Iic.2 hst)]
  have he : ∀ s t, has_line_deriv_at_pairing (E s) (E t) = ⟪e s, e t⟫_ℝ := fun s t => by
    rcases le_total s t with h | h
    · rw [hip s t h, lie_bracket_eq_zero_of_ne s t h]
    · rw [pairing_comm_1, hip t s h, real_inner_comm, lie_bracket_eq_zero_of_ne t s h]
  have hex : ∀ f : Lp ℝ 2 n, 0 ≤ᵐ[n] f → ∃ A, SubmoduleLimitModel E e A f := fun f hf => by
    refine closed_cone_of_interval_indicators (is_closed_submodule_limits hc he) ?_ ?_ ?_ hf
    · rintro f ⟨A, hA⟩ g ⟨B, hB⟩
      exact ⟨_, .sum (box_scalar_retraction (hA.exi_114 hc he hB).1) hA hB⟩
    · rintro c f ⟨A, hA⟩
      exact ⟨_, hA.smul c⟩
    · intro s t hst
      obtain ⟨V, hV⟩ := hle s t hst
      refine ⟨V, ?_⟩
      convert SubmoduleLimitModel.diff hV (.gen s) (.gen t) using 1
      rw [eq_sub_iff_add_eq, add_comm]
      simp only [e, algebraic_independent_of_adjoin_eq_top]
      rw [← indicatorConstLp_disjoint_union _ _ _ _ (Iic_disjoint_Ioc le_rfl)]
      congr 1
      exact Iic_union_Ioc_eq_Iic hst
  have hex' : ∀ φ, ∃ A, ∀ h : SmallRangeSequence n φ, SubmoduleLimitModel E e A (h.1.toLp φ) := fun φ => by
    by_cases h : SmallRangeSequence n φ
    · obtain ⟨A, hA⟩ := hex (h.1.toLp φ) (by filter_upwards [h.1.coeFn_toLp, h.2] with x h₁ h₂ using h₁ ▸ h₂)
      exact ⟨A, fun _ => hA⟩
    · exact ⟨E 0, fun h' => absurd h' h⟩
  choose I hI using hex'
  refine ⟨⟨I, fun hφ hψ => ((hI _ hφ).exi_114 hc he (hI _ hψ)).1,
    fun hφ hψ => ((hI _ hφ).exi_114 hc he (hI _ hψ)).2.trans (real_inner_to_lp_eq_integral _ _)⟩, fun t => ?_,
    fun W hW φ hφ => (hI φ hφ).local_sections_of_radial_contraction hW⟩
  have hφ : SmallRangeSequence n ((Iic t).indicator 1) := (SmallRangeSequence.const zero_le_one).ind_100 measurableSet_Iic
  have r₁ : SubmoduleLimitModel E e (I _) (e t) := hI _ hφ
  have r₂ : SubmoduleLimitModel E e (E t) (e t) := .gen t
  refine equivalent_of_pairing_bound (r₁.exi_114 hc he r₂).1 ?_
  rw [(r₁.exi_114 hc he r₁).2, (r₂.exi_114 hc he r₂).2, (r₁.exi_114 hc he r₂).2]
  linarith

namespace Integral
variable (J : Integral a n) {φ ψ χ : ℝ → ℝ}
theorem integral_relation_of_ae_add (hφ : SmallRangeSequence n φ) (hψ : SmallRangeSequence n ψ) (hχ : SmallRangeSequence n χ) (h : ∀ᵐ x ∂n, χ x = φ x + ψ x) :
    ScalarRetractionFamily (J.I φ) (J.I ψ) (J.I χ) := by
  have key : ∀ {ω}, SmallRangeSequence n ω → has_line_deriv_at_pairing (J.I χ) (J.I ω) = has_line_deriv_at_pairing (J.I φ) (J.I ω) + has_line_deriv_at_pairing (J.I ψ) (J.I ω) := fun hω => by
    rw [J.matrix_family_bilinear_form hχ hω, J.matrix_family_bilinear_form hφ hω, J.matrix_family_bilinear_form hψ hω, ← integral_add (hφ.int_101 hω) (hψ.int_101 hω)]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx, add_mul]
  exact scalar_retraction_of_pairing_add (J.compat hφ hψ) (J.compat hφ hχ) (J.compat hψ hχ) (key hφ) (key hψ) (key hχ)
theorem frame_smul_equiv (c : ℝ≥0) (hφ : SmallRangeSequence n φ) (hψ : SmallRangeSequence n ψ) (h : ∀ᵐ x ∂n, ψ x = c * φ x) :
    Eqv (J.I ψ) (c • J.I φ) := by
  have key : ∀ {ω}, SmallRangeSequence n ω → has_line_deriv_at_pairing (J.I ψ) (J.I ω) = c * has_line_deriv_at_pairing (J.I φ) (J.I ω) := fun hω => by
    rw [J.matrix_family_bilinear_form hψ hω, J.matrix_family_bilinear_form hφ hω, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx, mul_assoc]
  refine equivalent_of_pairing_bound (theta_transformation_smul (J.compat hψ hφ) c) ?_
  rw [line_deriv_pairing_smul_left, line_deriv_pairing_smul_right, line_deriv_pairing_smul_right, key hψ, pairing_comm_1 (J.I φ) (J.I ψ), key hφ]
  linarith
theorem map_sub_sum_zsmul (hφ : SmallRangeSequence n φ) (hψ : SmallRangeSequence n ψ) (h : ψ =ᵐ[n] φ) : Eqv (J.I ψ) (J.I φ) := by
  simpa only [EquivariantVectorCovectorFamily.one_smul_family] using J.frame_smul_equiv 1 hφ hψ (h.mono fun x hx => by simpa using hx)
end Integral

end Ari_102.PrimeLocalAnalysis.LocalIntegration_2
