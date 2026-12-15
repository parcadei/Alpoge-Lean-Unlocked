module
public import P.MultiplicityWeight_M91486
public import P.PairStepOfLoc_M33217
public import P.BijectiveResidueActionCriterion_M01689

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.matrix_sequence_bound_1.FiniteSetMeasure_9
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

theorem log_nat_cast_two_pow (x : ℕ) : Real.log ((2 ^ x : ℕ) : ℝ) = x * Real.log 2 := by
  push_cast
  exact Real.log_pow _ _

theorem rational_box_approximation_cast {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → RootEnumerationCertificate}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {D R o ε : ℝ} (hq : q = q')
    (s : RationalBoxApproximation w sc h η P q D R o ε) (p : σ → ℕ → ℝ → ℝ≥0) :
    ∃ s' : RationalBoxApproximation w sc h η P q' D R o ε, ∀ lo U δ : ℝ, prime_power_residue_family_condition.siegel_scale_bounds sc p s.y lo U δ → prime_power_residue_family_condition.siegel_scale_bounds sc p s'.y lo U δ := by
  subst hq
  exact ⟨s, fun _ _ _ hA => hA⟩

theorem wt_nonneg (P : RootEnumerationCertificate) {η : ℝ} (hη : 0 < η) (m : ℕ) (k₀ k₁ : ℤ) : 0 ≤ P.wt η m k₀ k₁ := by
  unfold RootEnumerationCertificate.wt
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _) ?_
  rw [sub_nonneg, Real.exp_le_exp]
  nlinarith

theorem indexed_root_affine_system {η : ℝ} (hη : 0 < η) {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} {A : ℝ≥0} (hA : A ≤ 1)
    (h_mem_156 : NumberFieldApproximationData η f) (hf : ∀ ℓ k, f ℓ k ≤ m) (α : Λ × Fin (m + 1)) :
    (scale_root_certificates_2 A (indexed_root_certificate m f) α).AffineRelationSystem m 0 (integer_scale η) := by
  have hs : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.mp α.2.isLt
  unfold RootEnumerationCertificate.AffineRelationSystem scale_root_certificates_2 indexed_root_certificate shifted_multiplicity RootEnumerationCertificate.exists_refined_invariant_approximation
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k j j' h_loc_15441
    dsimp only
    by_cases h1 : j' < f α.1 k + (α.2 : ℕ) - m
    · have h2 : j < f α.1 k + (α.2 : ℕ) - m := lt_of_le_of_lt h_loc_15441 h1
      simp [h1, h2]
    · simp [h1]
  · intro j k
    dsimp only
    split_ifs
    · simpa using hA
    · simp
  · intro j k hj
    dsimp only
    have h_inj_122 := hf α.1 k
    have hn : ¬ j < f α.1 k + (α.2 : ℕ) - m := by omega
    simp [hn]
  · intro j k eva_108
    dsimp only at eva_108
    have hj : j < f α.1 k + (α.2 : ℕ) - m := by
      by_contra hc
      simp [hc] at eva_108
    have eq_zero_of_rat_mul_integral : f α.1 k ≠ 0 := by omega
    obtain ⟨matrix_comparison_of_local_data, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := h_mem_156 α.1 k eq_zero_of_rat_mul_integral
    refine ⟨matrix_comparison_of_local_data, ?_⟩
    have hl := Real.log_le_log (Real.exp_pos _) parabolic_lie_automorphism_exp_of_nilpotent_ad
    rw [Real.log_exp] at hl
    have hk : ((k : ℝ) + 1) ≤ Real.log 1.8 / η := by rw [le_div_iff₀ hη]; exact hl
    unfold integer_scale
    exact Int.lt_ceil.mpr (by linarith)

theorem scaled_root_certificate_at_zero {m : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hf : ∀ ℓ k, f ℓ k ≤ m) (A : ℝ≥0)
    (α : Λ × Fin (m + 1)) (h0 : (α.2 : ℕ) = 0) : polynomial_system_at_point (scale_root_certificates_2 A (indexed_root_certificate m f)) α := by
  intro j k
  have h_inj_122 := hf α.1 k
  have hn : ¬ j < f α.1 k + (α.2 : ℕ) - m := by omega
  simp [scale_root_certificates_2, indexed_root_certificate, shifted_multiplicity, RootEnumerationCertificate.exists_refined_invariant_approximation, hn]

end ExtendedRiemannHypothesis_1.matrix_sequence_bound_1.FiniteSetMeasure_9
