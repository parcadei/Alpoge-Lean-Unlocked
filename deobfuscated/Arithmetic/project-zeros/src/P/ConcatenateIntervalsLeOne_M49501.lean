module

public import P.GaloisFieldMeasure_M55327
public import P.ConcatenateIntervalsBound_M72443

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125

theorem RootEnumerationCertificate.concatenate_intervals_le_one {P : RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AffineRelationSystem m k₀ k₁) (h η : ℝ) (j : ℕ) (μ : ℝ) :
    P.concatenate_intervals h η j μ ≤ 1 := by
  unfold RootEnumerationCertificate.concatenate_intervals
  split_ifs
  · exact hP.2.1 _ _
  · exact zero_le_one

theorem uniform_prime_scale_estimate : ∃ relation_idempotent_presentation : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (T' : ℝ), sc.T ≤ T' → T'⁻¹ ≤ sc.e →
    AdmissibleScale relation_idempotent_presentation sc g T' → (g.β * T') ^ relation_idempotent_presentation ≤ sc.G → sc.τ ≤ (T' ^ relation_idempotent_presentation)⁻¹ → g.β⁻¹ ≤ sc.τ →
    ∀ {σ : Type} (P : σ → RootEnumerationCertificate) (k₁ : ℤ), (∀ α, (P α).AffineRelationSystem sc.n 0 k₁) → k₁ ≤ g.K →
    ∀ (q : ℕ) [NeZero q], sc.Y ^ sc.n * (g.β * T') ^ relation_idempotent_presentation ≤ q → (q : ℝ) ≤ Real.exp sc.T →
    Nonempty (∀ α, w.InvariantPairApproximation sc q ((P α).concatenate_intervals g.β g.η)) := by
  obtain ⟨c, hc⟩ := com_125.exists_constant_of_galois_measure galois_field_measure
  refine ⟨c, fun w sc g T' h1 h2 h3 h4 h5 abv_100 σ P k₁ hP hk q _ tangent_size_one_of_height_axioms rat_norm_inv_two_le_one => ?_⟩
  have blo_104 : ∀ α, Nonempty (w.InvariantPairApproximation sc q ((P α).concatenate_intervals g.β g.η)) := fun α =>
    hc w sc g T' h1 h2 h3 h4 h5 abv_100 _ q (RootEnumerationCertificate.concatenate_intervals_bound_1 (hP α) _ _)
      (RootEnumerationCertificate.interval_condition_of_affine_relation (hP α) g le_rfl hk) (RootEnumerationCertificate.concatenate_intervals_le_one (hP α) _ _) tangent_size_one_of_height_axioms rat_norm_inv_two_le_one
  exact ⟨fun α => (blo_104 α).some⟩

end ExtendedRiemannHypothesis_1
