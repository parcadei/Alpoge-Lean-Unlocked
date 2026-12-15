module
public import P.ValuationPowDegreeLeOfTotalDegreeLe_M77800
public import P.ValuationExponentMul_M24412

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.HeightOneDivisors
open Finset NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (P : Finset (HeightOneSpectrum (𝓞 K))) (A C : Finset K)

theorem residue_factorization_eq {n n' : HeightOneSpectrum (𝓞 K) → ℤ} (hn : n ≤ n') {a a' : K}
    (h : exists_surjective_residue_map_1 P n' a = exists_surjective_residue_map_1 P n' a') : exists_surjective_residue_map_1 P n a = exists_surjective_residue_map_1 P n a' := by
  funext q
  by_cases hq : q ∈ P
  · rw [power_series_derivative_condition.residue_eq_iff_sub_mem_1 q n a a' hq]
    have h' := congrFun h q
    rw [power_series_derivative_condition.residue_eq_iff_sub_mem_1 q n' a a' hq] at h'
    exact power_series_derivative_condition.valuation_subgroup_antitone q (hn q) h'
  · simp [exists_surjective_residue_map_1, hq]

theorem normalized_gap_basis_reindex (σ : RationalShadowApproximation K) (hσ : σ.theta_value_entry_nonvanishing P A C) {A'' : Finset K} (hA : A'' ⊆ σ.A') (eva_108 : A''.Nonempty)
    {n' : HeightOneSpectrum (𝓞 K) → ℤ} (hn : σ.n ≤ n') :
    (⟨A'', n', σ.lam, σ.mu, σ.F⟩ : RationalShadowApproximation K).theta_value_entry_nonvanishing P A C := by
  obtain ⟨hsub, _, hF, hF₂, h_loc_4493⟩ := hσ
  refine ⟨hA.trans hsub, eva_108, fun a ha a' ha' c hc c' hc' => hF a (hA ha) a' (hA ha') c hc c' hc',
    fun a ha a' ha' c hc c' hc' => hF₂ a (hA ha) a' (hA ha') c hc c' hc', fun a ha a' ha' c hc h => ?_⟩
  exact h_loc_4493 a (hA ha) a' (hA ha') c hc (residue_factorization_eq P hn h)

theorem siegel_step_restrict_index (σ : RationalShadowApproximation K) (hσ : σ.theta_value_entry_nonvanishing P A C) (q : HeightOneSpectrum (𝓞 K)) (τ₂ : RationalShadowApproximation K)
    (h₂ : τ₂.A' = ∅) (hn₂ : σ.n ≤ τ₂.n) (hl₂ : τ₂.lam ≤ σ.lam) (hm₂ : τ₂.mu ≤ σ.mu) (hF₂ : τ₂.F ≤ σ.F) :
    RationalShadowApproximation.SiegelGeneratorStep P A C σ ⟨σ.A', Function.update σ.n q (σ.n q + 1), σ.lam, σ.mu, σ.F⟩ τ₂ := by
  have hle : σ.n ≤ Function.update σ.n q (σ.n q + 1) := by
    intro q'
    by_cases hq : q' = q
    · subst hq
      simp
    · simp [Function.update_of_ne hq]
  refine ⟨normalized_gap_basis_reindex P A C σ hσ subset_rfl hσ.2.1 hle, Or.inl h₂, by simp [h₂], by simp [h₂], ?_⟩
  intro τ hτ
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
  rcases hτ with rfl | rfl
  · exact ⟨hle, le_rfl, le_rfl, le_rfl⟩
  · exact ⟨hn₂, hl₂, hm₂, hF₂⟩

theorem siegel_step_partition (σ : RationalShadowApproximation K) (hσ : σ.theta_value_entry_nonvanishing P A C) {A₁ : Finset K} (hA : A₁ ⊆ σ.A') (eva_108 : A₁.Nonempty)
    {n₁ : HeightOneSpectrum (𝓞 K) → ℤ} (hn : σ.n ≤ n₁) :
    RationalShadowApproximation.SiegelGeneratorStep P A C σ ⟨A₁, n₁, σ.lam, σ.mu, σ.F⟩ ⟨σ.A' \ A₁, σ.n, σ.lam, σ.mu, σ.F⟩ := by
  refine ⟨normalized_gap_basis_reindex P A C σ hσ hA eva_108 hn, ?_, disjoint_sdiff, union_sdiff_of_subset hA, ?_⟩
  · rcases (σ.A' \ A₁).eq_empty_or_nonempty with h | h
    · exact Or.inl h
    · exact Or.inr (normalized_gap_basis_reindex P A C σ hσ sdiff_subset h le_rfl)
  · intro τ hτ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
    rcases hτ with rfl | rfl
    · exact ⟨hn, le_rfl, le_rfl, le_rfl⟩
    · exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩

end Corollaries_1.SumProduct_1.HeightOneDivisors
