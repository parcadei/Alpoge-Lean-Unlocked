module
public import P.ExistsQuarticDuplicationMatrix_M46938
public import P.ValuationExponentMul_M24412
public import P.ComponentSizeMono_M56770
public import P.HomCongruenceOfTraceNondegenerate_M95083

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1.DedekindNumberRing_2
open Finset NumberField IsDedekindDomain power_series_derivative_condition HeightOneBalls
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem uniform_lifting_property {Ω : Type} {s : Finset Ω} (hs : s.Nonempty) : (AdicLiftingConditions.exists_uniform_eventual_bound s).adic_lifting_property := by
  refine ⟨fun _ => by simp [AdicLiftingConditions.exists_uniform_eventual_bound], ?_⟩
  have : (#s : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [AdicLiftingConditions.exists_uniform_eventual_bound, this]

theorem adic_lifting_of_nonempty {B C : Finset K} {σ : RationalShadowApproximation K} (hA : σ.A'.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    (σ.exists_computable_theta_level B C).adic_lifting_property :=
  uniform_lifting_property (hA.product (hB.product hC))

theorem component_size_mono {Ω : Type} (μ : AdicLiftingConditions Ω) (hμ : ∀ ω, 0 ≤ μ.w ω) {E F : Ω → Prop}
    (h : ∀ ω ∈ μ.supp, E ω → F ω) : μ.analytic_component_size E ≤ μ.analytic_component_size F := by
  unfold AdicLiftingConditions.analytic_component_size
  refine sum_le_sum_of_subset_of_nonneg ?_ fun ω _ _ => hμ ω
  intro ω hω
  rw [mem_filter] at hω ⊢
  exact ⟨hω.1, h ω hω.1 hω.2⟩

theorem reindexed_weight_nonneg {Ω γ : Type} (μ : AdicLiftingConditions Ω) (hμ : μ.adic_lifting_property) (W : Ω → γ) (p : Ω × Ω) : 0 ≤ (μ.nonempty_limit_model_reindex W).w p := by
  unfold AdicLiftingConditions.nonempty_limit_model_reindex
  exact div_nonneg (mul_nonneg (hμ.1 _) (hμ.1 _)) (sum_nonneg fun ω _ => hμ.1 ω)

theorem reindex_eq_of_sigma_eq {C : Finset K} (σ : RationalShadowApproximation K) {ω ω' : K × K × K} (h : σ.differential_lie_comparison_sigma ω = σ.differential_lie_comparison_sigma ω') :
    σ.reindex_sum_matrix C ω.1 ω.2.2 = σ.reindex_sum_matrix C ω'.1 ω'.2.2 := by
  simp only [RationalShadowApproximation.differential_lie_comparison_sigma, Prod.mk.injEq, Quotient.eq] at h
  obtain ⟨hz, hl, hm⟩ := h
  unfold RationalShadowApproximation.reindex_sum_matrix
  congr 1
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨hp, h1, h2, h3⟩
    exact ⟨hp, by rw [h1, hz], σ.lam.iseqv.trans (σ.lam.iseqv.symm hl) h2, σ.mu.iseqv.trans (σ.mu.iseqv.symm hm) h3⟩
  · rintro ⟨hp, h1, h2, h3⟩
    exact ⟨hp, by rw [h1, hz], σ.lam.iseqv.trans hl h2, σ.mu.iseqv.trans hm h3⟩


theorem normalized_gap_valuation_estimate {P : Finset (HeightOneSpectrum (𝓞 K))} {A B C : Finset K} {σ : RationalShadowApproximation K}
    (hB : B.Nonempty) (hC : C.Nonempty) (h_loc_13934 : (0 : K) ∉ C) (wed_100 : σ.theta_value_entry_nonvanishing P A C) (q : HeightOneSpectrum (𝓞 K))
    {Δ : ℕ} (hΔ : 1 ≤ Δ) (m : K → ℤ) (R₀ : ℕ) (τ : Quotient σ.F → ℤ × Set K) {κ' : ℝ} (hκ' : 0 ≤ κ')
    (h : κ' ≤ (σ.exists_computable_theta_level B C).analytic_component_size fun ω =>
      (hom_congruence_of_trace_nondegenerate q m Δ ω.2.2, prime_valuation_neighborhood q (lift Δ + hom_congruence_of_trace_nondegenerate q m Δ ω.2.2) ω.2.2) = τ (Quotient.mk σ.F (ω.1, ω.2.2)) ∧
        R₀ ≤ σ.reindex_sum_matrix C ω.1 ω.2.2) :
    κ' ^ 2 ≤ σ.prime_weight_error B C q Δ R₀ := by
  set μ := σ.exists_computable_theta_level B C with h_arg_11858
  have hμ : μ.adic_lifting_property := adic_lifting_of_nonempty wed_100.2.1 hB hC
  set T : K × K × K → ℤ × Set K := fun ω => (hom_congruence_of_trace_nondegenerate q m Δ ω.2.2, prime_valuation_neighborhood q (lift Δ + hom_congruence_of_trace_nondegenerate q m Δ ω.2.2) ω.2.2)
  let rep : K × Quotient σ.lam × Quotient σ.mu → K × K × K := fun w =>
    if hw : ∃ ω ∈ μ.supp, σ.differential_lie_comparison_sigma ω = w then hw.choose else (0, 0, 0)
  have hrep : ∀ ω ∈ μ.supp, rep (σ.differential_lie_comparison_sigma ω) ∈ μ.supp ∧ σ.differential_lie_comparison_sigma (rep (σ.differential_lie_comparison_sigma ω)) = σ.differential_lie_comparison_sigma ω := by
    intro ω hω
    have hw : ∃ ω' ∈ μ.supp, σ.differential_lie_comparison_sigma ω' = σ.differential_lie_comparison_sigma ω := ⟨ω, hω, rfl⟩
    simp only [rep, hw, ↓reduceDIte]
    exact hw.choose_spec
  let τ' : K × Quotient σ.lam × Quotient σ.mu → ℤ × Set K := fun w =>
    τ (Quotient.mk σ.F ((rep w).1, (rep w).2.2))
  let G : K × Quotient σ.lam × Quotient σ.mu → Prop := fun w => R₀ ≤ σ.reindex_sum_matrix C (rep w).1 (rep w).2.2
  have hsupp : ∀ ω ∈ μ.supp, ω.1 ∈ σ.A' ∧ ω.2.1 ∈ B ∧ ω.2.2 ∈ C := by
    intro ω hω
    simpa [h_arg_11858, RationalShadowApproximation.exists_computable_theta_level, AdicLiftingConditions.exists_uniform_eventual_bound, mem_product] using hω
  have hF : ∀ ω ∈ μ.supp, Quotient.mk σ.F ((rep (σ.differential_lie_comparison_sigma ω)).1, (rep (σ.differential_lie_comparison_sigma ω)).2.2) = Quotient.mk σ.F (ω.1, ω.2.2) := by
    intro ω hω
    obtain ⟨hr, hw⟩ := hrep ω hω
    have h1 := hsupp _ hr
    have h2 := hsupp ω hω
    simp only [RationalShadowApproximation.differential_lie_comparison_sigma, Prod.mk.injEq, Quotient.eq] at hw
    exact Quotient.sound (wed_100.2.2.2.1 _ h1.1 _ h2.1 _ h1.2.2 _ h2.2.2 hw.1 hw.2.2)
  have hG : ∀ ω ∈ μ.supp, G (σ.differential_lie_comparison_sigma ω) ↔ R₀ ≤ σ.reindex_sum_matrix C ω.1 ω.2.2 := by
    intro ω hω
    simp only [G]
    rw [reindex_eq_of_sigma_eq σ (hrep ω hω).2]
  have h' : κ' ≤ μ.analytic_component_size fun ω => T ω = τ' (σ.differential_lie_comparison_sigma ω) ∧ G (σ.differential_lie_comparison_sigma ω) := by
    refine h.trans (component_size_mono μ hμ.1 fun ω hω hE => ?_)
    refine ⟨?_, (hG ω hω).2 hE.2⟩
    simp only [τ', T]
    rw [hF ω hω]
    exact hE.1
  have hsq := FinsetUnion.sq_le_collision_mass μ σ.differential_lie_comparison_sigma T τ' G hμ hκ' h'
  refine hsq.trans (component_size_mono _ (reindexed_weight_nonneg μ hμ σ.differential_lie_comparison_sigma) fun x hx hE => ?_)
  have hx' : x.1 ∈ μ.supp ∧ x.2 ∈ μ.supp := by
    simp only [AdicLiftingConditions.nonempty_limit_model_reindex, mem_filter, mem_product] at hx
    exact hx.1
  refine ⟨(hG x.1 hx'.1).1 hE.2, ?_⟩
  have hc0 : x.1.2.2 ≠ 0 := fun h0 => h_loc_13934 (h0 ▸ (hsupp _ hx'.1).2.2)
  obtain ⟨hl, hs⟩ := Prod.mk.injEq _ _ _ _ ▸ hE.1
  have hmem : x.2.2.2 ∈ prime_valuation_neighborhood q (lift Δ + hom_congruence_of_trace_nondegenerate q m Δ x.1.2.2) x.1.2.2 := by
    rw [hs]
    simp [prime_valuation_neighborhood]
  exact eq_or_le_valuation_ratio q m hΔ hc0 hmem

end Corollaries_1.SumProduct_1.DedekindNumberRing_2
