import Mathlib
import P.ExistsSectionDerivativeMatrix_M13195

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.B.FiniteSupport_3

open scoped NNReal ENNReal
open AnalyticFieldExtensions_1.B

theorem filtration_monomial_mul {Λ X : Type} [Fintype Λ] [Fintype X] (lam : Λ → ℂ) (x : X → ℂ)
    (γ : Λ →₀ ℕ) (β : X →₀ ℕ) :
    pow_smul_mem_filtration (Sum.elim lam x) (paired_residue_index γ β) = pow_smul_mem_filtration lam γ * pow_smul_mem_filtration x β := by
  simp only [pow_smul_mem_filtration, paired_residue_index, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]

theorem norm_monomial_le_weight {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (y : σ → ℂ)
    (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) (α : σ →₀ ℕ) :
    ‖pow_smul_mem_filtration y α‖ ≤ (wt ρ α).toReal := by
  rw [pow_smul_mem_filtration, norm_prod, wt, ENNReal.toReal_prod]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow, ENNReal.toReal_pow, ENNReal.coe_toReal]
  exact pow_le_pow_left₀ (norm_nonneg _) (hy i) _

theorem summable_of_radius_norm_lt_top {σ : Type} [Fintype σ] (ρ : σ → ℝ≥0) (f : MvPowerSeries σ ℂ)
    (hf : polyradius_norm ρ f < ⊤) (y : σ → ℂ) (hy : ∀ i, ‖y i‖ ≤ (ρ i : ℝ)) :
    Summable (fun α : σ →₀ ℕ => MvPowerSeries.coeff α f • pow_smul_mem_filtration y α) := by
  have hs : Summable (fun α : σ →₀ ℕ =>
      ((‖MvPowerSeries.coeff α f‖₊ : ℝ≥0∞) * wt ρ α).toReal) :=
    ENNReal.summable_toReal hf.ne
  refine Summable.of_norm_bounded hs fun α => ?_
  rw [norm_smul, ENNReal.toReal_mul, ENNReal.coe_toReal, coe_nnnorm]
  exact mul_le_mul_of_nonneg_left (norm_monomial_le_weight ρ y hy α) (norm_nonneg _)

theorem exists_prime_over_discriminant_divisor : ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (h_arg_6037 : Λ → ℝ≥0) (h_ge_2 : X → ℝ≥0)
      (f : MvPowerSeries (Λ ⊕ X) ℂ), polyradius_norm (Sum.elim h_arg_6037 h_ge_2) f < ⊤ →
      ∀ (lam : Λ → ℂ) (x : X → ℂ), (∀ i, ‖lam i‖ ≤ (h_arg_6037 i : ℝ)) → (∀ i, ‖x i‖ ≤ (h_ge_2 i : ℝ)) →
        HasSum (fun β : X →₀ ℕ => ev (slice f β) lam * pow_smul_mem_filtration x β) (ev f (Sum.elim lam x)) := by
  intro Λ X _ _ h_arg_6037 h_ge_2 f hf lam x homogeneous_pred hx
  have hy : ∀ i, ‖Sum.elim lam x i‖ ≤ ((Sum.elim h_arg_6037 h_ge_2 i : ℝ≥0) : ℝ) := by
    intro i
    cases i with
    | inl i => exact homogeneous_pred i
    | inr i => exact hx i
  have hsum := summable_of_radius_norm_lt_top (Sum.elim h_arg_6037 h_ge_2) f hf (Sum.elim lam x) hy
  set g : (Λ ⊕ X →₀ ℕ) → ℂ :=
    fun α => MvPowerSeries.coeff α f • pow_smul_mem_filtration (Sum.elim lam x) α with hg
  let E : (X →₀ ℕ) × (Λ →₀ ℕ) ≃ (Λ ⊕ X →₀ ℕ) :=
    (Equiv.prodComm (X →₀ ℕ) (Λ →₀ ℕ)).trans
      (Finsupp.sumFinsuppEquivProdFinsupp (α := Λ) (β := X) (γ := ℕ)).symm
  have hE : ∀ p : (X →₀ ℕ) × (Λ →₀ ℕ), E p = paired_residue_index p.2 p.1 := fun p => rfl
  have hG : HasSum (g ∘ E) (ev f (Sum.elim lam x)) := by
    rw [E.hasSum_iff]
    exact hsum.hasSum
  have hlo_133 : ∀ β : X →₀ ℕ,
      HasSum (fun γ : Λ →₀ ℕ => (g ∘ E) (β, γ)) (ev (slice f β) lam * pow_smul_mem_filtration x β) := by
    intro β
    have hs := hG.summable.prod_factor β
    have heq : (fun γ : Λ →₀ ℕ => (g ∘ E) (β, γ)) =
        fun γ => (MvPowerSeries.coeff γ (slice f β) • pow_smul_mem_filtration lam γ) * pow_smul_mem_filtration x β := by
      funext γ
      have hc : MvPowerSeries.coeff γ (slice f β) = MvPowerSeries.coeff (paired_residue_index γ β) f := by
        rw [MvPowerSeries.coeff_apply]
        rfl
      simp only [Function.comp_apply, hE, hg, filtration_monomial_mul, hc, smul_eq_mul, mul_assoc]
    rw [heq] at hs ⊢
    have h1 := hs.hasSum
    rw [tsum_mul_right] at h1
    exact h1
  exact hG.prod_fiberwise hlo_133

theorem eventually_exists_finite_sup : ∀ (Λ X : Type) [Fintype Λ] [Fintype X] (a : MvPowerSeries Λ ℂ)
      (lam : Λ → ℂ) (x : X → ℂ), ev (power_series_inl (X := X) a) (Sum.elim lam x) = ev a lam := by
  intro Λ X _ _ a lam x
  classical
  have hinj : Function.Injective (fun γ : Λ →₀ ℕ => paired_residue_index γ (0 : X →₀ ℕ)) := by
    intro γ γ' h
    have := congrArg (fun δ => (Finsupp.sumFinsuppEquivProdFinsupp δ).1) h
    simpa [paired_residue_index] using this
  have hsupp : Function.support (fun δ : Λ ⊕ X →₀ ℕ =>
      MvPowerSeries.coeff δ (power_series_inl (X := X) a) • pow_smul_mem_filtration (Sum.elim lam x) δ) ⊆
      Set.range (fun γ : Λ →₀ ℕ => paired_residue_index γ (0 : X →₀ ℕ)) := by
    intro δ hδ
    by_cases h2 : (Finsupp.sumFinsuppEquivProdFinsupp δ).2 = 0
    · refine ⟨(Finsupp.sumFinsuppEquivProdFinsupp δ).1, ?_⟩
      apply (Finsupp.sumFinsuppEquivProdFinsupp (α := Λ) (β := X) (γ := ℕ)).injective
      simp only [paired_residue_index, Equiv.apply_symm_apply]
      exact Prod.ext rfl h2.symm
    · exfalso
      apply hδ
      have hc : MvPowerSeries.coeff δ (power_series_inl (X := X) a) = 0 := by
        rw [MvPowerSeries.coeff_apply]
        simp only [power_series_inl, if_neg h2]
      simp [hc]
  unfold ev eval_mv_power_series
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun γ => ?_
  have hc : MvPowerSeries.coeff (paired_residue_index γ (0 : X →₀ ℕ)) (power_series_inl (X := X) a) =
      MvPowerSeries.coeff γ a := by
    rw [MvPowerSeries.coeff_apply]
    simp only [power_series_inl, paired_residue_index, Equiv.apply_symm_apply, if_pos]
  have h0 : pow_smul_mem_filtration x (0 : X →₀ ℕ) = 1 := by simp [pow_smul_mem_filtration]
  simp only [hc, filtration_monomial_mul, h0, mul_one]

theorem eval_reindex_power_series : ∀ (σ τ : Type) [Fintype σ] [Fintype τ] (e : σ ≃ τ)
      (f : MvPowerSeries σ ℂ) (y : τ → ℂ),
      ev (reindex_power_series_1 e f) y = ev f (fun i => y (e i)) := by
  intro σ τ _ _ e f y
  unfold ev eval_mv_power_series
  rw [← (Finsupp.equivCongrLeft (M := ℕ) e).tsum_eq]
  refine tsum_congr fun α => ?_
  have hα : Finsupp.equivMapDomain e.symm (Finsupp.equivCongrLeft (M := ℕ) e α) = α := by
    ext s
    simp [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]
  have hc : MvPowerSeries.coeff (Finsupp.equivCongrLeft (M := ℕ) e α) (reindex_power_series_1 e f) =
      MvPowerSeries.coeff α f := by
    rw [MvPowerSeries.coeff_apply]
    simp only [reindex_power_series_1]
    rw [hα]
  have hx : pow_smul_mem_filtration y (Finsupp.equivCongrLeft (M := ℕ) e α) = pow_smul_mem_filtration (fun i => y (e i)) α := by
    unfold pow_smul_mem_filtration
    refine (Fintype.prod_equiv e (fun s => y (e s) ^ α s) _ fun s => ?_).symm
    simp [Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_apply]
  rw [hc, hx]

theorem finite_support_extension : AnalyticFieldExtensions_1.B.power_series_evaluation_compatibility_1 := ⟨exists_prime_over_discriminant_divisor, eventually_exists_finite_sup, eval_reindex_power_series⟩

end AnalyticFieldExtensions_1.B.FiniteSupport_3
