module
public import P.SumEqZeroOfMomentsEqZero_M24467
public import P.FiniteRangeComparison_M77547

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.PairingPermutations

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

theorem finite_action_reindex {Γ Δ Θ scale_eq_1 Ω : Type} [Fintype Γ] [Fintype Δ] [DecidableEq Ω] {act : Γ → Δ → Γ}
    (hact : ∀ d, Function.Bijective fun a => act a d) (φ : Γ → Θ) (ψ : Δ → scale_eq_1) (V : Γ → Δ → Ω)
    (b : scale_eq_1 → Ω → Θ → Θ) (hb : ∀ e u, Function.Injective (b e u))
    (hφ : ∀ a d, φ (act a d) = b (ψ d) (V a d) (φ a)) (h_loc_16306 : Ω) (t : Finset Ω) (ht : ∀ a d, V a d ∈ t)
    {τ h : ℝ} (h_loc_6163 : 0 ≤ τ)
    (hτ : ((Finset.univ.filter fun p : Γ × Δ => V p.1 p.2 ≠ h_loc_16306).card : ℝ) ≤
      τ * (Fintype.card Γ * Fintype.card Δ))
    (hh : Real.log t.card ≤ h) (A : characteristic_locus → Γ) (X : characteristic_locus → Δ) (h_le_5470 : siegel_uniformization_1 fun o => (A o, X o)) :
    dist (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => φ (A o)) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => ψ (X o)))
      (witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => φ (act (A o) (X o))) ⊞₂ witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => ψ (X o))) ≤
      2 * int_to_lex_product τ h := by
  classical
  have h_loc_16997 : Ari_102.PrimeLocalAnalysis.siegel_uniformization_1 (Ari_102.PrimeLocalAnalysis.exi_114 A X) := h_le_5470
  have hL : Ari_102.PrimeLocalAnalysis.Loc fun o => (A o, X o) := h_le_5470.1
  have h_loc_143 : Ari_102.PrimeLocalAnalysis.siegel_uniformization_1 (Ari_102.PrimeLocalAnalysis.exi_114 (fun o => act (A o) (X o)) X) :=
    Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.finite_polynomial_system_estimate h_loc_16997 fun d => Equiv.ofBijective _ (hact d)
  have hI1 : Ari_102.PrimeLocalAnalysis.Indep (fun o => φ (A o)) (fun o => ψ (X o)) :=
    (Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.alg_100 h_loc_16997).mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  have hI2 : Ari_102.PrimeLocalAnalysis.Indep (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)) :=
    (Ari_102.PrimeLocalAnalysis.siegel_uniformization_1.alg_100 h_loc_143).mono (fun o o' h => by simp only [h]) (fun o o' h => by simp only [h])
  rw [← (Ari_102.PrimeLocalAnalysis.independent_sum_and_orthogonality (W := w.A.toNormalizedMeasureAction) hI1).1,
    ← (Ari_102.PrimeLocalAnalysis.independent_sum_and_orthogonality (W := w.A.toNormalizedMeasureAction) hI2).1]
  have h_mem_505 : Ari_102.PrimeLocalAnalysis.Loc (Ari_102.PrimeLocalAnalysis.exi_114 (fun o => φ (A o)) (fun o => ψ (X o))) :=
    hL.comp fun p => (φ p.1, ψ p.2)
  have h_loc_17337 : Ari_102.PrimeLocalAnalysis.Loc
      (Ari_102.PrimeLocalAnalysis.exi_114 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o))) :=
    hL.comp fun p => (φ (act p.1 p.2), ψ p.2)
  have hLU : Ari_102.PrimeLocalAnalysis.Loc fun o => V (A o) (X o) := hL.comp fun p => V p.1 p.2
  have hπ : (Ari_102.PrimeLocalAnalysis.thi_100 fun o => V (A o) (X o) ≠ h_loc_16306) ≤ τ := by
    have e := Ari_102.PrimeLocalAnalysis.ResidueSums.event_measure_eq_average h_loc_16997 (fun p : Γ × Δ => V p.1 p.2 ≠ h_loc_16306)
    rw [show (Ari_102.PrimeLocalAnalysis.thi_100 fun o => V (A o) (X o) ≠ h_loc_16306) = _ from e,
      Finset.expect_eq_sum_div_card]
    simp only [Finset.card_univ, Fintype.card_prod]
    push_cast
    refine div_le_of_le_mul₀ (by positivity) h_loc_6163 ?_
    convert hτ using 3
    rw [Finset.natCast_card_filter]
    exact Finset.sum_congr rfl fun p _ => by congr
  have shifted_commutator_sandwich_eq_zero := com_125.entropy_bound_of_frame_error hLU h_loc_17337 (fun _ => h_loc_16306) t (fun o => ht _ _) h_loc_6163 hπ hh
  have mul_106 := com_125.entropy_bound_of_frame_error hLU h_mem_505 (fun _ => h_loc_16306) t (fun o => ht _ _) h_loc_6163 hπ hh
  have m1 := Ari_102.PrimeLocalAnalysis.entropy_le_of_observable (Ari_102.PrimeLocalAnalysis.Loc.exi_114 hLU h_loc_17337)
    (Z' := Ari_102.PrimeLocalAnalysis.exi_114 (Ari_102.PrimeLocalAnalysis.exi_114 (fun o => φ (A o)) (fun o => ψ (X o)))
      (Ari_102.PrimeLocalAnalysis.exi_114 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) (by
      intro o o' h
      simp only [Ari_102.PrimeLocalAnalysis.exi_114, Prod.mk.injEq] at h ⊢
      obtain ⟨hu, h1, h2⟩ := h
      refine ⟨⟨?_, h2⟩, h1, h2⟩
      rw [hφ, hφ, hu, h2] at h1
      exact hb _ _ h1)
  have dot_product_singleton_words := Ari_102.PrimeLocalAnalysis.entropy_le_of_observable (Ari_102.PrimeLocalAnalysis.Loc.exi_114 hLU h_mem_505)
    (Z' := Ari_102.PrimeLocalAnalysis.exi_114 (Ari_102.PrimeLocalAnalysis.exi_114 (fun o => φ (A o)) (fun o => ψ (X o)))
      (Ari_102.PrimeLocalAnalysis.exi_114 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) (by
      intro o o' h
      simp only [Ari_102.PrimeLocalAnalysis.exi_114, Prod.mk.injEq] at h ⊢
      obtain ⟨hu, h1, h2⟩ := h
      refine ⟨⟨h1, h2⟩, ?_, h2⟩
      rw [hφ, hφ, hu, h1, h2])
  have matrix_comparison_of_local_data : 0 ≤ int_to_lex_product τ h := Real.sqrt_nonneg _
  have e1 : √(Ari_102.PrimeLocalAnalysis.H (Ari_102.PrimeLocalAnalysis.exi_114
        (Ari_102.PrimeLocalAnalysis.exi_114 (fun o => φ (A o)) (fun o => ψ (X o)))
        (Ari_102.PrimeLocalAnalysis.exi_114 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) -
      Ari_102.PrimeLocalAnalysis.H (Ari_102.PrimeLocalAnalysis.exi_114 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) ≤
      int_to_lex_product τ h :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq matrix_comparison_of_local_data)
  have e2 : √(Ari_102.PrimeLocalAnalysis.H (Ari_102.PrimeLocalAnalysis.exi_114
        (Ari_102.PrimeLocalAnalysis.exi_114 (fun o => φ (A o)) (fun o => ψ (X o)))
        (Ari_102.PrimeLocalAnalysis.exi_114 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)))) -
      Ari_102.PrimeLocalAnalysis.H (Ari_102.PrimeLocalAnalysis.exi_114 (fun o => φ (A o)) (fun o => ψ (X o)))) ≤
      int_to_lex_product τ h :=
    (Real.sqrt_le_sqrt (by linarith)).trans_eq (Real.sqrt_sq matrix_comparison_of_local_data)
  have hd := Ari_102.PrimeLocalAnalysis.prime_power_shift_estimate (W := w.A.toNormalizedMeasureAction) h_mem_505 h_loc_17337
  linarith

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.PairingPermutations
