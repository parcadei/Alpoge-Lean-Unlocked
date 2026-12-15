module

public import P.RationalBoxApproximation_M51188

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ModularAverages_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis

theorem card_upper_residues_le (U : ℕ) [NeZero U] (k : ℕ) [DecidablePred fun a : ZMod U => U ≤ a.val + k] :
    (Finset.univ.filter fun a : ZMod U => U ≤ a.val + k).card ≤ k := by
  calc _ ≤ (Finset.Ico (U - k) U).card := by
        apply Finset.card_le_card_of_injOn ZMod.val
        · intro a ha
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.coe_Ico,
            Set.mem_Ico] at ha ⊢
          exact ⟨by omega, ZMod.val_lt a⟩
        · intro a _ b _ hab
          exact ZMod.val_injective U hab
    _ ≤ k := by rw [Nat.card_Ico]; omega

theorem card_lower_residues_le (U : ℕ) [NeZero U] (k : ℕ) [DecidablePred fun a : ZMod U => a.val < k] :
    (Finset.univ.filter fun a : ZMod U => a.val < k).card ≤ k := by
  calc _ ≤ (Finset.range k).card := by
        apply Finset.card_le_card_of_injOn ZMod.val
        · intro a ha
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.coe_range,
            Set.mem_Iio] at ha ⊢
          exact ha
        · intro a _ b _ hab
          exact ZMod.val_injective U hab
    _ = k := Finset.card_range k

theorem frame_probability_filter_le {U : ℕ} [NeZero U] {Γ : Type} [Fintype Γ] (A : characteristic_locus → ZMod U) (B : characteristic_locus → Γ)
    (h : siegel_uniformization_1 fun o => (A o, B o)) (Q : ZMod U → Γ → Prop) [DecidableRel Q]
    {G : ℕ} (hQ : ∀ b, (Finset.univ.filter fun a : ZMod U => Q a b).card ≤ G) :
    thi_100 (fun o => Q (A o) (B o)) ≤ (G : ℝ) / U := by
  classical
  refine (FiniteMeasureModels.uniform_event_pullback_eq h (fun p : ZMod U × Γ => Q p.1 p.2)).trans_le ?_
  have hc : (Finset.univ.filter fun p : ZMod U × Γ => Q p.1 p.2).card ≤ G * Fintype.card Γ := by
    rw [Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    calc _ ≤ ∑ _b : Γ, G := Finset.sum_le_sum fun b _ => by
            have hb := hQ b
            rw [Finset.card_filter] at hb
            convert hb
      _ = G * Fintype.card Γ := by simp [mul_comm]
  have hU : (0 : ℝ) < U := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne U)
  unfold complex_function_condition_2.thi_100
  rw [Fintype.card_prod, ZMod.card]
  rcases Nat.eq_zero_or_pos (Fintype.card Γ) with h0 | h0
  · rw [h0, mul_zero, Nat.cast_zero, div_zero]
    exact div_nonneg (Nat.cast_nonneg _) hU.le
  · have hΓ : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast h0
    rw [div_le_div_iff₀ (by push_cast; positivity) hU]
    have hc' : ((Finset.univ.filter fun p : ZMod U × Γ => Q p.1 p.2).card : ℝ) ≤
        G * Fintype.card Γ := by exact_mod_cast hc
    push_cast
    calc _ ≤ ((G : ℝ) * Fintype.card Γ) * U := mul_le_mul_of_nonneg_right (by convert hc') hU.le
      _ = _ := by ring

theorem carry_probability_le {U : ℕ} [NeZero U] {Γ : Type} [Fintype Γ] (A : characteristic_locus → ZMod U) (B : characteristic_locus → Γ)
    (h : siegel_uniformization_1 fun o => (A o, B o)) (g : Γ → ℕ) {G : ℕ} (hg : ∀ b, g b ≤ G) :
    thi_100 (fun o => U ≤ (A o).val + g (B o)) ≤ (G : ℝ) / U := by
  classical
  exact frame_probability_filter_le A B h (fun a b => U ≤ a.val + g b) fun b => by
    convert (card_upper_residues_le U (g b)).trans (hg b)

theorem uniformization_pair_1 {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    (X : characteristic_locus → Box q) (hX : siegel_uniformization_1 X) {α β : σ} (hαβ : α ≠ β) : siegel_uniformization_1 fun o => (X o α, X o β) := by
  let f : Box q →+ ZMod (q α) × ZMod (q β) := (Pi.evalAddMonoidHom _ α).prod (Pi.evalAddMonoidHom _ β)
  have hf : Function.Surjective f := fun c => ⟨Pi.single α c.1 + Pi.single β c.2, by
    ext <;> simp [f, hαβ, hαβ.symm]⟩
  exact hX.comp (prime_condition_of_surjective f hf)

theorem variable_residue_cutoff_bound {U : ℕ} [NeZero U] {Γ : Type} [Fintype Γ] (A : characteristic_locus → ZMod U) (B : characteristic_locus → Γ)
    (h : siegel_uniformization_1 fun o => (A o, B o)) (g : Γ → ℕ) {G : ℕ} (hg : ∀ b, g b ≤ G) {P : characteristic_locus → Prop}
    (hP : ∀ o, P o → (A o).val < g (B o)) : thi_100 P ≤ (G : ℝ) / U := by
  classical
  calc thi_100 P ≤ thi_100 (fun o => (A o).val < g (B o)) := 
        MeasureTheory.measureReal_mono fun o ho => hP o ho
    _ ≤ _ := frame_probability_filter_le A B h (fun a b => a.val < g b) fun b => by
        convert (card_lower_residues_le U (g b)).trans (hg b)

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ModularAverages_1
