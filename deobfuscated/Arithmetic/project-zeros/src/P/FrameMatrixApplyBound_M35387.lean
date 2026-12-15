module
public import P.BoxPlaceTest_M92537

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1.FiniteResidueMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

variable {Pl h_arg_11590 σ : Type} (e : endpoint_order_condition Pl h_arg_11590 σ) {N Q : σ → ℕ}

theorem frame_matrix_apply_bound [Fintype σ] [DecidableEq σ] [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] {B' : characteristic_locus → Box Q}
    {Z : characteristic_locus → Box N} (h : siegel_uniformization_1 (exi_114 B' Z)) {T : ℝ} (hT : 0 < T) (hQ : ∀ α, (N α : ℝ) * T ^ 8 ≤ Q α) (π : Pl) :
    thi_100 (fun o => box_pair_test e (B' o) (Z o) π = true) ≤ (T ^ 8)⁻¹ := by
  classical
  let f : Box Q × Box N →+ ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) :=
    { toFun := fun p => (p.1 (e.lo π), p.2 (e.lo π)), map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    rintro ⟨x, y⟩
    exact ⟨(Pi.single (e.lo π) x, Pi.single (e.lo π) y), by simp [f]⟩
  have hU : siegel_uniformization_1 (⇑f ∘ exi_114 B' Z) := h.comp (prime_condition_of_surjective f hf)
  have h2 := FiniteMeasureModels.uniform_event_pullback_eq hU
    (fun p : ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) => Q (e.lo π) ≤ p.1.val + p.2.val)
  have h3 : thi_100 (fun o => box_pair_test e (B' o) (Z o) π = true) =
      Ari_102.complex_function_condition_2.thi_100 (fun p : ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) => Q (e.lo π) ≤ p.1.val + p.2.val) := by
    rw [← h2]
    exact FiniteMeasureModels.frame_matrix_congr fun o => by simp [box_pair_test, f]
  have key : ∀ (inst : DecidablePred fun p : ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) =>
      Q (e.lo π) ≤ p.1.val + p.2.val),
      ((Finset.univ.filter fun p : ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) =>
        Q (e.lo π) ≤ p.1.val + p.2.val).card : ℝ) ≤ N (e.lo π) * N (e.lo π) := by
    intro inst
    have hS : (Finset.univ.filter fun p : ZMod (Q (e.lo π)) × ZMod (N (e.lo π)) =>
        Q (e.lo π) ≤ p.1.val + p.2.val) ⊆
        (Finset.univ.filter fun x : ZMod (Q (e.lo π)) => Q (e.lo π) - N (e.lo π) ≤ x.val) ×ˢ Finset.univ := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_product, Finset.mem_filter]
      have h4 := ZMod.val_lt p.2
      have h5 := hp.2
      exact ⟨⟨Finset.mem_univ _, by omega⟩, Finset.mem_univ _⟩
    have hX : (Finset.univ.filter fun x : ZMod (Q (e.lo π)) => Q (e.lo π) - N (e.lo π) ≤ x.val).card ≤
        N (e.lo π) := by
      have h1 := Finset.card_le_card_of_injOn (fun x : ZMod (Q (e.lo π)) => x.val)
        (s := Finset.univ.filter fun x : ZMod (Q (e.lo π)) => Q (e.lo π) - N (e.lo π) ≤ x.val)
        (t := Finset.Ico (Q (e.lo π) - N (e.lo π)) (Q (e.lo π)))
        (fun x hx => by
          simp only [Finset.coe_filter, Finset.mem_coe, Set.mem_ofPred_eq,
            Finset.mem_univ, true_and, Finset.mem_Ico] at hx ⊢
          exact ⟨hx, ZMod.val_lt x⟩)
        (fun x _ y _ hxy => ZMod.val_injective _ hxy)
      rw [Nat.card_Ico] at h1
      omega
    have h7 : ((Finset.univ.filter fun x : ZMod (Q (e.lo π)) => Q (e.lo π) - N (e.lo π) ≤ x.val) ×ˢ
        (Finset.univ : Finset (ZMod (N (e.lo π))))).card ≤ N (e.lo π) * N (e.lo π) := by
      rw [Finset.card_product, Finset.card_univ, ZMod.card]
      exact Nat.mul_le_mul_right _ hX
    have abv_100 := (Finset.card_le_card hS).trans h7
    exact_mod_cast abv_100
  have h_ne_zero_368 : (0 : ℝ) < Q (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have lie_103 : (0 : ℝ) < N (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have h_loc_20097 : 0 < T ^ 8 := by positivity
  rw [h3]
  unfold Ari_102.complex_function_condition_2.thi_100
  rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, div_le_iff₀ (mul_pos h_ne_zero_368 lie_103)]
  refine (key _).trans ?_
  rw [inv_mul_eq_div, le_div_iff₀ h_loc_20097]
  nlinarith [mul_le_mul_of_nonneg_right (hQ (e.lo π)) lie_103.le]

end ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1.FiniteResidueMeasure_1
