module
public import P.FramesFiniteCardLe_M48156
public import P.FinitePlaceWeightEstimate_M10743

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.valuation_product_condition_2
open AbcStatement_1 NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

theorem sum_local_logs_le (hPL : AbsoluteValueExtensionLaws) (hG : Num_100 G) (hS : Pol_100.EquivariantRadialContraction G) (hC : adapted_basis_valuation_condition G)
    (hP : height_index_condition g P T) (hD : GeometricAuxiliaryHypotheses.admissible_multi_index P T) {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint P.K F)
    (hz : point_complexity_bound (G^[7] (g + 1)) (P.x ∘ T) z) (R : ℝ)
    (hR : ∀ (a : InfinitePlace F → frames g P T) (b : FinitePlace F → frames g P T),
      adelic_height (fun u : frames g P T => z.val (P.der_117 u)) (fun u i => z.val ((u : Fin P.n → P.K) i)) a b ≤ R)
    (ℓ : Place_1 F → ℝ) (hℓ : ℓ.support.Finite)
    (h : ∀ w : Place_1 F, ∃ u : Fin P.n → P.K, (∀ i, Alg_102 g (P.x ∘ T) (u i)) ∧ P.der_117 u ≠ 0 ∧
      ℓ w ≤ Real.log (w.norm (z.val (P.der_117 u))) - local_height_1 w (z.val ∘ u) + Real.log (w.bound (counting_profile_condition_factorial g))) :
    ∑ᶠ w, ℓ w ≤ R + 2 * finrank ℚ F * Real.log (g.factorial : ℝ) := by
  have : Finite (frames g P T) := (frames_finite_card_le hG hC hP).1.to_subtype
  choose c hc using h
  let c' : Place_1 F → frames g P T := fun w => ⟨c w, (hc w).1, (hc w).2.1⟩
  have com_102 := fun β : frames g P T => point_complexity_of_coordinate_change hG hS hP hD β.2 z hz
  have key := finite_place_weight_estimate_1 hPL (fun u : frames g P T => z.val (P.der_117 u))
    (fun u i => z.val ((u : Fin P.n → P.K) i)) (fun β => (com_102 β).2) (fun β i => (com_102 β).1 i) c'
    (counting_profile_condition_factorial g) ℓ hℓ (fun w => (hc w).2.2)
  have hsum := hR (fun v => c' (.inl v)) (fun v => c' (.inr v))
  have hcast : (((counting_profile_condition_factorial g : ℕ+) : ℕ) : ℝ) = (g.factorial : ℝ) := rfl
  rw [hcast] at key
  linarith

end w_arith.MonotoneChainCompleteness.valuation_product_condition_2
