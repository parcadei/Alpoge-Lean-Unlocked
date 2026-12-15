module
public import P.LogEmbeddingLeHeight_M65853

@[expose] public section

noncomputable section

namespace w_arith.PolynomialConjugates

open Real Module NumberField AbcStatement_1

namespace log_embedding_le_height

variable {L : Type} [Field L] [NumberField L]

theorem finrank_mul_height_eq_place_sum (x : L) : (finrank ℚ L : ℝ) * ht x = Height.logHeight₁ x := by
  have hpos : (0 : ℝ) < finrank ℚ L := by exact_mod_cast finrank_pos
  rw [ht, mul_div_cancel₀ _ hpos.ne']

theorem mult_log_pos_le_log_height (w : InfinitePlace L) (x : L) :
    (w.mult : ℝ) * log⁺ (w x) ≤ Height.logHeight₁ x := by
  rw [NumberField.logHeight₁_eq]
  have hfin : 0 ≤ ∑ᶠ v : FinitePlace L, log⁺ (v x) :=
    finsum_nonneg fun _ => posLog_nonneg
  have hinf : (w.mult : ℝ) * log⁺ (w x) ≤ ∑ v : InfinitePlace L, (v.mult : ℝ) * log⁺ (v x) :=
    Finset.single_le_sum (f := fun v : InfinitePlace L => (v.mult : ℝ) * log⁺ (v x))
      (fun v _ => mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ w)
  linarith

theorem log_norm_embedding_le_log_height_1 (σ : L →+* ℂ) (x : L) : log ‖σ x‖ ≤ Height.logHeight₁ x := by
  have h := mult_log_pos_le_log_height (InfinitePlace.mk σ) x
  rw [InfinitePlace.apply] at h
  have exh_100 : log ‖σ x‖ ≤ log⁺ ‖σ x‖ := by
    rw [posLog_apply]
    exact le_max_right _ _
  have h_loc_2456 : log⁺ ‖σ x‖ ≤ ((InfinitePlace.mk σ).mult : ℝ) * log⁺ ‖σ x‖ :=
    le_mul_of_one_le_left posLog_nonneg InfinitePlace.one_le_mult
  linarith

end log_embedding_le_height

theorem log_embedding_le_height_holds : log_embedding_le_height := by
  intro L _ _ σ x
  rw [log_embedding_le_height.finrank_mul_height_eq_place_sum]
  exact log_embedding_le_height.log_norm_embedding_le_log_height_1 σ x

end w_arith.PolynomialConjugates
