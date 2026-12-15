module
public import P.SkolemZerosPeriodic_M75280

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField Polynomial

private theorem finite_place_le_one_of_is_integral {K : Type} [Field K] [NumberField K]
    (v : FinitePlace K) {x : K} (hx : IsIntegral ℤ x) : v x ≤ 1 := by
  obtain ⟨y, rfl⟩ : ∃ y : 𝓞 K, (y : K) = x := ⟨⟨x, hx⟩, rfl⟩
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one K _ y

private theorem form_height_le_log {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K)
    (hfin : ∀ (v : FinitePlace K) i, v (x i) ≤ 1) {B : ℝ} (hB : 1 ≤ B)
    (hinf : ∀ (w : InfinitePlace K) i, w (x i) ≤ B) : formHeight_1 x ≤ Real.log B := by
  classical
  unfold formHeight_1 affineHeight_1
  set y : Fin (n + 1) → K := Fin.cons 1 x with hy
  have h_loc_4573 : ∀ v : FinitePlace K, finite_place_vector_value v y = 1 := by
    intro v
    unfold finite_place_vector_value
    apply le_antisymm
    · apply ciSup_le
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [y]
      · simpa [y] using hfin v i
    · have hb : BddAbove (Set.range fun i => v (y i)) := (Set.finite_range _).bddAbove
      exact le_ciSup_of_le hb 0 (by simp [y])
  have h_loc_22384 : ∀ w : InfinitePlace K, 1 ≤ infiniteNorm_1 w y ∧ infiniteNorm_1 w y ≤ B := by
    intro w
    unfold infiniteNorm_1
    constructor
    · have hb : BddAbove (Set.range fun i => w (y i)) := (Set.finite_range _).bddAbove
      exact le_ciSup_of_le hb 0 (by simp [y])
    · apply ciSup_le
      intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa [y] using hB
      · simpa [y] using hinf w i
  have hfp : (∏ᶠ v : FinitePlace K, finite_place_vector_value v y) = 1 := by
    simp only [h_loc_4573, finprod_one]
  have hrel : relativeLogHeight_1 y ≤ B ^ Module.finrank ℚ K := by
    unfold relativeLogHeight_1
    rw [hfp, mul_one, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
    have hnn : ∀ w : InfinitePlace K, 0 ≤ infiniteNorm_1 w y := fun w => by linarith [(h_loc_22384 w).1]
    gcongr with w hw <;>
      first | exact (h_loc_22384 w).2 | exact hnn w | (intro i _; exact pow_nonneg (hnn i) _)
  have h_lt_241 : 0 < relativeLogHeight_1 y := by
    unfold relativeLogHeight_1
    rw [hfp, mul_one]
    exact Finset.prod_pos (fun w _ => pow_pos (by linarith [(h_loc_22384 w).1]) _)
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hd]
  calc Real.log (relativeLogHeight_1 y) ≤ Real.log (B ^ Module.finrank ℚ K) := Real.log_le_log h_lt_241 hrel
    _ = Module.finrank ℚ K * Real.log B := Real.log_pow _ _
    _ = Real.log B * Module.finrank ℚ K := mul_comm _ _


theorem log_height_property : skolem_problem_bound := by
  intro K _ _ n R x hR hx
  refine form_height_le_log x (fun v i => finite_place_le_one_of_is_integral v (hx i).1) hR
    (fun w i => ?_)
  rw [← w.norm_embedding_eq]
  exact (hx i).2 w.embedding

end w_arith.Roth_1.Subspace_1
