import P.Kappa40_M96122
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
private theorem infinite_norm_pos_of_ne_zero (w : InfinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < infiniteNorm_1 w x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi' : x i ≠ 0 := hi
  exact lt_of_lt_of_le (InfinitePlace.pos_iff.mpr hi')
    (le_ciSup (Finite.bddAbove_range fun j => w (x j)) i)

private theorem finite_place_vector_value_pos (v : FinitePlace K) {x : Fin n → K} (hx : x ≠ 0) :
    0 < finite_place_vector_value v x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have hi' : x i ≠ 0 := hi
  exact lt_of_lt_of_le (FinitePlace.pos_iff.mpr hi')
    (le_ciSup (Finite.bddAbove_range fun j => v (x j)) i)

private theorem finprod_pos_of_pos {f : FinitePlace K → ℝ} (h : ∀ v, 0 < f v) :
    0 < ∏ᶠ v, f v := by
  by_cases hf : Function.HasFiniteMulSupport f
  · rw [finprod_eq_prod f hf]
    exact Finset.prod_pos fun v _ => h v
  · rw [finprod_of_infinite_mulSupport hf]
    exact one_pos

private theorem relative_height_pos {y : Fin n → K} (hy : y ≠ 0) : 0 < relativeLogHeight_1 y :=
  mul_pos (Finset.prod_pos fun w _ => pow_pos (infinite_norm_pos_of_ne_zero w hy) _)
    (finprod_pos_of_pos fun v => finite_place_vector_value_pos v hy)

private theorem finite_place_sum_le (v : FinitePlace K) {ι : Type} (s : Finset ι) (f : ι → K)
    {M : ℝ} (hM : 0 ≤ M) : (∀ i ∈ s, v (f i) ≤ M) → v (∑ i ∈ s, f i) ≤ M := by
  classical
  refine Finset.induction_on s ?_ ?_
  · intro _
    simpa using hM
  · intro a s ha ih h
    rw [Finset.sum_insert ha]
    exact (FinitePlace.add_le v _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

omit [NumberField K] in
private theorem tail_ne_zero_of_exponent_condition (hn : 1 ≤ n) {x : Fin (n + 1) → K} (hx : integer_exponent_condition x) :
    (fun j : Fin n => x j.succ) ≠ 0 := by
  intro h
  have eva_108 : ({(⟨0, hn⟩ : Fin n).succ} : Finset (Fin (n + 1))) ≠ Finset.univ := by
    intro hu
    have h0 : (0 : Fin (n + 1)) ∈ ({(⟨0, hn⟩ : Fin n).succ} : Finset (Fin (n + 1))) := by
      rw [hu]
      exact Finset.mem_univ _
    exact Fin.succ_ne_zero _ (Finset.mem_singleton.mp h0).symm
  have h1 := hx {(⟨0, hn⟩ : Fin n).succ} (Finset.singleton_nonempty _) eva_108
  rw [Finset.sum_singleton] at h1
  exact h1 (congrFun h ⟨0, hn⟩)

theorem fueter_polya_conjecture_holds : pairing_polynomial_fueter_polya_conjecture := by
  intro K _ _ n hn x hs hx
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hy0 : (fun j : Fin n => x j.succ) ≠ 0 := tail_ne_zero_of_exponent_condition hn hx
  have h_loc_24277 : x ≠ 0 := fun h => hy0 (by funext j; simp [h])
  have hx0 : x 0 = -∑ j : Fin n, x j.succ := by
    rw [Fin.sum_univ_succ] at hs
    exact eq_neg_of_add_eq_zero_left hs
  have hd : (0 : ℝ) < Module.finrank ℚ K := by
    exact_mod_cast Module.finrank_pos (R := ℚ) (M := K)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hI1 : ∀ w : InfinitePlace K, infiniteNorm_1 w (fun j : Fin n => x j.succ) ≤ infiniteNorm_1 w x := by
    intro w
    simp only [infiniteNorm_1]
    exact ciSup_le fun j => le_ciSup (Finite.bddAbove_range fun i => w (x i)) j.succ
  have hI2 : ∀ w : InfinitePlace K, infiniteNorm_1 w x ≤ n * infiniteNorm_1 w (fun j : Fin n => x j.succ) := by
    intro w
    simp only [infiniteNorm_1]
    have hb := Finite.bddAbove_range fun j : Fin n => w (x j.succ)
    have h0 : 0 ≤ ⨆ j : Fin n, w (x j.succ) := le_ciSup_of_le hb ⟨0, hn⟩ (w.1.nonneg _)
    refine ciSup_le fun i => ?_
    induction i using Fin.cases with
    | zero =>
      rw [hx0, show w (-∑ j : Fin n, x j.succ) = w (∑ j : Fin n, x j.succ) from w.1.map_neg _]
      calc w (∑ j : Fin n, x j.succ) ≤ ∑ j : Fin n, w (x j.succ) := w.1.sum_le _ _
        _ ≤ ∑ _j : Fin n, ⨆ j : Fin n, w (x j.succ) :=
          Finset.sum_le_sum fun j _ => le_ciSup hb j
        _ = n * ⨆ j : Fin n, w (x j.succ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    | succ j =>
      exact (le_ciSup hb j).trans (le_mul_of_one_le_left h0 (by exact_mod_cast hn))
  have hF : ∀ v : FinitePlace K, finite_place_vector_value v x = finite_place_vector_value v (fun j : Fin n => x j.succ) := by
    intro v
    simp only [finite_place_vector_value]
    have hb := Finite.bddAbove_range fun j : Fin n => v (x j.succ)
    have h0 : 0 ≤ ⨆ j : Fin n, v (x j.succ) := le_ciSup_of_le hb ⟨0, hn⟩ (v.1.nonneg _)
    apply le_antisymm
    · refine ciSup_le fun i => ?_
      induction i using Fin.cases with
      | zero =>
        rw [hx0, show v (-∑ j : Fin n, x j.succ) = v (∑ j : Fin n, x j.succ) from v.1.map_neg _]
        exact finite_place_sum_le v _ _ h0 fun j _ => le_ciSup hb j
      | succ j => exact le_ciSup hb j
    · exact ciSup_le fun j => le_ciSup (Finite.bddAbove_range fun i => v (x i)) j.succ
  have hP1 : ∏ w : InfinitePlace K, infiniteNorm_1 w (fun j : Fin n => x j.succ) ^ w.mult ≤
      ∏ w : InfinitePlace K, infiniteNorm_1 w x ^ w.mult :=
    Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infinite_norm_pos_of_ne_zero w hy0).le _)
      (fun w _ => pow_le_pow_left₀ (infinite_norm_pos_of_ne_zero w hy0).le (hI1 w) _)
  have hP2 : ∏ w : InfinitePlace K, infiniteNorm_1 w x ^ w.mult ≤
      (n : ℝ) ^ Module.finrank ℚ K * ∏ w : InfinitePlace K, infiniteNorm_1 w (fun j : Fin n => x
          j.succ) ^ w.mult := by
    calc ∏ w : InfinitePlace K, infiniteNorm_1 w x ^ w.mult
        ≤ ∏ w : InfinitePlace K, ((n : ℝ) * infiniteNorm_1 w (fun j : Fin n => x j.succ)) ^ w.mult :=
          Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infinite_norm_pos_of_ne_zero w h_loc_24277).le _)
            (fun w _ => pow_le_pow_left₀ (infinite_norm_pos_of_ne_zero w h_loc_24277).le (hI2 w) _)
      _ = _ := by
          simp only [mul_pow]
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  have h_lt_369 : 0 < ∏ᶠ v : FinitePlace K, finite_place_vector_value v (fun j : Fin n => x j.succ) :=
    finprod_pos_of_pos fun v => finite_place_vector_value_pos v hy0
  have hR : relativeLogHeight_1 x = (∏ w : InfinitePlace K, infiniteNorm_1 w x ^ w.mult) *
      ∏ᶠ v : FinitePlace K, finite_place_vector_value v (fun j : Fin n => x j.succ) := by
    unfold relativeLogHeight_1
    rw [finprod_congr hF]
  have h_le_1430 : relativeLogHeight_1 (fun j : Fin n => x j.succ) =
      (∏ w : InfinitePlace K, infiniteNorm_1 w (fun j : Fin n => x j.succ) ^ w.mult) *
        ∏ᶠ v : FinitePlace K, finite_place_vector_value v (fun j : Fin n => x j.succ) := rfl
  have h_loc_14580 := relative_height_pos hy0
  have diagonal_exponent_le_add_one : relativeLogHeight_1 (fun j : Fin n => x j.succ) ≤ relativeLogHeight_1 x := by
    rw [hR, h_le_1430]
    exact mul_le_mul_of_nonneg_right hP1 h_lt_369.le
  have term_le_of_neg_translate : relativeLogHeight_1 x ≤ (n : ℝ) ^ Module.finrank ℚ K * relativeLogHeight_1 (fun j : Fin n => x j.succ) := by
    rw [hR, h_le_1430, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hP2 h_lt_369.le
  constructor
  · unfold affineHeight_1
    exact div_le_div_of_nonneg_right (Real.log_le_log h_loc_14580 diagonal_exponent_le_add_one) hd.le
  · unfold affineHeight_1
    have exh_100 : Real.log (relativeLogHeight_1 x) ≤
        (Module.finrank ℚ K : ℝ) * Real.log n + Real.log (relativeLogHeight_1 (fun j : Fin n => x j.succ)) := by
      calc Real.log (relativeLogHeight_1 x)
          ≤ Real.log ((n : ℝ) ^ Module.finrank ℚ K * relativeLogHeight_1 (fun j : Fin n => x j.succ)) :=
            Real.log_le_log (h_loc_14580.trans_le diagonal_exponent_le_add_one) term_le_of_neg_translate
        _ = _ := by rw [Real.log_mul (pow_pos hn' _).ne' h_loc_14580.ne', Real.log_pow]
    rw [div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
    linarith

end ExplicitBounds_1.EffectiveSubspace_1
