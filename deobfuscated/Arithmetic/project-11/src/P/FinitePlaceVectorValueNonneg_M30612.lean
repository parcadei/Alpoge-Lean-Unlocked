import P.Kappa40_M96122
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1
open _root_.NumberField

variable {K : Type} [Field K] [NumberField K]

theorem isup_succ_le_isup {n : ℕ} (f : Fin (n + 1) → ℝ) (hf : ∀ j, 0 ≤ f j) :
    ⨆ i : Fin n, f i.succ ≤ ⨆ j, f j :=
  Real.iSup_le (fun i => le_ciSup (Finite.bddAbove_range f) i.succ) (Real.iSup_nonneg hf)

theorem infinite_norm_nonneg (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) : 0 ≤ infiniteNorm_1 w x :=
  Real.iSup_nonneg fun _ => apply_nonneg w _

theorem finite_place_vector_value_nonneg_1 (v : FinitePlace K) {n : ℕ} (x : Fin n → K) : 0 ≤ finite_place_vector_value v x :=
  Real.iSup_nonneg fun _ => apply_nonneg v _

theorem infinite_norm_le_cons_one (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) :
    infiniteNorm_1 w x ≤ infiniteNorm_1 w (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := isup_succ_le_isup (fun j => w ((Fin.cons 1 x : Fin (n + 1) → K) j))
    (fun _ => apply_nonneg w _)
  unfold infiniteNorm_1
  simpa only [Fin.cons_succ] using h

theorem finite_norm_le_cons_one (v : FinitePlace K) {n : ℕ} (x : Fin n → K) :
    finite_place_vector_value v x ≤ finite_place_vector_value v (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := isup_succ_le_isup (fun j => v ((Fin.cons 1 x : Fin (n + 1) → K) j))
    (fun _ => apply_nonneg v _)
  unfold finite_place_vector_value
  simpa only [Fin.cons_succ] using h

omit [NumberField K] in
private theorem one_le_infinite_norm_cons_one (w : InfinitePlace K) {n : ℕ} (x : Fin n → K) :
    1 ≤ infiniteNorm_1 w (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := le_ciSup (Finite.bddAbove_range (fun j => w ((Fin.cons 1 x : Fin (n + 1) → K) j))) 0
  unfold infiniteNorm_1
  simpa only [Fin.cons_zero, map_one] using h

private theorem one_le_vector_value_cons_one (v : FinitePlace K) {n : ℕ} (x : Fin n → K) :
    1 ≤ finite_place_vector_value v (Fin.cons 1 x : Fin (n + 1) → K) := by
  have h := le_ciSup (Finite.bddAbove_range (fun j => v ((Fin.cons 1 x : Fin (n + 1) → K) j))) 0
  unfold finite_place_vector_value
  simpa only [Fin.cons_zero, map_one] using h

theorem finite_support_finite_place_vector {n : ℕ} (x : Fin n → K) :
    (fun v : FinitePlace K => finite_place_vector_value v (Fin.cons 1 x : Fin (n + 1) → K)).HasFiniteMulSupport := by
  have hfin : (⋃ i : Fin n, {v : FinitePlace K | x i ≠ 0 ∧ v (x i) ≠ 1}).Finite := by
    refine Set.finite_iUnion fun i => ?_
    by_cases hi : x i = 0
    · simp [hi]
    · exact (FinitePlace.hasFiniteMulSupport hi).subset fun v wed_100 => wed_100.2
  refine hfin.subset fun v wed_100 => ?_
  by_contra hno
  simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_and, not_not] at hno
  apply wed_100
  refine le_antisymm ?_ (one_le_vector_value_cons_one v x)
  unfold finite_place_vector_value
  refine Real.iSup_le (fun j => ?_) zero_le_one
  rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨i, rfl⟩
  · simp only [Fin.cons_zero, map_one, le_refl]
  · rw [Fin.cons_succ]
    by_cases hi : x i = 0
    · simp [hi]
    · exact (hno i hi).le

theorem finite_product_le_cons_one {n : ℕ} (x : Fin n → K) :
    ∏ᶠ v : FinitePlace K, finite_place_vector_value v x ≤ ∏ᶠ v : FinitePlace K, finite_place_vector_value v (Fin.cons 1 x : Fin (n + 1) →
        K) := by
  by_cases hf : (fun v : FinitePlace K => finite_place_vector_value v x).HasFiniteMulSupport
  · exact finprod_le_finprod₀ hf (fun v => finite_place_vector_value_nonneg_1 v x) (finite_support_finite_place_vector x)
      fun v => finite_norm_le_cons_one v x
  · rw [finprod_of_not_hasFiniteMulSupport hf]
    exact one_le_finprod fun v => one_le_vector_value_cons_one v x

theorem relative_height_nonneg {n : ℕ} (x : Fin n → K) : 0 ≤ relativeLogHeight_1 x :=
  mul_nonneg (Finset.prod_nonneg fun w _ => pow_nonneg (infinite_norm_nonneg w x) _)
    (finprod_nonneg fun v => finite_place_vector_value_nonneg_1 v x)

private theorem one_le_relative_height_cons_one {n : ℕ} (x : Fin n → K) : 1 ≤ relativeLogHeight_1 (Fin.cons 1 x : Fin (n + 1) →
    K) :=
  one_le_mul_of_one_le_of_one_le (Finset.one_le_prod₀ fun w _ => one_le_pow₀ (one_le_infinite_norm_cons_one w x))
    (one_le_finprod fun v => one_le_vector_value_cons_one v x)

theorem relative_height_le_cons_one {n : ℕ} (x : Fin n → K) : relativeLogHeight_1 x ≤ relativeLogHeight_1 (Fin.cons 1 x : Fin (n + 1) →
    K) :=
  mul_le_mul
    (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (infinite_norm_nonneg w x) _)
      fun w _ => pow_le_pow_left₀ (infinite_norm_nonneg w x) (infinite_norm_le_cons_one w x) _)
    (finite_product_le_cons_one x) (finprod_nonneg fun v => finite_place_vector_value_nonneg_1 v x)
    (Finset.prod_nonneg fun w _ => pow_nonneg (infinite_norm_nonneg w _) _)

private theorem form_height_nonneg_1 {n : ℕ} (l : Fin n → K) : 0 ≤ formHeight_1 l :=
  div_nonneg (Real.log_nonneg (one_le_relative_height_cons_one l)) (Nat.cast_nonneg _)

theorem affine_height_le_form_height {n : ℕ} (l : Fin n → K) : affineHeight_1 l ≤ formHeight_1 l := by
  unfold formHeight_1 affineHeight_1
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rcases (relative_height_nonneg l).eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    exact Real.log_nonneg (one_le_relative_height_cons_one l)
  · exact Real.log_le_log h (relative_height_le_cons_one l)

theorem fueter_polya_conjecture_holds_3 : list_height_and_log_norm_bounds := by
  intro K _ _ n R L T
  refine ⟨Real.iSup_nonneg fun r => form_height_nonneg_1 (L r), ?_, ?_,
    fun r => (affine_height_le_form_height (L r)).trans (by
      unfold listHeight_1
      exact le_ciSup (Finite.bddAbove_range fun r => formHeight_1 (L r)) r)⟩
  · refine Real.log_nonneg ?_
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  · refine Real.log_nonneg (Finset.one_le_prod₀ fun v _ => ?_)
    exact Nat.one_le_cast.mpr
      (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.maximalIdeal.ne_bot))

end ExplicitBounds_1.EffectiveSubspace_1
