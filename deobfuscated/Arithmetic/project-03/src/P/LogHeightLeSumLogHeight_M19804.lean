module
public import P.ArithmeticIntegralityProperty_M26121
public import P.PeriodMatrixBoundPrincipleHolds_M52950

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1

open NumberField

private theorem log_height_le_sum_log_height {K : Type} [Field K] [NumberField K] {n : ℕ}
    (x : Fin n → K) : Height.logHeight x ≤ ∑ i, Height.logHeight₁ (x i) := by
  classical
  set z : (a : Fin n) → Fin 2 → K := fun a => ![x a, 1]
  have h_loc_8439 : ∀ a, z a ≠ 0 := fun a h => by
    have := congrFun h 1
    simp [z] at this
  have h_loc_11017 := Height.mulHeight_fun_prod_eq h_loc_8439
  set g : Fin n → ((a : Fin n) → Fin 2) := fun i a => if a = i then 0 else 1
  have hx : x = (fun I : (a : Fin n) → Fin 2 => ∏ a, z a (I a)) ∘ g := by
    funext i
    simp only [Function.comp, g, z]
    rw [Finset.prod_eq_single i]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  have hle : Height.mulHeight x ≤ ∏ a, Height.mulHeight₁ (x a) := by
    calc Height.mulHeight x
        ≤ Height.mulHeight (fun I : (a : Fin n) → Fin 2 => ∏ a, z a (I a)) := by
          conv_lhs => rw [hx]
          exact Height.mulHeight_comp_le _ _
      _ = ∏ a, Height.mulHeight (z a) := h_loc_11017
      _ = ∏ a, Height.mulHeight₁ (x a) := by simp [z, Height.mulHeight₁_eq_mulHeight]
  rw [Height.logHeight_eq_log_mulHeight]
  simp_rw [Height.logHeight₁_eq_log_mulHeight₁]
  rw [← Real.log_prod (fun a _ => Height.mulHeight₁_ne_zero _)]
  exact Real.log_le_log (Height.mulHeight_pos _) hle

private theorem cons_one_ne_zero {K : Type} [Field K] {n : ℕ} (x : Fin n → K) :
    (Fin.cons 1 x : Fin (n + 1) → K) ≠ 0 := fun h => by
  simpa using congrFun h 0

private theorem form_height_nonneg_1 {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K) :
    0 ≤ formHeight_1 x := by
  unfold formHeight_1
  rw [period_matrix_bound_principle_holds.2 K _ _ (cons_one_ne_zero x)]
  exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)

private theorem affine_height_zero {K : Type} [Field K] [NumberField K] {n : ℕ} :
    affineHeight_1 (0 : Fin n → K) = 0 := by
  have hinf : ∀ w : InfinitePlace K, infiniteNorm_1 w (0 : Fin n → K) = 0 := fun w => by
    simp [infiniteNorm_1, Real.iSup_const_zero]
  have height_bound_prod : ∏ w : InfinitePlace K, infiniteNorm_1 w (0 : Fin n → K) ^ w.mult = 0 := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by rw [hinf w]; exact zero_pow w.mult_ne_zero)
  simp [affineHeight_1, relativeLogHeight_1, height_bound_prod]

theorem field_element_bound : field_extension_condition_5 := by
  intro K _ _ n x
  constructor
  · unfold formHeight_1
    rw [period_matrix_bound_principle_holds.2 K _ _ (cons_one_ne_zero x)]
    simp_rw [period_matrix_bound_principle_holds.1 K]
    rw [← Finset.sum_div]
    gcongr
    refine (log_height_le_sum_log_height _).trans ?_
    rw [Fin.sum_univ_succ]
    simp [Height.logHeight₁_one]
  · rcases eq_or_ne x 0 with rfl | hx
    · rw [affine_height_zero]
      exact form_height_nonneg_1 _
    · unfold formHeight_1
      rw [period_matrix_bound_principle_holds.2 K _ _ hx, period_matrix_bound_principle_holds.2 K _ _ (cons_one_ne_zero x)]
      gcongr
      have hcomp : x = (Fin.cons 1 x : Fin (n + 1) → K) ∘ Fin.succ := by
        funext i
        simp
      conv_lhs => rw [hcomp]
      exact Height.logHeight_comp_le _ _

end w_arith.Roth_1.Subspace_1
