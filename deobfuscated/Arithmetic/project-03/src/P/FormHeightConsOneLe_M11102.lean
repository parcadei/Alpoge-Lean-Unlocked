module
public import P.AugmentedMatrix_M31977
public import P.HeightIndependenceConditionHolds_M55831
public import P.FinitePlaceVectorValueNonneg_M79316

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField Height

theorem form_height_cons_one_le {F : Type} [Field F] [NumberField F] {n : ℕ} (α : Fin n → F) :
    formHeight_1 (Fin.cons 1 α : Fin (n + 1) → F) ≤ formHeight_1 α := by
  set u : Fin (n + 1) → F := Fin.cons 1 α with hu
  set a : Fin (n + 1 + 1) → F := Fin.cons 1 u with ha
  have hcomp : a = u ∘ (Fin.cons 0 id : Fin (n + 1 + 1) → Fin (n + 1)) := by
    funext k
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · simp [ha, hu]
    · simp [ha]
  have hne1 : a ≠ 0 := fun h ↦ by simpa [ha] using congrFun h 0
  have hne2 : u ≠ 0 := fun h ↦ by simpa [hu] using congrFun h 0
  have e1 : relativeLogHeight_1 a = mulHeight a := by
    rw [NumberField.mulHeight_eq hne1]
    rfl
  have e2 : relativeLogHeight_1 u = mulHeight u := by
    rw [NumberField.mulHeight_eq hne2]
    rfl
  have hle : mulHeight a ≤ mulHeight u := by
    rw [hcomp]
    exact mulHeight_comp_le _ u
  show Real.log (relativeLogHeight_1 a) / (Module.finrank ℚ F : ℝ) ≤ Real.log (relativeLogHeight_1 u) / (Module.finrank ℚ F : ℝ)
  rw [e1, e2]
  exact div_le_div_of_nonneg_right (Real.log_le_log (mulHeight_pos a) hle) (Nat.cast_nonneg _)

theorem number_field_linear_independence_bound : linear_independence_condition_4 := by
  intro F _ _ n α σ hα q hq y hy hyx
  set u : Fin (n + 1) → F := Fin.cons 1 α with hu
  set γ : F := ∑ j, u j * (y j : F) with hγ
  have h_ne_zero_669 : γ ≠ 0 := by
    intro h
    apply hy
    funext j
    have h0 := Fintype.linearIndependent_iff.mp hα (fun j ↦ (y j : ℚ)) ?_ j
    · simpa using h0
    · calc ∑ j, (y j : ℚ) • u j = γ :=
            Finset.sum_congr rfl fun j _ ↦ by rw [Rat.smul_def, Rat.cast_intCast, mul_comm]
        _ = 0 := h
  have e0 : integer_approximation_vector σ α q 0 = q := rfl
  have eval_sum_smul_basis : ∀ i : Fin n, integer_approximation_vector σ α q i.succ = round ((q : ℝ) * σ (α i)) := fun i ↦ rfl
  have hyx' : (y 0 : ℝ) * q + ∑ i : Fin n, (y i.succ : ℝ) * (round ((q : ℝ) * σ (α i)) : ℝ) = 0 := by
    have h := congrArg (Int.cast : ℤ → ℝ) hyx
    rw [dotProduct, Fin.sum_univ_succ, e0] at h
    simp only [eval_sum_smul_basis] at h
    push_cast at h
    exact h
  have hs : σ γ = (y 0 : ℝ) + ∑ i : Fin n, σ (α i) * (y i.succ : ℝ) := by
    rw [hγ, map_sum, Fin.sum_univ_succ]
    simp [hu]
  have h_loc_12610 : (q : ℝ) * σ γ =
      ∑ i : Fin n, (y i.succ : ℝ) * ((q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i))) := by
    have h1 : ∑ i : Fin n, (y i.succ : ℝ) * ((q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i))) =
        ∑ i : Fin n, (q : ℝ) * (σ (α i) * (y i.succ : ℝ)) -
          ∑ i : Fin n, (y i.succ : ℝ) * (round ((q : ℝ) * σ (α i)) : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hs, mul_add, Finset.mul_sum, h1]
    linear_combination hyx'
  have h_mem_824 : ∀ j, |(y j : ℝ)| ≤ integer_vector_height y := fun j ↦ Finite.le_ciSup_of_le j le_rfl
  have hS1 : 1 ≤ integer_vector_height y := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hy
    have h1 : (1 : ℝ) ≤ |(y j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
    exact h1.trans (h_mem_824 j)
  have hbound : |(q : ℝ)| * |σ γ| ≤ ((n : ℝ) + 1) * integer_vector_height y := by
    rw [← abs_mul, h_loc_12610]
    calc |∑ i : Fin n, (y i.succ : ℝ) * ((q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i)))|
        ≤ ∑ i : Fin n, |(y i.succ : ℝ) * ((q : ℝ) * σ (α i) - round ((q : ℝ) * σ (α i)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, integer_vector_height y * 1 := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (h_mem_824 _) ((abs_sub_round _).trans (by norm_num)) (abs_nonneg _)
            (by linarith)
      _ = (n : ℝ) * integer_vector_height y := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      _ ≤ ((n : ℝ) + 1) * integer_vector_height y := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hL := height_independence_condition_holds F (Complex.ofRealHom.comp σ) γ h_ne_zero_669
  have hnorm : ‖(Complex.ofRealHom.comp σ) γ‖ = |σ γ| := by
    rw [RingHom.comp_apply, Complex.ofRealHom_eq_coe, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm] at hL
  have hH : formHeight_1 ![γ] ≤ formHeight_1 α + Real.log (((n : ℝ) + 1) * integer_vector_height y) := by
    have h1 := linear_independence_condition_holds_1 F (n + 1) u y hy
    have h2 := form_height_cons_one_le α
    rw [← hγ] at h1
    rw [← hu] at h2
    push_cast at h1
    linarith
  have hd : (0 : ℝ) ≤ Module.finrank ℚ F := Nat.cast_nonneg _
  have tangent_size_one_of_height_axioms : 0 < |(q : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hq)
  have h_lt_93 : 0 < |σ γ| := lt_of_lt_of_le (Real.exp_pos _) hL
  have h_loc_8655 : -((Module.finrank ℚ F : ℝ) * formHeight_1 ![γ]) ≤ Real.log |σ γ| := by
    have h := Real.log_le_log (Real.exp_pos _) hL
    rwa [Real.log_exp] at h
  have h_le_7457 : Real.log |(q : ℝ)| + Real.log |σ γ| ≤ Real.log ((n : ℝ) + 1) + Real.log (integer_vector_height y) := by
    rw [← Real.log_mul tangent_size_one_of_height_axioms.ne' h_lt_93.ne', ← Real.log_mul (by positivity) (by linarith)]
    exact Real.log_le_log (mul_pos tangent_size_one_of_height_axioms h_lt_93) hbound
  have h := mul_le_mul_of_nonneg_left hH hd
  linarith

end w_arith.Roth_1.Subspace_1
