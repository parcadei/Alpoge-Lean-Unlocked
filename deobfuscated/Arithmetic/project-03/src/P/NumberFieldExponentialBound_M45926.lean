module
public import P.IndexedCoefficients_M50044
public import P.FormHeightNonneg_M52458

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

theorem number_field_exponential_bound : uniform_polynomial_bound_3 := by
  classical
  intro F _ _ σ α
  set x : Fin 2 → F := Fin.cons 1 ![α] with hx
  have hd : (0 : ℝ) < (Module.finrank ℚ F : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hR : 1 ≤ relativeLogHeight_1 x := one_le_relative_log_height_cons x 0 (by simp [x])
  have hE : Real.exp ((Module.finrank ℚ F : ℝ) * formHeight_1 ![α]) = relativeLogHeight_1 x := by
    unfold formHeight_1 affineHeight_1
    rw [mul_div_cancel₀ _ hd.ne', Real.exp_log (by linarith)]
  rw [hE]
  have hI : ∀ w : InfinitePlace F, 1 ≤ infiniteNorm_1 w x := fun w => by
    unfold infiniteNorm_1
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) 0 (by simp [x])
  have hF : ∀ v : FinitePlace F, 1 ≤ finite_place_vector_value v x := fun v => by
    unfold finite_place_vector_value
    exact le_ciSup_of_le (Finite.bddAbove_range fun i => v (x i)) 0 (by simp [x])
  set w := InfinitePlace.mk σ
  have hw : max 1 ‖σ α‖ ≤ infiniteNorm_1 w x := by
    unfold infiniteNorm_1
    refine max_le ?_ ?_
    · exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) 0 (by simp [x])
    · exact le_ciSup_of_le (Finite.bddAbove_range fun i => w (x i)) 1
        (by simp [x, w, InfinitePlace.apply])
  have ten_101 : infiniteNorm_1 w x ≤ infiniteNorm_1 w x ^ w.mult :=
    le_self_pow₀ (hI w) InfinitePlace.mult_ne_zero
  have h_mem_588 : 1 ≤ ∏ w' ∈ Finset.univ.erase w, infiniteNorm_1 w' x ^ w'.mult :=
    Finset.one_le_prod₀ fun w' _ => one_le_pow₀ (hI w')
  have height_bound_prod : infiniteNorm_1 w x ^ w.mult ≤ ∏ w' : InfinitePlace F, infiniteNorm_1 w' x ^ w'.mult := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
    exact le_mul_of_one_le_right (zero_le_one.trans ((hI w).trans ten_101)) h_mem_588
  have hfin : 1 ≤ ∏ᶠ v : FinitePlace F, finite_place_vector_value v x := one_le_finprod hF
  unfold relativeLogHeight_1
  calc max 1 ‖σ α‖ ≤ ∏ w' : InfinitePlace F, infiniteNorm_1 w' x ^ w'.mult := hw.trans (ten_101.trans height_bound_prod)
    _ ≤ _ := le_mul_of_one_le_right
        (zero_le_one.trans (Finset.one_le_prod₀ fun w' _ => one_le_pow₀ (hI w'))) hfin

end w_arith.Roth_1.Subspace_1
