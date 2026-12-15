module

public import P.BoundedProjectiveMap_M62262

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open MvPolynomial ProjectiveLineMap AbcStatement_1 w_arith.V.EffectiveForm_1

variable {F : Type} [Field F] [NumberField F]

private theorem genus_condition_variable (g : ℕ) (e : Fin 2) :
    genus_condition (g + 1) (X e : MvPolynomial (Fin 2) F) := by
  refine ⟨by rw [totalDegree_X]; omega, fun m => ?_⟩
  rw [coeff_X]
  split_ifs <;> simp only [height_singleton_le, height_zero] <;> positivity

private theorem genus_condition_iterate_forms {G : ℕ → ℕ} (hG : Num_100 G) (hC : prime_growth_condition G) {g d : ℕ}
    {f : ProjectiveLineMap F d} (hf : bounded_projective_map g f) (j : ℕ) (e : Fin 2) :
    genus_condition (G^[j] (g + 1)) (f.iterate_forms j e) := by
  induction j generalizing e with
  | zero => exact genus_condition_variable g e
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact hC _ F _ _ ((hf.2 e).mono ((Nat.le_succ g).trans (hG.le_iterate_of_growth j _))) ih

private theorem genus_condition_sub_const_mul {s g : ℕ} {A B : MvPolynomial (Fin 2) F} {β : F}
    (hA : genus_condition s A) (hB : genus_condition s B) (hβ : ht β ≤ g) :
    genus_condition (2 * s + g + 1) (A - C β * B) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (hA.1.trans (by omega)) ?_), fun m => ?_⟩
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    exact hB.1.trans (by omega)
  · rw [coeff_sub, coeff_C_mul]
    have h₁ := height_sub_le_1 (A.coeff m) (β * B.coeff m)
    have h₂ := height_mul_le_2 β (B.coeff m)
    have h₃ := hA.2 m
    have h₄ := hB.2 m
    have h₅ : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    push_cast
    linarith

theorem dedekind_genus_condition : dedekind_field_condition_27 := by
  intro G G' blo_104 hD hC g F _ _ d f β i hf hβ hi
  have hG := blo_104.1
  have h_loc_18270 : G^[99] (G^[i] (g + 1)) ≤ G' g := by
    refine (hG.iterate_le_jump_1 (x := fun j => G^[j] (g + 1)) ?_ ?_ fun j _ => ?_).trans (blo_104.2 g)
    · exact hi.trans (hG.le_iterate_of_growth 97 g)
    · have := hG.add_le_iterate_succ_of_le_iterate_2 99 g
      simp only [Function.iterate_zero_apply]
      omega
    · simp only [Function.iterate_succ_apply']
      exact hG.iterate_le_size_add_mul (i := 1) (j := 99) (by norm_num) le_rfl
  have hsize : 2 * G^[i] (g + 1) + g + 1 ≤ G' g := by
    have h₁ : G^[i] (g + 1) + G^[i] (g + 1) ≤ G^[1] (G^[i] (g + 1)) :=
      hG.lev_100 (i := 0) le_rfl le_rfl
    have h₂ : G^[i] (g + 1) + G^[i] (g + 1) + G^[i] (g + 1) ≤ G^[2] (G^[i] (g + 1)) :=
      hG.lev_100 h₁ (hG.le_iterate_of_growth 1 _)
    have h₃ := hG.le_iterate_of_growth i (g + 1)
    have h₄ := hG.iterate_le_size_add_mul (i := 2) (j := 99) (b := G^[i] (g + 1)) (by norm_num) le_rfl
    omega
  have hA := genus_condition_iterate_forms hG hC hf i
  refine ⟨(hD _ _ F _ (f.binary_auxiliary_is_homogeneous β i)
    (genus_condition_sub_const_mul (hA 0) (hA 1) hβ)).mono hsize,
    (hD _ _ F _ (iterate_forms_homogeneous f i 1) (hA 1)).mono ?_⟩
  have := hG.le_iterate_of_growth 99 (G^[i] (g + 1))
  omega

end Corollaries_1.NumberFieldPolynomials_4
