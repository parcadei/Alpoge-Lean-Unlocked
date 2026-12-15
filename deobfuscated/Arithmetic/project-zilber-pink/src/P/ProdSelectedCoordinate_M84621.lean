import P.EffectiveFormBoundMono_M39779

noncomputable section
namespace w_arith.FieldPointFunctor.polynomial_log_height_bound
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V.EffectiveForm_1
open w_arith.V.Bounded_1 (homogenize_to_degree homogenize_to_degree_is_homogeneous eval_homogenize_one
  mul_height_bound_map_int)
open Fintype (card)

section number_field_zeta_condition

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem prod_selected_coordinate {τ : Type} [Fintype τ] [DecidableEq τ] (w : τ → F) (i : τ) :
    ∏ l, (![w l, 1] : Fin 2 → F) (if l = i then 0 else 1) = w i := by
  rw [Finset.prod_eq_single i (fun l _ hl => by simp [hl]) (by simp)]
  simp

theorem log_height_le_sum_coordinate_heights {τ : Type} [Fintype τ] (w : τ → F) :
    logHeight (fun o : Option τ => o.elim 1 w) ≤ ∑ l, logHeight₁ (w l) := by
  classical
  have hx : ∀ l : τ, (![w l, 1] : Fin 2 → F) ≠ 0 := fun l h => by
    simpa using congrFun h 1
  have hy : (fun o : Option τ => o.elim 1 w) =
      (fun I : τ → Fin 2 => ∏ l, (![w l, 1] : Fin 2 → F) (I l)) ∘
        fun o l => if some l = o then 0 else 1 := by
    funext o
    cases o with
    | none => simp
    | some i =>
      simp only [Function.comp_apply, Option.elim_some, Option.some.injEq]
      exact (prod_selected_coordinate w i).symm
  calc logHeight (fun o : Option τ => o.elim 1 w)
      = logHeight ((fun I : τ → Fin 2 => ∏ l, (![w l, 1] : Fin 2 → F) (I l)) ∘
          fun o l => if some l = o then 0 else 1) := by rw [← hy]
    _ ≤ logHeight (fun I : τ → Fin 2 => ∏ l, (![w l, 1] : Fin 2 → F) (I l)) :=
        logHeight_comp_le _ _
    _ = ∑ l, logHeight (![w l, 1] : Fin 2 → F) := logHeight_fun_prod_eq hx
    _ = ∑ l, logHeight₁ (w l) := by simp [logHeight₁_eq_logHeight]

theorem log_height_quotient_le {τ : Type} [Fintype τ] (w : τ → F) {g : ℕ}
    {a b : MvPolynomial τ ℤ} (ha : Bounded_1 g a) (hb : Bounded_1 g b) {u : F} (hbw : aeval w b ≠ 0)
    (hu : aeval w b * u = aeval w a) :
    logHeight₁ u ≤ g * ∑ l, logHeight₁ (w l) + finrank ℚ F * (g * Real.log 2) := by
  classical
  have hu' : u = aeval w a / aeval w b := eq_div_of_mul_eq hbw (by rw [mul_comm]; exact hu)
  rw [hu', logHeight₁_div_eq_logHeight]
  set h : Fin 2 → MvPolynomial (Option τ) ℤ := ![homogenize_to_degree g a, homogenize_to_degree g b]
  have exists_weighted_homogeneous_monic_relation : ∀ P : MvPolynomial τ ℤ, Bounded_1 g P → ∀ s ∈ P.support, s.degree ≤ g :=
    fun P hP s hs => (le_totalDegree hs).trans hP.1
  have hp : ∀ j, (map (Int.castRingHom F) (h j)).IsHomogeneous g := by
    intro j
    fin_cases j
    · exact (homogenize_to_degree_is_homogeneous (exists_weighted_homogeneous_monic_relation a ha)).map _
    · exact (homogenize_to_degree_is_homogeneous (exists_weighted_homogeneous_monic_relation b hb)).map _
  have key := logHeight_eval_le hp (fun o : Option τ => o.elim 1 w)
  have com_102 : (fun j => eval (fun o : Option τ => o.elim 1 w) (map (Int.castRingHom F) (h j))) =
      ![aeval w a, aeval w b] := by
    funext j
    fin_cases j
    · simp [h, eval_map, eval_homogenize_one, aeval_def, algebraMap_int_eq]
    · simp [h, eval_map, eval_homogenize_one, aeval_def, algebraMap_int_eq]
  rw [com_102] at key
  have hsum : ∀ j, ∑ s ∈ (h j).support, |((h j).coeff s : ℝ)| ≤ 2 ^ g := by
    intro j
    fin_cases j
    · exact abs_coeff_homogenize_le ha
    · exact abs_coeff_homogenize_le hb
  have hB := mul_height_bound_map_int (F := F) h (one_le_pow₀ one_le_two) hsum
  have exh_100 : Real.log (max (mulHeightBound fun j => map (Int.castRingHom F) (h j)) 1) ≤
      finrank ℚ F * (g * Real.log 2) := by
    calc _ ≤ Real.log (((2 : ℝ) ^ g) ^ finrank ℚ F) := Real.log_le_log (by positivity) hB
      _ = finrank ℚ F * (g * Real.log 2) := by rw [Real.log_pow, Real.log_pow]
  have hy := log_height_le_sum_coordinate_heights w
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  nlinarith [mul_le_mul_of_nonneg_left hy hg]

end number_field_zeta_condition

end w_arith.FieldPointFunctor.polynomial_log_height_bound
