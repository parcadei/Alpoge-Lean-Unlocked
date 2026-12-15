module
public import P.SupAevalLeGrowthBound_M40460
public import P.LogHeightLeSumLogHeight_M61191

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

theorem log_height_normalized_coordinates {F κ : Type} [Field F] [NumberField F] [Finite κ] (P : κ → F)
    (i₀ : κ) (hP₀ : P i₀ ≠ 0) :
    logHeight (fun o : Option κ => o.elim 1 fun i => P i / P i₀) = logHeight P := by
  have := Fintype.ofFinite κ
  set Q : Option κ → F := fun o => o.elim (P i₀) P
  have aeval_smul_of_homogeneous_2 : (P i₀)⁻¹ • Q = fun o : Option κ => o.elim 1 fun i => P i / P i₀ := by
    funext o
    cases o with
    | none => simp [Q, hP₀]
    | some i => simp [Q, div_eq_inv_mul]
  rw [← aeval_smul_of_homogeneous_2, logHeight_smul_eq_logHeight Q (inv_ne_zero hP₀)]
  apply le_antisymm
  · convert logHeight_comp_le (fun o : Option κ => o.elim i₀ id) P using 2
    funext o
    cases o <;> rfl
  · exact logHeight_comp_le some Q

theorem height_bound_of_normalized_root {F κ : Type} [Field F] [NumberField F] [Finite κ]
    {L S : ℕ} (A : Fin (L + 1) → MvPolynomial κ ℤ) (hA : ∀ j, Bounded_1 S (A j)) (P : κ → F)
    (i₀ : κ) (hP₀ : P i₀ ≠ 0) (y : F) (hlead : aeval (fun i => P i / P i₀) (A (Fin.last L)) ≠ 0)
    (hy : ∑ j, aeval (fun i => P i / P i₀) (A j) * y ^ (j : ℕ) = 0) :
    logHeight₁ y ≤
      finrank ℚ F * Real.log (L + 1) + S * logHeight P + S * finrank ℚ F * Real.log 2 := by
  have := Fintype.ofFinite κ
  have hcard : (Multiset.card (AdmissibleAbsValues.archAbsVal (K := F)) : ℝ) = finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have scaled_root_bound :=
    w_arith.V.PolynomialFieldExtensions.log_height_root_le (fun j => aeval (fun i => P i / P i₀) (A j)) hlead y hy
  have com_102 := log_height_aeval_le_of_bounded A hA (fun i => P i / P i₀)
  rw [log_height_normalized_coordinates P i₀ hP₀] at com_102
  rw [hcard] at scaled_root_bound
  linarith

end Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
