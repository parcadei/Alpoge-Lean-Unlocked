module
public import P.Bounded_M51105
public import P.AbsIntCastLe_M94214
public import P.LogHeightLeSumLogHeight_M61191

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

private theorem one_le_sup_option_abs {F κ : Type} [Field F] [Finite κ] (v : AbsoluteValue F ℝ)
    (b : κ → F) : 1 ≤ ⨆ o : Option κ, v (o.elim 1 b) := by
  simpa using w_arith.V.PolynomialFieldExtensions.absolute_value_le_isup v (fun o : Option κ => o.elim 1 b) none

private theorem sup_aeval_le_growth_bound {F κ : Type} [Field F] [Finite κ] {L S : ℕ} (v : AbsoluteValue F ℝ)
    (Q : Fin (L + 1) → MvPolynomial κ ℤ) (b : κ → F) (c : ℝ)
    (h : ∀ j, ∀ R : ℝ, 1 ≤ R → (∀ i, v (b i) ≤ R) → v (aeval b (Q j)) ≤ c * R ^ S) :
    (⨆ j, v (aeval b (Q j))) ≤
      c * ((⨆ k : Unit, v ((fun _ : Unit => (1 : F)) k)) *
        ∏ _j : Unit, (⨆ o : Option κ, v (o.elim 1 b)) ^ S) := by
  simp only [map_one, ciSup_const, one_mul, Finset.univ_unique, Finset.prod_singleton]
  exact ciSup_le fun j => h j _ (one_le_sup_option_abs v b) fun i =>
    w_arith.V.PolynomialFieldExtensions.absolute_value_le_isup v (fun o : Option κ => o.elim 1 b) (some i)

theorem log_height_aeval_le_of_bounded {F κ : Type} [Field F] [NumberField F] [Finite κ] {L S : ℕ}
    (Q : Fin (L + 1) → MvPolynomial κ ℤ) (hQ : ∀ j, Bounded_1 S (Q j)) (b : κ → F) :
    logHeight (fun j => aeval b (Q j)) ≤
      S * logHeight (fun o : Option κ => o.elim 1 b) + S * finrank ℚ F * Real.log 2 := by
  have := Fintype.ofFinite κ
  have bounded_field_representation_one : (fun _ : Unit => (1 : F)) ≠ 0 := fun h => one_ne_zero (congrFun h ())
  have hb : ∀ _j : Unit, (fun o : Option κ => o.elim 1 b) ≠ 0 :=
    fun _ h => one_ne_zero (congrFun h none)
  have key := w_arith.V.PolynomialFieldExtensions.log_height_le_sum_local_bounds (fun j => aeval b (Q j))
    (fun _ : Unit => (1 : F)) bounded_field_representation_one (fun _ : Unit => fun o : Option κ => o.elim 1 b) hb (fun _ => S)
    (c := 2 ^ S) (one_le_pow₀ one_le_two)
    (fun v _ => sup_aeval_le_growth_bound v Q b _ fun j _R hR h_mem_1178 => by
      simpa [mul_pow] using valuation_aeval_bound_2 v (hQ j) b hR h_mem_1178)
    (fun v wed_100 => (sup_aeval_le_growth_bound (S := S) v Q b 1 fun j _R hR h_mem_1178 => by
      simpa using aeval_le_pow_of_bounded v
        (AdmissibleAbsValues.isNonarchimedean v wed_100) (hQ j) b hR h_mem_1178).trans_eq (one_mul _))
  have hcard : (Multiset.card (AdmissibleAbsValues.archAbsVal (K := F)) : ℝ) = finrank ℚ F := by
    exact_mod_cast totalWeight_eq_finrank F
  have h_loc_12166 : logHeight (fun _ : Unit => (1 : F)) = 0 := logHeight_one
  rw [hcard, h_loc_12166, Real.log_pow] at key
  simp only [Finset.univ_unique, Finset.sum_singleton, zero_add] at key
  linarith

end Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
