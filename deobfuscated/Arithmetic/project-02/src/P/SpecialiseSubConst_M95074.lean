import Mathlib

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.PolynomialIntegration_2

open MvPolynomial

variable {ι k : Type*} [Field k]

open scoped Classical in
def specialize_variables (p : ι → k) (S : Set ι) :
    MvPolynomial ι k →ₐ[k] MvPolynomial ι k :=
  aeval fun i => if i ∈ S then C (p i) else X i

theorem partial_eval_comp_of_subset (p : ι → k) {S T : Set ι}
    (h : S ⊆ T) : (specialize_variables p T).comp (specialize_variables p S) = specialize_variables p T := by
  apply MvPolynomial.algHom_ext
  intro i
  by_cases hi : i ∈ S
  · simp [specialize_variables, hi, h hi, MvPolynomial.algebraMap_eq]
  · simp [specialize_variables, hi]

theorem ker_partial_eval_mono (p : ι → k) {S T : Set ι} (h : S ⊆ T) :
    RingHom.ker (specialize_variables p S) ≤ RingHom.ker (specialize_variables p T) := by
  intro f hf
  rw [RingHom.mem_ker] at hf ⊢
  rw [← partial_eval_comp_of_subset p h, AlgHom.comp_apply, hf, map_zero]

open scoped Classical in
theorem specialise_sub_const (p : ι → k) (S : Set ι) (i : ι) :
    specialize_variables p S (X i - C (p i)) = if i ∈ S then 0 else X i - C (p i) := by
  by_cases hi : i ∈ S <;> simp [specialize_variables, hi, MvPolynomial.algebraMap_eq]

theorem variable_sub_constant_ne_zero (c : k) (i : ι) : (X i - C c : MvPolynomial ι k) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun _ => c + 1) h
  simp at this

theorem partial_eval_univ (p : ι → k) (f : MvPolynomial ι k) :
    specialize_variables p Set.univ f = C (MvPolynomial.eval p f) := by
  have : specialize_variables p Set.univ = (Algebra.ofId k (MvPolynomial ι k)).comp (aeval p) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [specialize_variables, MvPolynomial.algebraMap_eq]
  rw [this, AlgHom.comp_apply]
  simp [Algebra.ofId_apply, MvPolynomial.algebraMap_eq]

theorem card_le_height_eval_ker [Fintype ι] (p : ι → k) :
    (Fintype.card ι : ℕ∞) ≤ (RingHom.ker (MvPolynomial.eval p)).height := by
  classical
  set e := Fintype.equivFin ι
  let S : ℕ → Set ι := fun j => {i | (e i : ℕ) < j}
  let Q : ℕ → PrimeSpectrum (MvPolynomial ι k) := fun j =>
    ⟨RingHom.ker (specialize_variables p (S j)), RingHom.ker_isPrime _⟩
  have hS : ∀ j, S j ⊆ S (j + 1) := fun j i hi => by
    simp only [S, Set.mem_ofPred_eq] at hi ⊢; omega
  have exists_square_parameter_configuration : ∀ j : Fin (Fintype.card ι), Q j < Q (j + 1) := by
    intro j
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal]
    refine lt_of_le_of_ne (ker_partial_eval_mono p (hS j)) fun heq => ?_
    have combine_arithmetic_bounds : X (e.symm j) - C (p (e.symm j)) ∈ RingHom.ker (specialize_variables p (S (j + 1))) := by
      rw [RingHom.mem_ker, specialise_sub_const]
      simp [S]
    have hout : X (e.symm j) - C (p (e.symm j)) ∉ RingHom.ker (specialize_variables p (S j)) := by
      rw [RingHom.mem_ker, specialise_sub_const]
      simpa [S] using variable_sub_constant_ne_zero (p (e.symm j)) (e.symm j)
    exact hout (heq.ge combine_arithmetic_bounds)
  let c : LTSeries (PrimeSpectrum (MvPolynomial ι k)) :=
    LTSeries.mk (Fintype.card ι) (fun j => Q j) (Fin.strictMono_iff_lt_succ.2 fun j => by
      simpa using exists_square_parameter_configuration j)
  have hprime : (RingHom.ker (MvPolynomial.eval p)).IsPrime := RingHom.ker_isPrime _
  have hlast : c.last ≤ ⟨RingHom.ker (MvPolynomial.eval p), hprime⟩ := by
    rw [← PrimeSpectrum.asIdeal_le_asIdeal]
    intro f hf
    have h_ne_zero_275 : S (Fintype.card ι) = Set.univ := Set.eq_univ_of_forall fun i => (e i).2
    have hf' : specialize_variables p (S (Fintype.card ι)) f = 0 := hf
    rw [h_ne_zero_275, partial_eval_univ] at hf'
    rw [RingHom.mem_ker]
    simpa using hf'
  have := Order.length_le_height hlast
  rw [← PrimeSpectrum.height_eq_orderHeight] at this
  simpa [c] using this

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.PolynomialIntegration_2
