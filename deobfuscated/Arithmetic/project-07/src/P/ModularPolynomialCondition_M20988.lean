module
public import P.Finset_M63050
public import P.FgAdjoinAndIsTranscendenceBasis_M01432

@[expose] public section
namespace Corollaries_1

open UpperHalfPlane

variable {σ : Type*} {N : ℕ} {S : Subring ℂ} {I : AddSubgroup ℂ} {P Q : ℍ → MvPolynomial σ ℂ}

private theorem modular_polynomial_condition_9 :
    modular_polynomial_condition (σ := σ) N S.toAddSubgroup fun _ => 1 := by
  simpa using modular_condition_constant (σ := σ) (modular_function_condition.const (N := N) (I := S.toAddSubgroup) S.one_mem)

theorem modular_polynomial_condition.mul (hN : 0 < N) (hI : ∀ x ∈ S, ∀ y ∈ I, x * y ∈ I)
    (hP : modular_polynomial_condition N S.toAddSubgroup P) (hQ : modular_polynomial_condition N I Q) :
    modular_polynomial_condition N I fun τ => P τ * Q τ := by
  classical
  intro m
  change modular_function_condition N I fun τ => (P τ * Q τ).coeff m
  simp only [MvPolynomial.coeff_mul]
  exact modular_function_condition.pol_100 _ fun x _ =>
    modular_function_condition.mul hN (fun a ha b hb => hI a ha b hb) (hP x.1) (hQ x.2)

theorem modular_polynomial_condition.mul' (hN : 0 < N) (hI : ∀ x ∈ S, ∀ y ∈ I, x * y ∈ I)
    (hP : modular_polynomial_condition N I P) (hQ : modular_polynomial_condition N S.toAddSubgroup Q) :
    modular_polynomial_condition N I fun τ => P τ * Q τ := by
  rw [show (fun τ => P τ * Q τ) = fun τ => Q τ * P τ from funext fun τ => mul_comm _ _]
  exact hQ.mul hN hI hP


theorem modular_polynomial_condition.pow (hN : 0 < N) (hP : modular_polynomial_condition N S.toAddSubgroup P) (n : ℕ) :
    modular_polynomial_condition N S.toAddSubgroup fun τ => P τ ^ n := by
  induction n with
  | zero => simpa using modular_polynomial_condition_9 (σ := σ) (N := N) (S := S)
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hN (fun a ha b hb => S.mul_mem ha hb) hP

theorem modular_polynomial_condition.eval₂ (hN : 0 < N) {ι : Type*} (Φ : MvPolynomial ι ℤ)
    {h : ι → ℍ → MvPolynomial σ ℂ} (hh : ∀ i, modular_polynomial_condition N S.toAddSubgroup (h i)) :
    modular_polynomial_condition N S.toAddSubgroup fun τ =>
      MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial σ ℂ)) (fun i => h i τ) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C a =>
    have key : (fun τ => MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial σ ℂ)) (fun i => h i τ)
        (MvPolynomial.C a)) = fun _ => MvPolynomial.C ((a : ℤ) : ℂ) :=
      funext fun _ => by rw [MvPolynomial.eval₂_C]; simp
    rw [key]
    exact modular_condition_constant (modular_function_condition.const (intCast_mem S a))
  | add p q hp hq =>
    simp only [MvPolynomial.eval₂_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact hp.mul hN (fun a ha b hb => S.mul_mem ha hb) (hh i)

end Corollaries_1
