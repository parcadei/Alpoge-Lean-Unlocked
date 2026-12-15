module
public import P.FgAdjoinAndIsTranscendenceBasis_M91553

@[expose] public section
namespace Corollaries_1

open UpperHalfPlane

variable {σ : Type*} {N : ℕ} {S : Subring ℂ} {I : AddSubgroup ℂ} {P Q : ℍ → MvPolynomial σ ℂ}

theorem mul_mem_additive_subgroup {l : ℕ} {x y : ℂ} (hx : x ∈ S) (hy : y ∈ complex_additive_subgroup S l) :
    x * y ∈ complex_additive_subgroup S l := by
  obtain ⟨c, hc, rfl⟩ := hy
  exact ⟨x * c, S.mul_mem hx hc, by ring⟩

theorem modular_polynomial_condition.add (hP : modular_polynomial_condition N I P) (hQ : modular_polynomial_condition N I Q) :
    modular_polynomial_condition N I fun τ => P τ + Q τ := by
  intro m
  have key : ∀ τ, (P τ + Q τ).coeff m = (P τ).coeff m + (Q τ).coeff m := fun τ => by simp
  simpa only [key] using (hP m).add (hQ m)

theorem modular_polynomial_condition.fg_adjoin_and_is_transcendence_basis (hP : modular_polynomial_condition N I P) (hQ : modular_polynomial_condition N I Q) :
    modular_polynomial_condition N I fun τ => P τ - Q τ := by
  intro m
  simpa only [MvPolynomial.coeff_sub] using (hP m).fg_adjoin_and_is_transcendence_basis (hQ m)

theorem modular_polynomial_condition.pol_100 {ι : Type*} (s : Finset ι) {P : ι → ℍ → MvPolynomial σ ℂ}
    (h : ∀ i ∈ s, modular_polynomial_condition N I (P i)) : modular_polynomial_condition N I fun τ => ∑ i ∈ s, P i τ := by
  intro m
  simpa only [MvPolynomial.coeff_sum] using modular_function_condition.pol_100 s fun i hi => h i hi m

theorem modular_condition_variable (i : σ) : modular_polynomial_condition N S.toAddSubgroup fun _ => MvPolynomial.X i := by
  intro m
  classical
  simp only [MvPolynomial.coeff_X]
  split_ifs
  · exact modular_function_condition.const S.one_mem
  · exact modular_function_condition.const S.zero_mem

theorem modular_condition_constant {f : ℍ → ℂ} (hf : modular_function_condition N I f) :
    modular_polynomial_condition N I fun τ => (MvPolynomial.C (f τ) : MvPolynomial σ ℂ) := by
  intro m
  classical
  simp only [MvPolynomial.coeff_C]
  split_ifs
  · exact hf
  · exact modular_function_condition.const I.zero_mem

theorem modular_polynomial_condition.weighted_condition_mul_constant (l : ℕ) (hP : modular_polynomial_condition N S.toAddSubgroup P) :
    modular_polynomial_condition N (complex_additive_subgroup S l) fun τ => (l : MvPolynomial σ ℂ) * P τ := by
  intro m
  obtain ⟨A, β, hβ, h_le_3771, hsum⟩ := hP m
  have key : ∀ τ, ((l : MvPolynomial σ ℂ) * P τ).coeff m = l * (P τ).coeff m := fun τ => by
    rw [← map_natCast (MvPolynomial.C (σ := σ) (R := ℂ)) l, MvPolynomial.coeff_C_mul]
  refine ⟨A, fun n => l * β n, fun n => ⟨β n, hβ n, rfl⟩, ?_, fun τ => ?_⟩
  · simp only [key]
    exact mdifferentiable_const.mul h_le_3771
  · simp only [key]
    convert (hsum τ).mul_left (l : ℂ) using 1
    · ext n; ring
    · ring

theorem modular_polynomial_condition.rename {σ' : Type*} {e : σ → σ'} (he : Function.Injective e)
    (hP : modular_polynomial_condition N I P) :
    modular_polynomial_condition N I fun τ => MvPolynomial.rename e (P τ) := by
  intro m
  by_cases hm : ∃ u, Finsupp.mapDomain e u = m
  · obtain ⟨u, rfl⟩ := hm
    simpa only [MvPolynomial.coeff_rename_mapDomain e he] using hP u
  · push Not at hm
    have h0 : ∀ τ, (MvPolynomial.rename e (P τ)).coeff m = 0 := fun τ =>
      MvPolynomial.coeff_rename_eq_zero e (P τ) m fun u hu => absurd hu (hm u)
    simp only [h0]
    exact modular_function_condition.const I.zero_mem

end Corollaries_1
