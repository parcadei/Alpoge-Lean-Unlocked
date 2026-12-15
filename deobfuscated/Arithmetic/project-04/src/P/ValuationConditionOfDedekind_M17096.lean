module
public import P.ExistsBoundedCounterexampleCondition_M50782
public import P.PermutationProductOfSpecialLinearActio_M99368
public import P.ModularTorsionCoordinate_M25666
public import P.NumberFieldCondition_M73365

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Function.Periodic
open scoped MatrixGroups
theorem valuation_condition_of_dedekind (h : number_field_dedekind_condition) : valuation_condition := by
  intro A ι _ _ n N f hn parabolic_lie_automorphism_exp_of_nilpotent_ad hinv
  classical
  let S := fourier_expansion_subring A hn
  have bracket_cartan_lowering : ∀ a, f a ∈ S := fun a => by
    obtain ⟨β, hβ, he⟩ := parabolic_lie_automorphism_exp_of_nilpotent_ad a
    exact form_condition_of_fourier_expansion hβ he
  let E := Finset.univ.filter fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a
  let Q : MvPolynomial (Option ι) S := ∏ e ∈ E, (MvPolynomial.X none -
    ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (⟨f (e a), bracket_cartan_lowering (e a)⟩ : S))
  let ev : ℍ → (S →+* ℂ) := fun τ => (Pi.evalRingHom (fun _ : ℍ => ℂ) τ).comp S.subtype
  have hQ : ∀ τ, MvPolynomial.map (ev τ) Q = ∏ e ∈ E, (MvPolynomial.X none -
      ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (f (e a) τ)) := by
    intro τ
    simp only [Q, map_prod, map_sub, map_sum, map_mul, MvPolynomial.map_X, MvPolynomial.map_C]
    rfl
  have hcoeff : ∀ m τ, ((Q.coeff m : S) : ℍ → ℂ) τ = (MvPolynomial.map (ev τ) Q).coeff m := by
    intro m τ
    rw [MvPolynomial.coeff_map]
    rfl
  have h_cont_120 : ∀ m (g : SL(2, ℤ)) τ, ((Q.coeff m : S) : ℍ → ℂ) (g • τ) =
      ((Q.coeff m : S) : ℍ → ℂ) τ := by
    intro m g τ
    rw [hcoeff, hcoeff, hQ, hQ]
    exact congrArg (fun R => R.coeff m) (permutation_product_of_special_linear_action f hinv g τ)
  have hP : ∀ m, ∃ P : Polynomial A, ∀ τ,
      ((Q.coeff m : S) : ℍ → ℂ) τ = Polynomial.eval₂ A.subtype (modular_discriminant τ) P := by
    intro m
    obtain ⟨K, β, hβ, hs⟩ := (Q.coeff m).2
    obtain ⟨P, -, -, h_loc_6642⟩ := h A ⊤ n K (fun k => ⟨β k, hβ k⟩) _ hn (h_cont_120 m)
      (fun _ => Submodule.mem_top) hs
    exact ⟨P, fun τ => (h_loc_6642 τ).trans (Polynomial.aeval_def _ _)⟩
  choose P hP using hP
  refine ⟨∑ m ∈ Q.support, MvPolynomial.monomial m (P m), fun τ => ?_⟩
  rw [← hQ τ]
  ext m
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial, Finset.sum_ite_eq', MvPolynomial.mem_support_iff]
  split_ifs with hm
  · exact hP m τ
  · rw [not_not] at hm
    rw [hm, map_zero, map_zero]

end Corollaries_1
