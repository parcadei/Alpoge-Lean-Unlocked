module
public import P.DedekindExtensionCondition_M18511

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

private theorem aeval_homogeneous_scale {σ R S : Type*} [CommSemiring R]
    [CommSemiring S] [Algebra R S] {Q : MvPolynomial σ R} {d : ℕ} (hQ : Q.IsHomogeneous d)
    (a : S) (y : σ → S) : aeval (fun c => a * y c) Q = a ^ d * aeval y Q := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ c ∈ e.support, e c = d := by
    have := hQ (mem_support_iff.mp he)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [Finset.prod_congr rfl fun c _ => mul_pow a (y c) (e c), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

private theorem eval_at_one_map {σ R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial σ R) : eval₂ f (fun _ => 1) P = f (eval (fun _ => 1) P) := by
  have := eval₂_comp_left f (RingHom.id R) (fun _ => (1 : R)) P
  simpa [Function.comp_def] using this.symm

private theorem theta_value_genus_zero (M : ℕ) (τ : Matrix (Fin 0) (Fin 0) ℂ)
    (z : Fin 0 → ℂ) (c : Der_100 0 M) : the_102 M τ z c = 1 := by
  simp [the_102, dotProduct]

theorem dedekind_field_criterion_16 : integral_basis_condition_13 := by
  intro hhom h_loc_13536 g M hM L _ i τ F _ _ ρ hτ hcone P hP
  have hx0 : ρ (X (standard_derivation_conditions hM)) ≠ 0 := by
    intro h
    apply h_loc_13536 g M hM L i τ hτ
    rw [← hcone]
    exact RingHom.mem_ker.mpr h
  have hcoe := comp_aeval_apply (f := fun c => evaluation_coordinate hM ρ c) (evaluation_field hM ρ).val P
  simp only [IntermediateField.coe_val] at hcoe
  suffices key : aeval (fun c => ((evaluation_coordinate hM ρ c : evaluation_field hM ρ) : F)) P = 0 by
    rw [← hcoe] at key
    exact_mod_cast key
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg
    have ht : (fun c => ((evaluation_coordinate hM ρ c : evaluation_field hM ρ) : F)) = fun _ => 1 := by
      funext c
      change ρ (X c) / ρ (X (standard_derivation_conditions hM)) = 1
      rw [Subsingleton.elim c (standard_derivation_conditions hM)]
      exact div_self hx0
    have hrel : P ∈ period_relation_ideal L i τ M := hcone ▸ hP
    have h1 := congrFun (RingHom.mem_ker.mp hrel) 0
    have h2 := eval₂_comp_left (Pi.evalRingHom (fun _ : Fin 0 → ℂ => ℂ) 0)
      ((Pi.constRingHom (Fin 0 → ℂ) ℂ).comp i) (fun c z => the_102 M τ z c) P
    have com_102 : i (eval (fun _ => (1 : L)) P) = 0 := by
      rw [← eval_at_one_map]
      simp only [coe_eval₂Hom] at h1
      have hcomp : (Pi.evalRingHom (fun _ : Fin 0 → ℂ => ℂ) 0).comp
          ((Pi.constRingHom (Fin 0 → ℂ) ℂ).comp i) = i := RingHom.ext fun _ => rfl
      rw [hcomp] at h2
      simp only [Pi.evalRingHom_apply] at h2
      rw [h1] at h2
      simpa [Function.comp_def, theta_value_genus_zero] using h2.symm
    have hP1 : eval (fun _ => (1 : L)) P = 0 := (map_eq_zero_iff i i.injective).mp com_102
    rw [ht, show aeval (fun _ => (1 : F)) P = eval₂ (algebraMap L F) (fun _ => 1) P from rfl,
      eval_at_one_map, hP1, map_zero]
  · have ht : (fun c => ((evaluation_coordinate hM ρ c : evaluation_field hM ρ) : F)) =
        fun c => (ρ (X (standard_derivation_conditions hM)))⁻¹ * ρ (X c) :=
      funext fun c => div_eq_inv_mul _ _
    rw [ht, ← sum_homogeneousComponent P, map_sum]
    refine Finset.sum_eq_zero fun d _ => ?_
    rw [aeval_homogeneous_scale (homogeneousComponent_isHomogeneous d P)]
    have hmem : homogeneousComponent d P ∈ RingHom.ker ρ := by
      rw [hcone] at hP ⊢
      exact hhom g M hg L i τ hτ P hP d
    have h0 : ρ (homogeneousComponent d P) = 0 := RingHom.mem_ker.mp hmem
    have hρ : aeval (fun c => ρ (X c)) (homogeneousComponent d P) =
        ρ (homogeneousComponent d P) := DFunLike.congr_fun (aeval_unique ρ).symm _
    rw [hρ, h0, mul_zero]

end w_arith.AbelianHeights_1
