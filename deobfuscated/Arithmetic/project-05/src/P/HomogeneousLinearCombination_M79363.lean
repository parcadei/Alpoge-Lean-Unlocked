import P.HomogeneousLinearCombination_M75627

noncomputable section

namespace w_arith.witt_homogeneous_certificate.polynomial_height_condition_1

open MvPolynomial

namespace common_zero_eq_origin

variable {F τ : Type} [Field F] {L : Type} [Field L] [Algebra F L]

theorem value_base_change_linear_combination {Λ : Set τ} (s : CosetPolynomialFamily F Λ) (z : τ → F) {q : ℕ} (y : Fin q → τ → F) (b : τ)
    (a : Fin s.N) (t : Fin q → L) :
    aeval t (reflected_polynomial_derivation_bound s z y b a) = s.value_1 a b (algebraMap F L ∘ z) (fun l => ∑ j, t j * algebraMap F L (y j l)) := by
  classical
  unfold reflected_polynomial_derivation_bound CosetPolynomialFamily.value_1
  rw [← AlgHom.comp_apply, comp_aeval]
  refine congrArg (fun f => aeval f (s.σ (a, b))) (funext fun i => ?_)
  cases i with
  | inl l => simp
  | inr l =>
    by_cases h : l ∈ Λ
    · simp [h, div_eq_mul_inv, mul_comm]
    · simp [h, mul_comm]

theorem homogeneous_linear_combination_1 {ι : Type} [Fintype τ] (ρ : ι → MvPolynomial τ F) (z : τ → F) {q : ℕ} (y : Fin q → τ → F)
    (hy : ∀ j, HomogeneousOppositeMap ρ z (y j)) (t : Fin q → L) :
    HomogeneousOppositeMap ρ (algebraMap F L ∘ z) (fun l => ∑ j, t j * algebraMap F L (y j l)) := by
  intro i
  have h : ∀ j, ∑ l, algebraMap F L (y j l) * aeval (algebraMap F L ∘ z) (pderiv l (ρ i)) = 0 := by
    intro j
    have e := congrArg (algebraMap F L) (hy j i)
    rw [map_sum, map_zero] at e
    rw [← e]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, aeval_algebraMap_apply]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← Finset.mul_sum, h j, mul_zero]

end common_zero_eq_origin

open common_zero_eq_origin in
theorem common_zero_is_origin : common_zero_eq_origin := by
  intro F ι τ _ _ _ Λ ρ s z q y b hs hy hind hb t ht
  have hb' : algebraMap F (AlgebraicClosure F) (z b) ≠ 0 := (map_ne_zero _).mpr hb
  have house_zero_2 : ∀ a c, aeval t (reflected_polynomial_derivation_bound s z y c a) = 0 := by
    intro a c
    have hg := congrArg (aeval t) (chart_change_formula F ι τ Λ ρ s z q y hs hy b c a)
    rw [map_mul, map_mul, ht a, mul_zero, eq_comm, mul_eq_zero, map_pow, aeval_C] at hg
    exact hg.resolve_left (pow_ne_zero _ hb')
  obtain ⟨u, hu⟩ := hs.free _ (homogeneous_linear_combination_1 ρ z y hy t) fun a c => by rw [← value_base_change_linear_combination]; exact house_zero_2 a c
  funext j
  refine (Module.forall_dual_apply_eq_zero_iff F (t j)).mp fun f => ?_
  have e : ∀ (w : AlgebraicClosure F) (c : F), f (w * algebraMap F _ c) = f w * c := fun w c => by
    rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have key := Fintype.linearIndependent_iff.mp hind (Fin.cons (-f u) fun j => f (t j)) (by
    funext l
    have hl := congrArg f (congrFun hu l)
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_sum, e] at hl
    simp only [Finset.sum_apply, Fin.sum_univ_succ, Pi.smul_apply, Fin.cons_zero, Fin.cons_succ, smul_eq_mul,
      Pi.zero_apply]
    linear_combination hl) j.succ
  simpa using key

end w_arith.witt_homogeneous_certificate.polynomial_height_condition_1
