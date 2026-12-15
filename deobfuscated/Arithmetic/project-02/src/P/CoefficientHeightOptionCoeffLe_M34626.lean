module
public import P.PolynomialDegreeBound_M39842
public import P.ResidueCongrMul_M48751

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition coefficient_height)

namespace polynomial_variable_bound_2

private theorem aeval_option_eq_eval_two_1 {σ S : Type} [CommRing S] (y : S) (t : σ → S)
    (P : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim y t) P =
      (optionEquivLeft ℤ σ P).eval₂ (aeval t : MvPolynomial σ ℤ →ₐ[ℤ] S).toRingHom y := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C, optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]

private theorem coefficient_height_option_coeff_le {σ : Type} (P : MvPolynomial (Option σ) ℤ) (n : ℕ) :
    coefficient_height ((optionEquivLeft ℤ σ P).coeff n) ≤ coefficient_height P := by
  classical
  unfold coefficient_height
  have hc : ∀ m, ((optionEquivLeft ℤ σ P).coeff n).coeff m = P.coeff (m.optionElim n) := by
    intro m
    have := optionEquivLeft_coeff_some_coeff_none ℤ σ (m.optionElim n) P
    rwa [Finsupp.optionElim_apply_none, Finsupp.some_optionElim] at this
  have hinj : Set.InjOn (fun m : σ →₀ ℕ => m.optionElim n)
      ((optionEquivLeft ℤ σ P).coeff n).support := by
    intro m _ m' _ h
    simpa [Finsupp.some_optionElim] using congrArg Finsupp.some h
  calc ∑ m ∈ ((optionEquivLeft ℤ σ P).coeff n).support,
        (((optionEquivLeft ℤ σ P).coeff n).coeff m).natAbs
      = ∑ a ∈ ((optionEquivLeft ℤ σ P).coeff n).support.image (fun m => m.optionElim n),
          (P.coeff a).natAbs := by
        rw [Finset.sum_image hinj]; simp [hc]
    _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro a ha
          obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ha
          exact (mem_support_coeff_optionEquivLeft ℤ).mp hm
        · intros; exact Nat.zero_le _

private theorem projective_field_condition_coeff {σ : Type} {X b : ℕ} {P : MvPolynomial (Option σ) ℤ}
    (h : projective_point_field_condition X b P) (n : ℕ) : projective_point_field_condition X b ((optionEquivLeft ℤ σ P).coeff n) :=
  ⟨by
    by_cases hn : n ≤ P.totalDegree
    · exact (Nat.le_of_add_right_le (totalDegree_coeff_optionEquivLeft_add_le ℤ σ P n hn)).trans h.1
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by
        rw [natDegree_optionEquivLeft]; exact (degreeOf_le_totalDegree P none).trans_lt (by omega))]
      simp,
    (coefficient_height_option_coeff_le P n).trans h.2⟩

end polynomial_variable_bound_2

open polynomial_variable_bound_2 in
theorem polynomial_variable_estimate : polynomial_variable_bound_2 := by
  intro F _ 𝒢 a X L f hR hf eq_zero_of_rat_mul_integral wed_100
  obtain ⟨hA, P, hP0, hPs, hPe⟩ := hf
  obtain ⟨-, -, hX, hH⟩ := hR
  set p := optionEquivLeft ℤ (Fin 𝒢.s) P with hp
  have hp0 : p ≠ 0 := by
    intro h; exact hP0 ((optionEquivLeft ℤ (Fin 𝒢.s)).injective (by rw [← hp, h, map_zero]))
  set n := p.natTrailingDegree
  obtain ⟨q, hq⟩ : Polynomial.X ^ n ∣ p :=
    Polynomial.X_pow_dvd_iff.mpr fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have tan_101 : q.coeff 0 = p.coeff n := by
    rw [hq, Polynomial.coeff_X_pow_mul']; simp
  set Q := (optionEquivLeft ℤ (Fin 𝒢.s)).symm q
  have hQ : ∀ {S : Type} [CommRing S] (y : S) (t : Fin 𝒢.s → S),
      aeval (fun o : Option (Fin 𝒢.s) => o.elim y t) Q =
        q.eval₂ (aeval t : MvPolynomial (Fin 𝒢.s) ℤ →ₐ[ℤ] S).toRingHom y := by
    intro S _ y t; rw [aeval_option_eq_eval_two_1]; simp [Q]
  have hQf : aeval (fun o : Option (Fin 𝒢.s) => o.elim f 𝒢.T) Q = 0 := by
    rw [aeval_option_eq_eval_two_1] at hPe
    rw [hQ]
    rw [← hp, hq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hPe
    exact (mul_eq_zero.mp hPe).resolve_left (pow_ne_zero _ eq_zero_of_rat_mul_integral)
  have hmem : ∀ o : Option (Fin 𝒢.s), o.elim f 𝒢.T ∈ 𝒢.z.A := by
    intro o; cases o
    · exact hA
    · exact 𝒢.mem _
  obtain ⟨-, com_102⟩ := place_aeval 𝒢.z _ hmem Q
  have hcomp : (𝒢.z.val ∘ fun o : Option (Fin 𝒢.s) => o.elim f 𝒢.T) =
      fun o => o.elim 0 (𝒢.z.val ∘ 𝒢.T) := by
    funext o; cases o
    · exact wed_100
    · rfl
  rw [hQf, place_val_zero, hcomp, hQ, Polynomial.eval₂_at_zero, tan_101] at com_102
  refine hH (p.coeff n) ?_ ?_ com_102.symm
  · exact mt Polynomial.trailingCoeff_eq_zero.mp hp0
  · simpa using projective_point_field_condition_mono_1 (by omega) le_rfl (polynomial_size_bounds_mono_2 (Nat.le_succ L)) (projective_field_condition_coeff hPs n)

end w_arith.V.number_field_polynomial_2
