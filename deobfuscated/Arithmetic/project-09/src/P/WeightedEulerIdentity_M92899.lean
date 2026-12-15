import P.TopDifferentialForm_M12723

noncomputable section

namespace w_arith.witt_homogeneous_certificate.discriminant_error_bound

open MvPolynomial

namespace top_forms_homogeneous_and_common_zero

theorem top_differential_form_homogeneous {F : Type} [Field F] {N : ℕ} {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F}
    (hG : G.IsHomogeneous N) (p : Fin 3 × Fin 3) : (top_differential_form Λ G p).IsHomogeneous (N - 1 + Λ.card) := by
  unfold top_differential_form
  by_cases hc : p.1 ∈ Λ
  · have hk : (Λ.erase p.1).card = Λ.card - 1 := Finset.card_erase_of_mem hc
    have h1 : 1 ≤ Λ.card := Finset.card_pos.mpr ⟨_, hc⟩
    have e : N - 1 + Λ.card = N - 1 + 1 + (Λ.erase p.1).card := by omega
    rw [ite_eq_left hc, e]
    exact ((hG.pderiv (i := p.1)).mul (isHomogeneous_X F p.1)).mul (isHomogeneous_X_pow p.2 _)
  · rw [ite_eq_right hc, Finset.erase_eq_of_notMem hc, mul_one]
    exact (hG.pderiv (i := p.1)).mul (isHomogeneous_X_pow p.2 _)

theorem partial_relation_of_top_forms_vanish {F : Type} [Field F] {Λ : Finset (Fin 3)} {G : MvPolynomial (Fin 3) F}
    {t : Fin 3 → AlgebraicClosure F} (ht : ∀ p, aeval t (top_differential_form Λ G p) = 0) {j : Fin 3} (hj : t j ≠ 0)
    (c : Fin 3) : aeval t (pderiv c G) * (if c ∈ Λ then t c else 1) = 0 := by
  have h := ht (c, j)
  simp only [top_differential_form, map_mul, map_pow, aeval_X] at h
  have h' := (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hj)
  split_ifs at h' ⊢ <;> simpa using h'

theorem weighted_euler_identity_1 {F : Type} [Field F] {N : ℕ} {G : MvPolynomial (Fin 3) F} (hG : G.IsHomogeneous N)
    (t : Fin 3 → AlgebraicClosure F) : ∑ c, t c * aeval t (pderiv c G) = N * aeval t G := by
  have h := congrArg (aeval t) hG.sum_X_mul_pderiv
  simpa [map_sum, map_mul, aeval_X, map_nsmul, nsmul_eq_mul] using h

end top_forms_homogeneous_and_common_zero

open top_forms_homogeneous_and_common_zero in
theorem number_field_polynomial_criterion_36 : top_forms_homogeneous_and_common_zero := by
  intro N F _ _ Λ G hN hG hS
  refine ⟨top_differential_form_homogeneous hG, fun t ht => ?_⟩
  by_contra exc_101
  obtain ⟨j, hj⟩ := Function.ne_iff.mp exc_101
  have hj' : t j ≠ 0 := hj
  have wed_100 := partial_relation_of_top_forms_vanish ht hj'
  have hsum : ∑ c, t c * aeval t (pderiv c G) = 0 := by
    refine Finset.sum_eq_zero fun c _ => ?_
    have h := wed_100 c
    by_cases hc : c ∈ Λ
    · rw [ite_eq_left hc] at h
      rw [mul_comm]
      exact h
    · rw [ite_eq_right hc, mul_one] at h
      rw [h, mul_zero]
  have : CharZero (AlgebraicClosure F) := charZero_of_injective_algebraMap (algebraMap F _).injective
  have hne_106 : aeval t G = 0 := by
    rw [weighted_euler_identity_1 hG t] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr hN.ne')
  obtain ⟨c, hc0, h_le_4309⟩ := hS t exc_101 hne_106
  have h := wed_100 c
  by_cases hc : c ∈ Λ
  · rw [ite_eq_left hc] at h
    exact (mul_ne_zero hc0 (h_le_4309 hc)) h
  · rw [ite_eq_right hc, mul_one] at h
    exact hc0 h

end w_arith.witt_homogeneous_certificate.discriminant_error_bound
