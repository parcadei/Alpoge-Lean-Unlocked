import P.SmoothDiscriminantChart_M80119

noncomputable section
namespace w_arith.FixedDegree_1
open MvPolynomial Ari_102.Pri_101.PolynomialElimination_2 w_arith.V w_arith.V.CoprimeSumHypotheses
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData witt_vector_mv_polynomial_eval wronskian_bounds_of_group_data)

private lemma wronskian_space_eq_bot (p : ℕ) {K : Type} [Field K] (n : ℕ) {ι κ : Type}
    {t : ℝ} {k : ℕ} (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)) (prime_condition_of_integral_matrix : (k : ℝ) < t) :
    wronskian_bounds_of_group_data p K n t k r = ⊥ := by
  have h : (weighted_polynomial_submodule_1 p (fun _ : κ => n) K 1 t ⊓ weight_filtration_1 p (fun _ : κ => n) K 1 k) = ⊥ := by
    rw [eq_bot_iff]
    intro P hP
    rw [Submodule.mem_inf] at hP
    obtain ⟨h₁, h₂⟩ := hP
    rw [weighted_polynomial_submodule_1, mem_restrictSupport_iff] at h₁
    rw [weight_filtration_1, mem_restrictSupport_iff] at h₂
    rw [Submodule.mem_bot, ← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have e₁ : t ≤ finrank_adjoin_le_card_of_galois_labels p 1 a := h₁ ha
    have e₂ : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ k := h₂ ha
    linarith
  rw [wronskian_bounds_of_group_data, h, Submodule.map_bot]

private lemma universal_specialization_constant_coeff (p : ℕ) [Fact p.Prime] (m : ℕ) {K S ι : Type}
    [Field K] [CommRing S] [Algebra K S] (x : WittCoordinateLift p ι S) (P : MvPolynomial ι (WittVector p K)) :
    ev K _ x ((witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => m + 1) K) P).coeff 0) =
      (witt_vector_mv_polynomial_eval p K x P).coeff 0 := by
  let f : AnalyticCoordinateData K (m + 1) ι →+* S := (ev K (fun _ : ι => m + 1) x).toRingHom
  let φ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp
      ((WittVector.map f).comp (witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : ι => m + 1) K)))
  let ψ : MvPolynomial ι (WittVector p K) →+* S :=
    (WittVector.constantCoeff (p := p) (R := S)).comp (witt_vector_mv_polynomial_eval p K x)
  have key : φ = ψ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [φ, ψ, f, RingHom.comp_apply, witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_C,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp
    · intro i
      simp only [φ, ψ, f, RingHom.comp_apply, witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_X,
        WittVector.constantCoeff_apply, WittVector.map_coeff]
      simp only [ev, AlgHom.toRingHom_eq_coe, exists_universal_support_polynomial, Order.lt_add_one_iff, WittVector.coeff_mk,
        zero_le, ↓reduceDIte, RingHom.coe_coe]
      exact MvPolynomial.aeval_X _ _
  have h := congrArg (fun g => g P) key
  simpa [φ, ψ, f, WittVector.constantCoeff_apply, WittVector.map_coeff] using h

theorem multivariate_polynomial_condition_holds_3 : multivariate_polynomial_condition_17 := by
  intro p _ m t k K S σ ν _ _ _ _ _ _ _ _ ρ Q x prime_condition_of_integral_matrix hQ hunit
  obtain ⟨E, -, hE⟩ := hQ
  rw [wronskian_space_eq_bot p (m + 1) _ (by exact_mod_cast prime_condition_of_integral_matrix), Submodule.bot_mul,
    Submodule.mem_bot] at hE
  have blo_104 : (witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p (fun _ : σ ⊕ ν => m + 1) K) (complement_jacobian ρ)).coeff 0 ≠ 0 := by
    intro h0
    have h1 := universal_specialization_constant_coeff p m x (complement_jacobian ρ)
    rw [h0, map_zero] at h1
    have hu := hunit.map (WittVector.constantCoeff (p := p) (R := S))
    rw [WittVector.constantCoeff_apply, ← h1] at hu
    exact not_isUnit_zero hu
  exact (mul_eq_zero.mp hE).resolve_left (pow_ne_zero _ blo_104)

end w_arith.FixedDegree_1
