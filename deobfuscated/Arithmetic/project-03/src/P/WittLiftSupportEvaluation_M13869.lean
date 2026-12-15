module
public import P.RealBoundOfPrimeEstimates_M25128
public import P.HermitianPairingEqTwiceNormSq_M04901

@[expose] public section

noncomputable section
namespace w_arith.Roth_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem witt_lift_support_evaluation {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {n : ℕ}
    (z : ι → ℤ) (ρ : MvPolynomial ι ℤ) (hρ : eval z ρ = 0) {i : ℕ} (hi : i < n) :
    ev K (fun _ : ι => n) (integer_witt_lift p K z) ((aeval (exists_universal_support_polynomial p (fun _ : ι => n) K) ρ).coeff i) = 0 := by
  set φ : Pol_101 K (fun _ : ι => n) →+* K := (ev K (fun _ : ι => n) (integer_witt_lift p K z)).toRingHom with hφ
  set T : WittVector p (Pol_101 K fun _ : ι => n) →+* TruncatedWittVector p n K :=
    (WittVector.truncate (p := p) n).comp (WittVector.map φ) with hT
  have huni : ∀ l, T (exists_universal_support_polynomial p (fun _ : ι => n) K l) = WittVector.truncate (p := p) n (integer_witt_lift p K z l) := by
    intro l
    apply TruncatedWittVector.ext
    intro j
    simp only [hT, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, exists_universal_support_polynomial,
      WittVector.coeff_mk, dif_pos j.isLt, hφ, ev]
    exact aeval_X _ _
  have key : T (aeval (exists_universal_support_polynomial p (fun _ : ι => n) K) ρ) = 0 := by
    rw [number_field_polynomial_property.map_aeval_int, funext huni, ← number_field_polynomial_property.map_aeval_int, number_field_polynomial_property.aeval_integer_witt_lift, hρ, Int.cast_zero,
      map_zero]
  have hc := congrArg (TruncatedWittVector.coeff (⟨i, hi⟩ : Fin n)) key
  simp only [hT, RingHom.comp_apply, WittVector.coeff_truncate, WittVector.map_coeff, hφ,
    AlgHom.coe_toRingHom, TruncatedWittVector.coeff_zero] at hc
  exact hc

theorem relation_term_vanishing {p : ℕ} {K S : Type} [CommRing K] [CommRing S] [Algebra K S] {ι : Type}
    {dep : ι → ℕ} {A : Type} [CommRing A] [Algebra K A] (φ : A →ₐ[K] S) (f : RelationTerm dep → A) (hf : ∀ v, φ (f v) = 0)
    (Q : Pol_101 K dep) (hQ : Q ∈ weighted_polynomial_submodule_1 p dep K 1 1) : φ (aeval f Q) = 0 := by
  have h0 : Q.coeff 0 = 0 := by
    by_contra h
    have hmem : (0 : Mat_100 dep) ∈ (Q.support : Set (Mat_100 dep)) := by simpa [MvPolynomial.mem_support_iff] using h
    have := ((mem_restrictSupport_iff K).1 hQ) hmem
    simp only [Set.mem_setOf_eq, finrank_adjoin_le_card_of_galois_labels, map_zero] at this
    exact absurd this (by norm_num)
  rw [comp_aeval_apply, show (fun v => φ (f v)) = 0 from funext hf, aeval_zero]
  exact (congrArg (algebraMap K S) h0).trans (map_zero _)

theorem polynomial_atlas_criterion : witt_lift_eval_eq_zero := by
  intro p _ n k R F z P _ hz hP
  set φ := ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : level_polynomial_data R => n) (integer_witt_lift p (PrimeLocalAnalysis.padic_matrix_set_transform p) z) with hφ
  have h0 : associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (bivariate_witt_lift p n R F) ≤ LinearMap.ker φ.toLinearMap := by
    rintro _ ⟨Q, hQ, rfl⟩
    rw [LinearMap.mem_ker]
    exact relation_term_vanishing φ _
      (fun v => witt_lift_support_evaluation z _ (hz v.1.1) v.2) Q (Submodule.mem_inf.1 hQ).1
  have hle : associated_submodule_2 p (PrimeLocalAnalysis.padic_matrix_set_transform p) n k (bivariate_witt_lift p n R F) *
      weight_filtration_1 p (fun _ : level_polynomial_data R => n) (PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k ≤ LinearMap.ker φ.toLinearMap := by
    refine Submodule.mul_le.2 fun a ha b _ => ?_
    have ha' := h0 ha
    rw [LinearMap.mem_ker] at ha' ⊢
    simp only [AlgHom.toLinearMap_apply] at ha' ⊢
    rw [map_mul, ha', zero_mul]
  have := hle hP
  rwa [LinearMap.mem_ker] at this

end w_arith.Roth_1
