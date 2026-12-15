module

public import P.BoundedPolynomialPresentation_M34677

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)

namespace BoundedPolynomialPresentation
variable {ι κ : Type} [Fintype ι] [Fintype κ] {c p : ℕ} [Fact p.Prime] (S : BoundedPolynomialPresentation ι κ c p)
  (K : Type) [Field K]

omit [Fintype ι] [Fact p.Prime] in
private theorem reflected_coefficient_identity (d r : AnalyticCoordinateData K 2 ι) (Q q : Polynomial (Polynomial (AnalyticCoordinateData K 2 ι))) :
    ∑ j ∈ Finset.range p, Polynomial.eval d (Polynomial.reflect (2 * p)
      ((algebraMap _ (Polynomial (Polynomial _)) r * Q + Polynomial.X ^ p * q).coeff j)) =
      r * ∑ j ∈ Finset.range p, Polynomial.eval d (Polynomial.reflect (2 * p) (Q.coeff j)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : ¬p ≤ j := not_le.2 (Finset.mem_range.1 hj)
  simp [Polynomial.coeff_X_pow_mul', hj, Polynomial.algebraMap_apply, Polynomial.reflect_C_mul]

omit [Fact p.Prime] in
private theorem eval_universal_coeff_zero {L A : Type} [CommRing A] [Algebra K A] (z : WittCoordinateLift p L A) (l : L) :
    ev K _ z ((exists_universal_support_polynomial p (fun _ : L => 2) K l).coeff 0) = (z l).coeff 0 := by
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
  exact aeval_X _ _

private theorem variable_dvd_witt_constant (l : ι) :
    Polynomial.X ∣ ev K _ (S.iterated_polynomial_witt_lift K) ((aeval_witt_coordinates p K (S.η l)).coeff 0) := by
  have hη : S.η l ∈ Ideal.span ((X : ι ⊕ Option κ → MvPolynomial _ ℤ) ''
      Set.range fun i => .inr (some i)) := by
    refine mem_ideal_span_X_image.2 fun m hm => ?_
    obtain ⟨i, -, hi⟩ :=
      Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 (S.support l m hm).1)
    exact ⟨_, ⟨i, rfl⟩, hi⟩
  let φ : MvPolynomial (ι ⊕ Option κ) ℤ →+* Polynomial (Polynomial (AnalyticCoordinateData K 2 ι)) :=
    (ev K (fun _ : ι ⊕ Option κ => 2) (S.iterated_polynomial_witt_lift K)).toRingHom.comp
      (WittVector.constantCoeff.comp (aeval (exists_universal_support_polynomial p (fun _ : ι ⊕ Option κ => 2) K)).toRingHom)
  have hle : Ideal.span ((X : ι ⊕ Option κ → MvPolynomial _ ℤ) ''
      Set.range fun i => .inr (some i)) ≤ Ideal.comap φ (Ideal.span {Polynomial.X}) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap]
    refine Ideal.mem_span_singleton.2 ⟨Polynomial.C (Polynomial.C
      ((aeval_witt_coordinates p K (S.ρ i)).coeff 0)), ?_⟩
    simp only [φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X,
      WittVector.constantCoeff_apply, eval_universal_coeff_zero]
    dsimp only [iterated_polynomial_witt_lift]
    rw [WittVector.teichmuller_coeff_zero]
  exact Ideal.mem_span_singleton.1 (hle hη)

private theorem witt_constant_eval_sum (l : ι) :
    ev K _ (S.iterated_polynomial_witt_lift K) (S.shift K ((exists_universal_support_polynomial p (fun _ : ι => 2) K l).coeff 0)) =
      algebraMap _ _ ((exists_universal_support_polynomial p (fun _ : ι => 2) K l).coeff 0) +
        ev K _ (S.iterated_polynomial_witt_lift K) ((aeval_witt_coordinates p K (S.η l)).coeff 0) := by
  rw [shift, eval_universal_coeff_zero, WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero,
    map_add, eval_universal_coeff_zero]
  simp [iterated_polynomial_witt_lift, Polynomial.algebraMap_apply, WittVector.map_coeff]

private theorem padic_map_eq_add_power_mul [CharP K p] (h : MvPolynomial ι ℤ) :
    ∃ q, ev K _ (S.iterated_polynomial_witt_lift K) (S.shift K (padic_polynomial_hom p K h)) =
      algebraMap _ _ (padic_polynomial_hom p K h) + Polynomial.X ^ p * q := by
  set I : Ideal (Polynomial (Polynomial (AnalyticCoordinateData K 2 ι))) := Ideal.span {Polynomial.X}
  let Φ : AnalyticCoordinateData K 2 ι →+* Polynomial (Polynomial (AnalyticCoordinateData K 2 ι)) :=
    ((ev K _ (S.iterated_polynomial_witt_lift K)).comp (S.shift K)).toRingHom
  let Ψ : AnalyticCoordinateData K 2 ι →+* Polynomial (Polynomial (AnalyticCoordinateData K 2 ι)) := algebraMap _ _
  have key : ((Ideal.Quotient.mk I).comp Φ).comp (aeval (R := ℤ) fun l =>
      (exists_universal_support_polynomial p (fun _ : ι => 2) K l).coeff 0).toRingHom =
      ((Ideal.Quotient.mk I).comp Ψ).comp (aeval (R := ℤ) fun l =>
        (exists_universal_support_polynomial p (fun _ : ι => 2) K l).coeff 0).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => by simp) fun l => ?_
    obtain ⟨e, he⟩ := S.variable_dvd_witt_constant K l
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
    rw [Ideal.Quotient.eq]
    change ev K _ (S.iterated_polynomial_witt_lift K) (S.shift K _) - algebraMap _ _ _ ∈ I
    rw [witt_constant_eval_sum, he, add_sub_cancel_left]
    exact Ideal.mem_span_singleton.2 (dvd_mul_right _ _)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (congrArg (· h) key))
  refine ⟨r ^ p, ?_⟩
  have hb : padic_polynomial_hom p K h = aeval (fun l => (exists_universal_support_polynomial p (fun _ : ι => 2) K l).coeff 0) h ^ p := by
    rw [padic_polynomial_hom, aeval_witt_coordinates]
    congr 1
    change (WittVector.constantCoeff (p := p) (R := AnalyticCoordinateData K 2 ι)).toIntAlgHom (aeval _ h) = _
    rw [← AlgHom.comp_apply, comp_aeval]
    rfl
  have hr' := sub_eq_iff_eq_add'.1 hr
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hr'
  change Φ (padic_polynomial_hom p K h) = Ψ (padic_polynomial_hom p K h) + _
  rw [hb, map_pow, map_pow, hr', add_pow_char, mul_pow]

end BoundedPolynomialPresentation

open BoundedPolynomialPresentation in
theorem multivariate_polynomial_lift_criterion : growth_map_linear_and_commutes_with_mul := by
  intro ι κ _ _ c p _ S K _ _
  refine ⟨⟨fun A B => ?_, fun a A => ?_⟩, fun h A => ?_⟩
  · simp [exists_uniform_growth_exponent, Polynomial.reflect_add, Finset.sum_add_distrib]
  · have ha := reflected_coefficient_identity (p := p) K ((aeval_witt_coordinates p K S.Δ).coeff 0) (algebraMap K _ a)
      (ev K _ (S.iterated_polynomial_witt_lift K) (S.shift K A)) 0
    rw [mul_zero, add_zero, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def,
      ← Algebra.smul_def] at ha
    simpa [exists_uniform_growth_exponent] using ha
  · obtain ⟨q, hq⟩ := S.padic_map_eq_add_power_mul K h
    rw [exists_uniform_growth_exponent, map_mul, map_mul, hq, add_mul, mul_assoc, reflected_coefficient_identity, exists_uniform_growth_exponent]

end w_arith.scalar_extension_condition_1.EffectiveForm_1
