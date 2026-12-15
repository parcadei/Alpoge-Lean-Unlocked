import P.ScaledWeightEqWeights_M91043
import P.SatisfiesPresentation_M26491

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.local_taylor_congruence
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace polynomial_degree_condition_4
open PolynomialCoordinates

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ B)

theorem polynomial_relation_map {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') {c : γ → S}
    {T : Fin s → S} {Θ : S}
    {v : Φ → S} (h : PolynomialDifferential_3.satisfies_presentation_1 𝓜 c T Θ v) :
    PolynomialDifferential_3.satisfies_presentation_1 𝓜
        (fun g => f (c g)) (fun i => f (T i)) (f Θ) (fun g => f (v g)) := by
  have e1 : ∀ P, eval_sum_vars
      (fun g => f (c g)) (fun i => f (T i)) P = f (eval_sum_vars c T P) := fun P => by
    rw [eval_sum_vars, eval_sum_vars, coe_eval₂Hom, coe_eval₂Hom, eval₂_comp_left]
    congr 1
    · exact RingHom.ext_int _ _
    · funext x
      cases x <;> rfl
  have e2 : ∀ a, eval_parameter_polynomial
      (fun g => f (c g)) (fun i => f (T i)) (f Θ) a = f (eval_parameter_polynomial c T Θ a) :=
      fun a => by
    rw [eval_parameter_polynomial, eval_parameter_polynomial, Polynomial.hom_eval₂]
    congr 1
    exact RingHom.ext e1
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [e1]; exact h1.map f, by rw [e2, h2, map_zero],
      fun g => by rw [e1, e2, ← map_mul, h3]⟩

theorem witt_condition_base_change {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {I : Ideal (MvPolynomial γ ℤ)}
    {c : γ → R} (h : vanishes_on_ideal I c) : vanishes_on_ideal I
        fun g => f (c g) := fun P hP => by
  have h0 := congrArg f (h P hP)
  rw [map_zero, aeval_def, eval₂_comp_left] at h0
  rw [aeval_def, ← h0]
  congr 1
  exact RingHom.ext_int _ _

end Main

section Trunc
variable (p : ℕ) [Fact p.Prime]

omit [Fact p.Prime] in
theorem universal_support_eval_eq_map {K S ι : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (Q : Pol_101 K dep) :
    ev K dep (exists_universal_support_polynomial p dep S) Q = MvPolynomial.map (algebraMap K S) Q := by
  have : ev K dep (exists_universal_support_polynomial p dep S) = mapAlgHom (Algebra.ofId K S) := by
    refine algHom_ext fun v => ?_
    rw [ev_variable, MultivariatePolynomialTheory.support_polynomial_top_coeff (p := p), mapAlgHom_apply, map_X]
  exact DFunLike.congr_fun this Q

theorem eval_map_const {K S ι σ : Type} [CommRing K] [CommRing S] [Algebra K S] {dep : ι → ℕ}
    (z : WittCoordinateLift p ι S)
    (Q : Pol_101 K dep) : ev K dep (WittCoordinateLift.map (C : S →+* MvPolynomial σ S) z) Q = C (ev K dep z Q) :=
  (map_coordinate_eval (IsScalarTower.toAlgHom K S (MvPolynomial σ S)) z Q).symm

variable (S : Type) [CommRing S] (s n t : ℕ)

def atlas_relation_ideal : Ideal (Pol_101 S fun _ : Fin s => n) :=
  Ideal.span ((fun J => monomial J (1 : S)) '' {J | (t : ℝ) + 1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 J})

abbrev polynomial_index_type_1 : Type := Pol_101 S (fun _ : Fin s => n) ⧸ atlas_relation_ideal p S s n t

def finite_witt_coordinate_lift : WittCoordinateLift p (Fin s) (polynomial_index_type_1 p S s n t) := WittCoordinateLift.map (Ideal.Quotient.mk _) (exists_universal_support_polynomial p _ S)

def witt_scalar_extension : WittVector p S →+* WittVector p (polynomial_index_type_1 p S s n t) :=
  WittVector.map (algebraMap S _)

variable {p S s n t}

theorem quotient_coordinate_lift_eq {K : Type} [CommRing K] [Algebra K S] (Q : Pol_101 K fun _ : Fin s => n) :
    ev K _ (finite_witt_coordinate_lift p S s n t) Q = Ideal.Quotient.mk _
        (MvPolynomial.map (algebraMap K S) Q) := by
  rw [← universal_support_eval_eq_map p]
  exact (map_coordinate_eval (Ideal.Quotient.mkₐ K (atlas_relation_ideal p S s n t)) (exists_universal_support_polynomial p _ S) Q).symm

omit [Fact p.Prime] in
theorem quotient_constant_eq_algebra_map (x : S) : Ideal.Quotient.mk (atlas_relation_ideal p S s n t) (C x) =
    algebraMap S (polynomial_index_type_1 p S s n t) x := rfl

theorem coeff_eq_of_weight_le {P P' : Pol_101 S fun _ : Fin s => n}
    (h : Ideal.Quotient.mk (atlas_relation_ideal p S s n t) P = Ideal.Quotient.mk _ P')
    {J : Mat_100 fun _ : Fin s => n}
    (blo_104 : finrank_adjoin_le_card_of_galois_labels p 1 J ≤ t) : P.coeff J = P'.coeff J := by
  rw [Ideal.Quotient.eq, atlas_relation_ideal, mem_ideal_span_monomial_image] at h
  by_contra eva_108
  obtain ⟨J', hJ', hle⟩ := h J (by rw [mem_support_iff, coeff_sub]; exact sub_ne_zero.2 eva_108)
  have : finrank_adjoin_le_card_of_galois_labels p 1 J' ≤ finrank_adjoin_le_card_of_galois_labels p 1 J := by
    rw [← add_tsub_cancel_of_le hle, support_partial_degree_add]
    exact le_add_of_nonneg_right (degree_nonneg_of_effective (fun _ => zero_le_one) _)
  have h' : (t : ℝ) + 1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 J' := hJ'
  linarith
end Trunc

section Main
variable {γ Φ B : Type} {s : ℕ} (𝓜 : IntegralPolynomialModel.ParametricPolynomialPresentation γ s Φ B) {p : ℕ} [Fact p.Prime] {S : Type}
    [CommRing S]
  {n t : ℕ}
variable {K : Type} [CommRing K] [Algebra K S] (κ : height_bound_with_error.FramedExponentData Φ B s)

def eval_witt_coordinates {A : Type} [CommRing A] [Algebra K A]
    (ρ : WittCoordinateLift p Φ (Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : Fin s => n))
    (w : WittCoordinateLift p Φ A) (ε : WittCoordinateLift p (Fin s) A) : WittCoordinateLift p Φ A := fun f =>
  1 + WittVector.map (eval₂Hom (ev K _ w).toRingHom fun x : RelationTerm (fun _ : Fin s => n) =>
      (ε x.1.1).coeff x.1.2) (ρ f)

end Main

end polynomial_degree_condition_4

end ExplicitBounds_1.NumberFieldPolynomials_7.local_taylor_congruence
