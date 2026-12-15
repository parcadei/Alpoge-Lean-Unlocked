import P.PolynomialWittLift_M40554
import P.HermitianPairingEqTwiceNormSq_M04901

noncomputable section
namespace w_arith.AllDegreesForm_1.DifferentialHypotheses.MultivariateElimination
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 Ari_102.Pri_101.PolynomialElimination_2.number_field_polynomial_property MvPolynomial MultivariatePolynomial_2

namespace sta_100

section exists_surjective_witt_lift
variable {p : ℕ} [Fact p.Prime] {S A : Type} [CommRing S] [CommRing A] {Φ : Mri_100 S} {m : ℕ} {σ : Type}

theorem witt_polynomial_filtration_bound {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0) {c : σ → WittVector p S}
    (hc : ∀ i, witt_coefficient_condition Φ 0 m (c i)) (P : MvPolynomial σ (WittVector p A)) :
    witt_coefficient_condition Φ 0 m (eval₂ (WittVector.map f) c P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂_C]
    intro j _
    rw [WittVector.map_coeff, zero_mul]
    exact hf _
  | add P Q hP hQ => rw [eval₂_add]; exact hP.add hQ
  | mul_X P i hP => rw [eval₂_mul, eval₂_X]; exact (hP.mul (hc i)).ideal_morphism_transport (add_zero 0)

theorem witt_coefficient_bound_of_perturbation (hm : Monotone Φ.F) {f : A →+* S} (hf : ∀ c : A, f c ∈ Φ.F 0) {u c : σ → WittVector p S}
    {γ : ℤ} (hγ : γ ≤ 0) (hc : ∀ i, witt_coefficient_condition Φ 0 m (c i)) (hu : ∀ i, witt_coefficient_condition Φ γ m (u i - c i))
    (P : MvPolynomial σ (WittVector p A)) :
    witt_coefficient_condition Φ γ m (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) := by
  have hu0 : ∀ i, witt_coefficient_condition Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using witt_coefficient_condition.exists_bounded_local_ideal_expansion
  | add P Q hP hQ =>
    have e : eval₂ (WittVector.map f) u (P + Q) - eval₂ (WittVector.map f) c (P + Q) =
        (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) +
          (eval₂ (WittVector.map f) u Q - eval₂ (WittVector.map f) c Q) := by
      rw [eval₂_add, eval₂_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : eval₂ (WittVector.map f) u (P * X i) - eval₂ (WittVector.map f) c (P * X i) =
        (eval₂ (WittVector.map f) u P - eval₂ (WittVector.map f) c P) * u i +
          eval₂ (WittVector.map f) c P * (u i - c i) := by
      rw [eval₂_mul, eval₂_mul, eval₂_X, eval₂_X]; ring
    rw [e]
    exact ((hP.mul (hu0 i)).ideal_morphism_transport (add_zero γ)).add (((witt_polynomial_filtration_bound hf hc P).mul (hu i)).ideal_morphism_transport (zero_add γ))
end exists_surjective_witt_lift

theorem frobenius_scaling_map {p : ℕ} [Fact p.Prime] {ι S S' : Type} [CommRing S] [CommRing S'] [CharP S p] [CharP S' p]
    (f : S →+* S') (k : ι → ℕ) (z : WittCoordinateLift p ι S) : WittCoordinateLift.frobenius_scaling_of_pow_mem_subring k (WittCoordinateLift.map f z) = WittCoordinateLift.map f (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring k z) := by
  funext l
  ext j
  simp only [frobenius_scaling_coeff_1, WittCoordinateLift.map, WittVector.map_coeff, map_pow]

theorem eval_witt_map_1 {p : ℕ} [Fact p.Prime] {K S : Type} [CommRing K] [CommRing S] (f : K →+* S) {d : ℕ}
    (y : Fin d → WittVector p K) (P : MvPolynomial (Fin d) (WittVector p K)) :
    eval₂ (WittVector.map f) (WittCoordinateLift.map f y) P = WittVector.map f (eval y P) := by
  rw [MvPolynomial.eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  rfl

end sta_100

open sta_100 in
theorem witt_lift_eval_mem_weight_filtration : witt_lift_polynomial_degree_condition := by
  intro p _ K _ _ ι _ _ dep d n Ξ y θ R hn hR
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set Φ := witt_complexity_filtration (fun _ : Fin d => n) K n Finset.univ y with hΦ
  have hm : Monotone Φ.F := fun x y hxy Q hQ => monotone_weight_filtration _ hxy hQ
  have hK : ∀ c : K, algebraMap K (Pol_101 K fun _ : Fin d => n) c ∈ Φ.F 0 := fun c => by
    change trdeg_of_independent_coordinate_polynomials _ K y (algebraMap K _ c) ∈ (weighted_polynomial_filtration_1 K _).F 0
    rw [AlgHom.commutes]
    exact constant_mem_weight_zero_2 _ c
  have hC : ∀ c : K, (C c : Pol_101 K fun _ : Fin d => n) ∈ Φ.F 0 := hK
  set η : WittCoordinateLift p ι (Pol_101 K fun _ : Fin d => n) := WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => n - dep l)
    ((fun l => eval₂ (WittVector.map C) (exists_universal_support_polynomial p (fun _ : Fin d => n) K) (Ξ l)) -
      fun l => eval₂ (WittVector.map C) (WittCoordinateLift.map C y) (Ξ l)) with hη
  have e1 : (fun l => eval₂ (WittVector.map C) (WittCoordinateLift.map C y) (Ξ l)) =
      WittCoordinateLift.map (algebraMap K (Pol_101 K fun _ : Fin d => n)) fun l => eval y (Ξ l) := by
    funext l
    rw [eval_witt_map_1]
    rfl
  have e : polynomial_witt_lift p n K dep Ξ =
      WittCoordinateLift.map (algebraMap K _) (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => n - dep l) fun l => eval y (Ξ l)) + η := by
    rw [hη, frobenius_scaling_sub, e1, frobenius_scaling_map, add_sub_cancel]
    rfl
  have h : ev K dep η (trdeg_of_independent_coordinate_polynomials dep K (WittCoordinateLift.frobenius_scaling_of_pow_mem_subring (fun l => n - dep l) fun l => eval y (Ξ l)) R) ∈
      Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine witt_eval_mem_filtration Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l))
      (fun l j hj => ?_) fun a ha => ?_
    · rw [hη]
      refine frobenius_coeff_mem_filtration (fun l => n - dep l) _ l ?_ (le_refl j)
      rw [Pi.sub_apply]
      refine witt_coefficient_bound_of_perturbation hm hC (by norm_num) (fun i k _ => ?_) (fun i => ?_) _
      · rw [WittCoordinateLift.map, WittVector.map_coeff, zero_mul]
        exact hC _
      · have := witt_coordinate_difference (p := p) (K := K) (dep := fun _ : Fin d => n) (n := n) Finset.univ y i
          (hj.trans_le (hn l))
        rwa [ite_eq_left (Finset.mem_univ i), Nat.sub_self, pow_zero] at this
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, sum_coordinate_weights_eq_weight hn]
      exact mul_lt_mul_of_pos_right (mem_weight_submodule_iff.1 hR a ha) (by positivity)
  rw [eval_translate_witt, ← e] at h
  refine mem_weight_submodule_iff.2 fun a ha => ?_
  have h1 := mem_weight_filtration_iff_1.1 h a ha
  have h2 : Finsupp.weight (fun v => -(weighted_monomial_index p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (weighted_monomial_index p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← weight_int_cast]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, Int.cast_natCast, scaled_exponent_weight_eq] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end w_arith.AllDegreesForm_1.DifferentialHypotheses.MultivariateElimination
