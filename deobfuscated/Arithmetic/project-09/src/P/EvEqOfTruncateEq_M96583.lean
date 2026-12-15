module
public import P.PolynomialCoordinateEndomorphism_M93498

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w_arith
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
namespace PolynomialCoefficients_1

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem ev_eq_of_truncate_eq {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : WittCoordinateLift p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [ev, aeval_X]
  exact h v.1.1 v.1.2 v.2

theorem comp_witt_eval {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] (n : ℕ)
    (ψ : S →ₐ[K] S') (z : WittCoordinateLift p ι S) :
    ψ.comp (ev K (fun _ : ι => n) z) = ev K (fun _ : ι => n) (fun l => WittVector.map ψ.toRingHom (z l)) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [ev, AlgHom.comp_apply, aeval_X, WittVector.map_coeff]
  rfl

theorem weight_filtration_matrix_substitution (h_loc_12608 : coordinate_endomorphism_monomial_mem_weight_space) (κ : Type) (d n k : ℕ) (e : Fin d → Fin d → WittVector p K)
    {P : Pol_101 K (fun _ : κ × Fin d => n)}
    (hP : P ∈ weighted_polynomial_submodule_1 p (fun _ : κ × Fin d => n) K 1 1 ⊓ weight_filtration_1 p (fun _ : κ × Fin d => n) K 1 k) :
    polynomial_coordinate_endomorphism p K κ d n e P ∈ weighted_polynomial_submodule_1 p (fun _ : κ × Fin d => n) K 1 1 ⊓ weight_filtration_1 p (fun _ : κ × Fin d => n) K 1 k := by
  rw [Submodule.mem_inf] at hP
  obtain ⟨h1, h2⟩ := hP
  rw [weighted_polynomial_submodule_1, mem_restrictSupport_iff] at h1
  rw [weight_filtration_1, mem_restrictSupport_iff] at h2
  rw [← P.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ (fun a ha => ?_)
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hd : polynomial_coordinate_endomorphism p K κ d n e (monomial a 1) ∈
      weighted_polynomial_subspace p (fun _ : κ × Fin d => n) K 1 (finrank_adjoin_le_card_of_galois_labels p (1 : κ × Fin d → ℝ) a) :=
    h_loc_12608 p K κ d n e (fun _ => 1) a
  rw [weighted_polynomial_subspace, mem_restrictSupport_iff] at hd
  have harnack_imaginary_part : 1 ≤ finrank_adjoin_le_card_of_galois_labels p (1 : κ × Fin d → ℝ) a := h1 ha
  have polynomial_differentiation : finrank_adjoin_le_card_of_galois_labels p (1 : κ × Fin d → ℝ) a ≤ k := h2 ha
  rw [Submodule.mem_inf, weighted_polynomial_submodule_1, weight_filtration_1, mem_restrictSupport_iff, mem_restrictSupport_iff]
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have hb' : finrank_adjoin_le_card_of_galois_labels p (1 : κ × Fin d → ℝ) b = finrank_adjoin_le_card_of_galois_labels p (1 : κ × Fin d → ℝ) a := hd hb
    show 1 ≤ finrank_adjoin_le_card_of_galois_labels p (1 : κ × Fin d → ℝ) b
    rw [hb']
    exact harnack_imaginary_part
  · have hb' : finrank_adjoin_le_card_of_galois_labels p (1 : κ × Fin d → ℝ) b = finrank_adjoin_le_card_of_galois_labels p (1 : κ × Fin d → ℝ) a := hd hb
    show finrank_adjoin_le_card_of_galois_labels p (1 : κ × Fin d → ℝ) b ≤ k
    rw [hb']
    exact polynomial_differentiation

end PolynomialCoefficients_1

open PolynomialCoefficients_1 in
theorem prime_field_condition_of_auxiliary_conditions (h_loc_12608 : coordinate_endomorphism_monomial_mem_weight_space) (h_loc_24243 : number_field_polynomial_condition_18) : map_associated_submodule_le_of_coeff_eq := by
  intro p _ K _ ν κ d n k ψ e r r' h
  rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
  refine ⟨polynomial_coordinate_endomorphism p K κ d n e P, PolynomialCoefficients_1.weight_filtration_matrix_substitution h_loc_12608 κ d n k e hP, ?_⟩
  have h1 := h_loc_24243 p K κ d n e (Pol_101 K (fun _ : ν => n)) r'
  have h2 := PolynomialCoefficients_1.comp_witt_eval (K := K) n ψ r
  simp only [AlgHom.toLinearMap_apply]
  calc ev K (fun _ : κ × Fin d => n) r' (polynomial_coordinate_endomorphism p K κ d n e P)
      = ((ev K (fun _ : κ × Fin d => n) r').comp (polynomial_coordinate_endomorphism p K κ d n e)) P := rfl
    _ = ev K (fun _ : κ × Fin d => n) (fun l => WittVector.map ψ.toRingHom (r l)) P := by
        rw [h1]
        congr 1
        apply PolynomialCoefficients_1.ev_eq_of_truncate_eq
        intro l j hj
        rw [MvPolynomial.algebraMap_eq]
        exact (h l.1 l.2 j hj).symm
    _ = (ψ.comp (ev K (fun _ : κ × Fin d => n) r)) P := by rw [h2]
    _ = ψ (ev K (fun _ : κ × Fin d => n) r P) := rfl

end w_arith
