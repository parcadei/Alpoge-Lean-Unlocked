module
public import P.PoleBoundData_M70210
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing

@[expose] public section

noncomputable section
namespace w_arith.ridout_form_condition
open Ari_102 MvPolynomial NumberField

namespace exists_witt_specialization

variable {p : ℕ} [Fact p.Prime]

theorem int_cast_is_unit {n : ℤ} (h : ¬ (p : ℤ) ∣ n) :
    IsUnit ((n : ℤ) : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have hc : WittVector.constantCoeff ((n : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) = (n : PrimeLocalAnalysis.padic_matrix_set_transform p) :=
    map_intCast _ _
  rw [WittVector.constantCoeff_apply] at hc
  rw [hc]
  intro h0
  exact h ((CharP.intCast_eq_zero_iff (PrimeLocalAnalysis.padic_matrix_set_transform p) p n).1 h0)

theorem embedding_unit_of_prime_not_dvd {R : Type} [CommRing R] {d : ℕ}
    (σ : Fin d → (R →+* WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) {x : R} {N : ℤ}
    (hx : ∏ i, σ i x = (N : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p))) (hN : ¬ (p : ℤ) ∣ N) (i : Fin d) :
    IsUnit (σ i x) :=
  isUnit_of_dvd_unit (hx ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (int_cast_is_unit hN)

theorem eval_bivariate_map_zero_one {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : eval_bivariate (map f G) 0 1 = f (eval_bivariate G 0 1) := by
  rw [eval_bivariate, eval_bivariate, eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp

theorem bivariate_specialization_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : bivariate_specialization (map f G) = Polynomial.map f (bivariate_specialization G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [bivariate_specialization]
  | add a b ha hb =>
    simp only [bivariate_specialization] at ha hb ⊢
    rw [map_add, map_add, map_add, ha, hb, Polynomial.map_add]
  | mul_X a n ha =>
    simp only [bivariate_specialization] at ha ⊢
    rw [map_mul, map_mul, map_mul, ha, Polynomial.map_mul, map_X, aeval_X, aeval_X]
    congr 1
    fin_cases n <;> simp

end exists_witt_specialization

theorem witt_specialization_exists : exists_witt_specialization := by
  intro hR F _ _ p _ d q σ hσ G s₀ n₀ M Δ h_loc_24364 u w hq hG hΔ h_loc_9115 hp
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  simp only [hpr.dvd_mul, not_or] at hp
  obtain ⟨⟨⟨hs, hn⟩, hM⟩, hN⟩ := hp
  have h_loc_20653 : ∀ i, IsUnit (σ i Δ) := exists_witt_specialization.embedding_unit_of_prime_not_dvd σ (hσ Δ) hN
  have hlead : ∀ i, IsUnit (σ i (eval_bivariate G 0 1)) := fun i => by
    have h := h_loc_20653 i
    rw [hΔ, map_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have h_loc_20836 : ∀ i, IsUnit (σ i h_loc_24364) := fun i => by
    have h := h_loc_20653 i
    rw [hΔ, map_mul] at h
    exact isUnit_of_mul_isUnit_right h
  have hroots := fun i => hR p q (map (σ i) G) hq (hG.map _)
    (by rw [exists_witt_specialization.eval_bivariate_map_zero_one]; exact hlead i) (σ i h_loc_24364) (u.map (σ i)) (w.map (σ i)) (h_loc_20836 i)
    (by rw [exists_witt_specialization.bivariate_specialization_map, Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
      ← Polynomial.map_add, h_loc_9115, Polynomial.map_C])
  choose θ hθ h_loc_7428 using hroots
  refine ⟨⟨fun i => σ i (eval_bivariate G 0 1), θ, fun _ => ![(s₀ : WittVector p (PrimeLocalAnalysis.padic_matrix_set_transform p)), n₀, M], hlead, hθ,
    ?_⟩, fun i => ?_, fun i => rfl⟩
  · intro i c
    fin_cases c
    · exact exists_witt_specialization.int_cast_is_unit hs
    · exact exists_witt_specialization.int_cast_is_unit hn
    · exact exists_witt_specialization.int_cast_is_unit hM
  · rw [BlowupSequenceOpenCover.gram_form_eq_quadratic_of_sum]
    dsimp only
    rw [← exists_witt_specialization.eval_bivariate_map_zero_one]
    exact (h_loc_7428 i).symm

end w_arith.ridout_form_condition
