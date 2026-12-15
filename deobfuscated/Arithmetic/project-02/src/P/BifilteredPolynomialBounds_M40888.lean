module
public import P.Value_M75674
public import P.EnergyGapLePerturbedNormSq_M02317

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1
open Polynomial prime_poly_ring
open scoped Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {T : Type} [CommRing T] [CharP T p] {Φ : RingBifiltration T} {d : ℕ}

theorem rational_substitution_mem_filtration {G num den : (prime_poly_ring p T)[X][Y]} (hG : (Φ.exists_surjective_witt_lift p).BifilteredPolynomialBounds d G)
    (hnum : (Φ.exists_surjective_witt_lift p).BifilteredPolynomialBounds d num) (hden : (Φ.exists_surjective_witt_lift p).BifilteredPolynomialBounds d den) :
    rational_substitution_poly G num den ∈ (Φ.energy_gap_le_perturbed_norm_sq d).F (3 * p * (d * (d + 1) ^ 2)) 1 := by
  have h_loc_10644 : ∀ {Q : (prime_poly_ring p T)[X][Y]}, (Φ.exists_surjective_witt_lift p).BifilteredPolynomialBounds d Q →
      polynomial_condition_of_prime_lift Q ^ p ∈ (Φ.energy_gap_le_perturbed_norm_sq d).F (p * (d * (d + 1) ^ 2)) 0 := fun h =>
    (Φ.energy_gap_le_perturbed_norm_sq d).mem_filtration_of_le ((Φ.energy_gap_le_perturbed_norm_sq d).pow_mem_witt_evaluation_submodule h.polynomial_condition_of_prime_lift.mem_filtration_of_bifiltered_bounds p) le_rfl (by simp)
  have has_deriv_at_radial_eval : ∀ {Q : (prime_poly_ring p T)[X][Y]}, (Φ.exists_surjective_witt_lift p).BifilteredPolynomialBounds d Q →
      derivative (polynomial_condition_of_prime_lift Q) ^ p ∈ (Φ.energy_gap_le_perturbed_norm_sq d).F (p * (d * (d + 1) ^ 2)) 0 := fun h =>
    (Φ.energy_gap_le_perturbed_norm_sq d).mem_filtration_of_le ((Φ.energy_gap_le_perturbed_norm_sq d).pow_mem_witt_evaluation_submodule (RingBifiltration.derivative_mem_bifiltration h.polynomial_condition_of_prime_lift.mem_filtration_of_bifiltered_bounds) p) le_rfl
      (by simp)
  have h_loc_20176 : ∀ {Q : (prime_poly_ring p T)[X][Y]}, (Φ.exists_surjective_witt_lift p).BifilteredPolynomialBounds d Q →
      prime_polynomial_transform G Q ∈ (Φ.energy_gap_le_perturbed_norm_sq d).F (2 * p * (d * (d + 1) ^ 2)) 1 := fun h => by
    unfold prime_polynomial_transform
    refine sub_mem ?_ ?_
    · exact (Φ.energy_gap_le_perturbed_norm_sq d).mem_filtration_of_le ((Φ.energy_gap_le_perturbed_norm_sq d).mul_mem (has_deriv_at_radial_eval hG) (RingBifiltration.witt_residue_mem_bifiltration h.mem_filtration_of_bifiltered_bounds))
        (le_of_eq (by ring)) le_rfl
    · exact (Φ.energy_gap_le_perturbed_norm_sq d).mem_filtration_of_le ((Φ.energy_gap_le_perturbed_norm_sq d).mul_mem (has_deriv_at_radial_eval h) (RingBifiltration.witt_residue_mem_bifiltration hG.mem_filtration_of_bifiltered_bounds))
        (le_of_eq (by ring)) le_rfl
  unfold rational_substitution_poly
  refine sub_mem ?_ ?_
  · exact (Φ.energy_gap_le_perturbed_norm_sq d).mem_filtration_of_le ((Φ.energy_gap_le_perturbed_norm_sq d).mul_mem (h_loc_20176 hnum) (h_loc_10644 hden)) (le_of_eq (by ring)) le_rfl
  · exact (Φ.energy_gap_le_perturbed_norm_sq d).mem_filtration_of_le ((Φ.energy_gap_le_perturbed_norm_sq d).mul_mem (h_loc_20176 hden) (h_loc_10644 hnum)) (le_of_eq (by ring)) le_rfl

structure BivariateFractionData.BifilteredPolynomialBounds (D : BivariateFractionData p T) (Φ : RingBifiltration T) (d : ℕ) : Prop where
  G : (Φ.exists_surjective_witt_lift p).BifilteredPolynomialBounds d D.G
  num : (Φ.exists_surjective_witt_lift p).BifilteredPolynomialBounds d D.num
  den : (Φ.exists_surjective_witt_lift p).BifilteredPolynomialBounds d D.den
  n : Φ.BifilteredPolynomialBounds d (C D.n)
  m : Φ.BifilteredPolynomialBounds d (C D.m)
  a : Φ.BifilteredPolynomialBounds d (C D.a)
  U : Φ.BifilteredPolynomialBounds d D.U

theorem BivariateFractionData.weighted_phase_mem {D : BivariateFractionData p T} (hD : D.BifilteredPolynomialBounds Φ d) (hG : D.G.Monic) (hm : D.m.Monic) {c : ℤ}
    {B : T[X][Y]} (hB : B ∈ (Φ.energy_gap_le_perturbed_norm_sq d).F c 0) (r : ℕ) :
    D.value_1 B r ∈ Φ.F (c + 10 * p * (d * (d + 1) ^ 2)) 1 := by
  have hp : (1 : ℤ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
  have hD0 : (0 : ℤ) ≤ (d : ℤ) * ((d : ℤ) + 1) ^ 2 := by positivity
  have h_le_4404 : ((2 * p - r : ℕ) : ℤ) ≤ 2 * p := by omega
  have h_mem_2016 := hD.G.polynomial_condition_of_prime_lift
  have hC : (C (D.a ^ (3 * p) * D.n ^ (2 * p - r)) : T[X][Y]) = C D.a ^ (3 * p) * C D.n ^ (2 * p - r) := by
    rw [map_mul, map_pow, map_pow]
  have hM : D.exists_cleared_numerator B r * derivative (polynomial_condition_of_prime_lift D.G) ∈ (Φ.energy_gap_le_perturbed_norm_sq d).F (c + 10 * p * (d * (d + 1) ^ 2)) 1 := by
    have h := (Φ.energy_gap_le_perturbed_norm_sq d).mul_mem ((Φ.energy_gap_le_perturbed_norm_sq d).mul_mem ((Φ.energy_gap_le_perturbed_norm_sq d).mul_mem
      ((Φ.energy_gap_le_perturbed_norm_sq d).mul_mem hB (rational_substitution_mem_filtration hD.G hD.num hD.den)) ((Φ.energy_gap_le_perturbed_norm_sq d).pow_mem_witt_evaluation_submodule hD.U.mem_filtration_of_bifiltered_bounds p))
      ((Φ.energy_gap_le_perturbed_norm_sq d).mul_mem ((Φ.energy_gap_le_perturbed_norm_sq d).pow_mem_witt_evaluation_submodule hD.a.mem_filtration_of_bifiltered_bounds (3 * p))
        ((Φ.energy_gap_le_perturbed_norm_sq d).pow_mem_witt_evaluation_submodule hD.n.mem_filtration_of_bifiltered_bounds (2 * p - r)))) (RingBifiltration.derivative_mem_bifiltration h_mem_2016.mem_filtration_of_bifiltered_bounds)
    rw [BivariateFractionData.exists_cleared_numerator, hC]
    refine (Φ.energy_gap_le_perturbed_norm_sq d).mem_filtration_of_le h ?_ (by simp)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h_le_4404 hD0, mul_le_mul_of_nonneg_right hp hD0]
  have h_loc_874 := h_mem_2016.mod_monic_mem_filtration (monic_prime_lift hG) hM
  have h_loc_16179 := (Φ.polynomial_bifiltration d).coeff_mem_bifiltration h_loc_874 ((polynomial_condition_of_prime_lift D.G).natDegree - 1)
  obtain ⟨-, parabolic_automorphism_and_mul_inv⟩ := hD.m
  have definable_is_homogeneous : D.m ∈ (Φ.polynomial_bifiltration d).F (d * D.m.natDegree) 0 :=
    Φ.monic_mem_bifiltration_of_coeff d hm fun i _ => by simpa using (parabolic_automorphism_and_mul_inv 0).2 i
  have hmp : D.m ^ p ∈ (Φ.polynomial_bifiltration d).F (d * (D.m ^ p).natDegree) 0 := by
    rw [hm.natDegree_pow]
    exact (Φ.polynomial_bifiltration d).mem_filtration_of_le ((Φ.polynomial_bifiltration d).pow_mem_witt_evaluation_submodule definable_is_homogeneous p) (le_of_eq (by push_cast; ring)) (by simp)
  exact Φ.coeff_mem_bifiltration (Φ.mod_by_monic_mem_bifiltration (hm.pow p) hmp h_loc_16179) _

end w_arith.scalar_extension_condition_1
