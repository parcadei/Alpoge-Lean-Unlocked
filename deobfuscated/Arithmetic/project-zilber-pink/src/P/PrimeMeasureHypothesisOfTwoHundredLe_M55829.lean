module

public import P.OneLeHeight_M51952
public import P.BoundOfDisjointPrimeSupports_M10547
public import P.LogNatTripleMulNonneg_M47444

@[expose] public section

noncomputable section
namespace com_125.EquivariantRadialContraction
open Ari_102 Ari_102.DenseRationalPlaceSystem

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A)

theorem log_weight_nonneg (R : ℕ) : 0 ≤ (R : ℝ) ^ 2 * Real.log (2 * R) := by
  apply mul_nonneg (by positivity)
  have h : (2 * (R : ℝ)) = ((2 * R : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

theorem prime_measure_hypothesis_of_two_hundred_le {C : ℝ} (hC : 200 ≤ C) : d.prime_measure_hypothesis_1 C := by
  intro k E p ν 𝔓 hc hp hd hν
  have hm : 200 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) ^ 2 * Real.log (2 * E.arithmetic_compatibility_of_three_comparisons) ≤ C * E.arithmetic_compatibility_of_three_comparisons ^ 2 * Real.log (2 * E.arithmetic_compatibility_of_three_comparisons) := by
    have := log_weight_nonneg E.arithmetic_compatibility_of_three_comparisons
    nlinarith
  refine ⟨?_, fun v₀ hv₀ hlt => ?_⟩
  · have h := PrimeMatrixConstructions.bound_of_disjoint_prime_supports d E ν hc hp hd hν (fun _ => 0)
      (fun j hj => PrimeMatrixConstructions.filtration_step_estimate d E hc hp hj)
    simp only [Finset.sum_const_zero, add_zero] at h
    unfold finite_prime_weight_1
    linarith
  · have h := PrimeMatrixConstructions.bound_of_disjoint_prime_supports d E ν hc hp hd hν
      (fun j => d.finite_support_mul_log_norm (odd_block_subobject (E.z v₀) (E.R v₀)) (rational_row_matrix (p.2 / p.1) (E.R v₀))
          ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)) -
        Fin_101.eta_100 ((E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin p)).step (E.arithmetic_compatibility_of_three_comparisons - j)) * (E.R v₀ * Real.log |((p.2 / p.1 : ℚ) : ℝ)|))
      (fun j hj => PrimeMatrixConstructions.row_height_bound d E hp hv₀ hlt hj)
    have hs := PrimeMatrixConstructions.step_log_estimate d (PrimeMatrixConstructions.integral_filtration_at_infty E hp) (E.z v₀) (E.R v₀) (p.2 / p.1)
    rw [hs] at h
    unfold finite_prime_weight_1
    nlinarith

end com_125.EquivariantRadialContraction
