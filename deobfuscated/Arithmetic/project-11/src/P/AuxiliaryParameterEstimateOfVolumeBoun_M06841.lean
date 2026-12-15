import P.Kappa26_M04381

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
open w_arith w_arith.Roth_1 w_arith.Roth_1.Subspace_1

theorem auxiliary_parameter_estimate_of_volume_bound {N q d t : ℕ} {S E h_arg_1102 h_arg_13991 x J : ℝ} (hN : 2 ≤ N) (hd : 1 ≤ d) (blo_104 : 0 < J)
    (hvol : S * J - E ≤ -((d : ℝ) * J / ((t : ℝ) + 1)))
    (hψ : ((d : ℝ) * (2 * kappa11_1 N q d t * lie_derivation_defects N q d t + kappa11_1 N q d t) - kappa9_1 N q t * S - d * N * kappa8_1 N
        q - d) * J ≤ h_arg_1102)
    (hu : kappa9_1 N q t * E - kappa9_1 N q t * d * J / (4 * ((t : ℝ) + 1)) - 6 * d * N * kappa8_1 N q * J ≤ h_arg_13991)
    (hx : h_arg_1102 + h_arg_13991 ≤ x) :
    ((d : ℝ) * (2 * kappa11_1 N q d t * lie_derivation_defects N q d t + kappa11_1 N q d t + 1) + 1) * J ≤ x := by
  have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hl : (kappa9_1 N q t : ℝ) = 16 * N * kappa8_1 N q * ((t : ℝ) + 1) := by
    simp only [kappa9_1]; push_cast; ring
  have h_le_7763 : (1 : ℝ) ≤ kappa8_1 N q := by
    have : 0 < kappa8_1 N q := by unfold kappa8_1; positivity
    exact_mod_cast this
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h1 : (kappa9_1 N q t : ℝ) * (S * J + d * J / ((t : ℝ) + 1)) ≤ kappa9_1 N q t * E :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : (kappa9_1 N q t : ℝ) * (d * J / ((t : ℝ) + 1)) = 16 * N * kappa8_1 N q * d * J := by
    rw [hl]; field_simp
  have h3 : (kappa9_1 N q t : ℝ) * d * J / (4 * ((t : ℝ) + 1)) = 4 * N * kappa8_1 N q * d * J := by
    rw [hl]; field_simp; ring
  have h_mem_1729 : (2 : ℝ) ≤ N * kappa8_1 N q := by nlinarith
  have h4 : 2 * ((d : ℝ) * J) ≤ (N * kappa8_1 N q) * ((d : ℝ) * J) :=
    mul_le_mul_of_nonneg_right h_mem_1729 (by positivity)
  have h5 : J ≤ (d : ℝ) * J := by nlinarith
  nlinarith [h1, h2, h3, h4, h5]

theorem packing_bound_condition_holds : fueter_polya_reduction_hypothesis := by
  intro N q d t u S E h_arg_1102 h_arg_13991 x J hN hd blo_104 hvol hψ hu hx
  have hlo_102 := auxiliary_parameter_estimate_of_volume_bound hN hd blo_104 hvol hψ hu hx
  have hT : (1 : ℝ) ≤ packing_degree_bound_1 N q d t := by
    have : 0 < packing_degree_bound_1 N q d t := by unfold packing_degree_bound_1; positivity
    exact_mod_cast this
  have hK : (1 : ℝ) ≤ self_pairing_eq_one_of_not_isomorphic N q d t u := by
    have : 0 < self_pairing_eq_one_of_not_isomorphic N q d t u := by unfold self_pairing_eq_one_of_not_isomorphic; positivity
    exact_mod_cast this
  have hxJ : (d : ℝ) * (2 * kappa11_1 N q d t * lie_derivation_defects N q d t + kappa11_1 N q d t + 1) + 1 ≤ x / J := by
    rw [le_div_iff₀ blo_104]; exact hlo_102
  have val_151 : 1 / (self_pairing_eq_one_of_not_isomorphic N q d t u : ℝ) ≤ 1 := by
    rw [div_le_one (by linarith)]; exact hK
  have hm := mul_le_mul_of_nonneg_left hxJ (by linarith : (0 : ℝ) ≤ packing_degree_bound_1 N q d t)
  refine ⟨by simp only [recursive_packing_degree_estimate]; positivity, ?_⟩
  simp only [recursive_packing_degree_estimate, iterated_packing_bound]
  nlinarith [hm, val_151, hT]

end ExplicitBounds_1.EffectiveSubspace_1.IntegerPolynomialMaps
