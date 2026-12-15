import P.NonnegOfInvariantApproximation_M74363
import P.FgAdjoinAndIsTranscendenceBasis_M04365
import P.MapNormAdjoinRoot_M33800

noncomputable section
namespace w_arith.IntegralPoints_1
open NumberField Polynomial number_field_polynomial_hypothesis_2

namespace degree_and_coeff_height_bound

theorem resultant_eq_aeval_homogeneous_resultant {R : Type} [CommRing R] [Nontrivial R] {a N : ℕ} {G H : R[X][X]} (hG : ValuativeRankOneBounds a N G)
    (hH : H.natDegree ≤ N) (hc : ∀ i, (H.coeff i).natDegree ≤ a * (N - i)) :
    isi_100 G H = MvPolynomial.aeval ![(1 : R[X]), (X : R[X])] (D.bivariate_resultant_1 (number_field_polynomial_hypothesis_2.exists_homogeneous_substitution a N G) (number_field_polynomial_hypothesis_2.exists_homogeneous_substitution a N H)) := by
  have h := D.map_norm_adjoin_root_1 (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])]).toRingHom (weighted_monic_of_rank_one_bounds hG).monic
    (number_field_polynomial_hypothesis_2.exists_homogeneous_substitution a N H)
  have h_loc_16674 : (number_field_polynomial_hypothesis_2.exists_homogeneous_substitution a N G).map (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])]).toRingHom = G :=
    to_iterated_homogeneous_substitution hG.deg.le hG.wt
  have scaled_pairing_coeff_square_bound : (number_field_polynomial_hypothesis_2.exists_homogeneous_substitution a N H).map (MvPolynomial.aeval ![(1 : R[X]), (X : R[X])]).toRingHom = H := to_iterated_homogeneous_substitution hH hc
  rw [h_loc_16674, scaled_pairing_coeff_square_bound] at h
  exact h.symm

theorem homogeneous_resultant_substitution {F : Type} [Field F] [NumberField F] {a N : ℕ} {G : (𝓞 F)[X][X]} (hG : ValuativeRankOneBounds a N G)
    (H : (𝓞 F)[X][X]) : (D.bivariate_resultant_1 (number_field_polynomial_hypothesis_2.exists_homogeneous_substitution a N G) (number_field_polynomial_hypothesis_2.exists_homogeneous_substitution a N H)).IsHomogeneous (a * N ^ 2) := by
  have hinj : Function.Injective (algebraMap (𝓞 F) F) := FaithfulSMul.algebraMap_injective (𝓞 F) F
  have is_unit_of_matrix_base_change := D.map_norm_adjoin_root_1 (MvPolynomial.map (algebraMap (𝓞 F) F)) (weighted_monic_of_rank_one_bounds hG).monic (number_field_polynomial_hypothesis_2.exists_homogeneous_substitution a N H)
  rw [eval_homogenization_eq_scaled_aeval_1, eval_homogenization_eq_scaled_aeval_1] at is_unit_of_matrix_base_change
  have h_loc_23403 := weighted_monic_of_rank_one_bounds (hG.map (algebraMap (𝓞 F) F))
  have hres := D.residue_specialization_homogeneous (w := a * N) (⟨h_loc_23403.monic, h_loc_23403.deg, h_loc_23403.hom⟩ : D.CommonFormallyEtaleHypersurfaceChart a N _)
    (H := number_field_polynomial_hypothesis_2.exists_homogeneous_substitution a N (H.map (mapRingHom (algebraMap (𝓞 F) F))))
    (fun i => by rw [← mul_tsub]; exact homogeneous_substitution_coeff_1 a N _ i)
    (fun i hi => by
      rw [coeff_paired_exponent]
      split_ifs with nonnegative_scale_3
      · exact absurd (Nat.mul_le_mul_left a nonnegative_scale_3) (Nat.not_le.mpr hi)
      · rfl)
  rw [show a * N ^ 2 = N * (a * N) by ring]
  intro m hm
  apply hres
  have h2 : (MvPolynomial.map (algebraMap (𝓞 F) F) (D.bivariate_resultant_1 (number_field_polynomial_hypothesis_2.exists_homogeneous_substitution a N G) (number_field_polynomial_hypothesis_2.exists_homogeneous_substitution a N H))).coeff m ≠ 0 := by
    rw [MvPolynomial.coeff_map]
    exact (map_ne_zero_iff _ hinj).mpr hm
  rw [D.bivariate_resultant_1, is_unit_of_matrix_base_change] at h2
  exact h2

def resultant_degree_bound (a N _d : ℕ) : ℕ := 2 * (N + 1) ^ 2 * (a * N + N + 1)

theorem polynomial_bound_le_coordinate_bound_pow {a N d : ℕ} (ha : 1 ≤ a) (hN : 2 ≤ N) :
    (resultant_degree_bound a N d : ℝ) ≤ exists_valuation_adapted_coordinates a N 1 ^ 4 := by
  have hw : 1 ≤ a * N ^ 2 := Nat.mul_pos (by omega) (pow_pos (by omega) 2)
  have hNN : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
  have h_le_1960 : N ≤ a * N ^ 2 := hNN.trans (Nat.le_mul_of_pos_left _ (by omega))
  have haN : a * N ≤ a * N ^ 2 := Nat.mul_le_mul_left a hNN
  have h : resultant_degree_bound a N d ≤ (30 * a * N ^ 2 * 1) ^ 4 := by
    calc resultant_degree_bound a N d = 2 * (N + 1) ^ 2 * (a * N + N + 1) := rfl
      _ ≤ 2 * (2 * (a * N ^ 2)) ^ 2 * (3 * (a * N ^ 2)) := by
          gcongr <;> linarith
      _ = 24 * (a * N ^ 2) ^ 3 := by ring
      _ ≤ 30 ^ 4 * (a * N ^ 2) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_right hw (by norm_num))
      _ = (30 * a * N ^ 2 * 1) ^ 4 := by ring
  unfold exists_valuation_adapted_coordinates
  exact_mod_cast h

end degree_and_coeff_height_bound

open degree_and_coeff_height_bound in
theorem degree_and_coeff_height_bound_of_estimate (hres : D.ternary_growth_condition resultant_degree_bound) : degree_and_coeff_height_bound := by
  intro a N F _ _ rational_matrix_algebra_extension_condition H Λ ha hN h_ne_zero_631 hH hc h_lt_646 h_lt_921
  have hΛ : 0 ≤ Λ := h_lt_646.nonneg_of_invariant_approximation
  have hP := homogeneous_resultant_substitution h_ne_zero_631 H
  have hcoeff : ∀ j, (isi_100 rational_matrix_algebra_extension_condition H).coeff j = (D.bivariate_resultant_1 (number_field_polynomial_hypothesis_2.exists_homogeneous_substitution a N rational_matrix_algebra_extension_condition) (number_field_polynomial_hypothesis_2.exists_homogeneous_substitution a N H)).coeff
      (Finsupp.single 0 (a * N ^ 2 - j) + Finsupp.single 1 j) := fun j => by
    rw [resultant_eq_aeval_homogeneous_resultant h_ne_zero_631 hH hc]
    exact coeff_aeval_one_x_of_homogeneous hP j
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_, fun j => ?_⟩
  · rw [hcoeff]
    by_contra eva_108
    have hw := hP eva_108
    rw [w_arith.D.weight_one_fin_two_2] at hw
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hw
    generalize a * N ^ 2 = t at hw hj
    simp at hw
    omega
  · rw [hcoeff]
    have hs := hres a N (Module.finrank ℚ F) F rfl (number_field_polynomial_hypothesis_2.exists_homogeneous_substitution a N rational_matrix_algebra_extension_condition) (number_field_polynomial_hypothesis_2.exists_homogeneous_substitution a N H) Λ hΛ
      (weighted_monic_of_rank_one_bounds h_ne_zero_631) (homogeneous_substitution_degree_le a N H)
      (fun i => (homogeneous_substitution_coeff_1 a N H i).totalDegree_le.trans (Nat.mul_le_mul_left a (Nat.sub_le N i)))
      (h_lt_646.exists_homogeneous_substitution a N) (h_lt_921.exists_homogeneous_substitution a N) (Finsupp.single 0 (a * N ^ 2 - j) + Finsupp.single 1 j)
    exact le_trans (b := (resultant_degree_bound a N (Module.finrank ℚ F) : ℝ) * (1 + Λ)) hs
      (mul_le_mul_of_nonneg_right (polynomial_bound_le_coordinate_bound_pow ha hN) (by linarith))

end w_arith.IntegralPoints_1
