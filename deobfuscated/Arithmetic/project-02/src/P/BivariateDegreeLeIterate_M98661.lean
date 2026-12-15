module
public import P.ValuationComparisonOfLinearForms_M58130
public import P.WeightedSizeLe_M80595
public import P.ExistsAuxiliaryOfOrbitApproximation_M51258
import all P.ExistsAuxiliaryOfOrbitApproximation_M51258

@[expose] public section

noncomputable section

open Ari_102 has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module w_arith.scalar_extension_condition_1.prime_poly_ring w_arith.V.EffectiveForm_1
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {s : WeightedBasisData} {A : Type} [CommRing A] {u : BranchCoordinateData s A} {P : PrimitiveElementDerivationData A} {c c' : s.σ.Γ} {e : ℕ}
  {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ}
include hG

private theorem bivariate_degree_le_iterate {l : ℕ} {Q : A[X][Y]} (hQ : (weighted_degree_filtration_3 A).energy_gap_le_perturbed_norm_sq.size Q ≤ G^[l] b) :
    bivariate_degree Q ≤ G^[l + 2] b := by
  have h1 : Q.natDegree ≤ G^[l] b := (weighted_degree_filtration_3 A).map_pow_and_aeval_of_map_mul_right.minpoly_nat_degree_le_of_size hG hQ
  have h2 : (Q.support.sup fun k => (Q.coeff k).natDegree) ≤ G^[l + 1] b := Finset.sup_le fun k _ => by
    have := (weighted_degree_filtration_3 A).map_pow_and_aeval_of_map_mul_right.exp_bound_of_scale_separation hG hQ k
    rwa [weighted_size_eq_nat_degree] at this
  exact hG.lev_100 (i := l + 1) (hG.up h1 (by omega)) h2

theorem PrimitiveElementDerivationData.IsNormalizedClassScaling.exists_bounded_scaling_index (h : P.IsNormalizedClassScaling u c c' e) (he₀ : 0 < e) (he : e ≤ G^[i] b)
    (hs : s.UniformBasisBound (G^[i] b)) (hu : u.UniformBasisBound (weighted_degree_filtration_3 A) (G^[i] b)) (hP : P.UniformBasisBound (weighted_degree_filtration_3 A) (G^[i] b)) :
    ∃ k ≤ G^[i + 50] b, ∀ (p : ℕ) [Fact p.Prime] (j j' : chart_finite_index s.σ.g) (m : ℕ), j.1.1 * m + j'.1.1 = p + 1 →
      ∃ r ∈ witt_evaluation_submodule p (P.relation_generator_set u c e) (k * p), ∀ (x : WittCoordinatePoint p A) (C : BranchCoordinateAlgebra u x),
        C.padic_matrix_coefficient j j' m = r x := by
  classical
  set N : chart_finite_index s.σ.g → A[X][Y] := fun j => u.auxiliary_variable_polynomial_transform c (s.basis j) %ₘ u.exists_local_hypersurface_presentation c with hN
  have hE := hu.presentation_growth_bound hG hs c
  have h_loc_1758 : ∀ j, bivariate_degree (N j) ≤ G^[i + 20] b := fun j =>
    bivariate_degree_le_iterate hG ((weighted_degree_filtration_3 A).map_pow_and_aeval_of_map_mul_right.size_mod_by_monic_le hG (hu.auxiliary_transform_iterate_bound hG hs c (s.basis j)) hE)
  have h_le_3797 : bivariate_degree (u.exists_local_hypersurface_presentation c) ≤ G^[i + 20] b := hG.up (bivariate_degree_le_iterate hG hE) (by omega)
  have hnum : bivariate_degree P.num ≤ G^[i + 20] b := hG.up (bivariate_degree_le_iterate hG hP.num) (by omega)
  have hden : bivariate_degree P.den ≤ G^[i + 20] b := hG.up (bivariate_degree_le_iterate hG hP.den) (by omega)
  have hpc : bivariate_degree P.size_le_4 ≤ G^[i + 20] b := hG.up (bivariate_degree_le_iterate hG hP.size_le_4) (by omega)
  have hwc : bivariate_degree P.size_le_1 ≤ G^[i + 20] b :=
    hG.up (bivariate_degree_le_iterate hG hP.size_le_1) (by omega)
  have hn : P.n.natDegree ≤ G^[i + 20] b := by
    have := hP.poly
    rw [weighted_size_eq_nat_degree] at this
    exact hG.up this (by omega)
  have ha : P.a.natDegree ≤ G^[i + 20] b := by
    have := hP.inverse
    rw [weighted_size_eq_nat_degree] at this
    exact hG.up this (by omega)
  have hpn : (P.auxiliary_poly ^ e).natDegree ≤ G^[i + 20] b := by
    have := (weighted_degree_filtration_3 A).map_pow_and_aeval_of_map_mul_right.pow_le_span_bounded_monomials hG (hP.auxiliary_poly_size_le hG) (hG.up he (by omega))
    rw [weighted_size_eq_nat_degree] at this
    exact hG.up this (by omega)
  have exists_normalized_moment_derivative : 1 ≤ G^[i + 20] b := hG.one_le_log_norm_discr_sum
  have hk : 14 * (G^[i + 20] b * (G^[i + 20] b + 1) ^ 2) + 1 ≤ G^[i + 50] b := by
    have h1 : G^[i + 20] b + 1 ≤ G^[i + 21] b := hG.step_succ_le_step le_rfl
    have h2 : (G^[i + 20] b + 1) ^ 2 ≤ G^[i + 22] b := by
      rw [sq]
      exact hG.mat_101 h1 h1
    have h3 : G^[i + 20] b * (G^[i + 20] b + 1) ^ 2 ≤ G^[i + 23] b :=
      hG.mat_101 (i := i + 22) (hG.up le_rfl (by omega)) h2
    have h4 : 14 * (G^[i + 20] b * (G^[i + 20] b + 1) ^ 2) ≤ G^[i + 24] b :=
      hG.mat_101 (i := i + 23) (hG.exists_uniform_auxiliary_threshold (i := i + 21) (by norm_num)) h3
    exact hG.up (hG.step_succ_le_step h4) (by omega)
  generalize G^[i + 20] b = d at h_loc_1758 h_le_3797 hnum hden hpc hwc hn ha hpn exists_normalized_moment_derivative hk
  refine ⟨14 * (d * (d + 1) ^ 2) + 1, hk, fun p _ j j' m hm => ?_⟩
  set Z := P.relation_generator_set u c e with h_arg_7554
  by_cases eva_108 : IsEmpty (WittCoordinatePoint p A)
  · exact ⟨0, zero_mem _, fun x => eva_108.elim x⟩
  have : Nonempty (WittCoordinatePoint p A) := not_isEmpty_iff.1 eva_108
  obtain ⟨g, hg0, hg1, hgt⟩ := exists_witt_coordinate_point p A
  set Φ := prime_bifiltration p Z with hΦ
  have hZ2 : ∀ {Q : A[X][Y]}, specialization_set Q ⊆ specialization_set (u.exists_local_hypersurface_presentation c) ∪ specialization_set P.num ∪ specialization_set P.den ∪
      specialization_set P.size_le_4 ∪ specialization_set P.size_le_1 ∪ complex_coeff_set P.n ∪ complex_coeff_set P.a ∪
        complex_coeff_set (P.auxiliary_poly ^ e) ∪ ⋃ i, specialization_set (u.auxiliary_variable_polynomial_transform c (s.basis i) %ₘ u.exists_local_hypersurface_presentation c) → specialization_set Q ⊆ Z :=
    fun hQ => hQ.trans (Set.subset_insert _ _)
  have map_zeta_ratio : ∀ {q : A[X]}, complex_coeff_set q ⊆ specialization_set (u.exists_local_hypersurface_presentation c) ∪ specialization_set P.num ∪ specialization_set P.den ∪
      specialization_set P.size_le_4 ∪ specialization_set P.size_le_1 ∪ complex_coeff_set P.n ∪ complex_coeff_set P.a ∪
        complex_coeff_set (P.auxiliary_poly ^ e) ∪ ⋃ i, specialization_set (u.auxiliary_variable_polynomial_transform c (s.basis i) %ₘ u.exists_local_hypersurface_presentation c) → complex_coeff_set q ⊆ Z :=
    fun hQ => hQ.trans (Set.subset_insert _ _)
  have h_diff : ∀ a ∈ Z, constant_degree_atlas p a ∈ Φ.F d 0 := fun a ha => by
    rw [hΦ, witt_filtration_mem_iff]
    exact witt_evaluation_submodule_mono subset_rfl (by omega) (constant_mem_witt_submodule ha)
  have hZc : ∀ a ∈ Z, (prime_polynomial_eval.comp g) a ∈ Φ.F d 0 := fun a ha => by
    rw [RingHom.comp_apply, hg0]
    exact h_diff a ha
  have h_loc_4923 : ∀ a ∈ Z, g a ∈ (Φ.exists_surjective_witt_lift p).F d 0 := fun a ha => by
    refine RingBifiltration.mem_witt_filtration_iff_1.2 ⟨by rw [hg0]; exact h_diff a ha, ?_⟩
    rw [hg1, show ((p : ℤ) * d) = ((p * d : ℕ) : ℤ) by push_cast; ring, hΦ, witt_filtration_mem_iff]
    exact witt_evaluation_submodule_mono subset_rfl (by nlinarith) (cone_term_mem_witt_submodule ha)
  set D := P.map_bivariate_fraction u c e g with h_arg_1973
  have h_measurable_43 : D.G.Monic := (ValuativeRankOneBounds.local_presentation_monic u.core c).map _
  have hm' : D.m.Monic := (h.weighted_coeff.monic_of_monic_specializations.pow e).map _
  have hD : D.BifilteredPolynomialBounds Φ d := by
    refine ⟨bifiltered_bounds_map h_loc_4923 (hZ2 ?_) (by omega), bifiltered_bounds_map h_loc_4923 (hZ2 ?_) (by omega),
      bifiltered_bounds_map h_loc_4923 (hZ2 ?_) (by omega), bifiltered_bounds_of_constant hZc (map_zeta_ratio ?_) (by omega),
      bifiltered_bounds_of_constant hZc (map_zeta_ratio ?_) (by omega), bifiltered_bounds_of_constant hZc (map_zeta_ratio ?_) (by omega),
      bifiltered_bounds_map hZc (hZ2 ?_) (by omega)⟩ <;> intro a ha <;> simp only [Set.mem_union] <;> tauto
  have h_le_2509 : ∀ i, Φ.BifilteredPolynomialBounds d ((N i).map (mapRingHom (constant_degree_atlas p))) := fun i =>
    bifiltered_bounds_map h_diff (hZ2 fun a ha => Set.mem_union_right _ (Set.mem_iUnion.2 ⟨i, ha⟩)) (h_loc_1758 i)
  have hPb : Φ.BifilteredPolynomialBounds d (P.size_le_4.map (mapRingHom (constant_degree_atlas p))) :=
    bifiltered_bounds_map h_diff (hZ2 fun a ha => by simp only [Set.mem_union]; tauto) (by omega)
  set B := (P.branch_coordinate_polynomial u c j j' m (p + 1)).map (mapRingHom (constant_degree_atlas p)) with h_arg_4920
  have hB : B ∈ (Φ.energy_gap_le_perturbed_norm_sq d).F (m * (d * (d + 1) ^ 2) + d * (d + 1) ^ 2 + (p + 1) * (d * (d + 1) ^ 2)) 0 := by
    have h1 := (Φ.energy_gap_le_perturbed_norm_sq d).mul_mem ((Φ.energy_gap_le_perturbed_norm_sq d).mul_mem ((Φ.energy_gap_le_perturbed_norm_sq d).pow_mem_witt_evaluation_submodule (h_le_2509 j).mem_filtration_of_bifiltered_bounds m)
      (h_le_2509 j').mem_filtration_of_bifiltered_bounds) ((Φ.energy_gap_le_perturbed_norm_sq d).pow_mem_witt_evaluation_submodule hPb.mem_filtration_of_bifiltered_bounds (p + 1))
    rw [h_arg_4920, PrimitiveElementDerivationData.branch_coordinate_polynomial, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_pow]
    exact (Φ.energy_gap_le_perturbed_norm_sq d).mem_filtration_of_le h1 (le_of_eq (by push_cast; ring)) (by simp)
  have hr := BivariateFractionData.weighted_phase_mem hD h_measurable_43 hm' hB (p + 1)
  have hp2 := (Fact.out : p.Prime).two_le
  have h_le_4506 : 4 ≤ j.1.1 := (Finset.mem_Icc.1 j.1.2).1
  have h_le_8390 : 4 * m ≤ p + 1 := (Nat.mul_le_mul_right m h_le_4506).trans (by omega)
  have hmp : (m : ℤ) + p + 2 ≤ 4 * p := by omega
  have hD0 : (0 : ℤ) ≤ (d : ℤ) * ((d : ℤ) + 1) ^ 2 := by positivity
  have hr' : D.value_1 B (p + 1) ∈ Φ.F ((14 * (d * (d + 1) ^ 2) * p : ℕ) : ℤ) 1 := by
    refine Φ.mem_filtration_of_le hr ?_ le_rfl
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hmp hD0]
  rw [hΦ, witt_filtration_mem_iff] at hr'
  refine ⟨D.value_1 B (p + 1), witt_evaluation_submodule_mono subset_rfl (le_of_eq (by ring)) hr', fun x C => ?_⟩
  rw [h.mapped_polynomial_value_bound he₀ C hm]
  set ev := Pi.evalRingHom (fun _ : WittCoordinatePoint p A => PrimeLocalAnalysis.padic_matrix_set_transform p) x with exi_115
  have hz : ev.comp (prime_polynomial_eval.comp g) = prime_polynomial_eval.comp x.truncated_coefficient_matrix := by
    rw [x.eval_comp_truncated_matrix]
    refine RingHom.ext fun a => ?_
    simp [exi_115, hg0, WittCoordinatePoint.exists_surjective_residue_map_1, WittVector.constantCoeff_apply]
  have hgx : (map_cell_measure ev).comp g = x.truncated_coefficient_matrix := hgt x
  have hne_103 : D.map_cell_measure ev = P.map_bivariate_fraction u c e x.truncated_coefficient_matrix := by
    simp only [h_arg_1973, BivariateFractionData.map_cell_measure, PrimitiveElementDerivationData.map_bivariate_fraction, map_bivariate_prime_poly, Polynomial.map_map, mapRingHom_comp, hgx, hz]
  have h_loc_11024 : B.map (mapRingHom ev) = (P.branch_coordinate_polynomial u c j j' m (p + 1)).map (mapRingHom x.exists_surjective_residue_map_1) := by
    rw [h_arg_4920, Polynomial.map_map, mapRingHom_comp]
    rfl
  change _ = ev (D.value_1 B (p + 1))
  rw [BivariateFractionData.map_bivariate_value D h_measurable_43 hm' ev B (p + 1), hne_103, h_loc_11024]

end w_arith.scalar_extension_condition_1
