module
public import P.PointCoordinateSpecialization_M90329
public import P.BifilteredPolynomialBounds_M40888

@[expose] public section

noncomputable section

open Ari_102 has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module w_arith.scalar_extension_condition_1.prime_poly_ring
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {s : WeightedBasisData} {A : Type} [CommRing A] {b : BranchCoordinateData s A} {P : PrimitiveElementDerivationData A} {c c' : s.σ.Γ} {e : ℕ}

private def bivariate_degree (Q : A[X][Y]) : ℕ := Q.natDegree + Q.support.sup fun j => (Q.coeff j).natDegree

private theorem nat_degree_le_bivariate_degree (Q : A[X][Y]) : Q.natDegree ≤ bivariate_degree Q := Nat.le_add_right _ _

private theorem coeff_nat_degree_le_bivariate_degree (Q : A[X][Y]) (j : ℕ) : (Q.coeff j).natDegree ≤ bivariate_degree Q := by
  by_cases hj : j ∈ Q.support
  · exact (Finset.le_sup (f := fun j => (Q.coeff j).natDegree) hj).trans (Nat.le_add_left _ _)
  · rw [Polynomial.notMem_support_iff.1 hj, natDegree_zero]
    exact Nat.zero_le _

private theorem bifiltered_bounds_map {T : Type} [CommRing T] {Φ : RingBifiltration T} {d : ℕ} {Z : Set A} {f : A →+* T}
    (hf : ∀ a ∈ Z, f a ∈ Φ.F d 0) {Q : A[X][Y]} (hQ : specialization_set Q ⊆ Z) (hd : bivariate_degree Q ≤ d) :
    Φ.BifilteredPolynomialBounds d (Q.map (mapRingHom f)) := by
  refine ⟨natDegree_map_le.trans ((nat_degree_le_bivariate_degree Q).trans hd), fun j => ⟨?_, fun i => ?_⟩⟩
  · rw [coeff_map, coe_mapRingHom]
    exact natDegree_map_le.trans ((coeff_nat_degree_le_bivariate_degree Q j).trans hd)
  · rw [coeff_map, coe_mapRingHom, coeff_map]
    exact hf _ (hQ ⟨(i, j), rfl⟩)

private theorem bifiltered_bounds_of_constant {T : Type} [CommRing T] {Φ : RingBifiltration T} {d : ℕ} {Z : Set A} {f : A →+* T}
    (hf : ∀ a ∈ Z, f a ∈ Φ.F d 0) {q : A[X]} (hq : complex_coeff_set q ⊆ Z) (hd : q.natDegree ≤ d) :
    Φ.BifilteredPolynomialBounds d (C (q.map f)) :=
  RingBifiltration.bifiltered_bounds_constant (natDegree_map_le.trans hd) fun i => by
    rw [coeff_map]
    exact hf _ (hq ⟨i, rfl⟩)

theorem PrimitiveElementDerivationData.IsNormalizedClassScaling.exists_auxiliary_of_orbit_approximation (h : P.IsNormalizedClassScaling b c c' e) (he : 0 < e) :
    ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (i j : chart_finite_index s.σ.g) (m : ℕ), i.1.1 * m + j.1.1 = p + 1 →
      ∃ r ∈ witt_evaluation_submodule p (P.relation_generator_set b c e) (k * p), ∀ (x : WittCoordinatePoint p A) (C : BranchCoordinateAlgebra b x),
        C.padic_matrix_coefficient i j m = r x := by
  classical
  set N : chart_finite_index s.σ.g → A[X][Y] := fun i => b.auxiliary_variable_polynomial_transform c (s.basis i) %ₘ b.exists_local_hypersurface_presentation c with hN
  set d : ℕ := 1 + bivariate_degree (b.exists_local_hypersurface_presentation c) + bivariate_degree P.num + bivariate_degree P.den + bivariate_degree P.size_le_4 +
    bivariate_degree P.size_le_1 + P.n.natDegree + (P.auxiliary_poly ^ e).natDegree + P.a.natDegree +
      ∑ i, bivariate_degree (N i) with hd
  have h_loc_1758 : ∀ i, bivariate_degree (N i) ≤ d := fun i => by
    have := Finset.single_le_sum (f := fun i => bivariate_degree (N i)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have exists_normalized_moment_derivative : 1 ≤ d := by omega
  clear_value d
  refine ⟨14 * (d * (d + 1) ^ 2) + 1, fun p _ i j m hm => ?_⟩
  set Z := P.relation_generator_set b c e with h_arg_7554
  by_cases eva_108 : IsEmpty (WittCoordinatePoint p A)
  · exact ⟨0, zero_mem _, fun x => eva_108.elim x⟩
  have : Nonempty (WittCoordinatePoint p A) := not_isEmpty_iff.1 eva_108
  obtain ⟨g, hg0, hg1, hgt⟩ := exists_witt_coordinate_point p A
  set Φ := prime_bifiltration p Z with hΦ
  have hZ2 : ∀ {Q : A[X][Y]}, specialization_set Q ⊆ specialization_set (b.exists_local_hypersurface_presentation c) ∪ specialization_set P.num ∪ specialization_set P.den ∪
      specialization_set P.size_le_4 ∪ specialization_set P.size_le_1 ∪ complex_coeff_set P.n ∪ complex_coeff_set P.a ∪
        complex_coeff_set (P.auxiliary_poly ^ e) ∪ ⋃ i, specialization_set (b.auxiliary_variable_polynomial_transform c (s.basis i) %ₘ b.exists_local_hypersurface_presentation c) → specialization_set Q ⊆ Z :=
    fun hQ => hQ.trans (Set.subset_insert _ _)
  have map_zeta_ratio : ∀ {q : A[X]}, complex_coeff_set q ⊆ specialization_set (b.exists_local_hypersurface_presentation c) ∪ specialization_set P.num ∪ specialization_set P.den ∪
      specialization_set P.size_le_4 ∪ specialization_set P.size_le_1 ∪ complex_coeff_set P.n ∪ complex_coeff_set P.a ∪
        complex_coeff_set (P.auxiliary_poly ^ e) ∪ ⋃ i, specialization_set (b.auxiliary_variable_polynomial_transform c (s.basis i) %ₘ b.exists_local_hypersurface_presentation c) → complex_coeff_set q ⊆ Z :=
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
  set D := P.map_bivariate_fraction b c e g with h_arg_1973
  have hG : D.G.Monic := (ValuativeRankOneBounds.local_presentation_monic b.core c).map _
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
  set B := (P.branch_coordinate_polynomial b c i j m (p + 1)).map (mapRingHom (constant_degree_atlas p)) with h_arg_4920
  have hB : B ∈ (Φ.energy_gap_le_perturbed_norm_sq d).F (m * (d * (d + 1) ^ 2) + d * (d + 1) ^ 2 + (p + 1) * (d * (d + 1) ^ 2)) 0 := by
    have h1 := (Φ.energy_gap_le_perturbed_norm_sq d).mul_mem ((Φ.energy_gap_le_perturbed_norm_sq d).mul_mem ((Φ.energy_gap_le_perturbed_norm_sq d).pow_mem_witt_evaluation_submodule (h_le_2509 i).mem_filtration_of_bifiltered_bounds m)
      (h_le_2509 j).mem_filtration_of_bifiltered_bounds) ((Φ.energy_gap_le_perturbed_norm_sq d).pow_mem_witt_evaluation_submodule hPb.mem_filtration_of_bifiltered_bounds (p + 1))
    rw [h_arg_4920, PrimitiveElementDerivationData.branch_coordinate_polynomial, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_pow]
    exact (Φ.energy_gap_le_perturbed_norm_sq d).mem_filtration_of_le h1 (le_of_eq (by push_cast; ring)) (by simp)
  have hr := BivariateFractionData.weighted_phase_mem hD hG hm' hB (p + 1)
  have hp2 := (Fact.out : p.Prime).two_le
  have h_le_4506 : 4 ≤ i.1.1 := (Finset.mem_Icc.1 i.1.2).1
  have h_le_8390 : 4 * m ≤ p + 1 := (Nat.mul_le_mul_right m h_le_4506).trans (by omega)
  have hmp : (m : ℤ) + p + 2 ≤ 4 * p := by omega
  have hD0 : (0 : ℤ) ≤ (d : ℤ) * ((d : ℤ) + 1) ^ 2 := by positivity
  have hr' : D.value_1 B (p + 1) ∈ Φ.F ((14 * (d * (d + 1) ^ 2) * p : ℕ) : ℤ) 1 := by
    refine Φ.mem_filtration_of_le hr ?_ le_rfl
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hmp hD0]
  rw [hΦ, witt_filtration_mem_iff] at hr'
  refine ⟨D.value_1 B (p + 1), witt_evaluation_submodule_mono subset_rfl (le_of_eq (by ring)) hr', fun x C => ?_⟩
  rw [h.mapped_polynomial_value_bound he C hm]
  set ev := Pi.evalRingHom (fun _ : WittCoordinatePoint p A => PrimeLocalAnalysis.padic_matrix_set_transform p) x with exi_115
  have hz : ev.comp (prime_polynomial_eval.comp g) = prime_polynomial_eval.comp x.truncated_coefficient_matrix := by
    rw [x.eval_comp_truncated_matrix]
    refine RingHom.ext fun a => ?_
    simp [exi_115, hg0, WittCoordinatePoint.exists_surjective_residue_map_1, WittVector.constantCoeff_apply]
  have hgx : (map_cell_measure ev).comp g = x.truncated_coefficient_matrix := hgt x
  have hne_103 : D.map_cell_measure ev = P.map_bivariate_fraction b c e x.truncated_coefficient_matrix := by
    simp only [h_arg_1973, BivariateFractionData.map_cell_measure, PrimitiveElementDerivationData.map_bivariate_fraction, map_bivariate_prime_poly, Polynomial.map_map, mapRingHom_comp, hgx, hz]
  have h_loc_11024 : B.map (mapRingHom ev) = (P.branch_coordinate_polynomial b c i j m (p + 1)).map (mapRingHom x.exists_surjective_residue_map_1) := by
    rw [h_arg_4920, Polynomial.map_map, mapRingHom_comp]
    rfl
  change _ = ev (D.value_1 B (p + 1))
  rw [BivariateFractionData.map_bivariate_value D hG hm' ev B (p + 1), hne_103, h_loc_11024]

end w_arith.scalar_extension_condition_1
