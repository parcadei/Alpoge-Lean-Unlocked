module
public import P.ValuationComparisonOfLinearForms_M58130
public import P.ExistsPrimeLeOfDerivativeDetNotMem_M00009
public import P.MonicRelationFromPointwiseBounds_M06574

@[expose] public section

noncomputable section

open w_arith.V.EffectiveForm_1 Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

private theorem degree_condition_pow {T : Type} [CommRing T] {n : ℕ} {q : T[X]} (h : coeff_eq_one_and_nat_degree_le n q) (e : ℕ) :
    coeff_eq_one_and_nat_degree_le (n * e) (q ^ e) := by
  refine ⟨?_, ?_⟩
  · rw [mul_comm, coeff_pow_of_natDegree_le h.2, h.1, one_pow]
  · exact natDegree_pow_le.trans ((Nat.mul_le_mul_left e h.2).trans_eq (mul_comm e n))

variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : WeightedRingFiltration R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ} {s : WeightedBasisData}
include hG

theorem indexed_coordinate_family_condition.projective_branch_basis_bound (h : indexed_coordinate_family_condition ν (G^[i + 60] b) π ρ) (hs : s.UniformBasisBound (G^[i] b)) {u : BranchCoordinateData s R}
    (hu : u.UniformBasisBound ν (G^[i] b)) {P : PrimitiveElementDerivationData R} (hP : P.UniformBasisBound ν (G^[i] b)) {c c' : s.σ.Γ} {e : ℕ}
    (he : e ≤ G^[i] b) (H : (P.map_abelian_variety_points ρ).IsNormalizedClassScaling (u.map_abelian_variety_points ρ) c c' e) :
    (P.map_abelian_variety_points π).IsNormalizedClassScaling (u.map_abelian_variety_points π) c c' e := by
  have hpd : s.σ.eight_times_genus_sub_one ≤ G^[i + 3] b := hs.model.genus_expression_le_iterate_add_three hG
  have hE (d : s.σ.Γ) : ν.energy_gap_le_perturbed_norm_sq.size (u.exists_local_hypersurface_presentation d) ≤ G^[i + 10] b := hu.presentation_growth_bound hG hs d
  have hN (t : s.σ.FilteredRationalSection) : ν.energy_gap_le_perturbed_norm_sq.size (u.auxiliary_variable_polynomial_transform c t) ≤ G^[i + 10] b := hu.auxiliary_transform_iterate_bound hG hs c t
  have hnorm : ν.map_pow_and_aeval_of_map_mul_right.size P.auxiliary_poly ≤ G^[i + 2] b := hP.auxiliary_poly_size_le hG
  have hm : (u.exists_local_hypersurface_presentation c).Monic := ValuativeRankOneBounds.local_presentation_monic u.core c
  have h_loc_5482 {T : Type} [CommRing T] (f : R →+* T) :
      (u.map_abelian_variety_points f).exists_local_hypersurface_presentation = fun d => (u.exists_local_hypersurface_presentation d).map (mapRingHom f) :=
    funext (BranchCoordinateData.hypersurface_presentation_map u f)
  have h_loc_21562 {T : Type} [CommRing T] (f : R →+* T) :
      (u.map_abelian_variety_points f).auxiliary_variable_polynomial_transform c = fun t => (u.auxiliary_variable_polynomial_transform c t).map (mapRingHom f) :=
    funext (BranchCoordinateData.auxiliary_transform_map u f c)
  have hD {x : R[X][Y]} (hx : ν.energy_gap_le_perturbed_norm_sq.size x ≤ G^[i + 40] b)
      (hd : (u.exists_local_hypersurface_presentation c).map (mapRingHom ρ) ∣ x.map (mapRingHom ρ)) :
      (u.exists_local_hypersurface_presentation c).map (mapRingHom π) ∣ x.map (mapRingHom π) :=
    (h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 50) (by omega)).map_dvd_of_size_bound hG (i := i + 40) hm (hG.up (hE c) (by omega)) hx hd
  refine ⟨?_, ?_, ?_, ?_, ?_, fun j => ?_, ?_, ?_, ?_⟩
  ·
    have hx : ν.energy_gap_le_perturbed_norm_sq.size (u.auxiliary_variable_polynomial_transform c (s.σ.s c' 1) * P.den - u.auxiliary_variable_polynomial_transform c (s.σ.s c' 0) * P.num) ≤
        G^[i + 12] b :=
      ν.energy_gap_le_perturbed_norm_sq.functional_sub_le_of_replacement hG (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (hN _) (hG.up hP.den (by omega)))
        (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (hN _) (hG.up hP.num (by omega)))
    have h1 := H.fraction
    rw [h_loc_5482, h_loc_21562] at h1
    have h2 := hD (hG.up hx (by omega)) (by simpa [PrimitiveElementDerivationData.map_abelian_variety_points] using h1)
    rw [h_loc_5482, h_loc_21562]
    simpa [PrimitiveElementDerivationData.map_abelian_variety_points] using h2
  ·
    have h2 := (h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 3) (by omega)).polynomial_condition_descends hG hP.solution_size_le hP.poly
      (by simpa [PrimitiveElementDerivationData.map_abelian_variety_points] using H.nonzero)
    simpa [PrimitiveElementDerivationData.map_abelian_variety_points] using h2
  ·
    have has_deriv_at_radial_eval : ν.energy_gap_le_perturbed_norm_sq.size (derivative (u.exists_local_hypersurface_presentation c)) ≤ G^[i + 14] b := ν.map_pow_and_aeval_of_map_mul_right.derivative_size_le_iterate hG (hE c)
    have hx : ν.energy_gap_le_perturbed_norm_sq.size (derivative (u.exists_local_hypersurface_presentation c) ^ s.σ.eight_times_genus_sub_one * P.size_le_4 - C P.n) ≤
        G^[i + 17] b :=
      ν.energy_gap_le_perturbed_norm_sq.functional_sub_le_of_replacement hG (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (ν.energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG has_deriv_at_radial_eval (hG.up hpd (by omega)))
        (hG.up hP.size_le_4 (by omega))) (ν.map_pow_and_aeval_of_map_mul_right.size_const_le_iterate hG (hG.up hP.poly (by omega)))
    have h1 := H.polar
    rw [h_loc_5482] at h1
    have h2 := hD (hG.up hx (by omega)) (by simpa [PrimitiveElementDerivationData.map_abelian_variety_points, derivative_map] using h1)
    rw [h_loc_5482]
    simpa [PrimitiveElementDerivationData.map_abelian_variety_points, derivative_map] using h2
  ·
    have hw : ν.energy_gap_le_perturbed_norm_sq.size (scalar_extension_ternary (u.exists_local_hypersurface_presentation c) P.den P.num) ≤ G^[i + 30] b :=
      ν.size_scalar_extension_ternary_le hG (hE c) (hG.up hP.den (by omega)) (hG.up hP.num (by omega))
    have hp : ν.map_pow_and_aeval_of_map_mul_right.size (P.n * P.auxiliary_poly ^ e) ≤ G^[i + 4] b :=
      ν.map_pow_and_aeval_of_map_mul_right.mat_101 hG (hG.up hP.poly (by omega)) (ν.map_pow_and_aeval_of_map_mul_right.pow_le_span_bounded_monomials hG hnorm (hG.up he (by omega)))
    have hx : ν.energy_gap_le_perturbed_norm_sq.size (scalar_extension_ternary (u.exists_local_hypersurface_presentation c) P.den P.num * P.size_le_1 -
        C (P.n * P.auxiliary_poly ^ e)) ≤ G^[i + 32] b :=
      ν.energy_gap_le_perturbed_norm_sq.functional_sub_le_of_replacement hG (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG hw (hG.up hP.size_le_1 (by omega)))
        (ν.map_pow_and_aeval_of_map_mul_right.size_const_le_iterate hG (hG.up hp (by omega)))
    have h1 := H.wronskian
    rw [h_loc_5482, PrimitiveElementDerivationData.auxiliary_poly_map] at h1
    have h2 := hD (hG.up hx (by omega)) (by simpa [PrimitiveElementDerivationData.map_abelian_variety_points, scalar_extension_ternary_map] using h1)
    rw [h_loc_5482, PrimitiveElementDerivationData.auxiliary_poly_map]
    simpa [PrimitiveElementDerivationData.map_abelian_variety_points, scalar_extension_ternary_map] using h2
  ·
    have h2 := ((h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 3) (by omega)).map_pow_and_aeval_of_map_mul_right hG (i := i + 2)).projective_coordinate_polynomial_bound hG (i := i) hP.eqn
      (by simpa [PrimitiveElementDerivationData.map_abelian_variety_points] using H.genus_polynomial_condition_2)
    simpa [PrimitiveElementDerivationData.map_abelian_variety_points] using h2
  ·
    have h2 := (h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 2) (by omega)).minpoly_nat_degree_le_of_size hG (i := i + 1) (ν.map_pow_and_aeval_of_map_mul_right.exp_bound_of_scale_separation hG hP.eqn j)
      (by simpa [PrimitiveElementDerivationData.map_abelian_variety_points, coeff_map] using H.coeff_nat_degree_le j)
    simpa [PrimitiveElementDerivationData.map_abelian_variety_points, coeff_map] using h2
  ·
    have mem_adjoint_orbit_approximation_1 : ν.energy_gap_le_perturbed_norm_sq.size (s.σ.bivariate_polynomial_1 u.exists_local_hypersurface_presentation (u.auxiliary_variable_polynomial_transform c) c') ≤ G^[i + 24] b :=
      (hs.model.mono (hG.iterate_le_size_add_mul (by omega) le_rfl)).bivariate_size_le_iterate hG hE hN c'
    have hx : ν.energy_gap_le_perturbed_norm_sq.size (∑ j ∈ Finset.range (s.σ.eight_times_genus_sub_one + 1), C (P.χ.coeff j) *
        (u.auxiliary_variable_polynomial_transform c (s.σ.s c' 0) * s.σ.bivariate_polynomial_1 u.exists_local_hypersurface_presentation (u.auxiliary_variable_polynomial_transform c) c') ^ j *
          u.auxiliary_variable_polynomial_transform c (s.σ.s c 0) ^ (s.σ.eight_times_genus_sub_one * (s.σ.eight_times_genus_sub_one - j))) ≤ G^[i + 29] b := by
      refine ν.energy_gap_le_perturbed_norm_sq.bound_of_disjoint_prime_supports hG (hG.card_range_le_1 (hG.up (hG.step_succ_le_step hpd) (by omega))) fun j hj => ?_
      have hj' : j ≤ G^[i + 25] b := hG.up (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj) |>.trans hpd) (by omega)
      have hk : s.σ.eight_times_genus_sub_one * (s.σ.eight_times_genus_sub_one - j) ≤ G^[i + 10] b :=
        hG.up ((Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (hG.mat_101 hpd hpd)) (by omega)
      have hC : ν.energy_gap_le_perturbed_norm_sq.size (C (P.χ.coeff j)) ≤ G^[i + 26] b :=
        hG.up (ν.map_pow_and_aeval_of_map_mul_right.size_const_le_iterate hG (ν.map_pow_and_aeval_of_map_mul_right.exp_bound_of_scale_separation hG hP.eqn j)) (by omega)
      have hlo_148 := ν.energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (hG.up (hN (s.σ.s c' 0)) (by omega)) mem_adjoint_orbit_approximation_1) hj'
      have h_loc_101 := ν.energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG (hN (s.σ.s c 0)) hk
      exact ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (ν.energy_gap_le_perturbed_norm_sq.mat_101 hG hC hlo_148) (hG.up h_loc_101 (by omega))
    have h1 := H.eqn
    rw [h_loc_5482, h_loc_21562] at h1
    have h2 := hD (hG.up hx (by omega))
      (by simpa [PrimitiveElementDerivationData.map_abelian_variety_points, Polynomial.map_sum, ValuativeRankOneBounds.bivariate_polynomial_map] using h1)
    rw [h_loc_5482, h_loc_21562]
    simpa [PrimitiveElementDerivationData.map_abelian_variety_points, Polynomial.map_sum, ValuativeRankOneBounds.bivariate_polynomial_map] using h2
  ·
    have h1 := H.weighted_coeff
    rw [PrimitiveElementDerivationData.auxiliary_poly_map] at h1
    rw [PrimitiveElementDerivationData.auxiliary_poly_map]
    exact (h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 4) (by omega)).projective_coordinate_polynomial_bound hG (i := i + 2) hnorm h1
  ·
    have h1 := H.exists_integer_of_power_basis_exists_root
    have hmn := H.weighted_coeff
    rw [PrimitiveElementDerivationData.auxiliary_poly_map] at h1 hmn
    have hn : s.σ.eight_times_genus_sub_one * s.σ.eight_times_genus_sub_one * e ≤ G^[i + 5] b :=
      hG.mat_101 (hG.mat_101 hpd hpd) (hG.up he (by omega))
    have hq : ν.map_pow_and_aeval_of_map_mul_right.size (P.auxiliary_poly ^ e) ≤ G^[i + 5] b :=
      hG.up (ν.map_pow_and_aeval_of_map_mul_right.pow_le_span_bounded_monomials hG hnorm (hG.up he (by omega))) (by omega)
    have hr : ν.map_pow_and_aeval_of_map_mul_right.size (1 - P.a * P.n) ≤ G^[i + 5] b :=
      hG.up (ν.map_pow_and_aeval_of_map_mul_right.functional_sub_le_of_replacement hG (ν.map_pow_and_aeval_of_map_mul_right.one_le_log_norm_discr_sum hG) (ν.map_pow_and_aeval_of_map_mul_right.mat_101 hG hP.inverse hP.poly)) (by omega)
    have h2 := (h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 19) (by omega)).map_dvd_of_map_dvd hG (i := i + 5)
      (by rw [Polynomial.map_pow]; exact degree_condition_pow hmn e) hn hq hr
      (by simpa [PrimitiveElementDerivationData.map_abelian_variety_points] using h1)
    rw [PrimitiveElementDerivationData.auxiliary_poly_map]
    simpa [PrimitiveElementDerivationData.map_abelian_variety_points] using h2

end w_arith.scalar_extension_condition_1
