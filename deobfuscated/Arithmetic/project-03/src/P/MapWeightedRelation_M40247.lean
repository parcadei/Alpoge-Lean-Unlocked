module
public import P.ValuationComparisonOfLinearForms_M58130
public import P.ExistsPrimeLeOfDerivativeDetNotMem_M00009
public import P.MonicRelationFromPointwiseBounds_M49545
import all P.RingMapCompCompatible_M98814

@[expose] public section

noncomputable section

open w_arith.V.EffectiveForm_1 Polynomial
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

private theorem map_weighted_relation {R S κ : Type} [CommRing R] [CommRing S] [Fintype κ] {N n m : ℕ}
    {L : FiberLineRelation κ R} (hm : 0 < m) (h_loc_10339 : L.G.Monic) (h_loc_10279 : coeff_eq_one_and_nat_degree_le m L.π) (t : AdjoinedPolynomialFamily κ N R)
    (f : R →+* S) (γ : κ → Fin N) :
    (t.τ γ * L.D ^ (∑ c, L.wt c * γ c)).map f =
      (t.map_abelian_variety_points f).τ γ * (L.map_abelian_variety_points f).D ^ (∑ c, (L.map_abelian_variety_points f).wt c * γ c) ∧
    ((bivariate_auxiliary_univariate_polynomial n m L.G L.π (∏ c, L.num c ^ (γ c : ℕ))).comp (C L.ρ * X + C L.b)).map f =
      (bivariate_auxiliary_univariate_polynomial n m (L.map_abelian_variety_points f).G (L.map_abelian_variety_points f).π (∏ c, (L.map_abelian_variety_points f).num c ^ (γ c : ℕ))).comp
        (C (L.map_abelian_variety_points f).ρ * X + C (L.map_abelian_variety_points f).b) := by
  refine ⟨by simp only [Polynomial.map_mul, Polynomial.map_pow, AdjoinedPolynomialFamily.map_abelian_variety_points, FiberLineRelation.map_abelian_variety_points], ?_⟩
  have hP : (∏ c, (L.map_abelian_variety_points f).num c ^ (γ c : ℕ)) = (∏ c, L.num c ^ (γ c : ℕ)).map (mapRingHom f) := by
    simp only [Polynomial.map_prod, Polynomial.map_pow, FiberLineRelation.map_abelian_variety_points]
  rw [hP, show (L.map_abelian_variety_points f).G = L.G.map (mapRingHom f) from rfl, show (L.map_abelian_variety_points f).π = L.π.map f from rfl,
    map_adjoin_polynomial f hm h_loc_10339 h_loc_10279, Polynomial.map_comp]
  simp [FiberLineRelation.map_abelian_variety_points]


variable {R A B : Type} [CommRing R] [CommRing A] [CommRing B] {ν : WeightedRingFiltration R} {π : R →+* A} {ρ : R →+* B}
  {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ}
include hG

theorem indexed_coordinate_family_condition.uniform_basis_bound_iterate (h : indexed_coordinate_family_condition ν (G^[i + 50] b) π ρ) {κ : Type} [Fintype κ] {N n m : ℕ}
    (hκ : Nat.card κ ≤ G^[i] b) (hN : N ≤ G^[i] b) (hn : n ≤ G^[i] b) (hm : m ≤ G^[i] b) (hm₀ : 0 < m)
    {L : FiberLineRelation κ R} (hL : L.UniformBasisBound ν (G^[i] b)) (h_loc_10339 : L.G.Monic) (h_loc_10279 : coeff_eq_one_and_nat_degree_le m L.π)
    {t : AdjoinedPolynomialFamily κ N R} (ht : t.UniformBasisBound ν (G^[i] b)) (H : (t.map_abelian_variety_points ρ).MonicRelationCertificate (L.map_abelian_variety_points ρ) n m) :
    (t.map_abelian_variety_points π).MonicRelationCertificate (L.map_abelian_variety_points π) n m := by
  have hnm : n * m ≤ G^[i + 1] b := hG.mat_101 hn hm
  have hcp : ν.map_pow_and_aeval_of_map_mul_right.size L.one_or_variable_of_coordinate ≤ G^[i + 2] b := hL.size_indexed_relation_le hG
  have hcard : (Finset.univ : Finset κ).card ≤ G^[i] b := hG.univ_card_le_iterate hκ
  refine ⟨fun c => ?_, fun c => ?_, fun γ => ?_⟩
  · exact ((h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 3) (by omega)).map_pow_and_aeval_of_map_mul_right hG (i := i + 2)).projective_coordinate_polynomial_bound hG (ht.eqn c) (H.monic c)
  · have hE : ν.energy_gap_le_perturbed_norm_sq.size (∑ j ∈ Finset.range (n * m + 1), C (((t.χ c).coeff j).comp L.one_or_variable_of_coordinate) *
        L.num c ^ j * C (L.D.comp L.one_or_variable_of_coordinate) ^ (L.wt c * (n * m - j))) ≤ G^[i + 10] b := by
      refine ν.energy_gap_le_perturbed_norm_sq.bound_of_disjoint_prime_supports hG (i := i + 9) (hG.card_range_le_1 (hG.up (hG.step_succ_le_step hnm) (by omega))) fun j hj => ?_
      have hj : j ≤ G^[i + 1] b := (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)).trans hnm
      have h1 : ν.energy_gap_le_perturbed_norm_sq.size (C (((t.χ c).coeff j).comp L.one_or_variable_of_coordinate)) ≤ G^[i + 6] b :=
        ν.map_pow_and_aeval_of_map_mul_right.size_const_le_iterate hG (ν.integral_structure_iteration_bound hG (hG.up (ν.map_pow_and_aeval_of_map_mul_right.exp_bound_of_scale_separation hG (ht.eqn c) j) (by omega)) hcp)
      have h2 : ν.energy_gap_le_perturbed_norm_sq.size (L.num c ^ j) ≤ G^[i + 2] b := ν.energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG (hG.up (hL.num c) (by omega)) hj
      have h3 : ν.energy_gap_le_perturbed_norm_sq.size (C (L.D.comp L.one_or_variable_of_coordinate)) ≤ G^[i + 6] b :=
        ν.map_pow_and_aeval_of_map_mul_right.size_const_le_iterate hG (ν.integral_structure_iteration_bound hG (hG.up hL.denom (by omega)) hcp)
      have hw : L.wt c * (n * m - j) ≤ G^[i + 6] b :=
        hG.up (hG.mat_101 (hG.up (hL.weight c) (by omega)) (hG.functional_sub_le_of_replacement hnm)) (by omega)
      have h4 := ν.energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG h3 hw
      have h5 := ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (i := i + 7) (hG.up h1 (by omega)) (hG.up h2 (by omega))
      exact ν.energy_gap_le_perturbed_norm_sq.mat_101 hG (i := i + 8) (hG.up h5 (by omega)) (hG.up h4 (by omega))
    have hd := H.eqn c
    rw [← map_weighted_polynomial_sum] at hd
    rw [← map_weighted_polynomial_sum]
    exact (h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 20) (by omega)).map_dvd_of_size_bound hG (i := i + 10) h_loc_10339 (hG.up hL.exists_local_hypersurface_presentation (by omega)) hE hd
  · obtain ⟨h1, h2⟩ := map_weighted_relation (n := n) hm₀ h_loc_10339 h_loc_10279 t ρ γ
    obtain ⟨h3, h4⟩ := map_weighted_relation (n := n) hm₀ h_loc_10339 h_loc_10279 t π γ
    rw [← h3, ← h4]
    refine (h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 34) (by omega)).power_series_difference_eq_partial_sum hG (i := i + 32) ?_ ?_ (by rw [h1, h2]; exact H.trace γ)
    · have he : ∑ c, L.wt c * (γ c : ℕ) ≤ G^[i + 2] b :=
        hG.bound_of_disjoint_prime_supports (i := i + 1) (hG.up hcard (by omega)) fun c _ =>
          hG.mat_101 (hL.weight c) ((γ c).2.le.trans hN)
      have hD := ν.map_pow_and_aeval_of_map_mul_right.pow_le_span_bounded_monomials hG (hG.up hL.denom (by omega)) he
      exact hG.up (ν.map_pow_and_aeval_of_map_mul_right.mat_101 hG (hG.up (ht.trace γ) (by omega)) hD) (by omega)
    · have hP : ν.energy_gap_le_perturbed_norm_sq.size (∏ c, L.num c ^ (γ c : ℕ)) ≤ G^[i + 2] b :=
        ν.energy_gap_le_perturbed_norm_sq.nonarchimedean_prod_bound hG (i := i + 1) (hG.up hcard (by omega)) fun c _ =>
          ν.energy_gap_le_perturbed_norm_sq.pow_le_span_bounded_monomials hG (hL.num c) ((γ c).2.le.trans hN)
      have hT := ν.adjoin_polynomial_size_le hG (i := i + 2) (hG.up hn (by omega)) (hG.up hm (by omega))
        (hG.up hL.exists_local_hypersurface_presentation (by omega)) (hG.up hL.poly (by omega)) hP
      have coefficient_linear_map_3 : ν.map_pow_and_aeval_of_map_mul_right.size (C L.ρ * X + C L.b) ≤ G^[i + 28] b :=
        hG.up (ν.map_pow_and_aeval_of_map_mul_right.lev_100 hG (ν.map_pow_and_aeval_of_map_mul_right.mat_101 hG (ν.size_const_le_iterate hG (hG.up hL.radius (by omega))) (ν.cubic_coordinate_le hG (i := i)))
          (ν.size_const_le_iterate hG (hG.up hL.centre (by omega)))) (by omega)
      exact ν.integral_structure_iteration_bound hG hT coefficient_linear_map_3

theorem indexed_coordinate_family_condition.uniform_basis_bound_of_map (h : indexed_coordinate_family_condition ν (G^[i + 80] b) π ρ) {s : WeightedBasisData} (hs : s.UniformBasisBound (G^[i] b)) {φ : Type}
    {c : WeightedLineSystem s φ} {u : BranchCoordinateData s R} (hu : u.UniformBasisBound ν (G^[i] b)) {t : WeightedCoefficientTable s φ R}
    (ht : t.UniformBasisBound ν (G^[i] b)) (H : (t.map_abelian_variety_points ρ).IsNormalizedClassScaling c (u.map_abelian_variety_points ρ)) :
    (t.map_abelian_variety_points π).IsNormalizedClassScaling c (u.map_abelian_variety_points π) := by
  intro f η hη
  have hH := H f η hη
  have aev_102 : ∀ c, ν.size (t.scale f c) ≤ G^[i] b := ht.scale f
  change ((t.table f η).map_abelian_variety_points ρ).MonicRelationCertificate ((u.map_abelian_variety_points ρ).valuation_comparison_of_linear_forms (fun c => ρ (t.scale f c)) η) _ _ at hH
  change ((t.table f η).map_abelian_variety_points π).MonicRelationCertificate ((u.map_abelian_variety_points π).valuation_comparison_of_linear_forms (fun c => π (t.scale f c)) η) _ _
  rw [BranchCoordinateData.map_linear_forms_comparison] at hH ⊢
  exact (h.exists_prime_le_of_derivative_det_not_mem hG (i := i + 80) le_rfl).uniform_basis_bound_iterate hG (i := i + 30)
    (hG.up (card_polynomial_index_le hG hs.model.prime_matrix_condition_of_siegel_geometry) (by omega)) (hG.up (hs.degree_bound_le_iterate_1 hG) (by omega))
    (hG.up (hs.model.genus_expression_le_iterate_add_three hG) (by omega)) (hG.up (hs.index_degree_mul_lt hG η) (by omega)) (s.polynomial_index_degree_pos η)
    ((hu.valuation_comparison_of_linear_forms hG hs aev_102 η).mono (hG.iterate_le_size_add_mul (by omega) le_rfl)) (u.local_presentation_degree _).monic_of_monic_specializations
    (u.restrict_to_line_degree η) ((ht.table f η).mono (hG.iterate_le_size_add_mul (by omega) le_rfl)) hH

end w_arith.scalar_extension_condition_1
