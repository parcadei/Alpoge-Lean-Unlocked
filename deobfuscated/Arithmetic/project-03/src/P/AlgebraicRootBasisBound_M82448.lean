module
public import P.TracePowerSpecialization_M93501
public import P.CharpolyCoeffEqProductCoeff_M67563

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

namespace Frame

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K] {η : Frame F K}

private instance char_zero_adjoin_simple (x : K) : CharZero F⟮x⟯ :=
  charZero_of_injective_algebraMap (algebraMap F F⟮x⟯).injective

omit [CharZero F] in
private theorem plane_parametrization_condition.pow {u : K} (hu : η.plane_parametrization_condition u) (k : ℕ) : η.plane_parametrization_condition (u ^ k) :=
  IsIntegral.pow hu k

omit [CharZero F] in
private theorem transpose_aeval (Q : F[X]) : aeval η.T Q = (aeval (AdjoinSimple.gen F η.T) Q : K) :=
  aeval_algHom_apply F⟮η.T⟯.val (AdjoinSimple.gen F η.T) Q

omit [CharZero F] in
private theorem aeval_injective_of_transcendental_2 : Function.Injective (aeval (R := F) (AdjoinSimple.gen F η.T)) := by
  refine Function.Injective.of_comp (f := F⟮η.T⟯.val) ?_
  convert transcendental_iff_injective.1 η.transcendental using 1
  funext Q
  exact (transpose_aeval Q).symm

omit [CharZero F] in
private theorem coordinate_map_zero_3 : η.exists_homogeneous_dot_product 0 = 0 := by
  simpa using polynomial_retraction_aeval (η := η) (0 : F[X])

omit [CharZero F] in
private theorem coordinate_map_one : η.exists_homogeneous_dot_product 1 = 1 := by
  simpa using polynomial_retraction_aeval (η := η) (1 : F[X])

private theorem coeff_charpoly_transport (u : K) (j : ℕ) :
    (η.adjoin_relation_polynomial u).coeff j = η.exists_homogeneous_dot_product ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j) := by
  rw [adjoin_relation_polynomial, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [coeff_eq_zero_of_natDegree_lt (by rw [LinearMap.charpoly_natDegree]; exact h), coordinate_map_zero_3]

private theorem lmul_charpoly_top_coeff_eq_one (u : K) : (Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff η.residue_degree_eq_finrank_of_surjective = 1 := by
  have h := (LinearMap.charpoly_monic (Algebra.lmul F⟮η.T⟯ K u)).coeff_natDegree
  rwa [LinearMap.charpoly_natDegree] at h

theorem is_integral_lmul_charpoly_coeff (A : Subring K) (hA : ∀ a ∈ A, a ∈ F⟮η.T⟯) {u : K}
    (hu : IsIntegral A u) (j : ℕ) : IsIntegral A ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : K) := by
  let : Algebra A F⟮η.T⟯ := (A.subtype.codRestrict F⟮η.T⟯ fun a ↦ hA a a.2).toAlgebra
  have : IsScalarTower A F⟮η.T⟯ K := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  exact (is_integral_lmul_charpoly_coeff_1 hu j).map (IsScalarTower.toAlgHom A F⟮η.T⟯ K)

private theorem plane_parametrization_condition.charpoly_coeff_parametrization {u : K} (hu : η.plane_parametrization_condition u) (j : ℕ) :
    η.plane_parametrization_condition ((Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : K) :=
  is_integral_lmul_charpoly_coeff (Algebra.adjoin F {η.T}).toSubring
    (fun _ ha ↦ algebra_adjoin_le_adjoin F {η.T} ha) hu j

theorem plane_parametrization_condition.map_adjoin_relation {u : K} (hu : η.plane_parametrization_condition u) :
    (η.adjoin_relation_polynomial u).map (aeval (R := F) (AdjoinSimple.gen F η.T)).toRingHom =
      (Algebra.lmul F⟮η.T⟯ K u).charpoly := by
  ext j : 1
  rw [coeff_map, coeff_charpoly_transport]
  exact aeval_homogeneous_substitution (hu.charpoly_coeff_parametrization j)

theorem adjoin_relation_nat_degree (u : K) : (η.adjoin_relation_polynomial u).natDegree = η.residue_degree_eq_finrank_of_surjective := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.2 fun N hN ↦ ?_) ?_
  · rw [coeff_charpoly_transport, coeff_eq_zero_of_natDegree_lt (by rw [LinearMap.charpoly_natDegree]; exact hN), coordinate_map_zero_3]
  · rw [coeff_charpoly_transport, lmul_charpoly_top_coeff_eq_one, coordinate_map_one]
    exact one_ne_zero

theorem adjoin_relation_monic (u : K) : (η.adjoin_relation_polynomial u).Monic := by
  rw [Monic, leadingCoeff, adjoin_relation_nat_degree, coeff_charpoly_transport, lmul_charpoly_top_coeff_eq_one, coordinate_map_one]

theorem plane_parametrization_condition.aeval_adjoin_relation_eq_zero {u : K} (hu : η.plane_parametrization_condition u) : aevalAeval η.T u (η.adjoin_relation_polynomial u) = 0 := by
  have key : aevalAeval η.T u = ((aeval u).restrictScalars F).comp (mapAlgHom (aeval (R := F) η.T)) :=
    algHom_ext' (by ext; simp) (by simp)
  have is_unit_of_matrix_base_change : (η.adjoin_relation_polynomial u).map (aeval (R := F) η.T).toRingHom =
      ((η.adjoin_relation_polynomial u).map (aeval (R := F) (AdjoinSimple.gen F η.T)).toRingHom).map (algebraMap F⟮η.T⟯ K) := by
    rw [Polynomial.map_map]
    congr 1
    exact Polynomial.ringHom_ext (fun a ↦ by simp) (by simp)
  rw [key]
  change aeval u ((η.adjoin_relation_polynomial u).map (aeval (R := F) η.T).toRingHom) = 0
  rw [is_unit_of_matrix_base_change, aeval_map_algebraMap,
    hu.map_adjoin_relation, Algebra.aeval_self_charpoly_lmul]

theorem local_value_condition.nat_degree_relation_coeff_le {D : ℕ} {u : K} (hu : η.local_value_condition D u) (j : ℕ) :
    ((η.adjoin_relation_polynomial u).coeff j).natDegree ≤ (η.residue_degree_eq_finrank_of_surjective - j) * D := by
  obtain ⟨hr, hi⟩ := hu
  set c : F⟮η.T⟯ := (AdjoinSimple.gen F η.T ^ D)⁻¹ with h_arg_3144
  have hc : c • u = u / η.T ^ D := by
    rw [Algebra.smul_def, div_eq_mul_inv, mul_comm]
    simp [c]
  have hsub : ∀ a ∈ (Algebra.adjoin F {η.T⁻¹}).toSubring, a ∈ F⟮η.T⟯ := fun _ ha ↦
    Algebra.adjoin_le (S := F⟮η.T⟯.toSubalgebra)
      (Set.singleton_subset_iff.2 (show η.T⁻¹ ∈ F⟮η.T⟯ from inv_mem (mem_adjoin_simple_self F η.T))) ha
  have hi' : IsIntegral (Algebra.adjoin F {η.T⁻¹})
      ((c ^ (η.residue_degree_eq_finrank_of_surjective - j) * (Algebra.lmul F⟮η.T⟯ K u).charpoly.coeff j : F⟮η.T⟯) : K) := by
    have h := is_integral_lmul_charpoly_coeff _ hsub (u := c • u) (by rw [hc]; exact hi) j
    rwa [charpoly_coeff_smul] at h
  rw [coeff_charpoly_transport]
  apply nat_degree_le_of_local_value (η := η)
  rw [transpose_aeval, aeval_homogeneous_substitution (hr.charpoly_coeff_parametrization j)]
  refine ⟨hr.charpoly_coeff_parametrization j, ?_⟩
  convert hi' using 2
  simp only [c, IntermediateField.coe_mul, IntermediateField.coe_pow, IntermediateField.coe_inv,
    AdjoinSimple.coe_gen]
  rw [div_eq_mul_inv, mul_comm, pow_mul', ← inv_pow]

theorem plane_parametrization_condition.adjoin_relation_coeff_identity {u : K} (hu : η.plane_parametrization_condition u) {j : ℕ} (hj : j ≤ η.residue_degree_eq_finrank_of_surjective) :
    ∑ i ∈ Finset.range j, (η.adjoin_relation_polynomial u).coeff (η.residue_degree_eq_finrank_of_surjective - i) * η.polynomial_of_adjoin_element (u ^ (j - i)) =
      -(j : F[X]) * (η.adjoin_relation_polynomial u).coeff (η.residue_degree_eq_finrank_of_surjective - j) := by
  apply aeval_injective_of_transcendental_2 (η := η)
  unfold residue_degree_eq_finrank_of_surjective at hj ⊢
  rw [map_sum, map_mul, map_neg, map_natCast, coeff_charpoly_transport, aeval_homogeneous_substitution (hu.charpoly_coeff_parametrization _),
    ← trace_power_newton_identity (k := F⟮η.T⟯) (K := K) u hj]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, coeff_charpoly_transport, aeval_homogeneous_substitution (hu.charpoly_coeff_parametrization _), ← (hu.pow _).trace_power_specialization]

theorem plane_parametrization_condition.algebraic_root_basis_bound {u : K} (hu : η.plane_parametrization_condition u) :
    Algebra.norm F⟮η.T⟯ u =
      (-1) ^ η.residue_degree_eq_finrank_of_surjective * aeval (AdjoinSimple.gen F η.T) ((η.adjoin_relation_polynomial u).coeff 0) := by
  rw [coeff_charpoly_transport, aeval_homogeneous_substitution (hu.charpoly_coeff_parametrization 0), Algebra.norm_apply, LinearMap.det_eq_sign_charpoly_coeff]
  rfl

theorem plane_parametrization_condition.adjoin_relation_coeff_smul {u : K} (hu : η.plane_parametrization_condition u) (c : F) (j : ℕ) :
    (η.adjoin_relation_polynomial (c • u)).coeff j = c ^ (η.residue_degree_eq_finrank_of_surjective - j) • (η.adjoin_relation_polynomial u).coeff j := by
  have hcu : η.plane_parametrization_condition (c • u) := IsIntegral.smul c hu
  apply aeval_injective_of_transcendental_2 (η := η)
  rw [coeff_charpoly_transport, coeff_charpoly_transport, aeval_homogeneous_substitution (hcu.charpoly_coeff_parametrization j), ← algebraMap_smul F⟮η.T⟯ c u,
    charpoly_coeff_smul, map_smul (aeval (R := F) (AdjoinSimple.gen F η.T)), aeval_homogeneous_substitution (hu.charpoly_coeff_parametrization j),
    Algebra.smul_def, map_pow]
  rfl

theorem plane_parametrization_condition.eq_zero_of_power_coordinates_zero {u : K} (hu : η.plane_parametrization_condition u)
    (h : ∀ j, j < η.residue_degree_eq_finrank_of_surjective → η.polynomial_of_adjoin_element (u ^ (j + 1)) = 0) : u = 0 := by
  refine eq_zero_of_trace_powers_eq_zero (k := F⟮η.T⟯) (K := K) fun j hj ↦ ?_
  rw [(hu.pow _).trace_power_specialization, h j hj, map_zero]

end Frame

end w_arith.scalar_extension_condition_1
