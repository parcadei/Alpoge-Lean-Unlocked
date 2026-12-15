module

public import P.LineDerivativePairingNonnegative_M66966
public import P.LocalWeightEqMulOfRankEq_M86220

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.weighted_order_bound
open MetricCone Had_100 weighted_atlas_transform EquivariantVectorCovectorFamily
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M}

theorem card_one_point_triple : Fintype.card (OnePoint (ZMod p)) = p + 1 := by
  have h : Fintype.card (Option (ZMod p)) = p + 1 := by rw [Fintype.card_option, ZMod.card p]
  exact h

theorem two_le_prime_real : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le

theorem exists_ne_pair (s t : OnePoint (ZMod p)) : ∃ u, s ≠ u ∧ t ≠ u := by
  classical
  have h : ({s, t} : Finset (OnePoint (ZMod p))).card < (Finset.univ : Finset (OnePoint (ZMod p))).card := by
    have := (Fact.out : p.Prime).two_le
    have := Finset.card_le_two (a := s) (b := t)
    rw [Finset.card_univ, card_one_point_triple]
    omega
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  exact ⟨u, Ne.symm hu.1, Ne.symm hu.2⟩

theorem exists_bool_encoding_iff (s : OnePoint (ZMod p)) : ∃ t u, s ≠ t ∧ s ≠ u ∧ t ≠ u := by
  obtain ⟨t, ht, -⟩ := exists_ne_pair s s
  obtain ⟨u, hu, hu'⟩ := exists_ne_pair s t
  exact ⟨t, u, ht, hu, hu'⟩

theorem interpolation_sum_eq_coeff (x : ℝ) : ∑ _s : OnePoint (ZMod p), x = (p + 1) * x := by
  rw [Finset.sum_const, Finset.card_univ, card_one_point_triple, nsmul_eq_mul]
  push_cast
  rfl

variable {X Y Z L : EquivariantVectorCovectorFamily a}

theorem pairing_comm_1 (X Y : EquivariantVectorCovectorFamily a) : has_line_deriv_at_pairing X Y = has_line_deriv_at_pairing Y X := matrix_family_pairing_comm _ _

theorem pairing_smul_smul (s t : ℝ≥0) (X Y : EquivariantVectorCovectorFamily a) : has_line_deriv_at_pairing (s • X) (t • Y) = s * t * has_line_deriv_at_pairing X Y := bilinear_form_smul_invariant _ _ _ _

theorem line_deriv_pairing_smul_left (s : ℝ≥0) (X Y : EquivariantVectorCovectorFamily a) : has_line_deriv_at_pairing (s • X) Y = s * has_line_deriv_at_pairing X Y := bilinear_form_smul_left _ _ _

theorem line_deriv_pairing_smul_right (t : ℝ≥0) (X Y : EquivariantVectorCovectorFamily a) : has_line_deriv_at_pairing X (t • Y) = t * has_line_deriv_at_pairing X Y := matrix_family_bilinear_form_smul_right _ _ _

theorem tendsto_self_pairing (X : EquivariantVectorCovectorFamily a) : has_line_deriv_at_pairing X X = isi_100 (X.f 0) ^ 2 := pairing_self_eq_norm_sq _

theorem box_bilinear_eq_half_pairing (h : theta_transformation_law X Y) (s) : matrix_family_bilinear_form (X.change_box_modulus s) (Y.change_box_modulus s) = has_line_deriv_at_pairing X Y / 2 := by
  classical
  rw [h.pairing_modulus_eq_ite, ite_eq_left rfl]

theorem pairing_change_box_modulus (h : theta_transformation_law X Y) {s t} (hst : s ≠ t) : matrix_family_bilinear_form (X.change_box_modulus s) (Y.change_box_modulus t) = -has_line_deriv_at_pairing X Y / 2 := by
  classical
  rw [h.pairing_modulus_eq_ite, ite_eq_right hst]

theorem norm_sq_eq_add_of_orthogonal (X : EquivariantVectorCovectorFamily a) (s) : isi_100 (X.change_box_modulus s) ^ 2 = has_line_deriv_at_pairing X X / 2 := by
  rw [← pairing_self_eq_norm_sq, box_bilinear_eq_half_pairing X.theta_transformation_refl]

theorem elimination_of_distinct_parameters (h : theta_transformation_law X Y) {s t} (hst : s ≠ t) : HomogeneousEliminationData (Y.change_box_modulus s) (Y.change_box_modulus t) (X.change_box_modulus s) :=
  ((Y.compatible_pair_of_ne_1 hst).filtration_split_iff _).1 (h.change_modulus_compatibility hst).1

theorem pairing_polarization (h : theta_transformation_law X Y) (s) :
    dist (X.change_box_modulus s) (Y.change_box_modulus s) ^ 2 = (has_line_deriv_at_pairing X X + has_line_deriv_at_pairing Y Y - 2 * has_line_deriv_at_pairing X Y) / 2 := by
  rw [dist_sq_eq_symm_integral, norm_sq_eq_add_of_orthogonal, norm_sq_eq_add_of_orthogonal, box_bilinear_eq_half_pairing h]
  ring

theorem box_distance_independence (h : theta_transformation_law X Y) (s t) : dist (X.change_box_modulus s) (Y.change_box_modulus s) = dist (X.change_box_modulus t) (Y.change_box_modulus t) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, pairing_polarization h, pairing_polarization h]

variable [Algebra (ZMod p) K]

def scaled_pair_sum (X : EquivariantVectorCovectorFamily a) (v : OnePoint K) : M.F := X.change_box_modulus (Function.invFun (exists_intermediate_field_with_indep_generators p) v)

theorem frame_pair_sum_eq_change_modulus (X : EquivariantVectorCovectorFamily a) (s) : scaled_pair_sum X (exists_intermediate_field_with_indep_generators p s) = X.change_box_modulus s := by
  rw [scaled_pair_sum, Function.leftInverse_invFun (exists_intermediate_field_with_indep_generators p).injective]

variable [Infinite K] [CharP K p] [PerfectRing K p]

def has_100 (X : EquivariantVectorCovectorFamily a) : scalar_extension_condition_1 p M := linear_relation_space p (Finset.univ.map (exists_intermediate_field_with_indep_generators p)) (scaled_pair_sum X)

def finrank_adjoin_le_card_of_galois_labels (X : EquivariantVectorCovectorFamily a) (η : scalar_extension_condition_1 p M) : ℝ := TranscendentalParameter.PolynomialGrowthFiltration (Finset.univ.map (exists_intermediate_field_with_indep_generators p)) (scaled_pair_sum X) η

theorem map_ne_zero_and_degree_eq (X : EquivariantVectorCovectorFamily a) (η : scalar_extension_condition_1 p M) : finrank_adjoin_le_card_of_galois_labels X η = ∑ s, TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators p s) (X.change_box_modulus s) η - η.coefficient_bound_of_algebraic_independence := by
  simp only [finrank_adjoin_le_card_of_galois_labels, TranscendentalParameter.PolynomialGrowthFiltration, Finset.sum_map, frame_pair_sum_eq_change_modulus]

theorem affine_line_eq_zero_one (X : EquivariantVectorCovectorFamily a) (t) : (has_100 X).exi_113 t = X.star 1 t := by
  simp only [has_100, finite_fiber_map_eq_modification, EquivariantVectorCovectorFamily.star, projective_residue_value_3, _root_.one_smul]
  rfl

theorem real_place_factor_sq (X : EquivariantVectorCovectorFamily a) : isi_100 (has_100 X) = X.S := by
  rw [S, ← affine_line_eq_zero_one, TranscendentalParameter.integrality_invariant_under_modification_1]

theorem equivariant_pair_extremality (X : EquivariantVectorCovectorFamily a) : TranscendentalParameter.ExtremalGrowthParameter (Finset.univ.map (exists_intermediate_field_with_indep_generators p)) (scaled_pair_sum X) (has_100 X) := transcendental_submodule_condition p _ _

theorem finite_conjugates_of_integral_tuple (X : EquivariantVectorCovectorFamily a) {η : scalar_extension_condition_1 p M} (h : η.transcendental_parameter_condition) : finrank_adjoin_le_card_of_galois_labels X η ≤ matrix_family_bilinear_form η (has_100 X) := (equivariant_pair_extremality X).le η h

theorem affine_line_pairing_eq_square (X : EquivariantVectorCovectorFamily a) : finrank_adjoin_le_card_of_galois_labels X (has_100 X) = X.S ^ 2 := by
  rw [← real_place_factor_sq]; exact (equivariant_pair_extremality X).eq

theorem quadratic_growth_remainder_bounds {R : EquivariantVectorCovectorFamily a} (h : theta_transformation_law X R) : X.S ^ 2 - R.S ^ 2 - 2 * (finrank_adjoin_le_card_of_galois_labels X (has_100 R) - finrank_adjoin_le_card_of_galois_labels R (has_100 R)) ≤
    2 * ((p + 1) * dist (X.change_box_modulus OnePoint.infty) (R.change_box_modulus OnePoint.infty)) ^ 2 := by
  have h₁ := ((equivariant_pair_extremality R).quadratic_growth_remainder_bounds (equivariant_pair_extremality X)).2
  have h₂ : ∑ v ∈ Finset.univ.map (exists_intermediate_field_with_indep_generators p), dist (scaled_pair_sum R v) (scaled_pair_sum X v) =
      (p + 1) * dist (X.change_box_modulus OnePoint.infty) (R.change_box_modulus OnePoint.infty) := by
    simp only [Finset.sum_map, frame_pair_sum_eq_change_modulus]
    rw [← interpolation_sum_eq_coeff]
    exact Finset.sum_congr rfl fun s _ => by rw [dist_comm, box_distance_independence h]
  rwa [h₂, real_place_factor_sq, real_place_factor_sq] at h₁

end Ari_102.PrimeLocalAnalysis.weighted_order_bound
