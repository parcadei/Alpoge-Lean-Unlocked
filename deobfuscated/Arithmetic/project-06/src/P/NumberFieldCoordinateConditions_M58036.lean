module
public import P.DerivationFinsetProd_M71879
public import P.BoundOfDisjointPrimeSupports_M93909

@[expose] public section

open Corollaries_1 UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace PrimeValuations.D
open H
variable {Y B B' E : matrix_degree_condition_1} {x x' z z' s t : ℍ} {σ : ℂ ≃+* ℂ} {l p : ℕ}

def RationalAndLocalMatrixData (x s : ℍ) : Prop := ∃ σ : ℂ ≃+* ℂ, σ (modular_discriminant x) = modular_discriminant s
def PolynomialGrowthFiltration (x : ℍ) (n : ℤ) : Prop := ∃ y Y, RationalAndLocalMatrixData x y ∧ satisfies_hypersurface_equations Y ∧ PrescribedLocalFactors Y x y ∧ Y.det = n
def Num_100 (l : ℕ) (x : ℍ) (B : matrix_degree_condition_1) : Prop :=
  ∀ y Y, RationalAndLocalMatrixData x y → satisfies_hypersurface_equations Y → PrescribedLocalFactors Y x y → (l : ℤ) ∣ Y.det → dist_le_of_rare_residue_error l B * (dist_le_of_rare_residue_error l Y).adjugate = 0

theorem RationalAndLocalMatrixData.symm (h : RationalAndLocalMatrixData s t) : RationalAndLocalMatrixData t s := let ⟨σ, e⟩ := h; ⟨σ.symm, σ.symm_apply_eq.2 e.symm⟩
theorem RationalAndLocalMatrixData.trans (h : RationalAndLocalMatrixData x s) (h' : RationalAndLocalMatrixData s t) : RationalAndLocalMatrixData x t :=
  let ⟨σ, e⟩ := h; let ⟨σ', e'⟩ := h'; ⟨σ.trans σ', by simp [e, e']⟩
theorem exists_theta_mem_mul_with_smul_identity (σ : ℂ ≃+* ℂ) (s : ℍ) : ∃ t, σ (modular_discriminant s) = modular_discriminant t := (modular_valuation_condition_holds.1 _).imp fun _ => Eq.symm

theorem squarefree_part_mul_gcd_sq {a b c k : ℕ} (ha : Squarefree a) (hb : Squarefree b) (hc : Squarefree c) (h : a * b = k ^ 2 * c) :
    c * a.gcd b ^ 2 = a * b := by
  have com_109 : k ≠ 0 := fun z => mul_ne_zero ha.ne_zero hb.ne_zero (by simp [h, z])
  rw [h, mul_comm, Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left ha.ne_zero) com_109 fun q => ?_]
  have := congrArg (·.factorization q) h
  simp only [Nat.factorization_mul ha.ne_zero hb.ne_zero, Nat.factorization_mul (pow_ne_zero 2 com_109) hc.ne_zero,
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
  have := ha.natFactorization_le_one q
  have := hb.natFactorization_le_one q
  have := hc.natFactorization_le_one q
  rw [Nat.factorization_gcd ha.ne_zero hb.ne_zero, Finsupp.inf_apply]
  omega

theorem squarefree_ord_compl_of_admissible (h : admissible_field_set p x) {n : ℤ} (d : PolynomialGrowthFiltration x n) : Squarefree (ordCompl[p] n.natAbs) := by
  obtain ⟨y, Y, a, b, c, rfl⟩ := d
  exact (h ![x, y, y] Y 1 Y (fun k => by
    fin_cases k
    exacts [⟨.refl _, rfl⟩, a, a]) b (hypersurface_equations_of_squarefree_det (by simp)) b c (local_projective_coordinates_single _) c).1

theorem local_factors_determinant_constraint [Fact l.Prime] (c : WithoutComplexMultiplication_1 x) (g : Num_100 l x B) (g' : Num_100 l x' B') (j : RationalAndLocalMatrixData x x') (b : PrescribedLocalFactors B x z)
    (b' : PrescribedLocalFactors B' x' z') (d : B.det = l) (d' : B'.det = l) (pr : satisfies_hypersurface_equations E) (e : PrescribedLocalFactors E x x') {n : ℤ}
    (w : PolynomialGrowthFiltration x n) (w' : (l : ℤ) ∣ n) : ∃ W, PrescribedLocalFactors W z z' ∧ W.det = E.det ∧ ((l : ℤ) ^ 2 ∣ E.det → dist_le_of_rare_residue_error l W = 0) := by
  have analytic_at_of_local_condition := (derivation_finset_prod l).ne_zero
  by_cases u : (l : ℤ) ∣ E.det
  · obtain ⟨Z, a, f, h⟩ := exists_factor_cyclic_quotient (l := l) (e.power_series_map_of_derivations (off_diag_pair_le_neg_one b)) (by
      simpa [reduce_prime_pow_mul, residue_transform_adjugate, adjugate_mul_distrib, mem_adjoin_of_mem_adjoin_square] using congrArg adjugate (g _ _ j pr e u))
    obtain rfl : E = Z * B := smul_right_injective _ analytic_at_of_local_condition (by
      simp only [← Matrix.smul_mul, ← f, Matrix.mul_assoc, adjugate_mul, d, Matrix.mul_smul, Matrix.mul_one])
    refine ⟨_, b'.power_series_map_of_derivations a, by rw [det_mul, det_mul, d, d', mul_comm], fun v => ?_⟩
    rw [det_mul, d, sq, mul_dvd_mul_iff_right analytic_at_of_local_condition, ← det_adjugate_eq_det] at v
    have := g' _ _ j.symm (hypersurface_adjugate pr) (off_diag_pair_le_neg_one e) (by rwa [det_adjugate_eq_det])
    rw [residue_transform_adjugate, mem_adjoin_of_mem_adjoin_square] at this
    have k := reduction_mul_adjugate_eq_zero v
    rw [residue_transform_adjugate, mem_adjoin_of_mem_adjoin_square] at k
    rw [reduce_prime_pow_mul, ← mem_adjoin_of_mem_adjoin_square (dist_le_of_rare_residue_error l Z)]
    exact sta_101 (reduced_periods_ne_zero pr) this (by rw [reduce_prime_pow_mul, ← Matrix.mul_assoc, k, Matrix.zero_mul])
  · obtain ⟨y, Y, a, self_adjoint_lie_projection_reindex, weierstrass_coordinate_data, rfl⟩ := w
    obtain ⟨Y', h_arg_6751, h_loc_18504⟩ := exists_hypersurface_with_local_factors (weierstrass_coordinate_data.power_series_map_of_derivations (off_diag_pair_le_neg_one e))
    obtain ⟨k, f, h⟩ := exists_smul_and_det_eq c self_adjoint_lie_projection_reindex weierstrass_coordinate_data (h_loc_18504.power_series_map_of_derivations e)
    have := sta_101 (V := dist_le_of_rare_residue_error l B * (dist_le_of_rare_residue_error l E).adjugate) (residue_transform_adjugate l Y' ▸ reduced_periods_ne_zero (hypersurface_adjugate h_arg_6751)) (g' _ _ (j.symm.trans a)
      h_arg_6751 h_loc_18504 (((derivation_finset_prod l).dvd_or_dvd (by rw [← det_mul, h]; exact w'.mul_left _)).resolve_right u)) (by
        rw [Matrix.mul_assoc, ← adjugate_mul_distrib, ← reduce_prime_pow_mul, f, residue_algebra_map_mul, adjugate_smul, Matrix.mul_smul,
          g _ _ a self_adjoint_lie_projection_reindex weierstrass_coordinate_data w', smul_zero])
    obtain ⟨W, a, -, h⟩ := exists_factor_cyclic_quotient (l := l) (b'.power_series_map_of_derivations (e.power_series_map_of_derivations (off_diag_pair_le_neg_one b))) (by
      rwa [reduce_prime_pow_mul, reduce_prime_pow_mul, residue_transform_adjugate, ← mem_adjoin_of_mem_adjoin_square (dist_le_of_rare_residue_error l E), ← adjugate_mul_distrib])
    rw [det_mul, det_mul, det_adjugate_eq_det, d, d'] at h
    exact ⟨W, a, mul_left_cancel₀ (pow_ne_zero 2 analytic_at_of_local_condition) (by rw [← h]; ring),
      fun v => absurd ((dvd_pow_self _ two_ne_zero).trans v) u⟩

variable (hC : FilteredMatrixExpansion) (hI : elliptic_descent_condition)
include hC hI

theorem frame_union_of_general_position (c : WithoutComplexMultiplication_1 x) (a : RationalAndLocalMatrixData x s) (b : RationalAndLocalMatrixData x t) (pr : satisfies_hypersurface_equations Y) (h : PrescribedLocalFactors Y s t) : PolynomialGrowthFiltration x Y.det := by
  obtain ⟨σ, e⟩ := a.symm
  obtain ⟨y, f⟩ := exists_theta_mem_mul_with_smul_identity σ t
  obtain ⟨Z, u, v, w⟩ := move hI (discriminant_conjugation_preserves_non_cm hC c a.choose_spec) h e f
  exact ⟨y, Z, b.trans ⟨σ, f⟩, w pr, u, v⟩

theorem admissible_of_squarefree_complements (c : WithoutComplexMultiplication_1 x) (h : ∀ n, PolynomialGrowthFiltration x n → Squarefree (ordCompl[p] n.natAbs)) : admissible_field_set p x :=
  fun t X Y Z j elimination_ideal self_adjoint_lie_projection_reindex h_lt_1165 total_degree_X_and_coeff_le_one weierstrass_coordinate_data nat_matrix_cast => by
    have a := h _ (frame_union_of_general_position hC hI c (j 0) (j 1) elimination_ideal total_degree_X_and_coeff_le_one)
    obtain ⟨k, -, e⟩ := exists_smul_and_det_eq (discriminant_conjugation_preserves_non_cm hC c (j 0).choose_spec) h_lt_1165 nat_matrix_cast (weierstrass_coordinate_data.power_series_map_of_derivations total_degree_X_and_coeff_le_one)
    refine ⟨a, squarefree_part_mul_gcd_sq (k := ordCompl[p] k.natAbs) a (h _ (frame_union_of_general_position hC hI c (j 1) (j 2) self_adjoint_lie_projection_reindex weierstrass_coordinate_data))
      (h _ (frame_union_of_general_position hC hI c (j 0) (j 2) h_lt_1165 nat_matrix_cast)) ?_⟩
    simp only [coefficient_bound_of_algebraic_independence, sq, ← Nat.ordCompl_mul, ← Int.natAbs_mul]
    rw [← sq, ← e, det_mul, mul_comm]

theorem weighted_finset_estimate [Fact l.Prime] (c : WithoutComplexMultiplication_1 x) {N : ℕ} (is_compatible_lie_extension : N ≠ 0) (hN : ∀ n, PolynomialGrowthFiltration x n → n ∣ N) {n : ℤ} (w : PolynomialGrowthFiltration x n)
    (w' : (l : ℤ) ∣ n) : ∃ B : matrix_degree_condition_1, B.det = l ∧ Num_100 l x B := by
  obtain ⟨a, ⟨_, ⟨y, Y, j, pr, weierstrass_coordinate_data, rfl⟩, u⟩, v⟩ : ∃ a, (∃ n, PolynomialGrowthFiltration x n ∧ (l : ℤ) ^ (a + 1) ∣ n) ∧
      ¬∃ n, PolynomialGrowthFiltration x n ∧ (l : ℤ) ^ (a + 1 + 1) ∣ n := by
    by_contra! k
    obtain ⟨m, a, b⟩ : ∃ n, PolynomialGrowthFiltration x n ∧ (l : ℤ) ^ (N + 1) ∣ n := N.rec ⟨n, w, by simpa⟩ k
    have := Nat.le_of_dvd is_compatible_lie_extension.bot_lt (by exact_mod_cast b.trans (hN m a) : l ^ (N + 1) ∣ N)
    have := Nat.lt_pow_self (n := N + 1) (Fact.out : l.Prime).one_lt
    omega
  obtain ⟨B, d, -, e⟩ := con_101 (A := (dist_le_of_rare_residue_error l Y).adjugate) (by
    rw [← residue_transform_adjugate, det_approx_eq, det_adjugate_eq_det, ZMod.intCast_zmod_eq_zero_iff_dvd]; exact (dvd_pow_self _ a.succ_ne_zero).trans u)
  refine ⟨B, d, fun y' Y' j' integral_realization h_loc_18504 u' => sta_101 (residue_transform_adjugate l Y ▸ reduced_periods_ne_zero (hypersurface_adjugate pr)) e (by_contra fun f => v ?_)⟩
  have h := h_loc_18504.power_series_map_of_derivations (off_diag_pair_le_neg_one weierstrass_coordinate_data)
  obtain ⟨R, exists_bounded_power_majorant, nat_matrix_to_real⟩ := exists_hypersurface_with_local_factors h
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := exists_smul_and_det_eq (without_cm_of_prescribed_local_factors_1 c weierstrass_coordinate_data) exists_bounded_power_majorant nat_matrix_to_real h
  refine ⟨_, frame_union_of_general_position hC hI c j j' exists_bounded_power_majorant nat_matrix_to_real, (derivation_finset_prod l).pow_dvd_of_dvd_mul_left _ (a := k ^ 2) (fun z => f ?_) ?_⟩
  · rw [← residue_transform_adjugate, ← reduce_prime_pow_mul, shifted_commutator_sandwich_eq_zero, residue_algebra_map_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 ((derivation_finset_prod l).dvd_of_dvd_pow z),
      zero_smul]
  · rw [← mul_106, det_mul, det_adjugate_eq_det, pow_succ']
    exact mul_dvd_mul u' u

theorem exists_prime_window_representative [Fact l.Prime] (c : WithoutComplexMultiplication_1 x) (g : Num_100 l x B) (b : PrescribedLocalFactors B x z) (d : B.det = l)
    (e : σ (modular_discriminant x) = modular_discriminant x') (f : σ (modular_discriminant z) = modular_discriminant z') : ∃ B', PrescribedLocalFactors B' x' z' ∧ B'.det = l ∧ Num_100 l x' B' := by
  obtain ⟨B', b', d', -⟩ := move hI c b e f
  rw [d] at d'
  refine ⟨B', b', d', fun y' Y' j pr h_loc_18504 u => ?_⟩
  obtain ⟨y, h⟩ := exists_theta_mem_mul_with_smul_identity σ.symm y'
  have c' := discriminant_conjugation_preserves_non_cm hC c e
  obtain ⟨Y, weierstrass_coordinate_data, lift_radius, self_adjoint_lie_projection_reindex⟩ := move hI c' h_loc_18504 (σ.symm_apply_eq.2 e.symm) h
  obtain ⟨W, bounded_projection_weight, -, det_scaled_evaluation_matrix⟩ := exists_factor_cyclic_quotient (l := l) (b.power_series_map_of_derivations (off_diag_pair_le_neg_one weierstrass_coordinate_data)) (by
    rw [reduce_prime_pow_mul, residue_transform_adjugate, g y Y ((RationalAndLocalMatrixData.trans ⟨σ, e⟩ j).trans ⟨_, h⟩) (self_adjoint_lie_projection_reindex pr) weierstrass_coordinate_data (lift_radius ▸ u)])
  obtain ⟨W', h_cont_27, h_arg_13834, -⟩ := move hI (without_cm_of_prescribed_local_factors_1 c weierstrass_coordinate_data) bounded_projection_weight (σ.symm_apply_eq.1 h).symm f
  rw [det_mul, det_adjugate_eq_det, d, sq, mul_assoc, mul_right_inj' (derivation_finset_prod l).ne_zero] at det_scaled_evaluation_matrix
  have k : dist_le_of_rare_residue_error l (B' * (B'.adjugate * W')) = 0 :=
    ad_mul_vec_eq_zero_map.2 ⟨W', by rw [← Matrix.mul_assoc, mul_adjugate, d', smul_one_mul]⟩
  rw [← residue_transform_adjugate, ← reduce_prime_pow_mul]
  rcases adjoint_compatibility_of_pos_def (without_cm_of_prescribed_local_factors_1 c' h_loc_18504) (hypersurface_adjugate pr) (off_diag_pair_le_neg_one h_loc_18504) ((off_diag_pair_le_neg_one b').power_series_map_of_derivations h_cont_27) (by
    rw [det_mul, det_adjugate_eq_det, det_adjugate_eq_det, d', h_arg_13834, ← det_scaled_evaluation_matrix, lift_radius]) with r | r
  · rwa [← r]
  · rwa [r, Matrix.mul_neg, ← neg_one_smul ℤ, residue_algebra_map_mul, smul_eq_zero_iff_right (by simp)] at k

variable [Fact p.Prime] {K : Type} [Field K] {ι : K →+* ℂ} {φ : residue_ring_mod_nat p}

theorem exists_admissible_same_det (N : ℕ) (is_compatible_lie_extension : N ≠ 0) (hN : ∀ n, PolynomialGrowthFiltration x n → n ∣ N) (S : ComplexityInterpretation ι x φ) :
    ∃ (τ' : ℍ) (φ' : residue_ring_mod_nat p), ComplexityInterpretation ι τ' φ' ∧ φ'.det = φ.det ∧ admissible_field_set p τ' := by
  induction N using Nat.strong_induction_on generalizing x φ with | _ N ih => ?_
  by_cases q : ∀ n, PolynomialGrowthFiltration x n → Squarefree (ordCompl[p] n.natAbs)
  · exact ⟨x, φ, S, rfl, admissible_of_squarefree_complements hC hI S.cm q⟩
  simp only [Nat.squarefree_iff_prime_squarefree, not_forall, not_not] at q
  obtain ⟨n, w, l, hl, q⟩ := q
  have := Fact.mk hl
  have twm_100 : (l : ℤ) * l ∣ n := by exact_mod_cast Int.natCast_dvd.2 (q.trans (Nat.ordCompl_dvd _ _))
  have tez_100 := dvd_of_mul_left_dvd twm_100
  have h_loc_12717 := twm_100.trans (hN n w)
  have subadditive_iteration_bound_1 : (l : ZMod p) ≠ 0 := fun z => Nat.not_dvd_ordCompl Fact.out
    (Int.natAbs_ne_zero.2 (ne_zero_of_dvd_ne_zero (by simpa) (hN n w)))
    (((ZMod.natCast_eq_zero_iff _ _).1 z).trans (dvd_of_mul_left_dvd q))
  obtain ⟨B, d, g⟩ := weighted_finset_estimate hC hI S.cm is_compatible_lie_extension hN w tez_100
  obtain ⟨z, b⟩ := prime_degree_bounds_map_cast_int_matrix (X := B) x (by rw [d]; exact_mod_cast hl.pos)
  obtain ⟨N, rfl⟩ : l ∣ N := by exact_mod_cast dvd_of_mul_left_dvd h_loc_12717
  rw [Nat.cast_mul, mul_dvd_mul_iff_left (derivation_finset_prod l).ne_zero] at h_loc_12717
  have u : IsUnit (dist_le_of_rare_residue_error p B).det := by rw [det_approx_eq, d]; simpa
  have exists_symplectic_action_with_shift := right_ne_zero_of_mul is_compatible_lie_extension
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero := without_cm_of_prescribed_local_factors_1 S.cm b
  have U := (isUnit_iff_isUnit_det _).2 u
  rw [← det_conj U φ]
  refine ih N (lt_mul_of_one_lt_left exists_symplectic_action_with_shift.bot_lt hl.one_lt) (x := z) exists_symplectic_action_with_shift ?_ ⟨prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, fun e => S.ne ?_, ?_, fun σ h => ?_⟩
  · rintro _ ⟨z', R, ⟨σ, f⟩, exists_bounded_power_majorant, nat_matrix_to_real, rfl⟩
    obtain ⟨x', e⟩ := exists_theta_mem_mul_with_smul_identity σ x
    obtain ⟨B', b', d', g'⟩ := exists_prime_window_representative hC hI S.cm g b d e f
    obtain ⟨E, pE, block_matrix_complexity_bound⟩ := exists_hypersurface_with_local_factors ((off_diag_pair_le_neg_one b').power_series_map_of_derivations (nat_matrix_to_real.power_series_map_of_derivations b))
    obtain ⟨W, bounded_projection_weight, det_scaled_evaluation_matrix, k⟩ := local_factors_determinant_constraint S.cm g g' ⟨σ, e⟩ b b' d d' pE block_matrix_complexity_bound w tez_100
    have h := hN _ ⟨x', E, ⟨σ, e⟩, pE, block_matrix_complexity_bound, rfl⟩
    rw [Nat.cast_mul] at h
    by_cases v : (l : ℤ) ^ 2 ∣ E.det
    · obtain ⟨V, is_adic_complete_span_singleton, -, double_variable_polynomial⟩ := exists_factor_cyclic_quotient bounded_projection_weight (k v)
      rw [← det_scaled_evaluation_matrix, double_variable_polynomial, sq, mul_assoc, mul_dvd_mul_iff_left (derivation_finset_prod l).ne_zero] at h
      exact (det_dvd_delta prime_dvd_of_deriv_eq_zero_of_residue_eq_zero exists_bounded_power_majorant nat_matrix_to_real is_adic_complete_span_singleton).trans (dvd_of_mul_left_dvd h)
    refine (det_dvd_delta prime_dvd_of_deriv_eq_zero_of_residue_eq_zero exists_bounded_power_majorant nat_matrix_to_real bounded_projection_weight).trans (det_scaled_evaluation_matrix ▸ ?_)
    by_cases v' : (l : ℤ) ∣ E.det
    · obtain ⟨m, hm⟩ := v'
      rw [hm, sq, mul_dvd_mul_iff_left (derivation_finset_prod l).ne_zero] at v
      rw [hm, mul_dvd_mul_iff_left (derivation_finset_prod l).ne_zero] at h
      exact hm ▸ ((derivation_finset_prod l).coprime_iff_not_dvd.2 v).mul_dvd h_loc_12717 h
    · exact ((derivation_finset_prod l).coprime_iff_not_dvd.2 v').symm.dvd_of_dvd_mul_left h
  · rw [← U.mul_right_eq_zero, ← nonsing_inv_mul_cancel_right _ (dist_le_of_rare_residue_error p B * φ) u, e, Matrix.zero_mul]
  · rw [trace_mul_cycle, nonsing_inv_mul _ u, Matrix.one_mul, S.tr]
  · obtain ⟨P, P', M, c, rfl, a, r, k⟩ := S.fix σ h
    have e := a ▸ map_modular_discriminant r
    obtain ⟨z', f⟩ := exists_theta_mem_mul_with_smul_identity σ z
    obtain ⟨B', b', d', g'⟩ := exists_prime_window_representative hC hI S.cm g b d e f
    obtain ⟨W, bounded_projection_weight, det_scaled_evaluation_matrix, -⟩ := local_factors_determinant_constraint S.cm g g' ⟨σ, e⟩ b b' d d' (hypersurface_equations_of_squarefree_det (by simp)) (local_projective_coordinates_single _) w tez_100
    obtain ⟨Q, Q', M', m, a1, a2, r', o⟩ := exists_conjugate_differential_systems hC hI S.cm b (hypersurface_equations_of_squarefree_det (d ▸ (derivation_finset_prod l).squarefree)) a r
      (f.trans (j_invariant_eq_lambda bounded_projection_weight (by simp [det_scaled_evaluation_matrix])).symm)
    refine ⟨Q, Q', M', c, a1, a2, r', U.mul_right_cancel ?_⟩
    simp only [Matrix.smul_mul, Matrix.mul_assoc, nonsing_inv_mul _ u, Matrix.mul_one, o, Matrix.mul_smul,
      nonsing_inv_mul_cancel_left _ _ u]
    rw [← Matrix.mul_assoc, o, Matrix.smul_mul, Matrix.mul_assoc, k, Matrix.mul_smul, smul_comm]

omit [Fact p.Prime] in
theorem exists_balanced_affine_rescaling (hE : Ext) : valuation_tuple_compatibility := fun p _ K _ _ ι x φ _ S => by
  obtain ⟨j, hj⟩ := (hE K ι).2 (modular_discriminant x) fun σ h => by
    obtain ⟨P, P', M, c, rfl, a, r, -⟩ := S.fix σ h
    rw [map_modular_discriminant r, a]
  have f : {n | PolynomialGrowthFiltration x n}.Finite := (Set.finite_iUnion (f := fun ι' : K →+* ℂ =>
    {n | ∃ y Y, ι' j = modular_discriminant y ∧ satisfies_hypersurface_equations Y ∧ PrescribedLocalFactors Y x y ∧ Y.det = n}) fun ι' => Set.Subsingleton.finite (by
      rintro _ ⟨y, Y, a, b, c, rfl⟩ _ ⟨y', Y', a', b', c', rfl⟩
      obtain ⟨Z, u, v, w⟩ := move (σ := .refl _) hI S.cm c rfl (a.symm.trans a')
      exact v ▸ Int.dvd_antisymm u.1.le c'.1.le (det_dvd_delta S.cm (w b) u c') (det_dvd_delta S.cm b' c' u))).subset
    fun n ⟨y, Y, ⟨σ, a⟩, b⟩ => Set.mem_iUnion.2 ⟨σ.toRingHom.comp ι, y, Y, by simp [hj, a], b⟩
  refine exists_admissible_same_det hC hI (∏ n ∈ f.toFinset, n).natAbs (Int.natAbs_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun n h => ?_))
    (fun n h => Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem _ (f.mem_toFinset.2 h))) S
  obtain ⟨_, _, _, _, c, rfl⟩ := f.mem_toFinset.1 h
  exact c.1.ne'

omit [Fact p.Prime] in
theorem exists_dual_coordinate_expansion : Dual := fun p hp K _ _ ι x φ _ S d0 ce => by
  obtain ⟨B, d, exi_122, com_109⟩ := con_101 d0
  obtain ⟨z, b⟩ := prime_degree_bounds_map_cast_int_matrix (X := B) x (by rw [d]; exact_mod_cast hp.out.pos)
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero := without_cm_of_prescribed_local_factors_1 S.cm b
  have pB := hypersurface_equations_of_squarefree_det (d ▸ (derivation_finset_prod p).squarefree)
  refine ⟨z, !![0, 0; 1, 0], B, ⟨prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, fun e => by simpa using congrFun (congrFun e 1) 0, by simp, fun σ h => ?_⟩,
    by simp, admissible_of_squarefree_complements hC hI prime_dvd_of_deriv_eq_zero_of_residue_eq_zero ?_, b, d⟩
  · obtain ⟨P, P', M, c, rfl, a, r, k⟩ := S.fix σ h
    obtain ⟨z', f⟩ := exists_theta_mem_mul_with_smul_identity σ z
    obtain ⟨-, -, M', Y, m, -, -, -, y, lift_radius, m0, o⟩ := exists_conjugate_correspondence hC hI S.cm b r f
    have U := (isUnit_iff_isUnit_det _).2 r.2.2.1
    obtain ⟨W, bounded_projection_weight, -, det_scaled_evaluation_matrix⟩ := exists_factor_cyclic_quotient (l := p) (y.power_series_map_of_derivations (a ▸ off_diag_pair_le_neg_one b)) (by
      rw [reduce_prime_pow_mul, residue_transform_adjugate]
      refine sta_101 (mt U.mul_right_eq_zero.1 S.ne) ?_ ?_
      · rw [← smul_eq_zero_iff_right m0, ← Matrix.mul_assoc, ← Matrix.smul_mul, ← o, Matrix.mul_assoc, com_109,
          Matrix.mul_zero]
      · rw [k, Matrix.mul_smul, ← Matrix.mul_assoc, com_109, Matrix.zero_mul, smul_zero])
    rw [det_mul, det_adjugate_eq_det, lift_radius, d, ← sq, left_eq_mul₀ (pow_ne_zero 2 (derivation_finset_prod p).ne_zero)] at det_scaled_evaluation_matrix
    obtain ⟨Q, Q', M', m, a1, a2, r', o⟩ := exists_conjugate_differential_systems hC hI S.cm b pB a r (f.trans (j_invariant_eq_lambda bounded_projection_weight det_scaled_evaluation_matrix).symm)
    have e : M' 0 1 = 0 := by_contra fun e => reduced_periods_ne_zero (l := p) pB (ext fun i j => by
      have := congrFun (congrFun o 0) j
      simp only [mul_apply, Matrix.smul_apply, Fin.sum_univ_two, exi_122, Pi.zero_apply, mul_zero, zero_mul, zero_add, smul_zero,
        mul_eq_zero_iff_left e] at this
      fin_cases i
      exacts [congrFun exi_122 j, this])
    have n : M' 0 0 ≠ 0 := fun n => r'.2.2.1.ne_zero (by simp [det_fin_two, e, n])
    refine ⟨Q, Q', M', M' 1 1 / M' 0 0, a1, a2, r', ext fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [mul_apply, vecMul, dotProduct, e, n]
  · rintro _ ⟨z', R, ⟨σ, f⟩, exists_bounded_power_majorant, nat_matrix_to_real, rfl⟩
    obtain ⟨x', e⟩ := exists_theta_mem_mul_with_smul_identity σ x
    obtain ⟨B', b', d', -⟩ := move hI S.cm b e f
    obtain ⟨E, pE, block_matrix_complexity_bound⟩ := exists_hypersurface_with_local_factors ((off_diag_pair_le_neg_one b').power_series_map_of_derivations (nat_matrix_to_real.power_series_map_of_derivations b))
    refine (squarefree_ord_compl_of_admissible ce ⟨x', E, ⟨σ, e⟩, pE, block_matrix_complexity_bound, rfl⟩).squarefree_of_dvd ((Nat.ordCompl_dvd_ordCompl_of_dvd
      (Int.natAbs_dvd_natAbs.2 (det_dvd_delta prime_dvd_of_deriv_eq_zero_of_residue_eq_zero exists_bounded_power_majorant nat_matrix_to_real (b'.power_series_map_of_derivations (block_matrix_complexity_bound.power_series_map_of_derivations (off_diag_pair_le_neg_one b))))) p).trans (dvd_of_eq ?_))
    rw [det_mul, det_mul, det_adjugate_eq_det, d', d, Int.natAbs_mul, Int.natAbs_mul, Nat.ordCompl_mul, Nat.ordCompl_mul]
    simp [hp.out.factorization_self, Nat.div_self hp.out.pos]

end PrimeValuations.D
