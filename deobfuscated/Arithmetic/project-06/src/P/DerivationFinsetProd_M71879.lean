module
public import P.PowDvdOfMemSupSpan_M37672
public import P.ModularValuationEstimates_M29293
public import P.UpperHalfPlaneValueNeZero_M43155

@[expose] public section

open Corollaries_1 UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace PrimeValuations.D
open H
variable {X Y B : matrix_degree_condition_1} {s t s' t' : ℍ} {σ : ℂ ≃+* ℂ}

theorem valuation_comparison_of_linear_forms (t : ℍ) : ∃ P : DifferentialGeneratingSystem, P.τ = t :=
  let ⟨u, h⟩ := IsAlgClosed.exists_pow_nat_eq (upper_half_plane_value t) (n := 6) (by norm_num); ⟨⟨t, u, h⟩, rfl⟩

theorem c_four_cube_eq_discriminant (P : DifferentialGeneratingSystem) : P.c₄ ^ 3 = modular_discriminant P.τ := by
  rw [← modular_polynomial_condition_holds, modular_value_1, ← P.scaled_ball_mean_le_integral, DifferentialGeneratingSystem.c₄]; ring

theorem c_six_sq_eq_discriminant_sub (P : DifferentialGeneratingSystem) : P.c₆ ^ 2 = modular_discriminant P.τ - 1728 := by
  have := upper_half_plane_value_ne_zero_1 P.τ
  rw [← modular_polynomial_condition_holds, modular_value_1, DifferentialGeneratingSystem.c₆, div_pow, ← pow_mul, P.scaled_ball_mean_le_integral, div_sub' this]
  rw [upper_half_plane_value]; ring

theorem coordinate_derivative_of_simple_root {a b : ℂ} {n : ℕ} (h : a ^ (n + 1) = b ^ (n + 1)) : ∃ w, w ^ (n + 1) = 1 ∧ a = b / w := by
  rcases eq_or_ne a 0 with rfl | z
  · exact ⟨1, by simp, by simp [pow_eq_zero_iff n.succ_ne_zero |>.1 (h.symm.trans (by simp))]⟩
  have z' := pow_ne_zero (n + 1) z
  have : b ≠ 0 := fun e => z' (by simp [h, e])
  exact ⟨b / a, by rw [div_pow, ← h, div_self z'], by field_simp⟩

theorem lie_representation_subquotient (P : DifferentialGeneratingSystem) (h : σ (modular_discriminant P.τ) = modular_discriminant t) : ∃ Q : DifferentialGeneratingSystem, Q.τ = t ∧ σ P.c₄ = Q.c₄ ∧ σ P.c₆ = Q.c₆ := by
  obtain ⟨Q, rfl⟩ := valuation_comparison_of_linear_forms t
  obtain ⟨w, tez_100, twm_100⟩ := coordinate_derivative_of_simple_root (n := 2) (a := σ P.c₄) (b := Q.c₄) (by rw [← map_pow, c_four_cube_eq_discriminant, c_four_cube_eq_discriminant, h])
  obtain ⟨e, e1, e2⟩ := coordinate_derivative_of_simple_root (n := 1) (a := σ P.c₆) (b := Q.c₆) (by
    rw [← map_pow, c_six_sq_eq_discriminant_sub, c_six_sq_eq_discriminant_sub, map_sub, h, map_ofNat])
  refine ⟨⟨Q.τ, Q.u * (e * w ^ 2), ?_⟩, rfl, twm_100.trans ?_, e2.trans ?_⟩
  · rw [← Q.scaled_ball_mean_le_integral]; grind
  · rw [DifferentialGeneratingSystem.c₄, DifferentialGeneratingSystem.c₄, div_div]; grind
  · rw [DifferentialGeneratingSystem.c₆, DifferentialGeneratingSystem.c₆, div_div]; grind

theorem prime_degree_bounds_map_cast_int_matrix (s : ℍ) (h : 0 < X.det) : ∃ t, PrescribedLocalFactors X s t := by
  have z : (X 1 0 : ℂ) * s + X 1 1 ≠ 0 := fun z => by
    have a : X 1 0 = 0 := by simpa [s.im_ne_zero] using congrArg Complex.im z
    have b : X 1 1 = 0 := by simpa [a] using z
    simp [det_fin_two, a, b] at h
  refine ⟨⟨(X 0 0 * s + X 0 1) / (X 1 0 * s + X 1 1), ?_⟩, h, (mul_div_cancel₀ _ z).symm⟩
  rw [Complex.div_im, ← sub_div]
  refine div_pos ((mul_pos (Int.cast_pos.2 h : (0 : ℝ) < _) s.im_pos).trans_eq ?_) (Complex.normSq_pos.2 z)
  simp [det_fin_two]; ring

theorem j_invariant_eq_lambda (h : PrescribedLocalFactors X s t) (e : X.det = 1) : modular_discriminant s = modular_discriminant t :=
  (modular_valuation_condition_holds.2 _ _).2 ⟨⟨X, e⟩, prescribed_local_factors_unique (finite_measure_condition_2.prescribed_local_factors_smul_1 ⟨X, e⟩ s) h⟩

theorem _root_.Corollaries_1.PrescribedLocalFactors.power_series_map_of_derivations (h : PrescribedLocalFactors X t t') (h' : PrescribedLocalFactors Y s t) : PrescribedLocalFactors (X * Y) s t' :=
  finite_measure_condition_2.PrescribedLocalFactors.mul h h'

theorem det_integer_smul (k : ℤ) (X : matrix_degree_condition_1) : (k • X).det = k ^ 2 * X.det := by rw [det_smul, Fintype.card_fin]

theorem local_projective_coordinates_single (s : ℍ) : PrescribedLocalFactors 1 s s := ⟨by simp, by simp⟩

theorem without_cm_of_prescribed_local_factors_1 (c : WithoutComplexMultiplication_1 s) (h : PrescribedLocalFactors X s t) : WithoutComplexMultiplication_1 t := fun Y y => by
  obtain ⟨k, e⟩ := c _ ((off_diag_pair_le_neg_one h).power_series_map_of_derivations (y.power_series_map_of_derivations h))
  have e2 : X.det ^ 2 • Y = (X.det * k) • (1 : matrix_degree_condition_1) := by
    have := congrArg (fun Z => X * Z * X.adjugate) e
    simp only [← Matrix.mul_assoc, mul_adjugate, Matrix.mul_assoc _ X, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, smul_smul] at this
    rw [sq, this, mul_comm]
  have d := pow_ne_zero 2 h.1.ne'
  have a := congrFun (congrFun e2 0) 0
  exact ⟨Y 0 0, smul_right_injective _ d (by
    simp only [Matrix.smul_apply, smul_eq_mul, one_apply_eq, mul_one] at a
    simp only [e2, smul_smul, a])⟩

theorem exists_smul_and_det_eq (c : WithoutComplexMultiplication_1 s) (pr : satisfies_hypersurface_equations X) (h : PrescribedLocalFactors X s t) (h' : PrescribedLocalFactors Y s t) :
    ∃ k : ℤ, Y = k • X ∧ Y.det = k ^ 2 * X.det :=
  let ⟨k, _, e⟩ := exists_integer_multiple_of_non_cm c pr h h'; ⟨k, e, e ▸ det_integer_smul _ _⟩

theorem det_dvd_delta (c : WithoutComplexMultiplication_1 s) (pr : satisfies_hypersurface_equations X) (h : PrescribedLocalFactors X s t) (h' : PrescribedLocalFactors Y s t) : X.det ∣ Y.det :=
  let ⟨_, _, e⟩ := exists_smul_and_det_eq c pr h h'; e ▸ dvd_mul_left _ _

theorem adjoint_compatibility_of_pos_def (c : WithoutComplexMultiplication_1 s) (pr : satisfies_hypersurface_equations X) (h : PrescribedLocalFactors X s t) (h' : PrescribedLocalFactors Y s t) (d : Y.det = X.det) :
    Y = X ∨ Y = -X := by
  obtain ⟨k, e, f⟩ := exists_smul_and_det_eq c pr h h'
  rw [d, eq_comm, mul_eq_right₀ h.1.ne', sq_eq_one_iff] at f
  exact f.imp (by simp [e, ·]) (by simp [e, ·])

theorem exists_hypersurface_with_local_factors (h : PrescribedLocalFactors X s t) : ∃ Y, satisfies_hypersurface_equations Y ∧ PrescribedLocalFactors Y s t := by
  obtain ⟨k, Y, a, b, rfl⟩ := exists_automorphism_determining_element h.1.ne'
  exact ⟨Y, b, (prescribed_local_factors_smul_iff a).1 h⟩

theorem mem_adjoin_of_mem_adjoin_square {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) : A.adjugate.adjugate = A := by
  simp [adjugate_adjugate']

theorem det_adjugate_eq_det : X.adjugate.det = X.det := by simp [det_adjugate]

theorem hypersurface_adjugate (h : satisfies_hypersurface_equations X) : satisfies_hypersurface_equations X.adjugate := fun k Y e =>
  h k Y.adjugate (by rw [← mem_adjoin_of_mem_adjoin_square X, e, adjugate_smul]; simp)

theorem hypersurface_equations_of_squarefree_det (h : Squarefree X.det) : satisfies_hypersurface_equations X := fun k Y e => h k ⟨Y.det, by rw [e, det_integer_smul, sq]⟩

theorem discriminant_conjugation_preserves_non_cm (hC : FilteredMatrixExpansion) (c : WithoutComplexMultiplication_1 s) (h : σ (modular_discriminant s) = modular_discriminant t) : WithoutComplexMultiplication_1 t := by
  obtain ⟨P, rfl⟩ := valuation_comparison_of_linear_forms s
  obtain ⟨Q, rfl, a, b⟩ := lie_representation_subquotient P h
  exact ((hC σ P).2 Q c a b).1

theorem move (hI : elliptic_descent_condition) (c : WithoutComplexMultiplication_1 s) (h : PrescribedLocalFactors X s t) (a : σ (modular_discriminant s) = modular_discriminant s') (b : σ (modular_discriminant t) = modular_discriminant t') :
    ∃ Y, PrescribedLocalFactors Y s' t' ∧ Y.det = X.det ∧ (satisfies_hypersurface_equations X → satisfies_hypersurface_equations Y) := by
  obtain ⟨P, rfl⟩ := valuation_comparison_of_linear_forms s
  obtain ⟨Q, rfl⟩ := valuation_comparison_of_linear_forms t
  obtain ⟨P', rfl⟩ := valuation_comparison_of_linear_forms s'
  obtain ⟨Q', rfl⟩ := valuation_comparison_of_linear_forms t'
  exact (hI σ P Q P' Q' X c h a b).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

theorem map_modular_discriminant {P P' : DifferentialGeneratingSystem} {N : ℕ} {M : residue_ring_mod_nat N} (h : Bou_100 σ P P' N M) : σ (modular_discriminant P.τ) = modular_discriminant P'.τ := by
  rw [← c_four_cube_eq_discriminant, map_pow, h.1, c_four_cube_eq_discriminant]

variable {l : ℕ} [Fact l.Prime]

theorem sta_101 {A U V : residue_ring_mod_nat l} (a : A ≠ 0) (u : U * A = 0) (v : V * A = 0) : U * V.adjugate = 0 := by
  obtain ⟨i, j, n⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! z
    exact a (ext z)
  have u0 := congrFun (congrFun u 0) j
  have u1 := congrFun (congrFun u 1) j
  have v0 := congrFun (congrFun v 0) j
  have v1 := congrFun (congrFun v 1) j
  simp only [mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at u0 u1 v0 v1
  ext x y
  refine (mul_eq_zero_iff_left n).1 ?_
  fin_cases i <;> fin_cases x <;> fin_cases y <;> simp [adjugate_fin_two, mul_apply, -mul_eq_zero] <;> grind

theorem ad_mul_vec_eq_zero_map : dist_le_of_rare_residue_error l X = 0 ↔ ∃ W, X = (l : ℤ) • W :=
  ⟨fun h => ⟨fun i j => X i j / l, ext fun i j => (Int.mul_ediv_cancel'
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 (congrFun (congrFun h i) j))).symm⟩,
    by rintro ⟨W, rfl⟩; rw [residue_algebra_map_mul]; simp⟩

theorem derivation_finset_prod (l : ℕ) [h : Fact l.Prime] : Prime (l : ℤ) := Nat.prime_iff_prime_int.1 h.out

theorem reduced_periods_ne_zero (h : satisfies_hypersurface_equations X) : dist_le_of_rare_residue_error l X ≠ 0 := fun z => let ⟨W, e⟩ := ad_mul_vec_eq_zero_map.1 z; (derivation_finset_prod l).not_isUnit (h _ W e)

theorem exists_factor_cyclic_quotient (h : PrescribedLocalFactors X s t) (z : dist_le_of_rare_residue_error l X = 0) :
    ∃ W, PrescribedLocalFactors W s t ∧ X = (l : ℤ) • W ∧ X.det = l ^ 2 * W.det := by
  obtain ⟨W, rfl⟩ := ad_mul_vec_eq_zero_map.1 z
  exact ⟨W, (prescribed_local_factors_smul_iff (derivation_finset_prod l).ne_zero).1 h, rfl, det_integer_smul _ _⟩

theorem reduction_mul_adjugate_eq_zero (h : (l : ℤ) ∣ X.det) : dist_le_of_rare_residue_error l X * (dist_le_of_rare_residue_error l X).adjugate = 0 := by
  rw [mul_adjugate, det_approx_eq, (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).2 h, zero_smul]

theorem con_101 {A : residue_ring_mod_nat l} (h : A.det = 0) : ∃ B : matrix_degree_condition_1, B.det = l ∧ dist_le_of_rare_residue_error l B 0 = 0 ∧ dist_le_of_rare_residue_error l B * A = 0 := by
  obtain ⟨w, n, e⟩ := exists_vecMul_eq_zero_iff.2 h
  have e := congrFun e
  simp only [vecMul, dotProduct, Fin.sum_univ_two, Pi.zero_apply] at e
  by_cases z : w 1 = 0
  · have : w 0 ≠ 0 := fun y => n (by ext i; fin_cases i <;> assumption)
    refine ⟨!![0, -l; 1, 0], by simp, by ext i; fin_cases i <;> simp, ext fun i j => ?_⟩
    have := e j
    fin_cases i <;> simp_all [mul_apply]
  · refine ⟨!![l, 0; (w 0 / w 1).val, 1], by simp, by ext i; fin_cases i <;> simp, ext fun i j => ?_⟩
    have := e j
    fin_cases i <;> simp [mul_apply]
    grind

theorem exists_conjugate_correspondence (hC : FilteredMatrixExpansion) (hI : elliptic_descent_condition) {P P' : DifferentialGeneratingSystem} {M : residue_ring_mod_nat l} (c : WithoutComplexMultiplication_1 P.τ) (h : PrescribedLocalFactors X P.τ t)
    (r : Bou_100 σ P P' l M) (e : σ (modular_discriminant t) = modular_discriminant t') : ∃ (Q Q' : DifferentialGeneratingSystem) (M' : residue_ring_mod_nat l) (Y : matrix_degree_condition_1) (k : ZMod l), Q.τ = t ∧
      Q'.τ = t' ∧ Bou_100 σ Q Q' l M' ∧ PrescribedLocalFactors Y P'.τ t' ∧ Y.det = X.det ∧ k ≠ 0 ∧ M' * dist_le_of_rare_residue_error l X = k • (dist_le_of_rare_residue_error l Y * M) := by
  obtain ⟨Q, rfl⟩ := valuation_comparison_of_linear_forms t
  obtain ⟨Q', rfl, a, b⟩ := lie_representation_subquotient Q e
  obtain ⟨M', r', -⟩ := ((hC σ Q).2 Q' (without_cm_of_prescribed_local_factors_1 c h) a b).2 l Fact.out
  obtain ⟨Y, y, d, -, f⟩ := hI σ P Q P' Q' X c h (map_modular_discriminant r) e
  rcases f l M M' Fact.out r r' with f | f
  · exact ⟨Q, Q', M', Y, 1, rfl, rfl, r', y, d, by simp, by simp [f]⟩
  · exact ⟨Q, Q', M', Y, -1, rfl, rfl, r', y, d, by simp, by simp [f]⟩

theorem exists_conjugate_differential_systems (hC : FilteredMatrixExpansion) (hI : elliptic_descent_condition) {P P' : DifferentialGeneratingSystem} {M : residue_ring_mod_nat l} (c : WithoutComplexMultiplication_1 P.τ) (h : PrescribedLocalFactors X P.τ t)
    (pr : satisfies_hypersurface_equations X) (u : P'.τ = P.τ) (r : Bou_100 σ P P' l M) (e : σ (modular_discriminant t) = modular_discriminant t) :
    ∃ (Q Q' : DifferentialGeneratingSystem) (M' : residue_ring_mod_nat l) (k : ZMod l), Q.τ = t ∧ Q'.τ = t ∧ Bou_100 σ Q Q' l M' ∧
      M' * dist_le_of_rare_residue_error l X = k • (dist_le_of_rare_residue_error l X * M) := by
  obtain ⟨Q, Q', M', Y, k, a, b, r', y, -, -, f⟩ := exists_conjugate_correspondence hC hI c h r e
  obtain ⟨n, -, rfl⟩ := exists_integer_multiple_of_non_cm c pr h (u ▸ y)
  exact ⟨Q, Q', M', k * n, a, b, r', by rw [f, residue_algebra_map_mul, Matrix.smul_mul, smul_smul]⟩

end PrimeValuations.D
