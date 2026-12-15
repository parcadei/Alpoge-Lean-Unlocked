import P.ExistsAnalyticInverseAdd_M67260
import P.MatrixReductionOfHeightBounds_M23114

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.IntegralPolynomial_2
open Matrix IsHypersurfacePresentation
open L (SurjectiveParabolicLieEndomorphism affine_map_intertwines parabolic_lie_automorphism_affine)
open R (pair_indexed_matrix map_lie_automorphism_iff)
open SiegelGeometry (real_matrix_of_int DifferentialHeightData)
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
open scoped Kronecker
variable {n : ℕ} {Λ : IntegralLieBracket n} {S S' : Type} [CommRing S] [CommRing S'] {P Q : transform_compatible n S}

theorem uniform_bound_self_adjoint_integral_matrix (det_102 : SiegelGeometry.obs_100) (κ : Type) [Fintype κ] [DecidableEq κ] {c : ℝ} (hc : 0 < c) : ∃ C : ℝ, ∀ (Q A P P' : Matrix κ κ ℝ)
    (Z : Matrix κ κ ℤ) χ (ν : ℝ), P * P' = 1 → real_matrix_of_int Z = P' * A * P → DifferentialHeightData c (Pᵀ * Q * P) χ → Q.det ≠ 0 → Aᵀ * Q = Q * A → 0 < ν →
      (A * A).trace ≤ ν → ∀ i j, |(Z i j : ℝ)| ≤ C * ν := (R.uniform_bound_self_adjoint_integral_matrix det_102 κ hc).imp fun C H Q A P P' Z χ ν e z w d s h0 t => by
  have o : real_matrix_of_int (1 : Matrix κ κ ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  have e2 : ∀ X, P * (P' * X) = X := fun X => by rw [← mul_assoc, e, one_mul]
  have spe_100 : ∀ X, P'ᵀ * (Pᵀ * X) = X := fun X => by rw [← mul_assoc, ← transpose_mul, e, transpose_one, one_mul]
  have := (isUnit_det_of_right_inverse e).ne_zero
  simpa only [mul_one, one_mul] using H (Pᵀ * Q * P) Z 1 1 χ ν (mul_one _) (by rwa [o, transpose_one, one_mul, mul_one])
    (by rw [det_mul, det_mul, det_transpose]; positivity) (by
      simp only [z, transpose_mul, mul_assoc, e2, spe_100]; rw [← mul_assoc _ Q, s, mul_assoc]) h0 (by
      simp only [z, mul_assoc, e2]; rwa [trace_mul_comm, mul_assoc, mul_assoc, e, mul_one])
theorem map_ad_intertwining (f : S →+* S') (h : SurjectiveParabolicLieEndomorphism Λ P) : SurjectiveParabolicLieEndomorphism Λ (P.map f) := map_lie_automorphism_iff.2 (by
  ext k p; simpa [mul_apply, pair_indexed_matrix] using congrArg f (congrFun (congrFun (map_lie_automorphism_iff.1 h) k) p))
abbrev preserves_product_and_polynomial (n : ℕ) := (Fin n × Fin n) ⊕ Fin n
def IsTerm (P : transform_compatible n S) : Matrix (preserves_product_and_polynomial n) (preserves_product_and_polynomial n) S := fromBlocks (P ⊗ₖ P) 0 0 P
theorem term_map_mul : IsTerm (P * Q) = IsTerm P * IsTerm Q := by simp [IsTerm, fromBlocks_multiply, mul_kronecker_mul]
theorem term_transform_mul_eq_one (h : P * Q = 1) : IsTerm P * IsTerm Q = 1 := by rw [← term_map_mul, h, IsTerm, one_kronecker_one, fromBlocks_one]
theorem map_term_transform (f : S →+* S') : (IsTerm P).map f = IsTerm (P.map f) := by ext (a | a) (b | b) <;> simp [IsTerm]
theorem transpose_term : (IsTerm P)ᵀ = IsTerm Pᵀ := by ext (a | a) (b | b) <;> simp [IsTerm]
theorem matrix_term_mem {A : Subring S} (h : P ∈ A.matrix) : IsTerm P ∈ A.matrix := by
  rintro (a | a) (b | b)
  exacts [A.mul_mem (h _ _) (h _ _), zero_mem _, zero_mem _, h _ _]
variable (Λ S) in
def local_bracket_compatibility := adjugate (scaled_mul_mem_filtration Λ S ⊗ₖ scaled_mul_mem_filtration Λ S)
variable (Λ S) in
def fin_100 : Matrix (preserves_product_and_polynomial n) (preserves_product_and_polynomial n) S := fromBlocks 0 (-(local_bracket_compatibility Λ S * (pair_indexed_matrix Λ S)ᵀ * scaled_mul_mem_filtration Λ S)) ((scaled_mul_mem_filtration Λ S ⊗ₖ scaled_mul_mem_filtration Λ S).det • pair_indexed_matrix Λ S) 0
theorem map_coefficient_compatibility (f : S →+* S') : (fin_100 Λ S).map f = fin_100 Λ S' := by
  have k : f.mapMatrix (scaled_mul_mem_filtration Λ S ⊗ₖ scaled_mul_mem_filtration Λ S) = scaled_mul_mem_filtration Λ S' ⊗ₖ scaled_mul_mem_filtration Λ S' := by ext; simp [scaled_mul_mem_filtration]
  rw [fin_100, fin_100, local_bracket_compatibility, local_bracket_compatibility, ← k, ← f.map_adjugate, ← f.map_det]
  generalize scaled_mul_mem_filtration Λ S ⊗ₖ scaled_mul_mem_filtration Λ S = K
  generalize adjugate K = K', K.det = d
  ext (a | a) (b | b) <;> simp [pair_indexed_matrix, scaled_mul_mem_filtration, mul_apply]
theorem coefficient_matrix_mem (A : Subring S) : fin_100 Λ S ∈ A.matrix := map_coefficient_compatibility (Int.castRingHom S) ▸ fun i j => intCast_mem A (fin_100 Λ ℤ i j)
theorem tensor_filtration_det_ne_zero {F : Type} [Field F] [CharZero F] (D : IsHypersurfacePresentation) : (scaled_mul_mem_filtration D.L F ⊗ₖ scaled_mul_mem_filtration D.L F).det ≠ 0 := by
  rw [det_kronecker]; exact mul_ne_zero (pow_ne_zero _ (L.killing_det_ne_zero D.mem)) (pow_ne_zero _ (L.killing_det_ne_zero D.mem))
theorem coefficient_matrix_commutes (u : IsUnit (scaled_mul_mem_filtration Λ S ⊗ₖ scaled_mul_mem_filtration Λ S)) (h : SurjectiveParabolicLieEndomorphism Λ P) (e : P * Q = 1) : fin_100 Λ S * IsTerm P = IsTerm P * fin_100 Λ S := by
  have shifted_commutator_sandwich_eq_zero : scaled_mul_mem_filtration Λ S * P = Qᵀ * scaled_mul_mem_filtration Λ S := by
    nth_rewrite 2 [← h.scaled_mul_mem_filtration e]
    rw [← mul_assoc, ← mul_assoc, ← transpose_mul, e, transpose_one, one_mul]
  have mul_106 : (P ⊗ₖ P) * local_bracket_compatibility Λ S = local_bracket_compatibility Λ S * (Q ⊗ₖ Q)ᵀ := u.mul_left_cancel (by
    rw [← mul_assoc, ← mul_assoc, ← mul_kronecker_mul, shifted_commutator_sandwich_eq_zero, mul_kronecker_mul, kroneckerMap_transpose, mul_assoc, local_bracket_compatibility, mul_adjugate,
      mul_smul_comm, smul_mul_assoc, mul_one, one_mul])
  simp only [fin_100, IsTerm, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_smul, Matrix.smul_mul,
    map_lie_automorphism_iff.1 h, Matrix.mul_neg, Matrix.neg_mul, smul_zero, neg_zero]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_106, Matrix.mul_assoc _ _ P, shifted_commutator_sandwich_eq_zero, Matrix.mul_assoc _ _ (pair_indexed_matrix Λ S)ᵀ, ← transpose_mul,
    ← map_lie_automorphism_iff.1 (h.exi_104 e), transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
theorem basepoint_term_commutes (D : IsHypersurfacePresentation) : (fin_100 D.L ℝ)ᵀ * IsTerm (D.exists_exponential_summability D.y₀) = IsTerm (D.exists_exponential_summability D.y₀) * fin_100 D.L ℝ := by
  have q : D.exists_exponential_summability D.y₀ = -((affine_map_intertwines D.L D.y₀)ᵀ * scaled_mul_mem_filtration D.L ℝ) := by rw [R.integer_matrix_certificate_spec D.mem]; rfl
  have auxiliary_polynomial_substitution_1 : (D.exists_exponential_summability D.y₀)ᵀ = D.exists_exponential_summability D.y₀ := D.mem.2.1
  have a1 : ((scaled_mul_mem_filtration D.L ℝ ⊗ₖ scaled_mul_mem_filtration D.L ℝ).det • pair_indexed_matrix D.L ℝ)ᵀ * D.exists_exponential_summability D.y₀ =
      (D.exists_exponential_summability D.y₀ ⊗ₖ D.exists_exponential_summability D.y₀) * -(local_bracket_compatibility D.L ℝ * (pair_indexed_matrix D.L ℝ)ᵀ * scaled_mul_mem_filtration D.L ℝ) := by
    rw [q, show ∀ X : transform_compatible D.n ℝ, (-X) ⊗ₖ (-X) = X ⊗ₖ X from fun X => by ext; simp, mul_kronecker_mul, kroneckerMap_transpose,
      Matrix.mul_neg, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ (local_bracket_compatibility D.L ℝ),
      local_bracket_compatibility, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← transpose_mul (pair_indexed_matrix D.L ℝ), ← map_lie_automorphism_iff.1 (parabolic_lie_automorphism_affine D.mem.1),
      transpose_mul, transpose_smul, Matrix.smul_mul]
  have a2 := congrArg transpose a1
  rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, auxiliary_polynomial_substitution_1, transpose_transpose] at a2
  simp only [fin_100, IsTerm, fromBlocks_transpose, fromBlocks_multiply, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, a1, a2]
def exists_bounded_conjugate_cocharacter (f : S →+* S') : (transform_compatible n S)ˣ →* (transform_compatible n S')ˣ := Units.map f.mapMatrix.toMonoidHom
variable (D : IsHypersurfacePresentation)
def PlaneCurveParametrizationData (P : (transform_compatible D.n ℚ)ˣ) : Prop := (∃ N, polynomial_ideal_point_set_condition N P.1) ∧ ∀ l : prime_matrix_type 0, ∃ g k : (transform_compatible D.n ℚ_[l.1.1])ˣ, SurjectiveParabolicLieEndomorphism D.L g.1 ∧
  k.1 ∈ (PadicInt.subring _).matrix ∧ k⁻¹.1 ∈ (PadicInt.subring _).matrix ∧ exists_bounded_conjugate_cocharacter (Rat.castHom _) P = g * k
def ReductionCompatible (c : ℝ) := {P // PlaneCurveParametrizationData D P ∧ ∃ χ, DifferentialHeightData c ((exists_bounded_conjugate_cocharacter (Rat.castHom ℝ) P).1ᵀ * D.exists_exponential_summability D.y₀ * (exists_bounded_conjugate_cocharacter (Rat.castHom ℝ) P).1) χ}
variable {D}
theorem exists_basis_with_residue_control (mul_vec_eq_zero_of_det_ne_zero : SiegelGeometry.TypeARootRelations) (det_102 : SiegelGeometry.obs_100) {c : ℝ} (hc : 0 < c) :
    (Set.range fun P : ReductionCompatible D c => P.1⁻¹.1 * pair_indexed_matrix D.L ℚ * (P.1.1 ⊗ₖ P.1.1)).Finite := by
  have m0 : 0 < min c (c ^ 2) := by positivity
  obtain ⟨C, H⟩ := uniform_bound_self_adjoint_integral_matrix det_102 (preserves_product_and_polynomial D.n) m0
  obtain ⟨N, hN⟩ := exists_nat_ge (C * (|(fin_100 D.L ℝ * fin_100 D.L ℝ).trace| + 1))
  refine ((Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-N : ℤ) N).image fun Z : Matrix (preserves_product_and_polynomial D.n) (preserves_product_and_polynomial D.n) ℤ =>
    (scaled_mul_mem_filtration D.L ℚ ⊗ₖ scaled_mul_mem_filtration D.L ℚ).det⁻¹ • (Z.map (Int.cast : ℤ → ℚ)).toBlocks₂₁).subset ?_
  rintro _ ⟨⟨P, ⟨_, adjoin_image_eq_top_of_base_change⟩, χ, w⟩, rfl⟩
  have twm_100 := ((mul_vec_eq_zero_of_det_ne_zero _ _ c _ χ hc w).2 _ χ w).1
  have analytic_tensor_entry := ((mul_vec_eq_zero_of_det_ne_zero _ _ _ _ _ m0 ((mul_vec_eq_zero_of_det_ne_zero _ Unit _ _ _ (pow_pos hc 2) twm_100).1 _ m0 (min_le_right _ _))).2 _ χ
    ((mul_vec_eq_zero_of_det_ne_zero _ Unit _ _ _ hc w).1 _ m0 (min_le_left _ _))).2
  have y : ∀ (F : Type) [Field F] [CharZero F], (IsTerm P⁻¹.1 * fin_100 D.L ℚ * IsTerm P.1).map (Rat.castHom F) =
      IsTerm (exists_bounded_conjugate_cocharacter (Rat.castHom F) P)⁻¹.1 * fin_100 D.L F * IsTerm (exists_bounded_conjugate_cocharacter (Rat.castHom F) P).1 := fun F _ _ => by
    rw [Matrix.map_mul, Matrix.map_mul, map_term_transform, map_term_transform, map_coefficient_compatibility]; rfl
  obtain ⟨Z, int_109⟩ : ∃ Z : Matrix _ _ ℤ, Z.map (Int.cast : ℤ → ℚ) = IsTerm P⁻¹.1 * fin_100 D.L ℚ * IsTerm P.1 :=
    ⟨.map _ Rat.num, Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (Nat.eq_one_iff_not_exists_prime_dvd.2 fun l hl =>
      not_dvd_den_of_padic_norm_le_one (q := ⟨⟨l, hl⟩, hl.ne_zero⟩) (by
        obtain ⟨g, k, a, b, b', e⟩ := adjoin_image_eq_top_of_base_change ⟨⟨l, hl⟩, hl.ne_zero⟩
        have := mul_mem (mul_mem (matrix_term_mem b') (coefficient_matrix_mem (Λ := D.L) _)) (matrix_term_mem b)
        rw [← one_mul (fin_100 _ _), ← term_transform_mul_eq_one g.inv_mul, mul_assoc (IsTerm g⁻¹.1), ← coefficient_matrix_commutes ((isUnit_iff_isUnit_det _).2 (tensor_filtration_det_ne_zero D).isUnit) a g.mul_inv,
          ← mul_assoc, ← mul_assoc, mul_assoc _ (IsTerm g.1), ← term_map_mul, ← term_map_mul, ← Units.val_mul, ← Units.val_mul, ← _root_.mul_inv_rev,
          ← e, ← y] at this
        exact this i j))⟩
  refine ⟨Z, fun i j => abs_le.1 ?_, ?_⟩
  · exact_mod_cast (H _ _ _ _ Z _ _ (term_transform_mul_eq_one (Units.mul_inv _)) (by rw [← y, ← int_109]; ext; simp [real_matrix_of_int])
      (by rw [transpose_term, ← term_map_mul, ← term_map_mul]; exact analytic_tensor_entry) (by
        have : 0 < (D.exists_exponential_summability D.y₀).det := D.mem.2.det_pos
        rw [IsTerm, det_fromBlocks_zero₂₁, det_kronecker]; positivity) (basepoint_term_commutes D) (by positivity)
      ((le_abs_self _).trans (lt_add_one _).le) i j).trans hN
  · simp only [int_109, IsTerm, fin_100, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, toBlocks_fromBlocks₂₁,
      Matrix.mul_smul, Matrix.smul_mul, inv_smul_smul₀ (tensor_filtration_det_ne_zero (F := ℚ) D)]
theorem rational_cast_condition (γ : matrix_transformation_group n) : polynomial_ideal_point_set_condition 1 (exists_bounded_conjugate_cocharacter (Int.castRingHom ℚ) γ).1 := ⟨one_pos, ((isUnit_iff_isUnit_det _).1 (Units.isUnit _)).ne_zero, γ.1, γ⁻¹.1,
  by rw [Nat.cast_one, one_smul]; rfl, by rw [Nat.cast_one, one_smul, ← coe_units_inv]; rfl⟩
theorem inverse_mem_padic_matrix {N : ℕ} {P : (transform_compatible n ℚ)ˣ} (h : polynomial_ideal_point_set_condition N P.1) (l : prime_matrix_type 0) (c : N.Coprime l.1.1) :
    (exists_bounded_conjugate_cocharacter (Rat.castHom _) P).1 ∈ (PadicInt.subring l.1.1).matrix ∧ (exists_bounded_conjugate_cocharacter (Rat.castHom _) P)⁻¹.1 ∈ (PadicInt.subring l.1.1).matrix := by
  have := (exists_bounded_germ_expression.1 (trace_pairing_nondegenerate (p := 0) h)).2 l
  rw [← mul_one (1 : ℝ)] at this
  nth_rewrite 1 [← Padic.norm_natCast_eq_one_iff.2 c.symm] at this
  nth_rewrite 2 [← Padic.norm_natCast_eq_one_iff.2 c.symm] at this
  exact ⟨(smod_iff_pow_dvd_sub h.1).1 this.1, (smod_iff_pow_dvd_sub h.1).1 this.2⟩
theorem PlaneCurveParametrizationData.mul {P} (h : PlaneCurveParametrizationData D P) (γ : matrix_transformation_group D.n) : PlaneCurveParametrizationData D (P * exists_bounded_conjugate_cocharacter (Int.castRingHom ℚ) γ) :=
  ⟨h.1.elim fun _ a => ⟨_, polynomial_ideal_point_set_condition.det_mul_balance_invariant a (rational_cast_condition γ)⟩, fun l =>
    let ⟨g, k, a, b, c, d⟩ := h.2 l; let ⟨b', c'⟩ := inverse_mem_padic_matrix (rational_cast_condition γ) l (Nat.coprime_one_left _)
    ⟨g, k * _, a, mul_mem b b', mul_mem c' c, by rw [map_mul, d, mul_assoc]⟩⟩
theorem exists_valuation_adapted_coordinates {p N : ℕ} (hp : p.Prime) {a : U D.n p} (h : SurjectiveParabolicLieEndomorphism D.L a.1) (d : IsTraceDualFrame N a) : ∃ P, PlaneCurveParametrizationData D P ∧ IsTraceDualFrame 1 (a⁻¹ * le_pow_of_exponent_le p P) := by
  obtain ⟨N, c, d⟩ : ∃ N : ℕ, N.Coprime p ∧ IsTraceDualFrame N a := by
    obtain ⟨M, m0, c, -, e⟩ := K.weighted_sum_on_count_fibre hp d.1
    have : ∀ (q : prime_matrix_type p) (b : transform_compatible D.n (EventuallyRingHom p)), CartierOperator q 1 ((N : EventuallyRingHom p) • b) → CartierOperator q 1 ((M : EventuallyRingHom p) • b) := fun q b k => by
      rw [← mul_inv_cancel₀ (K.padic_norm_nat_cast_pos q d.1).ne', smod_iff_pow_dvd_sub d.1] at k
      rwa [← mul_inv_cancel₀ (K.padic_norm_nat_cast_pos q m0).ne', smod_iff_pow_dvd_sub m0, e]
    exact ⟨M, c, exists_bounded_germ_expression.2 ⟨m0, fun q => ((exists_bounded_germ_expression.1 d).2 q).imp (this q _) (this q _)⟩⟩
  have n0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.1.ne'
  obtain ⟨B, hB⟩ := exists_matrix_congruent_at_level (pow_pos d.1 2).ne' d.2.2.1
  obtain ⟨P, X, Y, X', Y', e1, e2, spe_100⟩ := finite_scale_index.IntegralPolynomial_2.exists_kernel_vector_or_bounded_multiplier B (M := N ^ 2) (by exact_mod_cast (pow_pos d.1 2).ne')
  have i : (N : ℚ)⁻¹ • pairing_condition_of_abs_det_le P * (N : ℚ)⁻¹ • pairing_condition_of_abs_det_le Y' = 1 := by
    rw [smul_mul_smul_comm, ← coordinate_map_mul_vec, ← spe_100, ← Nat.cast_pow, matrix_cast_smul, K.det_bound_one, smul_smul, Nat.cast_pow, ← pow_two, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero _ n0), one_smul]
  let P₀ : (transform_compatible D.n ℚ)ˣ := ⟨_, _, i, mul_eq_one_comm.1 i⟩
  have exi_145 : polynomial_ideal_point_set_condition N P₀.1 := ⟨d.1, ((isUnit_iff_isUnit_det _).1 P₀.isUnit).ne_zero, P, Y', (smul_inv_smul₀ n0 _).symm,
    coe_units_inv P₀ ▸ (smul_inv_smul₀ n0 _).symm⟩
  have ε : exists_ring_realization_of_stabilizer p (N : ℚ)⁻¹ * N = 1 := by rw [← map_natCast (exists_ring_realization_of_stabilizer p), ← map_mul, inv_mul_cancel₀ n0, map_one]
  have s : ∀ A : transform_compatible D.n ℚ, skew_adjoint_of_hermitian_contraction p ((N : ℚ)⁻¹ • A) = exists_ring_realization_of_stabilizer p (N : ℚ)⁻¹ • skew_adjoint_of_hermitian_contraction p A := fun A => Matrix.ext fun i j => map_mul (exists_ring_realization_of_stabilizer p) _ _
  obtain ⟨E, hE⟩ : ∃ E, skew_adjoint_of_hermitian_contraction p (pairing_condition_of_abs_det_le B) - (N : EventuallyRingHom p) • a.1 = (N : EventuallyRingHom p) ^ 2 • E :=
    ⟨exists_ring_realization_of_stabilizer p (N : ℚ)⁻¹ ^ 2 • _, by rw [smul_smul, ← mul_pow, mul_comm, ε, one_pow, one_smul]⟩
  have h_loc_17204 : ∀ q, CartierOperator q 1 E := fun q => (smod_iff_pow_dvd_sub (pow_pos d.1 2)).1 (by rw [mul_one, Nat.cast_pow (α := EventuallyRingHom p), ← hE]; exact valuation_condition_iff_cartier_1.1 hB q)
  let φ : transform_compatible D.n ℤ →+* transform_compatible D.n (EventuallyRingHom p) := (exists_ring_realization_of_stabilizer p).mapMatrix.comp (Int.castRingHom ℚ).mapMatrix
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := finite_scale_index.IntegralPolynomial_2.scaled_product_congruence (P := φ P) (X := φ X) (Y := φ Y) (X' := φ X') (Y' := φ Y') ε a.inv_mul
    (by rw [← eq_add_of_sub_eq' hE, e1, map_add, map_mul, map_zsmul, ← Int.cast_smul_eq_zsmul (EventuallyRingHom p), Int.cast_pow, Int.cast_natCast]; rfl)
    ((eq_add_of_sub_eq' hE).symm.trans ((congrArg φ e2).trans (map_mul φ _ _)))
    ((congrArg₂ (· * ·) (s _) (s _)).symm.trans (le_pow_of_exponent_le p P₀).inv_mul)
  have k : IsTraceDualFrame 1 (a⁻¹ * le_pow_of_exponent_le p P₀) := trace_dual_one_iff.2 fun q =>
    ⟨cartier_operator_congr ((congrArg (a⁻¹.1 * ·) (s _)).trans shifted_commutator_sandwich_eq_zero) <| (cartier_operator_of_integer_matrix X).add (((exists_bounded_germ_expression.1 d).2 q).2.definable_matrix_mul_eq_one (((h_loc_17204 q).definable_matrix_mul_eq_one (cartier_operator_of_integer_matrix X)).add (cartier_operator_of_integer_matrix Y))),
      cartier_operator_congr ((congrArg (· * a.1) (s _)).trans (mul_106.trans (sub_eq_add_neg _ _))) <| (cartier_operator_of_integer_matrix X').add ((cartier_operator_of_integer_matrix Y').definable_matrix_mul_eq_one (h_loc_17204 q)).exi_106⟩
  refine ⟨P₀, ⟨⟨N, exi_145⟩, fun l => ?_⟩, k⟩
  by_cases e : l.1.1 = p
  · exact ⟨1, _, fun x => by simp, (inverse_mem_padic_matrix exi_145 l (e ▸ c)).1, (inverse_mem_padic_matrix exi_145 l (e ▸ c)).2, (one_mul _).symm⟩
  · let f := Pi.evalRingHom (fun q : prime_matrix_type p => ℚ_[q.1.1]) ⟨l.1, e⟩
    exact ⟨exists_bounded_conjugate_cocharacter f a, exists_bounded_conjugate_cocharacter f (a⁻¹ * le_pow_of_exponent_le p P₀), map_ad_intertwining f h, (trace_dual_one_iff.1 k ⟨l.1, e⟩).1, (trace_dual_one_iff.1 k ⟨l.1, e⟩).2, by
      rw [← map_mul, mul_inv_cancel_left]; rfl⟩
theorem prime_matrix_condition_of_siegel_geometry (pow_100 : SiegelGeometry.valuation_reduction_principle) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) (mul_vec_eq_zero_of_det_ne_zero : SiegelGeometry.TypeARootRelations) (det_102 : SiegelGeometry.obs_100) : prime_matrix_condition_14 := fun D => by
  obtain ⟨c, hc, H⟩ := R.invariant_subspace_isometry pow_100 exists_square_decomposition_of_quartic D.n
  let ρ := exists_bounded_conjugate_cocharacter (n := D.n) (Rat.castHom ℝ)
  have ex : ∀ P, PlaneCurveParametrizationData D P → ∃ (γ : matrix_transformation_group D.n) (y : ReductionCompatible D c), y.1 = P * exists_bounded_conjugate_cocharacter (Int.castRingHom ℚ) γ := fun P h => by
    obtain ⟨γ, χ, w⟩ := H _ (D.mem.2.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit (ρ P).isUnit))
    refine ⟨γ, ⟨_, h.mul γ, χ, ?_⟩, rfl⟩
    rw [map_mul, Units.val_mul, show (exists_bounded_conjugate_cocharacter (Rat.castHom ℝ) (exists_bounded_conjugate_cocharacter (Int.castRingHom ℚ) γ)).1 = real_matrix_of_int γ.1 from
      Matrix.ext fun _ _ => Rat.cast_intCast _, transpose_mul]
    simpa only [mul_assoc, conjTranspose_eq_transpose_of_trivial, IsHypersurfacePresentation.exists_exponential_summability] using w
  cases isEmpty_or_nonempty (ReductionCompatible D c)
  · refine ⟨1, ∅, by simp, fun p N a hp weighted_projectors_mul_inverse d => ?_⟩
    obtain ⟨a, rfl⟩ := weighted_projectors_mul_inverse.1
    obtain ⟨P, g, -⟩ := exists_valuation_adapted_coordinates hp weighted_projectors_mul_inverse.2 d
    exact isEmptyElim (ex P g).choose_spec.choose
  let β := fun y : ReductionCompatible D c => y.1⁻¹.1 * pair_indexed_matrix D.L ℚ * (y.1.1 ⊗ₖ y.1.1)
  have hm : ∀ a b, β a = β b → SurjectiveParabolicLieEndomorphism D.L (a.1 * b.1⁻¹).1 := fun a b e => map_lie_automorphism_iff.2 (by
    have := congrArg (fun X => a.1.1 * X * (b.1⁻¹.1 ⊗ₖ b.1⁻¹.1)) e
    simp only [β, Matrix.mul_assoc, ← mul_kronecker_mul, Units.mul_inv, one_kronecker_one, Matrix.mul_one] at this
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul, Units.val_mul] using this.symm)
  have h1 : ∀ y, SurjectiveParabolicLieEndomorphism D.L (ρ _).1 := fun y => map_ad_intertwining _ (hm (Function.invFun β (β y)) y (Function.invFun_eq ⟨y, rfl⟩))
  choose Y z map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le using fun y => R.number_field_valuation_bound_holds_2 _ _ _ D.mem _ ((h1 y).homogeneous_system_of_integral_extension (Units.mul_inv _) D.mem)
  have four_tuple_coordinates := fun y => (unit_equation_ratio_height_le y).symm ▸ L.exp_ad_mem (Y y) (mem_connectedComponentIn (map_zeta_ratio_inv_action y))
  let f := fun y => (β y, z y)
  have fin : (Set.range f).Finite := ((exists_basis_with_residue_control mul_vec_eq_zero_of_det_ne_zero det_102 hc).prod (R.eventually_polynomial_condition D.mem)).subset
    (Set.range_subset_iff.2 fun y => ⟨⟨y, rfl⟩, map_zeta_ratio_inv_action y, determinant_product_equations_of_fintype y⟩)
  choose M hM using fun y : ReductionCompatible D c => y.2.1.1
  classical
  refine ⟨∏ t ∈ fin.toFinset, M (Function.invFun f t), fin.toFinset.image fun t => (Function.invFun f t).1.1,
    Finset.forall_mem_image.2 fun t m => ?_, fun p N a hp weighted_projectors_mul_inverse d => ?_⟩
  · rw [← Finset.prod_erase_mul _ _ m]
    exact polynomial_ideal_point_set_condition.mul (hM _) (Finset.prod_pos fun _ _ => (hM _).1)
  obtain ⟨a, rfl⟩ := weighted_projectors_mul_inverse.1
  obtain ⟨P, g, k⟩ := exists_valuation_adapted_coordinates hp weighted_projectors_mul_inverse.2 d
  obtain ⟨γ, y, hy⟩ := ex P g
  obtain ⟨x, hx⟩ : ∃ x, x = Function.invFun f (f y) := ⟨_, rfl⟩
  obtain ⟨e1, e2⟩ : β y = β x ∧ z y = z x := Prod.mk.inj (hx ▸ Function.invFun_eq ⟨_, rfl⟩ : f x = f y).symm
  have a1 := hm _ _ e1
  have a2 : SurjectiveParabolicLieEndomorphism D.L (ρ _).1 := map_ad_intertwining _ a1
  have m : (ρ (y.1 * x.1⁻¹)).1 *ᵥ D.y₀ ∈ D.X := by
    have := R.mul_vec_mem_substitution_relations (h1 y) (Units.mul_inv _) D.mem (four_tuple_coordinates y) (e2 ▸ four_tuple_coordinates x)
    rwa [mulVec_mulVec, ← Units.val_mul, ← map_inv, ← map_mul, e1, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at this
  obtain ⟨d0, -, A, B, d1, d2⟩ := polynomial_ideal_point_set_condition.det_mul_balance_invariant (hM y) (polynomial_ideal_point_set_condition.exi_104 (hM x) x.1.inv_mul)
  refine ⟨x.1.1, Finset.mem_image.2 ⟨_, fin.mem_toFinset.2 ⟨y, rfl⟩, hx ▸ rfl⟩, _, (y.1 * x.1⁻¹).1, K.weighted_pullback_self_iff.2 ⟨d0, ?_,
    ⟨a1, fun _ => R.mul_vec_mem_of_preserves_relations a2 (Units.mul_inv _) D.mem m⟩, ?_, ⟨A, d1⟩, B, d2⟩, ?_⟩
  · rw [← coe_units_inv, Units.mul_inv]
  · rw [← coe_units_inv]
    exact ⟨a1.exi_104 (Units.mul_inv _), fun _ => R.mul_vec_mem_substitution_relations a2 (Units.mul_inv _) D.mem m⟩
  · rw [← Units.val_mul, inv_mul_cancel_right, hy, ← coe_units_inv]
    exact (k.mul (trace_pairing_nondegenerate (rational_cast_condition γ))).reindex_bounded_family (y := a⁻¹ * le_pow_of_exponent_le p (P * _)) (by rw [map_mul, mul_assoc]) (mul_one 1)

theorem arithmetic_variety_of_minpoly (germ_bound_of_invertible_intertwiner : intermediate_field_property_1) : arithmetic_variety_condition_1 := fun D 𝔱 x s m i => by
  obtain ⟨t, a, b⟩ := (germ_bound_of_invertible_intertwiner D 𝔱 x m).2
  obtain ⟨P, e⟩ := finite_scale_index.IntegralPolynomial_2.exists_unique_controlled_labelling (f := toLin' (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t))) (s := toLin' s) (W := 𝔱) (fun z h => ⟨(m.2 z).1 h _ a, i.2.2 z h⟩)
    (by rwa [Module.finrank_fin_fun, minpoly_toLin']) (fun z h => local_approximation_bound.eq_zero_of_residue_pairings ⟨m.1.1, m.1.2.1, fun v k => by
      rw [ad_mul_vec_eq_zero_of_mem m.1.2.2 ((m.2 v).1 k)]; exact zero_mem _⟩ h fun v k => by
      rw [toLin'_apply, L.ad_skew_adjoint, (m.2 v).1 k _ a, mulVec_zero, dotProduct_zero, neg_zero])
    (Commute.map (show Commute s _ from (i.1.1 _).trans (by rw [i.2.2 _ a])) toLinAlgEquiv')
  refine ⟨_, a, toLinAlgEquiv'.injective (e.trans (Polynomial.aeval_algHom_apply toLinAlgEquiv' _ P)) ▸ ?_⟩
  exact Polynomial.aeval_mem_adjoin_singleton _ _

end finite_scale_index.RankedValueSpace.IntegralPolynomial_2
