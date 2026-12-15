module
public import P.EventuallyConstantAdjoinOfUltralimit_M89702

@[expose] public section

open Corollaries_1 UpperHalfPlane Matrix Module
open scoped MatrixGroups Classical

namespace PrimeValuations.H
variable {P Q : DifferentialGeneratingSystem} {σ ρ : ℂ ≃+* ℂ} {p N : ℕ} {O : ValuationSubring ℂ} {X Y Z : matrix_degree_condition_1} {τ : ℍ}

theorem determinant_prime_free_part (hp : p.Prime) {a n : ℕ} (h : X.det = (p ^ a * n : ℕ)) (hn : ¬p ∣ n) : coefficient_bound_of_algebraic_independence p X = n := by
  rw [coefficient_bound_of_algebraic_independence, h, Int.natAbs_natCast, Nat.ordCompl_pow_mul_of_not_dvd a hp hn]

theorem derivation_cross_mul_of_cyclic (p : ℕ) (h : 0 < X.det) : X.det = (p ^ X.det.natAbs.factorization p * coefficient_bound_of_algebraic_independence p X : ℕ) := by
  rw [coefficient_bound_of_algebraic_independence, Nat.ordProj_mul_ordCompl_eq_self, Int.natAbs_of_nonneg h.le]

theorem exists_rescaled_parameter_bounds (hp : p.Prime) (c : admissible_field_set p τ) {t : Fin 3 → ℍ} (ht : ∀ k, ∃ σ : ℂ ≃+* ℂ, σ (modular_discriminant τ) = modular_discriminant (t k))
    (a : satisfies_hypersurface_equations X) (b : satisfies_hypersurface_equations Y) (hX : PrescribedLocalFactors X (t 0) (t 1)) (hY : PrescribedLocalFactors Y (t 1) (t 2)) (e : Y.det = X.det)
    (k : ¬(p : ℤ) ∣ X.det ∨ ¬(p : ℤ) ^ 2 ∣ X.det ∧ dist_le_of_rare_residue_error p (Y * X) = 0) :
    ∃ g : SL(2, ℤ), Y * X = X.det • g.1 ∧ t 2 = g • t 0 := by
  have m := prescribed_local_factors_mul_1 hY hX
  obtain ⟨l, Z, analytic_at_of_local_condition, pr, z⟩ := exists_automorphism_determining_element m.1.ne'
  have int_109 := (prescribed_local_factors_smul_iff analytic_at_of_local_condition).1 (z ▸ m)
  have d := congrArg det z
  rw [det_mul, e, det_smul, Fintype.card_fin] at d
  have q := (c t X Y Z ht a b pr hX hY int_109).2
  rw [show coefficient_bound_of_algebraic_independence p Y = coefficient_bound_of_algebraic_independence p X by rw [coefficient_bound_of_algebraic_independence, coefficient_bound_of_algebraic_independence, e], Nat.gcd_self, sq, mul_eq_right₀ (mul_self_ne_zero.2
    (show coefficient_bound_of_algebraic_independence p X ≠ 0 from (Nat.ordCompl_pos p (Int.natAbs_ne_zero.2 hX.1.ne')).ne'))] at q
  have pi := Nat.prime_iff_prime_int.1 hp
  have map_zeta_ratio_inv_action : Z.det = 1 := by
    have f := derivation_cross_mul_of_cyclic p int_109.1
    rw [q, mul_one] at f
    by_contra n
    have exists_monic_division_degree_bound : (p : ℤ) ∣ Z.det := f ▸ Int.natCast_dvd_natCast.2 (dvd_pow_self p fun z => n (by simpa [z] using f))
    have has_deriv_at_linear_exp_action := (pi.dvd_or_dvd (d ▸ exists_monic_division_degree_bound.mul_left _)).elim id id
    obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := k.resolve_left (not_not.2 has_deriv_at_linear_exp_action)
    have := Fact.mk hp
    rw [z, residue_algebra_map_mul, smul_eq_zero] at mul_106
    rcases mul_106 with mul_106 | mul_106
    · obtain ⟨l, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 mul_106
      obtain ⟨x, hx⟩ := has_deriv_at_linear_exp_action
      rw [hx] at d shifted_commutator_sandwich_eq_zero
      have : x * x = l ^ 2 * Z.det := mul_left_cancel₀ (pow_ne_zero 2 pi.ne_zero) (by linear_combination d)
      exact shifted_commutator_sandwich_eq_zero (sq (p : ℤ) ▸ mul_dvd_mul_left _ ((pi.dvd_or_dvd (this ▸ exists_monic_division_degree_bound.mul_left _)).elim id id))
    · exact pi.not_unit (pr p (Z.map (· / (p : ℤ))) (Matrix.ext fun i j => (Int.mul_ediv_cancel'
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (congrFun (congrFun mul_106 i) j))).symm))
  rw [map_zeta_ratio_inv_action, mul_one, sq] at d
  obtain ⟨g, rfl⟩ : ∃ g : SL(2, ℤ), g.1 = Z := ⟨⟨Z, map_zeta_ratio_inv_action⟩, rfl⟩
  have := prescribed_local_factors_unique int_109 (prescribed_local_factors_smul_2 g _)
  rcases mul_self_eq_mul_self_iff.1 d with d | d
  · exact ⟨g, d ▸ z, this⟩
  · exact ⟨-g, by rw [d, z, SpecialLinearGroup.coe_neg, neg_smul_neg], by rwa [ModularGroup.SL_neg_smul]⟩

theorem adjoin_generator_comparison (n : 1 < N) {M : residue_ring_mod_nat N} (h : Bou_100 σ P Q N M) {g : SL(2, ℤ)} (e : Q.τ = g • τ) :
    ∃ R : DifferentialGeneratingSystem, R.τ = τ ∧ R.c₄ = Q.c₄ ∧ R.c₆ = Q.c₆ ∧ ∀ N M, 1 < N → Bou_100 σ P Q N M → Bou_100 σ P R N (dist_le_of_rare_residue_error N g.1.adjugate * M) := by
  obtain ⟨R, a, b⟩ := exists_nonzero_smul_of_common_image g⁻¹ Q
  exact ⟨R, by rw [a, e, inv_smul_smul], (b N n).1.symm, (b N n).2.1.symm, fun N M n h => bounded_correspondence_trans h (b N n)⟩

variable (S : FilteredValuationUnit) (C : FilteredMatrixExpansion) (I : elliptic_descent_condition) (hp : p.Prime) (c : admissible_field_set p P.τ) (cm : WithoutComplexMultiplication_1 P.τ) (pr : satisfies_hypersurface_equations X)
  (hX : PrescribedLocalFactors X P.τ Q.τ) (d : ¬(p : ℤ) ∣ X.det)
include C I hp c cm pr hX d

theorem determinant_complexity_bound (h4 : σ P.c₄ = Q.c₄) (abv_100 : σ P.c₆ = Q.c₆) : ∃ R : DifferentialGeneratingSystem, R.τ = P.τ ∧ ∀ N M, 1 < N → IsUnit (X.det : ZMod N) →
    Bou_100 σ P Q N M → ∃ B, Bou_100 (σ.trans σ) P R N B ∧ ((dist_le_of_rare_residue_error N X.adjugate * M) ^ 2 = (X.det : ZMod N) • B ∨
      (dist_le_of_rare_residue_error N X.adjugate * M) ^ 2 = -((X.det : ZMod N) • B)) := by
  obtain ⟨Q', definable_exists_finite_coefficient_data, definable_determinant_product_equations⟩ := (C σ Q).1
  have j : σ (modular_discriminant P.τ) = modular_discriminant Q.τ := by rw [j_invariant_eq_lambda, j_invariant_eq_lambda, map_pow, h4]
  have j' : σ (modular_discriminant Q.τ) = modular_discriminant Q'.τ := by rw [j_invariant_eq_lambda, j_invariant_eq_lambda, map_pow, definable_exists_finite_coefficient_data]
  obtain ⟨Y, hY, e, self_adjoint_lie_projection_reindex, k⟩ := I σ P Q Q Q' X cm hX j j'
  obtain ⟨g, g1, g2⟩ := exists_rescaled_parameter_bounds hp c (t := ![P.τ, Q.τ, Q'.τ]) (Fin.forall_fin_succ.2 ⟨⟨.refl _, rfl⟩,
    Fin.forall_fin_two.2 ⟨⟨σ, j⟩, σ.trans σ, (congrArg σ j).trans j'⟩⟩) pr (self_adjoint_lie_projection_reindex pr) hX hY e (.inl d)
  obtain ⟨R, a, b⟩ := exists_nonzero_smul_of_common_image g⁻¹ Q'
  refine ⟨R, by rw [a, show Q'.τ = g • P.τ from g2, inv_smul_smul], fun N M n u h => ?_⟩
  have : NeZero N := ⟨by omega⟩
  obtain ⟨M', h', -⟩ := ((C σ Q).2 Q' ((C σ P).2 Q cm h4 abv_100).1 definable_exists_finite_coefficient_data definable_determinant_product_equations).2 N n
  refine ⟨dist_le_of_rare_residue_error N (g⁻¹).1 * (M' * M), (bounded_correspondence_trans (bounded_correspondence_trans h h') (b N n) :), ?_⟩
  have a1 : (dist_le_of_rare_residue_error N X).adjugate * (dist_le_of_rare_residue_error N Y).adjugate = (X.det : ZMod N) • dist_le_of_rare_residue_error N (g⁻¹).1 := by
    rw [← adjugate_mul_distrib, ← reduce_prime_pow_mul, g1, residue_algebra_map_mul, adjugate_smul, ← residue_transform_adjugate]; simp
  have a2 : (X.det : ZMod N) • (dist_le_of_rare_residue_error N X.adjugate * M) ^ 2 =
      (X.det : ZMod N) • (dist_le_of_rare_residue_error N (g⁻¹).1 * (dist_le_of_rare_residue_error N Y * M) * (dist_le_of_rare_residue_error N X).adjugate * M) := by
    rw [← smul_mul_assoc, ← smul_mul_assoc, ← smul_mul_assoc, ← a1, mul_assoc _ _ (_ * M), ← mul_assoc _ _ M,
      adjugate_mul, det_approx_eq, e, residue_transform_adjugate, sq]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_assoc]
  rw [u.smul_left_cancel] at a2
  refine (k N M M' n h h').imp (fun k => ?_) fun k => ?_ <;>
    simp only [a2, k, mul_neg, neg_mul, mul_assoc, ← mul_assoc (dist_le_of_rare_residue_error N X), mul_adjugate, det_approx_eq, smul_mul_assoc,
      mul_smul_comm, one_mul]

include S

theorem gaussian_twist_jet [Fact p.Prime] {q : ℕ} [Fact q.Prime] (definable_formula_exists_arrays : (2 : ZMod q) ≠ 0) (p2 : (2 : ZMod p) ≠ 0)
    (hq : X.det = 1 ∨ ¬IsSquare (X.det : ZMod q)) (o : (6 * (p * q : ℕ) : ℂ)⁻¹ ∈ O) (op : (6 * p : ℂ)⁻¹ ∈ O)
    (co : P.c₄ ∈ O) {M : residue_ring_mod_nat p} {M' : residue_ring_mod_nat (p * q)} (h : Bou_100 σ P Q p M) (h' : Bou_100 σ P Q _ M') (m : M'.det = 1)
    (ist_101 : preserves_hypersurface O σ P p) (ite_101 : preserves_hypersurface O (σ.trans σ) P p) (ite_102 : preserves_hypersurface O (σ.trans σ) P (p * q))
    (ne : (Q.c₄, Q.c₆) ≠ (P.c₄, P.c₆)) :
    (dist_le_of_rare_residue_error p X.adjugate * M) ^ 24 = (X.det : ZMod p) ^ 12 • 1 ∧ ∀ k : ZMod p, dist_le_of_rare_residue_error p X.adjugate * M ≠ k • 1 := by
  have p1 := hp.one_lt
  have q0 := (Fact.out : q.Prime)
  have n1 : 1 < p * q := one_lt_mul'' p1 q0.one_lt
  have u : (X.det : ZMod p) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 d
  obtain ⟨R, r, k⟩ := determinant_complexity_bound C I hp c cm pr hX d h.1 h.2.1
  obtain ⟨B, evr_100, blm_100⟩ := k p M p1 u.isUnit h
  obtain ⟨s1, s2⟩ := sta_101 S p1 op co r evr_100 ite_101
  have mm := correspondence_matrix_eq_or_neg S p1 h (bounded_correspondence_mod_factor hp.pos q0.pos h')
  have dyadic_quadratic_valuation_bound : M.det = 1 := by
    have := (ZMod.castHom (dvd_mul_right p q) (ZMod p)).map_det M'
    rw [m, map_one] at this
    rcases mm with e | e <;> rw [e] <;> simpa [det_neg] using this.symm
  refine ⟨?_, fun t e => ?_⟩
  · have : B ^ 12 = 1 := by rw [show 12 = 6 * 2 from rfl, pow_mul]; rcases s1 with e | e <;> simp [e]
    rw [show 24 = 2 * 12 from rfl, pow_mul]
    rcases blm_100 with e | e <;> simp only [e, Even.neg_pow (n := 12) (by decide), smul_pow, this]
  have t2 : (X.det : ZMod p) = t ^ 2 := by simpa [residue_transform_adjugate, det_approx_eq, dyadic_quadratic_valuation_bound, det_adjugate] using congrArg det e
  rcases hq with hq | hq
  · obtain ⟨R, a, b, f, g⟩ := adjoin_generator_comparison p1 h (prescribed_local_factors_unique hX (prescribed_local_factors_smul_2 ⟨X, hq⟩ _))
    rw [hq, Int.cast_one, eq_comm, sq_eq_one_iff] at t2
    obtain rfl := (sta_101 S p1 op co a (g p M p1 h) ist_101).2.2 (t2.imp (fun t => e.trans (by simp [t]))
      fun t => e.trans (by simp [t]))
    exact ne (Prod.ext b.symm f.symm)
  have e2 : (dist_le_of_rare_residue_error p X.adjugate * M) ^ 2 = (X.det : ZMod p) • 1 := by rw [e, smul_pow, one_pow, t2]
  obtain rfl := s2.2 (blm_100.imp (fun b => (smul_right_injective _ u (e2.symm.trans b)).symm) fun b =>
    neg_eq_iff_eq_neg.1 (smul_right_injective _ u ((smul_neg _ _).trans (b.symm.trans e2))))
  have paired_splitting_comparison : (X.det : ZMod q) ≠ 0 := fun z => hq (z ▸ IsSquare.zero)
  obtain ⟨B', c1, c2⟩ := k _ M' n1 ((ZMod.coe_int_isUnit_iff_isCoprime _ _).2 (by
    push_cast
    exact ((Nat.prime_iff_prime_int.1 hp).coprime_iff_not_dvd.2 d).mul_left
      ((Nat.prime_iff_prime_int.1 q0).coprime_iff_not_dvd.2 (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 paired_splitting_comparison)))) h'
  have curve_point_vanishing_of_fiber_hypotheses := (sta_101 S n1 o co rfl c1 ite_102).2.1 rfl
  have mp : ∀ {r : ℕ} (f : ZMod (p * q) →+* ZMod r) (s : ℤ), (dist_le_of_rare_residue_error _ X.adjugate * M') ^ 2 = (s : ZMod (p * q)) • 1 →
      (dist_le_of_rare_residue_error r X.adjugate * M'.map f) ^ 2 = (s : ZMod r) • 1 := fun f s e => by
    have := congrArg f.mapMatrix e
    rw [map_pow, map_mul, Int.cast_smul_eq_zsmul, map_zsmul, map_one] at this
    rw [Int.cast_smul_eq_zsmul, ← this]
    congr 2; ext; simp
  have : (dist_le_of_rare_residue_error _ X.adjugate * M') ^ 2 = (X.det : ZMod (p * q)) • 1 ∨
      (dist_le_of_rare_residue_error _ X.adjugate * M') ^ 2 = ((-X.det : ℤ) : ZMod (p * q)) • 1 := by
    rcases c2 with a | a <;> rcases curve_point_vanishing_of_fiber_hypotheses with b | b <;> simp [a, b]
  rcases this with a | a
  · have a1 := mp (ZMod.castHom (dvd_mul_left q p) (ZMod q)) _ a
    have a2 : (dist_le_of_rare_residue_error q X.adjugate * M'.map (ZMod.castHom (dvd_mul_left q p) (ZMod q))).det = X.det := by
      have := (ZMod.castHom (dvd_mul_left q p) (ZMod q)).map_det M'
      rw [m, map_one, RingHom.mapMatrix_apply] at this
      simp [residue_transform_adjugate, det_approx_eq, ← this, det_adjugate]
    generalize dist_le_of_rare_residue_error q X.adjugate * _ = A at a1 a2
    rw [det_fin_two] at a2
    simp [sq, exists_uniform_residue_bound, mul_apply] at a1
    exact hq ⟨(A 0 0 + A 1 1) / 2, by field_simp; linear_combination -a1.1 - a1.2.2.2 - 2 * a2⟩
  · have a1 := mp (ZMod.castHom (dvd_mul_right p q) (ZMod p)) _ a
    have : (X.det : ZMod p) • (1 : residue_ring_mod_nat p) = ((-X.det : ℤ) : ZMod p) • 1 := by
      rw [← a1, ← e2]; rcases mm with e | e <;> simp [e]
    have := (exists_uniform_residue_bound.1 this).1
    simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Int.cast_neg] at this
    exact mul_ne_zero p2 u (by linear_combination this)

end PrimeValuations.H
