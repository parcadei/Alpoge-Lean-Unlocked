import P.NormKroneckerEqMul_M60232

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.polynomial_differentiation_condition_1
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration
open finite_scale_index.SelfAdjointLieProjection (SplitAdicFrameConditions local_condition_of_mem_1 self_adjoint_lie_projection_map_1 differential_transition_mul frobenius_lifts_congruent witt_lift_of_coordinate_congruence bounded_matrix_comparison_of_odd_prime differential_transform_identity SplitInvariantFrame eq_zero_of_mem_all_ideal_powers)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ Λ' : growth_subalgebra.IntegralLieBracketBasis l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : ScaledLaurentMonomialData n m R} {b : ScaledLaurentMonomialData n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : transform_compatible n A}
  {Z Z' : complex_coordinate_condition n A}

variable (H μ) in
def Isr_100 (s : ℤ) (c : A) (g : transform_compatible n A) : Prop := ∀ i j, s ≤ H.wt i ⬝ᵥ μ - H.wt j ⬝ᵥ μ → c ∣ g i j
variable {s : ℤ} {c : A} {u : transform_compatible n A} {ν : Fin l → ℤ}
theorem Isr_100.scaled_det_eq_of_mem_span (f : RingBifiltration H (-μ) g) (h : Isr_100 H μ s c g') : Isr_100 H μ s c (g * g') := fun i j q => by
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum fun r _ => ?_
  by_cases e : g i r = 0
  · rw [e, zero_mul]; exact dvd_zero _
  · have := mt (f i r) e
    rw [dotProduct_neg, dotProduct_neg] at this
    exact (h r j (by omega)).mul_left _
theorem Isr_100.bifiltration_and_deriv_compatibility_of_over (h : Isr_100 H μ s c g) (f : RingBifiltration H (-μ) g') : Isr_100 H μ s c (g * g') := fun i j q => by
  rw [Matrix.mul_apply]
  refine Finset.dvd_sum fun r _ => ?_
  by_cases e : g' r j = 0
  · rw [e, mul_zero]; exact dvd_zero _
  · have := mt (f r j) e
    rw [dotProduct_neg, dotProduct_neg] at this
    exact (h i r (by omega)).mul_right _
theorem Isr_100.add (h : Isr_100 H μ s c g) (h' : Isr_100 H μ s c g') : Isr_100 H μ s c (g + g') := fun i j q => (h i j q).add (h' i j q)
theorem dvd_of_locally_bounded_ratio (f : RingBifiltration H (-μ) g) : Isr_100 H μ 1 c g := fun i j q => by
  rw [f i j (by simp only [dotProduct_neg]; omega)]; exact dvd_zero c
theorem Isr_100.weight_inequality_of_eventual_comparison (P : comm_ring_condition p A) (h : ∀ k, Isr_100 H μ 1 ((p : A) ^ k) g) : RingBifiltration H (-μ) g := fun i j q => by
  have := P.2
  refine eq_zero_of_mem_all_ideal_powers (I := differential_lie_comparison_reindex p A) fun k => ?_
  rw [dotProduct_neg, dotProduct_neg] at q
  rw [Ideal.span_singleton_pow, mem_span_singleton]; exact h k i j (by omega)
theorem Isr_100.bifiltration_of_relative_derivation (P : comm_ring_condition p A) (h : ∀ k, Isr_100 H μ 1 ((p : A) ^ k) (g - 1)) : RingBifiltration H (-μ) g :=
  sub_add_cancel g 1 ▸ Isr_100.weight_inequality_of_eventual_comparison P fun k => (h k).add (dvd_of_locally_bounded_ratio (ring_bifiltration_diagonal_1 _))
theorem prime_pow_dvd_derivation (d : DualDerivationBasis A) (h : (p : A) ^ k ∣ c) : (p : A) ^ k ∣ d c := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨d z, by rw [← Nat.cast_pow, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]⟩
theorem nat_cast_dvd_iff_dvd_coeff (f : A →+* B) (h : (p : A) ^ k ∣ c) : (p : B) ^ k ∣ f c := by simpa using map_dvd f h
theorem exp_bifiltration_and_relative_derivation (P : comm_ring_condition p A) (z : wit_100 H μ Λ Z) : RingBifiltration H (-μ) (ex H Z) ∧ Isr_100 H μ 0 c (ex H Z - 1) := by
  have h : ∀ c, Isr_100 H μ 0 c (ad H.L A Z) := fun c i j q => by
    rw [show ad H.L A Z i j = 0 from by_contra fun e => by
      have : _ ⬝ᵥ μ = -1 := PairedRepresentationBounds.lo z i j e
      rw [sub_dotProduct] at this; omega]
    exact dvd_zero c
  have h' : ∀ c, Isr_100 H μ 0 c (ex H Z - 1) := fun c => by
    rw [ex, add_assoc, add_sub_cancel_left, sq]
    exact (h c).add fun i j q => ((h c).bifiltration_and_deriv_compatibility_of_over (Isr_100.weight_inequality_of_eventual_comparison P fun _ i j q => h _ i j (by omega)) i j q).mul_left _
  exact ⟨Isr_100.bifiltration_of_relative_derivation P fun _ i j q => h' _ i j (by omega), h' c⟩
theorem estimate_of_single_depth_weight (ok : a.AffineRelationSystem p H μ Λ) (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) {u : transform_compatible n R} (hu : valuation_transform_condition H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) u) (e : a.G = bounded_bilinear_relation_complexity p H μ R * u)
    (s0 : 0 ≤ s) (k : ℕ) (h : ∀ i, Isr_100 H μ s ((p : R) ^ k) (u.map (a.d i))) (i) : Isr_100 H μ s ((p : R) ^ k) (ad H.L R (a.A i)) := by
  induction k generalizing i with
  | zero => exact fun _ _ _ => (pow_zero (p : R)).symm ▸ one_dvd _
  | succ k ih =>
    have ih := ih fun i a b q => (pow_dvd_pow _ k.le_succ).trans (h i a b q)
    choose r hr using fun j => show (p : R) ∣ a.d i (a.φ (a.t j)) by
      obtain ⟨v, wed_100⟩ := mem_span_singleton.1 (ok.pad.2 (a.t j))
      rw [sub_eq_iff_eq_add.1 wed_100, map_add, Derivation.leibniz_pow, ← nsmul_eq_mul, map_nsmul, ← smul_add, nsmul_eq_mul]
      exact dvd_mul_right _ _
    have f := ok.flat i
    rw [e, finite_scale_index.SelfAdjointLieProjection.PeriodGrowthBounds.derivation_map_matrix_mul, show (bounded_bilinear_relation_complexity p H μ R).map (a.d i) = 0 by ext; simp [bounded_bilinear_relation_complexity, diagonal_apply, apply_ite (a.d i)], zero_mul, zero_add,
      mul_assoc, ← mul_add, finite_scale_index.SelfAdjointLieProjection.ad_linear_combination_map (x := a.φ), ← commutes_with_bilinear_operator hu, ← mul_assoc] at f
    simp only [hr, mul_smul, ← Finset.smul_sum, smul_mul_assoc (p : R) _ u] at f
    have hM := Isr_100.bifiltration_and_deriv_compatibility_of_over (s := s) (g := ∑ j, r j • (ad H.L R (a.A j)).map a.φ) (fun b c q => by
      rw [Matrix.sum_apply]; exact Finset.dvd_sum fun j _ => (nat_cast_dvd_iff_dvd_coeff a.φ (ih j b c q)).mul_left _) (norm_kronecker_eq_mul.1 hu).2.2
    rw [← nonsing_inv_mul_cancel_left u (ad H.L R (a.A i)) (analytic_at_det_of_entries hu)]
    refine .scaled_det_eq_of_mem_span (exists_nonzero_product_inv_mem (norm_kronecker_eq_mul.1 hu).2.2 (analytic_at_det_of_entries hu)) fun b c q => (dvd_add_right (h i b c q)).1 ?_
    have f := congrFun (congrFun f b) c
    have := abs_le.1 (w b)
    rw [bounded_bilinear_relation_complexity, diagonal_mul, mul_diagonal, show (1 - H.wt c ⬝ᵥ μ).toNat = (H.wt b ⬝ᵥ μ - H.wt c ⬝ᵥ μ).toNat + (1 - H.wt b ⬝ᵥ μ).toNat by
      omega, pow_add, ← mul_assoc, mul_comm] at f
    rw [← Matrix.add_apply, (ok.pad.1.1.pow _).2 f, pow_succ']
    exact (mul_dvd_mul_left _ (hM b c q)).mul_right _
theorem exists_nonsingular_derivative_matrix (f : ∀ i, RingBifiltration H (-μ) (ad H.L R (a.A i))) (h : ∀ i, Isr_100 H μ s ((p : R) ^ k) (ad H.L R (a.A i))) (w) :
    (RingBifiltration H (-μ) (exists_glued_residue_data H a w) ∧ ∀ d : DualDerivationBasis R, Isr_100 H μ s ((p : R) ^ k) ((exists_glued_residue_data H a w).map d)) ∧
      (w ≠ [] → Isr_100 H μ s ((p : R) ^ k) (exists_glued_residue_data H a w)) := by
  induction w with
  | nil => exact ⟨⟨ring_bifiltration_diagonal_1 _, fun d => by rw [exists_glued_residue_data, one_map_dual_derivation]; exact fun _ _ _ => dvd_zero _⟩, fun c => (c rfl).elim⟩
  | cons i w ih =>
    have z := (ih.1.2 (a.d i)).add (.scaled_det_eq_of_mem_span ih.1.1 (h i))
    exact ⟨⟨fun b c q => by rw [exists_glued_residue_data, Matrix.add_apply, Matrix.map_apply, ih.1.1 b c q, map_zero, exists_leibniz_correction ih.1.1 (f i) b c q, add_zero],
      fun d b c q => prime_pow_dvd_derivation d (z b c q)⟩, fun _ => z⟩
theorem relative_derivation_of_lift_1 (t : SelfAdjointLieProjection H a (differential_lie_comparison_reindex p A) x x' Y) (h : ∀ w ≠ [], Isr_100 H μ s ((p : R) ^ k) (exists_glued_residue_data H a w)) : Isr_100 H μ s ((p : A) ^ k) (Y - 1) := by
  intro i j e
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := t.2
  obtain ⟨M, u, v⟩ := ((definable_formula_exists_arrays k).and (Filter.eventually_gt_atTop 0)).exists
  have u := u i j
  rw [Ideal.span_singleton_pow, mem_span_singleton, ← Finset.add_sum_erase _ _ (a := 0) (by simp [v]), show q 0 = 1 by simpa using bracket_quadratic_form_le 0,
    show ((List.finRange m).flatMap fun i => List.replicate ((0 : Fin m → ℕ) i) i) = [] by simp, exists_glued_residue_data,
    Matrix.map_one _ (map_zero x) (map_one x), one_smul, ← sub_sub, Matrix.sub_apply, Matrix.sum_apply] at u
  exact (dvd_sub_left (Finset.dvd_sum fun J blo_104 => (nat_cast_dvd_iff_dvd_coeff x (h _ (fun c => Finset.ne_of_mem_erase blo_104 (funext fun r =>
    List.replicate_eq_nil_iff r |>.1 (List.flatMap_eq_nil_iff.1 c r (List.mem_finRange r)))) i j e)).mul_left _)).1 u
theorem matrix_action_mul_eq_comp (h : val_166 p k g 1) (h' : val_166 p k g' 1) : val_166 p k (g * g') 1 := fun i j => by
  rw [← sub_add_sub_cancel _ (1 * g'), ← sub_mul, one_mul, Matrix.add_apply, Matrix.mul_apply]
  exact add_mem (sum_mem fun r _ => Ideal.mul_mem_right _ _ (h i r)) (h' i j)
theorem valuation_endomorphism_map_one (h : val_166 p k g 1) (f : A →+* B) : val_166 p k (g.map f) 1 := fun i j => by
  rw [← Matrix.map_one f (map_zero f) (map_one f), ← Matrix.map_sub _ (map_sub f)]
  exact mem_span_singleton.2 (nat_cast_dvd_iff_dvd_coeff f (mem_span_singleton.1 (h i j)))
theorem polynomial_subspace_neg_top (z : wit_100 H μ Λ Z) : wit_100 H μ Λ (-Z) := fun i e => z i (neg_ne_zero.1 e)
theorem theta_level_smul_smul (z : wit_100 H μ Λ Z) (c : A) : wit_100 H μ Λ (c • Z) := fun i e => z i (right_ne_zero_of_mul e)
theorem PrimeAdicLiftingHypotheses.exists_bounded_endomorphism_factorization (K : PrimeAdicLiftingHypotheses p H μ) (ok : a.AffineRelationSystem p H μ ⊤) (P : comm_ring_condition p A) (s : WeightFiltrationSplitting p H μ k a.G) (f : ControlledFiberMap p H a φ x G) :
    ∃ Z u, wit_100 H μ ⊤ Z ∧ valuation_transform_condition H (growth_subalgebra.homogeneous_pullback_vanishing ⊤ μ) u ∧ val_166 p k u 1 ∧ G = bounded_bilinear_relation_complexity p H μ A * ex H Z * u := by
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := s
  obtain ⟨Y, t, rfl⟩ := f
  have E := K.g_of_lefschetz_and_symmetric_operators P
  have c1 := fun k => estimate_of_single_depth_weight ok E.w u1 triple_sub_one_mul_eq_zero zero_le_one k fun i => dvd_of_locally_bounded_ratio fun b c q =>
    (congrArg (a.d i) ((norm_kronecker_eq_mul.1 u1).2.2 b c q)).trans (map_zero _)
  have f := fun i => Isr_100.weight_inequality_of_eventual_comparison ok.pad.1 (c1 · i)
  have frame_residual := relative_derivation_of_lift_1 t fun w => (exists_nonsingular_derivative_matrix f (estimate_of_single_depth_weight ok E.w u1 triple_sub_one_mul_eq_zero le_rfl k fun i b c _ => by
    rw [← sub_zero (u.map _), ← one_map_dual_derivation (a.d i), ← Matrix.map_sub _ (map_sub _)]
    exact prime_pow_dvd_derivation (a.d i) (mem_span_singleton.1 (mem_subfield_of_algebraic_sequence b c))) w).2
  obtain ⟨y2, h_le_4472⟩ := K.projection_congruent_one ok P t
  obtain ⟨Z, ⟨z, map_zeta_ratio_inv_action⟩, -⟩ := E.exists_unique_bifiltration_parameter P.1 (exists_section_derivative_matrix P) y2 (finite_scale_index.SelfAdjointLieProjection.low h_le_4472)
  obtain ⟨e1, e0⟩ := exp_bifiltration_and_relative_derivation P (theta_level_smul_smul z p)
  have hm := norm_kronecker_eq_mul.2 ⟨siegel_arithmetic_action_mul y2 (E.extension_condition_of_polynomial_subspace (theta_level_smul_smul z p)), map_zeta_ratio_inv_action, exists_leibniz_correction (Isr_100.bifiltration_of_relative_derivation P fun k => relative_derivation_of_lift_1 t fun w => (exists_nonsingular_derivative_matrix f (c1 k) w).2) e1⟩
  have m1 := (frame_residual.bifiltration_and_deriv_compatibility_of_over e1).add e0
  have dot_product_singleton_words : Y * ex H ((p : A) • Z) * ex H ((p : A) • -Z) = Y := by
    rw [mul_assoc, ← E.determinant_product_equations_add (theta_level_smul_smul z p) (theta_level_smul_smul (polynomial_subspace_neg_top z) p), smul_neg, add_neg_cancel, PairedRepresentationBounds.ex_zero_2, mul_one]
  rw [sub_mul, one_mul, sub_add_sub_cancel] at m1
  generalize Y * ex H ((p : A) • Z) = v at map_zeta_ratio_inv_action hm m1 dot_product_singleton_words
  refine ⟨_, _, E.subspace_condition_mul_vec (norm_kronecker_eq_mul.1 hm).1 (norm_kronecker_eq_mul.1 hm).2.2 (polynomial_subspace_neg_top z), siegel_arithmetic_action_mul hm (map_aeval_matrix u1 x), matrix_action_mul_eq_comp (fun i j => ?_) (valuation_endomorphism_map_one mem_subfield_of_algebraic_sequence x), ?_⟩
  · obtain q | q := lt_or_ge (H.wt i ⬝ᵥ μ) (H.wt j ⬝ᵥ μ)
    · rw [Matrix.sub_apply, map_zeta_ratio_inv_action i j q, show (1 : transform_compatible n A) i j = 0 from ring_bifiltration_diagonal_1 _ i j q, sub_zero]; exact zero_mem _
    · exact mem_span_singleton.2 (m1 i j (by omega))
  · rw [triple_sub_one_mul_eq_zero, Matrix.map_mul, map_canonical_polynomial, ← mul_assoc, ← mul_assoc, mul_assoc _ _ v, ← ex_conjugation (hm.1.2 _), ← mul_assoc, ← commutes_with_bilinear_operator hm,
      mul_assoc v, E.scaling_intertwines_exponential (polynomial_subspace_neg_top z), ← mul_assoc, dot_product_singleton_words]
theorem integral_exponent_matrix_bound (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (h : ∀ i, |H.wt i ⬝ᵥ ν| ≤ N) : bounded_lattice_pairs_of_mem p H ⊤ (2 * N) (integral_exponent_matrix p H μ N ν A) := by
  have b : ∀ i, -(2 * N) ≤ H.wt i ⬝ᵥ (ν + (N : ℤ) • μ) ∧ _ := fun i => abs_le.1 (by
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul, two_mul]
    refine (abs_add_le _ _).trans (add_le_add (h i) ?_)
    rw [abs_mul, Nat.abs_cast]; exact mul_le_of_le_one_right (Int.natCast_nonneg N) (w i))
  refine ⟨fun x => ?_, ⟨diagonal fun i => (p : A) ^ (2 * N + H.wt i ⬝ᵥ (ν + (N : ℤ) • μ)).toNat, ?_⟩, fun _ _ _ => trivial⟩
  · rw [integral_exponent_matrix, ← smul_mul_assoc, ← diagonal_smul]
    refine parabolic_conjugation_integrality (μ := ν + (N : ℤ) • μ) _ _ _ (fun q i j e => ?_) x
    have := b q; have := b i; have := b j
    rw [Pi.smul_apply, smul_eq_mul, ← pow_add, ← pow_add]; congr 1; omega
  · rw [integral_exponent_matrix, diagonal_mul_diagonal, smul_one_eq_diagonal]
    refine congrArg _ (funext fun i => ?_)
    have := b i
    rw [← pow_add]; congr 1; omega
theorem valuation_transform_of_intertwining (r : IsRegular (p : A)) (U : bounded_lattice_pairs_of_mem p H Λ N Γ) (h : valuation_transform_condition H Λ' g) (e : g' * Γ = Γ * g) : valuation_transform_condition H ⊤ g' := by
  obtain ⟨Γ', q⟩ := U.2.1
  refine exists_bounded_projective_scaling ⟨(isUnit_iff_isUnit_det _).2 (((is_regular_det_of_prime_regular r U).2 (show g'.det * _ = g.det * _ by
    rw [← det_mul, e, det_mul, mul_comm])).symm ▸ analytic_at_det_of_entries h), fun y => smul_cancel_of_regular (r.pow (2 * N)) (mul_right_cancel_of_regular (r.pow _) q ?_)⟩
  rw [← mul_smul_comm, ← smul_mul_assoc, ← L.ad_smul_of_comm_ring, ← L.ad_smul_of_comm_ring, ← mulVec_smul, ← one_mulVec y, ← smul_mulVec, ← q,
    ← mulVec_mulVec, mul_assoc, ← U.1, mul_assoc, e, mulVec_mulVec _ g', e, ← mulVec_mulVec, ← mul_assoc, ← U.1, mul_smul_comm,
    ← mul_assoc, e, mul_assoc, h.1.2, smul_mul_assoc, mul_assoc]
theorem PrimeAdicLiftingHypotheses.adic_lift_of_frobenius_compatibility (K : PrimeAdicLiftingHypotheses p H μ) (ok : a.AffineRelationSystem p H μ ⊤) (P : comm_ring_condition p A) (s : WeightFiltrationSplitting p H μ k a.G) (f : ControlledFiberMap p H a φ x G) (q : 4 * N < k)
    (P' : comm_ring_condition p W) {σ : W →+* W} {j : W →+* A} (e : φ.comp j = j.comp σ) {Γ} (h : Γ ∈ PeriodPairCorrespondence p H μ σ N) :
    bounded_lattice_pairs_of_mem p H ⊤ (2 * N) (Γ.map j) ∧ ∃ G', differential_family_bound p H μ ⊤ G' ∧ com_120 φ G G' (Γ.map j) := by
  obtain ⟨Z, u, z, u1, mem_subfield_of_algebraic_sequence, rfl⟩ := K.exists_bounded_endomorphism_factorization ok P s f
  obtain ⟨ν, g, ⟨v, v'⟩, h, rfl⟩ := h
  have E := K.g_of_lefschetz_and_symmetric_operators P
  have mollify_support_and_fderiv : ∀ {B : Type} [CommRing B] (j : W →+* B), (integral_exponent_matrix p H μ N ν W * g).map j = integral_exponent_matrix p H μ N ν B * g.map j := fun j => by
    rw [Matrix.map_mul, integral_exponent_matrix, diagonal_map (map_zero j)]; simp only [map_pow, map_natCast, integral_exponent_matrix]
  have v := map_aeval_matrix (K.transfer_invariant_valuation_predicate P' v) j
  simp only [com_120]
  rw [show (Matrix.map _ j).map φ = (Matrix.map _ σ).map j from congrArg (fun f : W →+* A => Matrix.map _ f) e, mollify_support_and_fderiv σ, v', mollify_support_and_fderiv j]
  have U : bounded_lattice_pairs_of_mem p H ⊤ (2 * N) _ := valuation_eq_one_of_mul_eq_one (integral_exponent_matrix_bound E.w h) (padic_subfield_at_zero (norm_kronecker_eq_mul.1 v).1)
  have c : bounded_bilinear_relation_complexity p H μ A * (integral_exponent_matrix p H μ N ν A * g.map j) = integral_exponent_matrix p H μ N ν A * g.map j * bounded_bilinear_relation_complexity p H μ A := by
    rw [mul_assoc, commutes_with_bilinear_operator v, ← mul_assoc, ← mul_assoc]; exact congrArg (· * _) (commute_diagonal _ _)
  choose Z' int_109 using fun i => show (p : A) ^ (2 * N) ∣ ((integral_exponent_matrix p H μ N ν A * g.map j) *ᵥ Z) i by
    rw [← mulVec_mulVec, integral_exponent_matrix, mulVec_diagonal]
    by_cases o : (g.map j *ᵥ Z) i = 0
    · rw [o, mul_zero]; exact dvd_zero _
    have := abs_le.1 (h i)
    rw [dotProduct_add, dotProduct_smul, (E.subspace_condition_mul_vec (norm_kronecker_eq_mul.1 v).1 (norm_kronecker_eq_mul.1 v).2.2 z i o).1, smul_eq_mul]
    exact (pow_dvd_pow _ (by omega)).mul_right _
  generalize integral_exponent_matrix p H μ N ν A * g.map j = Γ at U c int_109
  obtain ⟨Γ', e⟩ := U.2.1
  choose M hM using fun i j => mem_span_singleton.1 (mem_subfield_of_algebraic_sequence i j)
  have e' : Γ' * Γ = _ := (isRegular_of_isLeftRegular_det (is_regular_det_of_prime_regular P.1 U).1).1 (show Γ * _ = Γ * (p : A) ^ (2 * (2 * N)) • 1 by
    rw [← mul_assoc, e, smul_mul_assoc, mul_smul_comm, one_mul, mul_one])
  have e1 : ex H Z' * (1 + (p : A) ^ (k - 2 * (2 * N)) • (Γ * of M * Γ')) * Γ = Γ * (ex H Z * u) := by
    rw [← mul_assoc Γ (ex H Z), ex_conjugation (Z' := Z') (smul_cancel_of_regular (P.1.pow (2 * N)) (by
      rw [U.1, show Γ *ᵥ Z = (p : A) ^ (2 * N) • Z' from funext int_109, L.ad_smul_of_comm_ring, smul_mul_assoc])), mul_assoc, mul_assoc (ex H Z'),
      sub_eq_iff_eq_add'.1 (show u - 1 = (p : A) ^ k • of M from Matrix.ext hM), add_mul, mul_add Γ, smul_mul_assoc, mul_assoc _ Γ', e',
      mul_smul_comm, smul_smul, ← pow_add, Nat.sub_add_cancel (by omega), mul_smul_comm, one_mul, mul_one, mul_one]
  exact ⟨U, _, ⟨_, valuation_transform_of_intertwining P.1 U (siegel_arithmetic_action_mul (E.extension_condition_of_polynomial_subspace z) (norm_kronecker_eq_mul.1 u1).1) e1, rfl⟩, by
    rw [mul_assoc, e1, ← mul_assoc, c, mul_assoc, mul_assoc]⟩

theorem ring_extension_property_1 : integral_polynomial_hypothesis_1 := uniform_paired_coordinate_condition_of_lifting fun _ _ _ _ _ _ _ K _ _ _ _ _ _ _ _ _ _ w affine_lie_morphism_of_torsion_fixed _ I _ _ _ _ _ P h_loc_24047 f =>
  ⟨K.exists_bounded_endomorphism_factorization I.ok.1 P I.ok.2.2 f, fun _ q _ h => have := P.2
    (K.adic_lift_of_frobenius_compatibility I.ok.1 P I.ok.2.2 f q w.2.1 (eq_of_adic_matrix_bounds (mem_span_singleton_self _) (exists_pow_congruent_mod_prime w) (frobenius_lifts_congruent h_loc_24047 affine_lie_morphism_of_torsion_fixed)) h).2⟩

end finite_scale_index.period_coordinate_list.polynomial_differentiation_condition_1
