import P.CurvePointVanishingOfFiberHypotheses_M69088
import P.ExistsRightInverseMinorBound_M98117

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.X
open Matrix IsHypersurfacePresentation K BoundedLieFiltration IsLocalRing
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses AnalyticLocalSection Over admissible_real_coordinates)
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le)

abbrev scale_growth_condition := ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime], RationalMatrixAlgebraConditions D C p → Prop
abbrev IntegralMatrixHypotheses (P : scale_growth_condition) : Prop := uniform_matrix_algebra_condition fun e _ => P e
theorem IntegralMatrixHypotheses.eve_100 {P Q : scale_growth_condition} (a : IntegralMatrixHypotheses P) (b : IntegralMatrixHypotheses Q) : IntegralMatrixHypotheses fun e => P e ∧ Q e := fun D C g s =>
  let ⟨c, h, u⟩ := a D C g s; let ⟨c', _, v⟩ := b D C g s
  ⟨c + c', by omega, fun p _ e t l => ⟨u p e t (by omega), v p e t (by omega)⟩⟩
theorem IntegralMatrixHypotheses.mono {P Q : scale_growth_condition} (a : IntegralMatrixHypotheses P) (h : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] (e : RationalMatrixAlgebraConditions D C p), P e → Q e) : IntegralMatrixHypotheses Q :=
  fun D C g s => let ⟨c, h0, u⟩ := a D C g s; ⟨c, h0, fun p _ e t l => h e (u p e t l)⟩
theorem power_series_evaluation : IntegralMatrixHypotheses fun {_ _ p _} _ => 3 < p := fun _ _ _ _ => ⟨3, three_pos, fun _ _ _ _ l => l⟩
section
variable {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B] {I J : Ideal A} {x y z : R →+* A}
theorem analytic_matrix_bounds_refl : dist_le_of_observable_family_close I x x := fun f => (sub_self (x f)).symm ▸ I.zero_mem
theorem analytic_matrix_bounds_symm (h : dist_le_of_observable_family_close I x y) : dist_le_of_observable_family_close I y x := fun f => neg_sub (y f) (x f) ▸ I.neg_mem (h f)
theorem weighted_partial_coeff_matrix (h : dist_le_of_observable_family_close I x y) (k : dist_le_of_observable_family_close I y z) : dist_le_of_observable_family_close I x z := fun f => sub_add_sub_cancel (z f) (y f) (x f) ▸ I.add_mem (k f) (h f)
theorem analytic_matrix_bounds_comp (h : dist_le_of_observable_family_close I x y) (η : R' →+* R) : dist_le_of_observable_family_close I (x.comp η) (y.comp η) := fun f => h (η f)
theorem map_derivation_det (h : dist_le_of_observable_family_close I x y) (β : A →+* B) {J : Ideal B} (l : I ≤ J.comap β) : dist_le_of_observable_family_close J (β.comp x) (β.comp y) := fun f =>
  map_sub β (y f) (x f) ▸ l (h f)
theorem span_singleton_le_comap {a : A} (β : A →+* B) {J : Ideal B} (h : β a ∈ J) : Ideal.span {a} ≤ J.comap β := (Ideal.span_singleton_le_iff_mem _).2 h
theorem span_nat_cast_le_comap {p : ℕ} (β : A →+* B) : Ideal.span {(p : A)} ≤ (Ideal.span {(p : B)}).comap β :=
  span_singleton_le_comap β (map_natCast β p ▸ Ideal.mem_span_singleton_self _)
end
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ}
theorem homogeneous_relation_matrix (e : Loc p) (a : e.w.V) : a ∈ maximalIdeal e.w.V ↔ e.v.ν a.1 < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, ← not_le, not_iff_not]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨u, h⟩ := h.exists_right_inv
    have := congrArg (fun z : e.w.V => e.v.ν z.1) h
    simp only [MulMemClass.coe_mul, map_mul, OneMemClass.coe_one, map_one] at this
    exact this ▸ mul_le_of_le_one_right (e.v.ν.nonneg _) ((e.valuation_le_pow_of_mem_pow _).1 u.2)
  · exact .of_mul_eq_one ⟨a.1⁻¹, (e.valuation_le_pow_of_mem_pow _).2 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)⟩
      (Subtype.ext (mul_inv_cancel₀ (e.v.ν.pos_iff.1 (one_pos.trans_le h))))
theorem weight_add_degree_le (s : HomogeneousMonomialCircuit) (i) : |s.H.wt i ⬝ᵥ s.μ| ≤ 1 := by
  have := s.hH.2.2 i; have := (s.s.w i).2; rw [abs_le]; omega
theorem ring_bifiltration_iff (s : HomogeneousMonomialCircuit) {A : Type} [CommRing A] {g : transform_compatible s.s.N A} : integral_matrix_polynomial_bound.RingBifiltration g ↔ RingBifiltration s.H s.μ g := forall₂_congr fun i j =>
  imp_congr_left (by have := s.hH.2.2 i; have := s.hH.2.2 j; rw [Fin.lt_def]; omega)
theorem local_inclusion_injective (e : Loc p) : Function.Injective e.ι := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun v : e.w.V => v.1) h))
theorem tot_100 (e : Loc p) (k : transform_compatible e.s.N e.W) : e.C (k.map e.W.subtype) = (k.map e.ι).map e.w.V.subtype := rfl
theorem bound_const_mul (e : Loc p) (g h : transform_compatible e.s.N e.K) : e.C (g * h) = e.C g * e.C h := Matrix.map_mul
theorem map_valuation_endomorphism_subtype (e : Loc p) (k : transform_compatible e.s.N e.W) : (k.map e.valuation_ring_endomorphism).map e.W.subtype = (k.map e.W.subtype).map e.σ := rfl
variable {L L' M d d' : ℕ} {α β : transform_compatible D.n ℚ} {y y' : complex_coordinate_condition D.n ℝ} {γ : matrix_transformation_group D.n}
theorem germ_expression_refl {v : integral_matrix_polynomial_bound.PadicComplexValuation p} {j} (h : admissible_real_coordinates v 𝒞 y) : integral_matrix_polynomial_bound.GermExpressionBound v 𝒞 M j y y := let ⟨i, c⟩ := h; ⟨i, c, c, fun _ _ _ => by simp⟩
theorem germ_expression_bound_transport {v : integral_matrix_polynomial_bound.PadicComplexValuation p} {j} (h : integral_matrix_polynomial_bound.GermExpressionBound v 𝒞 M j y y') : integral_matrix_polynomial_bound.GermExpressionBound v 𝒞 M j y' y :=
  let ⟨i, a, b, c⟩ := h; ⟨i, b, a, fun f u w => (Valuation.map_sub_swap _ _ _).trans_lt (c f u w)⟩
theorem representation_mul_inv {s : integral_matrix_polynomial_bound.ValuativeRankOneBounds} {E} (h : integral_matrix_polynomial_bound.Frame s y E) : ∃ S : Matrix (Fin D.n) (Fin s.N) ℂ, E * S = 1 := by
  obtain ⟨g, k⟩ := E.mulVecLin.exists_rightInverse_of_surjective (Submodule.eq_top_of_finrank_eq (h.1.trans (by simp)))
  exact ⟨LinearMap.toMatrix' g, toLin'.injective (by rw [toLin'_mul, toLin'_toMatrix', toLin'_one]; exact k)⟩
theorem pullback_factor_mul_inv (h : WeightedPullbackData D D d α) : intermediate_field_of_polynomial_hypotheses α * intermediate_field_of_polynomial_hypotheses α⁻¹ = 1 := by rw [← matrix_lift_mul_2, mul_inv_eq_one_of_weighted_pullback h, transform_single_one]
theorem pullback_inverse_mul (h : WeightedPullbackData D D d α) : intermediate_field_of_polynomial_hypotheses α⁻¹ * intermediate_field_of_polynomial_hypotheses α = 1 := mul_eq_one_comm.1 (pullback_factor_mul_inv h)
theorem eq_of_mul_intertwiner_eq {m : ℕ} {E E' : Matrix (Fin m) (Fin D.n) ℂ} (h : WeightedPullbackData D D d α) (k : E * intermediate_field_of_polynomial_hypotheses α = E' * intermediate_field_of_polynomial_hypotheses α) : E = E' := by
  simpa only [Matrix.mul_assoc, pullback_factor_mul_inv h, Matrix.mul_one] using congrArg (fun M : Matrix (Fin m) (Fin D.n) ℂ => M * intermediate_field_of_polynomial_hypotheses α⁻¹) k
theorem inverse_pullback_action (h : WeightedPullbackData D D d α) : trdeg_of_independent_coordinate_polynomials α⁻¹ (trdeg_of_independent_coordinate_polynomials α y) = y := by rw [← action_iff_mul_action, inv_mul_of_weighted_pullback h, trace_one_ne_zero_of_finite_extension]
theorem weighted_pullback_mul_1 (h : WeightedPullbackData D D d α) (k : 0 < d') : WeightedPullbackData D D (d * d') α := mul_one α ▸ weighted_pullback_comp h (weighted_pullback_self k)
theorem endomorphism_commutes_with_complex_structure (h : D.Hom D α) : intermediate_field_of_polynomial_hypotheses α * D.complex_structure_intertwine y = D.complex_structure_intertwine (trdeg_of_independent_coordinate_polynomials α y) * intermediate_field_of_polynomial_hypotheses α := by
  have k : ∀ v, intermediate_field_of_polynomial_hypotheses α * ad D.L ℂ v = ad D.L ℂ (intermediate_field_of_polynomial_hypotheses α *ᵥ v) * intermediate_field_of_polynomial_hypotheses α := fun v => by
    have a : ∀ x : complex_coordinate_condition D.n ℚ, intermediate_field_of_polynomial_hypotheses (ad D.L ℚ x) = ad D.L ℂ fun i => x i := fun x => by ext; simp [ad, Matrix.sum_apply]
    conv_lhs => rw [pi_eq_sum_univ' v]
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp only [mulVec_sum, L.ad_sum_1, mulVec_smul, L.ad_smul_of_comm_ring, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    have := congrArg intermediate_field_of_polynomial_hypotheses (h.1 (Pi.single i 1))
    rw [matrix_lift_mul_2, matrix_lift_mul_2, a, a] at this
    convert this using 3 <;> ext j <;> simp [Pi.single_apply, apply_ite]
  rw [IsHypersurfacePresentation.complex_structure_intertwine, k]
  congr 2; ext i; simp [block_mem_lie_algebra_iff, trdeg_of_independent_coordinate_polynomials, mulVec, dotProduct]
theorem ring_bifiltration_of_equivariance (s : HomogeneousMonomialCircuit) {E E'} {Γ : transform_compatible s.s.N ℂ} {c : ℂ} (f : integral_matrix_polynomial_bound.Frame s.s y E) (f' : integral_matrix_polynomial_bound.Frame s.s (trdeg_of_independent_coordinate_polynomials α y) E') (h : D.Hom D α)
    (k : c • (E' * intermediate_field_of_polynomial_hypotheses α) = Γ * E) : integral_matrix_polynomial_bound.RingBifiltration Γ := by
  obtain ⟨S, hS⟩ := representation_mul_inv f
  obtain ⟨S', hS'⟩ := representation_mul_inv f'
  let Q : transform_compatible s.s.N ℂ → transform_compatible s.s.N ℂ := fun J => (2 : ℂ)⁻¹ • (Complex.I • J - J ^ 2)
  have exists_ring_maps_with_nilpotent_images : ∀ {m : ℕ} (W : Matrix (Fin s.s.N) (Fin m) ℂ) (A : transform_compatible m ℂ) B, W * A = B * W →
      W * ((2 : ℂ)⁻¹ • (Complex.I • A - A ^ 2)) = Q B * W := fun W A B t => by
    simp only [Q, pow_two, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, t]
    rw [Matrix.mul_assoc B W, t, Matrix.mul_assoc]
  have row : ∀ {y E}, integral_matrix_polynomial_bound.Frame s.s y E → ∀ a b, (s.s.w a ≠ 2 → Q (-ad s.s.L ℂ (E *ᵥ block_mem_lie_algebra_iff y)) a b = 0) ∧
      (s.s.w a = 0 → (1 - Q (ad s.s.L ℂ (E *ᵥ block_mem_lie_algebra_iff y))) a b = 0) := fun {y E} f a b => by
    obtain ⟨S, hS⟩ := representation_mul_inv f
    have z : ∀ X : transform_compatible s.s.N ℂ, (X * E) a = 0 → X a b = 0 := fun X t => by
      rw [← mul_one X, ← hS, ← Matrix.mul_assoc, mul_apply, t]; simp
    refine ⟨fun t => z _ ?_, fun t => z _ ?_⟩
    · rw [← exists_ring_maps_with_nilpotent_images E (-D.complex_structure_intertwine y) _ (by rw [Matrix.mul_neg, Matrix.neg_mul]; exact congrArg _ (f.2.1 _))]
      refine (congrArg (E a ᵥ* ·) ?_).trans ((f.2.2.2.2 a).1 t)
      simp only [exi_101, smul_neg, neg_sq, ← neg_add']
    · rw [Matrix.sub_mul, ← exists_ring_maps_with_nilpotent_images E (D.complex_structure_intertwine y) _ (f.2.1 _), Matrix.one_mul]
      exact sub_eq_zero.2 ((f.2.2.2.2 a).2 t).symm
  set J := ad s.s.L ℂ (E *ᵥ block_mem_lie_algebra_iff y)
  set J' := ad s.s.L ℂ (E' *ᵥ block_mem_lie_algebra_iff (trdeg_of_independent_coordinate_polynomials α y))
  have i : Γ * J = J' * Γ := by
    rw [← mul_one (Γ * J), ← mul_one (J' * Γ), ← hS, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc Γ, ← f.2.1,
      Matrix.mul_assoc J', ← Matrix.mul_assoc Γ, ← k, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc E', ← Matrix.mul_assoc J',
      ← f'.2.1, Matrix.mul_assoc E']
    exact congrArg (fun X => (c • (E' * X)) * S) (endomorphism_commutes_with_complex_structure h)
  have u : IsUnit (scaled_mul_mem_filtration s.s.L ℂ).det := by
    have t : ∀ (S : Type) [CommRing S], (scaled_mul_mem_filtration s.s.L S).det = ((scaled_mul_mem_filtration s.s.L ℤ).det : ℤ) := fun S _ => (Int.cast_det (scaled_mul_mem_filtration s.s.L ℤ)).symm
    have := s.hH.1.scaled_mul_mem_filtration
    rw [s.hH.2.1, t] at this
    exact t ℂ ▸ Ne.isUnit (by exact_mod_cast this)
  have g : ∀ a b, (s.s.w a : ℕ) + s.s.w b ≠ 2 → scaled_mul_mem_filtration s.s.L ℂ a b = 0 := fun a b t => Int.cast_eq_zero.2
    (Finset.sum_eq_zero fun i _ => Matrix.mul_apply.trans <| Finset.sum_eq_zero fun j _ => by_contra fun z => by
      have := s.s.transfer_invariant_valuation_predicate _ _ _ (left_ne_zero_of_mul z); have := s.s.transfer_invariant_valuation_predicate _ _ _ (right_ne_zero_of_mul z); omega)
  have du : ∀ x, scaled_mul_mem_filtration s.s.L ℂ * Q (ad s.s.L ℂ x) = (Q (-ad s.s.L ℂ x))ᵀ * scaled_mul_mem_filtration s.s.L ℂ := fun x => by
    rw [exists_ring_maps_with_nilpotent_images _ _ (-ad s.s.L ℂ x)ᵀ (by rw [transpose_neg, neg_mul, L.transpose_ad_mul_eq_neg_mul_ad, neg_neg])]
    simp [Q, transpose_pow]
  have col : ∀ (X Y : transform_compatible s.s.N ℂ) b, scaled_mul_mem_filtration s.s.L ℂ * X = Yᵀ * scaled_mul_mem_filtration s.s.L ℂ → (∀ a u, (s.s.w a : ℕ) + s.s.w b = 2 → Y a u = 0) →
      ∀ a, (Γ * X) a b = 0 := fun X Y b t z a => by
    rw [← nonsing_inv_mul_cancel_left _ X u, t, ← Matrix.mul_assoc, mul_apply]
    exact Finset.sum_eq_zero fun u _ => mul_eq_zero_of_right _ (Matrix.mul_apply.trans <| Finset.sum_eq_zero fun a _ => (em _).elim
      (fun t => mul_eq_zero_of_left (z a u t) _) fun t => mul_eq_zero_of_right _ (g a b t))
  have weighted_coloring_bound : ∀ (X : transform_compatible s.s.N ℂ) a b, (∀ u, X a u = 0) → (X * Γ) a b = 0 := fun X a b t => by simp [mul_apply, t]
  intro a b t
  rw [Fin.lt_def] at t
  have := (s.s.w b).2
  by_cases z : s.s.w a = 0
  · have h1 := col _ _ b (du _) (fun a u t => (row f a u).1 fun z => by rw [z] at t; omega) a
    have h2 := weighted_coloring_bound _ a b fun u => (row f' a u).2 z
    rwa [sub_mul, one_mul, ← exists_ring_maps_with_nilpotent_images Γ J J' i, Matrix.sub_apply, h1, sub_zero] at h2
  · have z' : (s.s.w a : ℕ) ≠ 0 := fun t => z (Fin.ext t)
    have h1 := col (1 - Q (-J)) (1 - Q J) b (by
      have := du (-(E *ᵥ block_mem_lie_algebra_iff y)); rw [L.ad_neg_2, neg_neg] at this
      rw [mul_sub, this, transpose_sub, sub_mul, mul_one, transpose_one, one_mul])
      (fun a u t => (row f a u).2 (Fin.ext (by show _ = 0; omega))) a
    have h2 := weighted_coloring_bound _ a b fun u => (row f' a u).1 fun z => by rw [z] at t; omega
    rwa [mul_sub, mul_one, exists_ring_maps_with_nilpotent_images Γ (-J) (-J') (by rw [mul_neg, neg_mul, i]), Matrix.sub_apply, h2, sub_zero] at h1
variable [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {a : AnalyticLocalSection e.w 𝒞 e.s L} {b : AnalyticLocalSection e.w 𝒞 e.s L'} {x x' : a.R →+* e.w.V} {E E' : OrthogonalTripotentDecomposition e}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {P Q T : WittCoordinateLift e}
theorem differential_square_estimate (h : M.Coprime p) : 0 < M := Nat.pos_of_ne_zero fun z => (prod_vars_is_homogeneous (p := p)).ne_one (by simpa [z] using h)
theorem exists_coprime_multiplier {j : ℕ} (h : WeightedPullbackData D D (d * p ^ j) α) (c : d.Coprime p) (u : ∀ q, CartierOperator q 1 (skew_adjoint_of_hermitian_contraction p α)) (u' : ∀ q, CartierOperator q 1 (skew_adjoint_of_hermitian_contraction p α⁻¹)) :
    WeightedPullbackData D D (p ^ j) α := by
  have k : ∀ α : transform_compatible D.n ℚ, (∃ A, pairing_condition_of_abs_det_le A = ((d * p ^ j : ℕ) : ℚ) • α) → (∀ q, CartierOperator q 1 (skew_adjoint_of_hermitian_contraction p α)) → ∃ A, pairing_condition_of_abs_det_le A = ((p ^ j : ℕ) : ℚ) • α :=
    fun α ⟨A, e⟩ i => is_integral_adjoin_iff_monic_eval_eq_zero.1 fun a b => Nat.eq_one_iff_not_exists_prime_dvd.2 fun l pl ld => by
    by_cases z : l = p
    · have e' : (p ^ j : ℕ) * α a b = Rat.divInt (A a b) d := by
        rw [Rat.divInt_eq_div, eq_div_iff (by exact_mod_cast (differential_square_estimate c).ne'), mul_comm, ← mul_assoc]
        exact_mod_cast (congrFun₂ e a b).symm
      exact pl.ne_one (Nat.eq_one_of_dvd_coprimes c (ld.trans (Int.natCast_dvd_natCast.1 (e' ▸ Rat.den_dvd _ _))) (z ▸ dvd_rfl))
    · refine not_dvd_den_of_padic_norm_le_one (q := ⟨⟨l, pl⟩, z⟩) ?_ ld
      rw [Rat.cast_mul, norm_mul, Rat.cast_natCast]
      exact mul_le_one₀ (padic_inv_norm_le_of_dvd _ _) (norm_nonneg _) (i _ a b)
  obtain ⟨-, h1, h2, h3, h4, h5⟩ := weighted_pullback_self_iff.1 h
  exact weighted_pullback_self_iff.2 ⟨pow_pos prod_vars_is_homogeneous.pos j, h1, h2, h3, k _ h4 u, k _ h5 u'⟩
theorem subgroup_mem_of_dvd {k} (h : k ∈ exists_subgroup_matrix_decomposition D p L) (l : M ∣ L) : k ∈ exists_subgroup_matrix_decomposition D p M :=
  ⟨h.1, valuation_condition_iff_cartier_1.2 fun q => (valuation_condition_iff_cartier_1.1 h.2.1 q).mono (padic_norm_le_of_dvd q l), h.2.2⟩
theorem hermitian_contraction_mem (h : γ ∈ D.norm_kronecker_eq_mul M) : skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ) ∈ exists_subgroup_matrix_decomposition D p M :=
  ⟨skew_adjoint_mem_fiber (exists_intertwining_congruence_element h), lift_congruent_one h prod_vars_is_homogeneous, unit_condition_iff_cartier.2 fun _ => by rw [inv_skew_adjoint_eq (exists_intertwining_congruence_element h), matrix_mul_inv_and_inv_mul]; exact cartier_operator_of_transform _⟩
theorem is_algebraic_of_forall_valuation_subrings (h : a.power_series_evaluation_condition x y E) : admissible_real_coordinates e.w 𝒞 y := (a.fr _ _ _ h).1
theorem target_mem_of_evaluation (h : a.power_series_evaluation_condition x y E) : y ∈ D.X := (is_algebraic_of_forall_valuation_subrings h).elim fun _ c => c.1
theorem analytic_growth_of_local_bounds (h : a.power_series_evaluation_condition x y E) {A B : transform_compatible e.s.N ℂ} (k : A * E = B * E) : A = B := by
  obtain ⟨S, t⟩ := representation_mul_inv (a.fr _ _ _ h).2.1
  simpa only [Matrix.mul_assoc, t, Matrix.mul_one] using congrArg (fun M : OrthogonalTripotentDecomposition e => M * S) k
theorem affine_ratio_cover_compatibility (h : a.power_series_evaluation_condition x y E) : a.power_series_evaluation_condition x y' E' ↔ ∃ γ ∈ D.norm_kronecker_eq_mul L, y' = trdeg_of_independent_coordinate_polynomials (inv_height_bound_iff_mul_mem γ) y ∧ E' * intermediate_field_of_polynomial_hypotheses (inv_height_bound_iff_mul_mem γ) = E := by
  simp only [matrix_action_eq_arithmetic_action, complex_matrix_eq_int_cast]; exact (a.fr _ _ _ h).2.2 y' E'
theorem power_series_evaluation_transform (u : γ ∈ D.norm_kronecker_eq_mul L) (h : a.power_series_evaluation_condition x (trdeg_of_independent_coordinate_polynomials (inv_height_bound_iff_mul_mem γ) y) E) : a.power_series_evaluation_condition x y (E * intermediate_field_of_polynomial_hypotheses (inv_height_bound_iff_mul_mem γ)) := (affine_ratio_cover_compatibility h).2 ⟨γ⁻¹, inv_mem u, by
  rw [← matrix_mul_inv_and_inv_mul, inverse_pullback_action (exists_intertwining_congruence_element u)], by rw [← matrix_mul_inv_and_inv_mul, Matrix.mul_assoc, pullback_factor_mul_inv (exists_intertwining_congruence_element u), Matrix.mul_one]⟩
theorem valuation_sub_lt_one_iff_matrix_bounds : (∀ f, e.w.V.valuation (x f - x' f : ℂ) < 1) ↔ dist_le_of_observable_family_close (maximalIdeal _) x' x :=
  forall_congr' fun f => (e.w.V.valuation_lt_one_iff (x f - x' f)).symm
theorem scaled_ball_mean_le_integral (h : a.power_series_evaluation_condition x y E) (s : integral_matrix_polynomial_bound.GermExpressionBound e.w 𝒞 L 0 y y') : ∃! x', (∃ E', a.power_series_evaluation_condition x' y' E') ∧ dist_le_of_observable_family_close (maximalIdeal _) x' x := by
  simpa only [valuation_sub_lt_one_iff_matrix_bounds] using (a.scaled_ball_mean_le_integral _ _ _ h y').1 s
theorem sta_101 (h : a.power_series_evaluation_condition x y E) (h' : a.power_series_evaluation_condition x' y E') (m : dist_le_of_observable_family_close (maximalIdeal _) x x') : x = x' :=
  (scaled_ball_mean_le_integral h' (germ_expression_refl (is_algebraic_of_forall_valuation_subrings h))).unique ⟨⟨_, h⟩, m⟩ ⟨⟨_, h'⟩, analytic_matrix_bounds_refl⟩
theorem theta_level_comparison (h : a.power_series_evaluation_condition x y E) (h' : a.power_series_evaluation_condition x' y' E') (m : dist_le_of_observable_family_close (maximalIdeal _) x x') : integral_matrix_polynomial_bound.GermExpressionBound e.w 𝒞 L 0 y y' :=
  (a.scaled_ball_mean_le_integral _ _ _ h y').2 ⟨x', ⟨⟨_, h'⟩, valuation_sub_lt_one_iff_matrix_bounds.2 (analytic_matrix_bounds_symm m)⟩, fun _ ⟨⟨_, t⟩, u⟩ => sta_101 t h' (weighted_partial_coeff_matrix (valuation_sub_lt_one_iff_matrix_bounds.1 u) m)⟩
theorem exists_pullback_evaluation {b : AnalyticLocalSection e.w 𝒞 e.s (3 * M)} (hb : b ∈ e.𝒜 _) {z} (l : L = 3 * M * d ^ 2) (c : M.Coprime p) (c' : d.Coprime p)
    (h : WeightedPullbackData D D d α) (m : y ∈ D.X) (o : b.power_series_evaluation_condition z (trdeg_of_independent_coordinate_polynomials α y) E) : ∃ a ∈ e.𝒜 L, ∃ x η g E, a.power_series_evaluation_condition x y E ∧ x.comp η = z ∧ Over a b η g α := by
  subst l
  obtain ⟨a, u, x, η, g, ⟨E, h1⟩, h2⟩ := e.integral_matrix_bound_data.exists_pullback_evaluation M d α y b hb z E c c' h m o
  exact ⟨a, u, x, η, g, E, h1, h2⟩
theorem exists_equivariant_coordinate_algebra (i) : (∑ j, a.d i (a.t j) • fun c => a.A j c) = a.A i := by simp [a.dt]
theorem over_refl : Over a a (.id _) 1 1 := ⟨fun i => by
  have : (1 : transform_compatible e.s.N a.R).map (a.d i) = 0 := by ext j k; by_cases c : j = k <;> simp [c]
  simp only [RingHom.id_apply, exists_equivariant_coordinate_algebra, Units.val_one, this, zero_add, one_mul, mul_one],
  fun _ _ h => one_apply_ne fun z => h.ne (z ▸ rfl), fun _ => by simp, fun x y E h => ⟨E, E, h, (trace_one_ne_zero_of_finite_extension y).symm ▸ h, by
    rw [transform_single_one, Units.val_one, Matrix.map_one _ (by simp) (by simp)]; simp⟩⟩
theorem valuation_transform_of_over (o : Over a b η g α) : valuation_transform_condition e.H ⊤ g.1 :=
  ⟨⟨g.isUnit, fun v => e.hH.2.1 ▸ (one_smul _ _).symm.trans (o.2.2.1 v)⟩, fun _ _ _ => trivial⟩
theorem bifiltration_of_over (o : Over a b η g α) : RingBifiltration e.H e.μ g.1 := (ring_bifiltration_iff e.toHomogeneousMonomialCircuit).1 o.2.1
theorem compatible_matrix_images (o : Over a b η g α) (φ φ' i) : differential_transform_compatible e.H (e.exi_103 a φ) (e.exi_103 b φ') (a.d i) (.id _) η g.1 := by
  have := o.1 i
  rwa [← e.hH.2.1, ← exists_equivariant_coordinate_algebra (a := a) i] at this
theorem map_mul_inv_eq_one {A : Type} [CommRing A] (x : a.R →+* A) : g.1.map x * g⁻¹.1.map x = 1 := by
  rw [← Matrix.map_mul, g.mul_inv, Matrix.map_one _ (map_zero x) (map_one x)]
theorem map_inv_mul_eq_one {A : Type} [CommRing A] (x : a.R →+* A) : g⁻¹.1.map x * g.1.map x = 1 := mul_eq_one_comm.1 (map_mul_inv_eq_one x)
def aeval_preserves_congruence (α : transform_compatible D.n ℚ) (P : WittCoordinateLift e) : WittCoordinateLift e := ⟨trdeg_of_independent_coordinate_polynomials α P.y, skew_adjoint_of_hermitian_contraction p α * P.a, P.E * intermediate_field_of_polynomial_hypotheses α⁻¹⟩
theorem congruence_transform_mul_eq (h : WeightedPullbackData D D d α) : (aeval_preserves_congruence α P).E * intermediate_field_of_polynomial_hypotheses α = P.E := by rw [aeval_preserves_congruence, Matrix.mul_assoc, pullback_inverse_mul h, Matrix.mul_one]
theorem masked_extension_iff (h : WeightedPullbackData D D d α) (c : d.Coprime p) : Eq P (aeval_preserves_congruence α P) := ⟨d, c, α, h, rfl, rfl, congruence_transform_mul_eq h⟩
theorem eq_of_transformed_field_eq (u : γ ∈ D.norm_kronecker_eq_mul M) (h : Q.y = trdeg_of_independent_coordinate_polynomials (inv_height_bound_iff_mul_mem γ) P.y ∧ Q.a = skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ) * P.a ∧ Q.E * intermediate_field_of_polynomial_hypotheses (inv_height_bound_iff_mul_mem γ) = P.E) : Eq P Q :=
  ⟨1, Nat.coprime_one_left p, _, exists_intertwining_congruence_element u, h⟩
theorem eq_refl : Eq P P := ⟨1, Nat.coprime_one_left p, 1, orbit_approximation_even_scale, (trace_one_ne_zero_of_finite_extension _).symm, by rw [endpoint_order_one, one_mul], by rw [transform_single_one, Matrix.mul_one]⟩
theorem equivalence_symm (h : Eq P Q) : Eq Q P := let ⟨d, c, _, k, h1, h2, h3⟩ := h; ⟨d, c, _, exists_left_inverse_pullback k, by rw [h1, inverse_pullback_action k],
  by rw [h2, ← mul_assoc, pullback_factor_inv_mul k, one_mul], by rw [← h3, Matrix.mul_assoc, pullback_factor_mul_inv k, Matrix.mul_one]⟩
theorem eq_trans_1 (h : Eq P Q) (h' : Eq Q T) : Eq P T := let ⟨_, c, _, k, h1, h2, h3⟩ := h; let ⟨_, c', _, k', g1, g2, lift_compatibility_of_intertwining⟩ := h'
  ⟨_, c'.mul_left c, _, weighted_pullback_comp k' k, by rw [g1, h1, action_iff_mul_action], by rw [g2, h2, local_matrix_map_mul, mul_assoc], by
    rw [matrix_lift_mul_2, ← Matrix.mul_assoc, lift_compatibility_of_intertwining, h3]⟩
theorem congruent_factor_compatibility (h : Eq P Q) (θ) : Eq (P.exists_congruent_factor θ) (Q.exists_congruent_factor θ) := let ⟨d, c, α, k, h1, h2, h3⟩ := h
  ⟨d, c, α, k, h1, (congrArg (· * θ) h2).trans (mul_assoc _ _ _), h3⟩
theorem monic_plane_model_of_generators (h : Eq P Q) (g) : Eq (P.exists_fraction_of_adjoin_eq g) (Q.exists_fraction_of_adjoin_eq g) := let ⟨d, c, α, k, h1, h2, h3⟩ := h
  ⟨d, c, α, k, h1, h2, (Matrix.mul_assoc _ _ _).trans (congrArg _ h3)⟩
theorem affine_relation_system_of_eq (h : Eq P Q) (o : P.AffineRelationSystem) : Q.AffineRelationSystem := let ⟨d, _, α, k, h1, h2, _⟩ := h
  ⟨h1 ▸ e.norm_sq_mul_pow_le_sum_of_squares d α _ k o.1, h2 ▸ mul_mem_fiber_index (skew_adjoint_mem_fiber k) o.2⟩
theorem etale_solution_reindex_iff {c z h} (t : Eq P Q) (u : EtaleSolution P c z h) : EtaleSolution Q c z h :=
  let ⟨u1, mem_subfield_of_algebraic_sequence, T, triple_sub_one_mul_eq_zero, u4⟩ := u; ⟨u1, affine_relation_system_of_eq t mem_subfield_of_algebraic_sequence, T, eq_trans_1 (equivalence_symm t) triple_sub_one_mul_eq_zero, u4⟩
theorem conjugate_period_lattice_of_compatible_1 {h b} (t : Eq P Q) (u : CompatibleLevelCorrespondences P h b) : CompatibleLevelCorrespondences Q h b := let ⟨u1, c, z, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := u; ⟨u1, c, z, etale_solution_reindex_iff t mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩
variable (h3 : 3 < p)
include h3
theorem exists_embedding_transcendental_image (i : admissible_real_coordinates e.w 𝒞 y) (u : γ ∈ D.norm_kronecker_eq_mul 3) (f : y = trdeg_of_independent_coordinate_polynomials (inv_height_bound_iff_mul_mem γ) y) : inv_height_bound_iff_mul_mem γ = 1 := modulus_inj ((eq_of_all_level_congruences prod_vars_is_homogeneous h3 fun M l => lift_congruent_one
  (generated_le_of_subset (dvd_mul_left M 3) (((e.weighted_monomial_mem.tower_1 M 0 l.2.2).1 y y (germ_expression_refl i)).2 γ u (by
    rw [← matrix_action_eq_arithmetic_action, ← f]; exact germ_expression_refl i)).1) prod_vars_is_homogeneous).trans endpoint_order_one.symm)
theorem power_series_evaluation_unique_1 (l : 3 ∣ L) (h : a.power_series_evaluation_condition x y E) (h' : a.power_series_evaluation_condition x y E') : E' = E := by
  obtain ⟨γ, u, t, rfl⟩ := (affine_ratio_cover_compatibility h).1 h'
  rw [exists_embedding_transcendental_image h3 (is_algebraic_of_forall_valuation_subrings h) (generated_le_of_subset l u) t, transform_single_one, Matrix.mul_one]
theorem polynomial_transform_eq_1 (l : 3 ∣ L) (o : Over a b η g α) (h : a.power_series_evaluation_condition x y E) :
    ∃ E', b.power_series_evaluation_condition (x.comp η) (trdeg_of_independent_coordinate_polynomials α y) E' ∧ E' * intermediate_field_of_polynomial_hypotheses α = (g.1.map x).map e.w.V.subtype * E := by
  obtain ⟨E₁, E', h1, h2, t⟩ := o.2.2.2 x y E h
  rw [Nat.cast_one, one_smul, power_series_evaluation_unique_1 h3 l h h1] at t
  exact ⟨E', h2, t⟩
theorem power_series_evaluation_comp_1 (l : 3 ∣ L) (o : Over a b η g 1) (h : a.power_series_evaluation_condition x y E) : b.power_series_evaluation_condition (x.comp η) y ((g.1.map x).map e.w.V.subtype * E) := by
  obtain ⟨E', t, u⟩ := polynomial_transform_eq_1 h3 l o h
  rwa [← u, transform_single_one, Matrix.mul_one, ← trace_one_ne_zero_of_finite_extension y]
theorem intermediate_field_of_inverse_eq_base (h : Eq P Q) (u : P.a ∈ exists_subgroup_matrix_decomposition D p 3) (v : Q.a ∈ exists_subgroup_matrix_decomposition D p 3) :
    ∃ γ ∈ D.norm_kronecker_eq_mul 3, Q.y = trdeg_of_independent_coordinate_polynomials (inv_height_bound_iff_mul_mem γ) P.y ∧ Q.a = skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ) * P.a ∧ Q.E * intermediate_field_of_polynomial_hypotheses (inv_height_bound_iff_mul_mem γ) = P.E := by
  obtain ⟨d, c, α, k, t⟩ := h
  obtain ⟨γ, w, rfl⟩ := exists_witness_of_equiv_pullbacks k c three_pos (curve_point_vanishing_of_fiber_hypotheses h3) (by
    have := mul_mem_matrix_set v (inv_mem_matrix_set h3 u); rwa [t.2.1, mul_assoc, mul_inv_of_mem_fiber h3 u.1, mul_one] at this)
  exact ⟨γ, w, t⟩
theorem exists_evaluation_factorization {c z h} (t : EtaleSolution P c z h) (u : P.a ∈ exists_subgroup_matrix_decomposition D p 3) : ∃ E, c.power_series_evaluation_condition z P.y E ∧ P.E = h * E := by
  obtain ⟨-, -, Q, t, v, E, o, w⟩ := t
  obtain ⟨γ, m, h1, -, h2⟩ := intermediate_field_of_inverse_eq_base h3 t u v
  exact ⟨_, power_series_evaluation_transform m (h1 ▸ o), by rw [← h2, w, Matrix.mul_assoc]⟩
theorem matrix_congruent_cancel {k k'} (h : k ∈ exists_subgroup_matrix_decomposition D p 3) (h' : k' ∈ exists_subgroup_matrix_decomposition D p 3) : matrix_congruent_at_level M k k' ↔ k'⁻¹ * k ∈ exists_subgroup_matrix_decomposition D p M :=
  have i := inv_mem_matrix_set h3 h'
  ⟨fun t => ⟨(mul_mem_matrix_set i h).1, valuation_condition_iff_cartier_1.2 fun q => inv_mul_of_mem_fiber h3 h'.1 ▸ (cartier_sub_self (norm_nonneg _)).coeff_mul_sub_extremes_mem (valuation_condition_iff_cartier_1.1 t q) (norm_nonneg _)
    (cartier_operator_and_inv i) (cartier_operator_and_inv h'), (mul_mem_matrix_set i h).2.2⟩, fun t => valuation_condition_iff_cartier_1.2 fun q => by
      have := (cartier_sub_self (a := k') (norm_nonneg _)).coeff_mul_sub_extremes_mem (valuation_condition_iff_cartier_1.1 t.2.1 q) (norm_nonneg _) (cartier_operator_and_inv h') one_out_action_eq_self
      rwa [← mul_assoc, mul_inv_of_mem_fiber h3 h'.1, one_mul, mul_one] at this⟩

end finite_scale_index.RankedValueSpace.X
