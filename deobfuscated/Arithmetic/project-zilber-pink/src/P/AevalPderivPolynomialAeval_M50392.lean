import P.EventuallyScaleEstimateOfLiftAndShadow_M59057

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralExtensions.M
open Matrix finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.Z.Ari_100
open MvPolynomial (eval X aeval)
variable {p n : ℕ} [hp : Fact p.Prime] {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {S : bounded_lattice_pairs_of_mem p → (InvariantTensorStabilizer → transform_compatible D.n ℤ_[p]) → transform_compatible D.n ℂ} {u : bounded_lattice_pairs_of_mem p}
  {ρ ρ' : InvariantTensorStabilizer → transform_compatible D.n ℤ_[p]} {y : complex_coordinate_condition D.n ℝ} {θ θ' : complex_coordinate_condition D.n ℂ} {b : Finset ℂ}

lemma padic_matrix_map_mul (a b : transform_compatible n ℤ_[p]) : matrix_condition_quadratic_update (a * b) = matrix_condition_quadratic_update a * matrix_condition_quadratic_update b := Matrix.map_mul (f := PadicInt.Coe.ringHom)
omit hp in
lemma fubini_study_form_identity {K ι : Type} [Field K] [Fintype ι] (ν : AbsoluteValue K ℝ) (P : MvPolynomial ι K) (z : ι → K) {η : ℝ} (h : 0 < η) :
    ∃ ε > 0, ∀ z', (∀ i, ν (z' i - z i) < ε) → ν (eval z' P - eval z P) < η := by
  letI := ν.toNormedField
  obtain ⟨ε, e, k⟩ := Metric.continuous_iff.1 P.continuous_eval z η h
  exact ⟨ε, e, fun z' a => (dist_eq_norm _ _).symm.trans_lt (k z' ((dist_pi_lt_iff e).2 fun i => (dist_eq_norm _ _).trans_lt (a i)))⟩
lemma standard_growth_le {σ : InvariantTensorStabilizer} (h : σ ∈ u.G b) : σ ∈ u.G ∅ := ⟨h.1, h.2.1, by simp⟩
lemma convolution_approximation_bound (r : u.SubmoduleLimitModel ∅ ρ) (a : u.is_dependent_over_set b) : u.SubmoduleLimitModel b ρ := ⟨a, r.2.1, fun σ s τ t => r.2.2.1 σ (standard_growth_le s) τ (standard_growth_le t),
  fun ε e => (r.2.2.2 ε e).imp fun _ h => ⟨h.1, fun σ s => h.2 σ (standard_growth_le s)⟩⟩
lemma exists_finite_stabilizer_kernel (r : u.SubmoduleLimitModel ∅ ρ) (j : ℕ) : ∃ b, u.is_dependent_over_set b ∧ ∀ σ ∈ u.G ∅, (∀ a ∈ b, σ a = a) → pow_100 j (ρ σ) = 1 :=
  (r.2.2.2 _ (zpow_pos (Nat.cast_pos.2 hp.out.pos) (-j : ℤ))).imp fun _ h => ⟨h.1, fun σ s f =>
    (congruent_iff_norm_sub_le.2 fun k k' => (h.2 σ s f k k').le).trans (map_one _)⟩
omit hp in
lemma lie_target_unique {g : transform_compatible D.n ℂ} (i : IsUnit g) (a : SurjectiveParabolicLieEndomorphism D.L g) (e : g * ad D.L ℂ θ = ad D.L ℂ θ' * g) : θ' = g *ᵥ θ :=
  ad_injective_1 D.mem (i.mul_right_cancel (e.symm.trans (a θ)))
lemma aev_100 (s : PadicIntertwinerCompatibility S) (r : u.SubmoduleLimitModel ∅ ρ) (a : ∀ σ ∈ u.G ∅, SurjectiveParabolicLieEndomorphism D.L (ρ σ)) : ∃ θ, S u ρ = ad D.L ℂ θ := by
  have height_aeval_le : ∀ {R : Type} [CommRing R] (j : ℚ_[p] →+* R) (A : transform_compatible D.n R) i k l, ev j ((mvPolynomialX _ _ _ * ad D.L _ (Pi.single i 1) -
      ad D.L _ (mvPolynomialX _ _ _ *ᵥ Pi.single i 1) * mvPolynomialX _ _ _ : transform_compatible D.n _) k l) A =
      (A * ad D.L R (Pi.single i 1) - ad D.L R (A *ᵥ Pi.single i 1) * A) k l := fun j A i k l => by
    change (MvPolynomial.eval₂Hom j fun i : Fin D.n × Fin D.n => A i.1 i.2).mapMatrix _ k l = _
    have : (MvPolynomial.eval₂Hom j fun i : Fin D.n × Fin D.n => A i.1 i.2).mapMatrix (mvPolynomialX _ _ _) = A :=
      Matrix.ext fun k l => MvPolynomial.eval₂Hom_X' j (fun i : Fin D.n × Fin D.n => A i.1 i.2) (k, l)
    rw [map_sub, map_mul, map_mul, map_matrix_ad, map_matrix_ad, map_matrix_mul_vec_1, real_bound_of_theta_relations, this]
  have shifted_commutator_sandwich_eq_zero : ∀ i, ad D.L ℂ (S u ρ *ᵥ Pi.single i 1) = S u ρ * ad D.L ℂ (Pi.single i 1) - ad D.L ℂ (Pi.single i 1) * S u ρ := fun i =>
    (sub_eq_zero.1 (Matrix.ext fun k l => by
      have t := s.loc u ∅ ρ _ r (fun σ m => (height_aeval_le _ _ i k l).trans (congrFun (congrFun (sub_eq_zero.2
        (map_ad_intertwining PadicInt.Coe.ringHom (a σ m) _)) k) l)) 2
      generalize S u ρ = Θ at t ⊢
      have e : ∀ A B E : transform_compatible D.n (Polynomial ℂ), ∀ x : Polynomial ℂ, (1 + x • A) * E - (E + x • B) * (1 + x • A) =
          x • (A * E - E * A - B) - x ^ 2 • (B * A) := fun A B E x => by
        simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; module
      rw [height_aeval_le, show ∑ i ∈ Finset.range 2, (Polynomial.X : Polynomial ℂ) ^ i • (((i.factorial : ℂ)⁻¹ • Θ ^ i).map Polynomial.C) =
        1 + (Polynomial.X : Polynomial ℂ) • Polynomial.C.mapMatrix Θ by simp [Finset.sum_range_succ], add_mulVec, one_mulVec, smul_mulVec, ad_add_3, ad_smul_of_comm_ring,
        e, ← real_bound_of_theta_relations Polynomial.C, ← map_matrix_mul_vec_1, ← map_matrix_ad, ← map_matrix_ad, ← map_mul, ← map_mul, ← map_sub, ← map_sub] at t
      exact (Polynomial.coeff_C_zero.symm.trans (Polynomial.coeff_X_mul _ 0).symm).trans
        (Polynomial.X_pow_dvd_iff.1 ((dvd_sub_left (dvd_mul_right _ _)).1 t) 1 one_lt_two))).symm
  refine exists_ad_eq_of_derivation D.mem fun x => ?_
  rw [pi_eq_sum_univ' x]
  simp only [mulVec_sum, mulVec_smul, ad_sum_1, ad_smul_of_comm_ring, shifted_commutator_sandwich_eq_zero, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc]
omit hp in
lemma derivation_eq_on_transcendence_basis {A : transform_compatible n ℤ} {α : transform_compatible n ℚ} {q : ℚ} (q0 : q ≠ 0) (h : pairing_condition_of_abs_det_le A = q • α) : A.det = 0 ↔ α.det = 0 := by
  rw [← Int.cast_eq_zero (α := ℚ), Int.cast_det, show A.map _ = q • α from h, det_smul, mul_eq_zero, or_iff_right (pow_ne_zero _ q0)]
lemma level_correspondence_compatibility_1 (fn : galois_level_hom_compatibility) {σ : InvariantTensorStabilizer} {α : transform_compatible D.n ℚ} {A : transform_compatible D.n ℤ} {q : ℚ} (hA : pairing_condition_of_abs_det_le A = q • α) (i : D.Hom D α) {a a' : transform_compatible D.n ℤ_[p]}
    (m : CompatibleLevelCorrespondences C σ y y a) (m' : CompatibleLevelCorrespondences C σ (exists_positive_trace_ratio α *ᵥ y) (exists_positive_trace_ratio α *ᵥ y) a') :
    ∃ β B, pairing_condition_of_abs_det_le B = q • β ∧ D.Hom D β ∧ exists_positive_trace_ratio α *ᵥ y = exists_positive_trace_ratio β *ᵥ y ∧ a' * residue_factors_through_zmod A = residue_factors_through_zmod B * a := by
  obtain ⟨w, k, r⟩ := mk_iff.1 m
  obtain ⟨w', k', r'⟩ := mk_iff.1 m'
  obtain ⟨v, k₁, o⟩ := C.inv _ _ _ _ k
  obtain ⟨β, j, ⟨d, A₀, B₀, d0, h1, h2, l⟩, e⟩ := fn D D C C σ α y y _ w w' i k k'
  have c : representation_sequence_condition w := (C.wf _ _ _ _ k).2.2.2.1
  have c' : representation_sequence_condition w' := (C.wf _ _ _ _ k').2.2.2.1
  have e1 := map_ad_mul_transform l
  rw [surjective_intertwiner_comp_automorphism w' fun _ => A₀, surjective_intertwiner_comp_automorphism (fun _ => B₀) w, parabolic_lie_automorphism_transform, parabolic_lie_automorphism_transform, pairing_condition_of_abs_det_le, pairing_condition_of_abs_det_le, h1, h2, map_smul, map_smul, mul_smul_comm, smul_mul_assoc,
    analytic_growth_of_local_bounds d0] at e1
  have e2 : rational_matrix_bound_base (fun N => w' N * A) = map_mod_principal (q • β) * rational_matrix_bound_base w := by
    rw [surjective_intertwiner_comp_automorphism w' fun _ => A, parabolic_lie_automorphism_transform, hA, map_smul, map_smul, mul_smul_comm, smul_mul_assoc, e1]
  obtain ⟨B, hB⟩ := exists_integral_matrix_lift ((c'.mul (.const A)).mul (C.wf _ _ _ _ k₁).2.2.2.1) (β := q • β) (by
    rw [surjective_intertwiner_comp_automorphism (fun N => w' N * A) v, e2, mul_assoc, ← surjective_intertwiner_comp_automorphism, map_ad_mul_transform (v := fun _ => 1) fun N p => reverse_mul_congruent_one (o N p), assemble_one_eq_one, mul_one])
  rw [hB, ← parabolic_lie_automorphism_transform, ← surjective_intertwiner_comp_automorphism] at e2
  exact ⟨β, B, hB.symm, j, e, matrix_eq_of_mul_vec_eq_2 fun j => by
    rw [map_mul, map_mul, r, r', integral_matrix_residue_bound, integral_matrix_residue_bound, ← map_mul, ← map_mul]
    exact local_conjugacy_of_period_lattice.1 ((conjugate_period_lattice_iff_local (c'.mul (.const A)) ((representation_sequence_condition.const B).mul c)).2 e2 _ weighted_derivative_sequence)⟩
lemma pullback_vector_eq (fn : galois_level_hom_compatibility) (s : PadicIntertwinerCompatibility S) {q : ℕ} {α : transform_compatible D.n ℚ} (h : integral_matrix_polynomial_bound.WeightedPullbackData D D q α) (v : Val C S u y θ) (v' : Val C S u (integral_matrix_polynomial_bound.trdeg_of_independent_coordinate_polynomials α y) θ') :
    θ' = α.map (Rat.castHom ℂ) *ᵥ θ := by
  classical
  obtain ⟨q0, i, α', -, -, e, d⟩ := h
  obtain ⟨⟨m, -⟩, ρ, k, r, t⟩ := v
  obtain ⟨-, ρ', k', r', t'⟩ := v'
  have bracket_quadratic_form_le : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 q0.ne'
  obtain ⟨A, hA⟩ : ∃ A : transform_compatible D.n ℤ, pairing_condition_of_abs_det_le A = (q : ℚ) • α := ⟨fun i j => (q * α i j).num, Matrix.ext fun i j =>
    Rat.coe_int_num_of_den_eq_one (d i j).1⟩
  have a0 := (isUnit_det_of_right_inverse e).ne_zero
  obtain ⟨K, hK⟩ := analytic_on_complex_ball.P.large_degree_power_bounds (D := analytic_on_complex_ball.P.norm_leading_coeff_mul_le m)
  have norm_sq_mul_pow_le_sum_of_squares : ∀ β B, pairing_condition_of_abs_det_le B = (q : ℚ) • β → D.Hom D β → β.det ≠ 0 → ∀ i j, |(B i j : ℝ)| ≤ q * (K * (1 + ‖exists_positive_trace_ratio β *ᵥ y‖)) :=
    fun β B h j z k l => by
    have : (B k l : ℝ) = q * exists_positive_trace_ratio β k l := by simpa [exists_positive_trace_ratio] using congrArg (Rat.cast : ℚ → ℝ) (congrFun (congrFun h k) l)
    rw [this, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (hK (exists_positive_trace_ratio β) ⟨(((Rat.castHom ℝ).map_det β).symm.trans_ne ((map_ne_zero _).2 z)).isUnit,
      (hom_intertwines_ad j :)⟩ k l).1 q.cast_nonneg
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (q * (K * (1 + ‖exists_positive_trace_ratio α *ᵥ y‖)) + q * (K * (1 + ‖exists_positive_trace_ratio α *ᵥ y‖))) (Nat.one_lt_cast.2 hp.out.one_lt)
  obtain ⟨b, evr_100, blm_100⟩ := exists_finite_stabilizer_kernel r N
  obtain ⟨b', def_100, par_102⟩ := exists_finite_stabilizer_kernel r' N
  have al : u.is_dependent_over_set (b ∪ b') := fun a h => (Finset.mem_union.1 h).elim (evr_100 a) (def_100 a)
  have c := s.affine_relation_arithmetic_action u _ ρ ρ' (matrix_condition_quadratic_update (residue_factors_through_zmod A)) (convolution_approximation_bound r al) (convolution_approximation_bound r' al) fun σ g => by
    obtain ⟨β, B, h, j, e1, e2⟩ := level_correspondence_compatibility_1 fn hA i (k σ (standard_growth_le g)) (k' σ (standard_growth_le g))
    have z : β.det ≠ 0 := fun z => a0 ((derivation_eq_on_transcendence_basis bracket_quadratic_form_le hA).1 (by
      have := congrArg det e2
      rwa [det_mul, det_mul, residue_factors_through_zmod, ← RingHom.map_det, ← RingHom.map_det, (derivation_eq_on_transcendence_basis bracket_quadratic_form_le h).2 z, map_zero, zero_mul,
        ((isUnit_iff_isUnit_det _).1 (product_field_automorphism_of_compatible_levels (k' σ (standard_growth_le g))).1).mul_right_eq_zero, eq_intCast, Int.cast_eq_zero] at this))
    have := congrArg (pow_100 N) e2
    rw [map_mul, map_mul, blm_100 σ (standard_growth_le g) fun a h => g.2.2 a (Finset.mem_union_left _ h),
      par_102 σ (standard_growth_le g) fun a h => g.2.2 a (Finset.mem_union_right _ h), one_mul, mul_one, integral_matrix_residue_bound, integral_matrix_residue_bound] at this
    obtain rfl : A = B := sub_eq_zero.1 (Matrix.ext fun k l => Int.eq_zero_of_abs_lt_dvd (local_conjugacy_of_period_lattice.2 this k l) (by
      have := ((abs_sub _ _).trans (add_le_add (norm_sq_mul_pow_le_sum_of_squares _ _ hA i a0 k l) (e1 ▸ norm_sq_mul_pow_le_sum_of_squares _ _ h j z k l :))).trans_lt hN
      exact_mod_cast this))
    rw [← padic_matrix_map_mul, ← padic_matrix_map_mul, e2]
  rw [t, t', show (matrix_condition_quadratic_update (residue_factors_through_zmod A)).map u.j = (q : ℂ) • α.map (Rat.castHom ℂ) from Matrix.ext fun k l =>
    (map_intCast (u.j.comp PadicInt.Coe.ringHom) _).trans (by
      simpa using congrArg (Rat.cast : ℚ → ℂ) (congrFun (congrFun hA k) l)), smul_mul_assoc, mul_smul_comm] at c
  exact lie_target_unique (((isUnit_iff_isUnit_det α).2 a0.isUnit).map (Rat.castHom ℂ).mapMatrix) (map_ad_intertwining _ i.1)
    (smul_right_injective _ (Nat.cast_ne_zero.2 q0.ne') c)
lemma coordinate_eq_transformed_vector (s : PadicIntertwinerCompatibility S) {u' : bounded_lattice_pairs_of_mem p} {τ : InvariantTensorStabilizer} {y' : complex_coordinate_condition D.n ℝ} {a : transform_compatible D.n ℤ_[p]} (i : OrderedFamilyIso u u' τ) (m : CompatibleLevelCorrespondences C τ y y' a)
    (v : Val C S u y θ) (v' : Val C S u' y' θ') : θ' = (matrix_condition_quadratic_update a).map u'.j *ᵥ (τ.toRingHom ∘ θ) := by
  obtain ⟨-, ρ, k, r, t⟩ := v
  obtain ⟨-, ρ', k', r', t'⟩ := v'
  obtain ⟨b, m', e⟩ := exists_inverse_conjugate_lattice m
  have e' : ∀ c, a * (b * c) = c := fun c => by rw [← mul_assoc, mul_eq_one_comm.1 e, one_mul]
  have r1 : u'.SubmoduleLimitModel ∅ fun σ => b * (ρ' σ * a) := ⟨r'.1, by simp only [r'.2.1, one_mul, e], fun σ g σ' g' => by
    simp only [r'.2.2.1 σ g σ' g', mul_assoc, e'], fun ε p => (exists_level_controlling_entry_distances p).elim fun j q => (exists_finite_stabilizer_kernel r' j).imp fun c h => ⟨h.1, fun σ g f =>
      q _ _ (by rw [map_mul, map_mul, h.2 σ g f, one_mul, ← map_mul, e])⟩⟩
  have c := s.affine_relation_arithmetic_action u' ∅ _ ρ' (matrix_condition_quadratic_update a) r1 r' fun σ _ => by rw [← padic_matrix_map_mul, ← padic_matrix_map_mul, e']
  rw [s.nat u u' τ.toRingHom ∅ ∅ ρ _ i.1 (fun a => (i.2 a).2) r r1 fun σ g σ' g' h => compatible_level_correspondence_unique
    ((show τ⁻¹ * (σ' * τ) = σ from RingEquiv.ext fun z => τ.symm_apply_eq.2 (h ⟨z, trivial⟩ ⟨_, trivial⟩ rfl)) ▸
      compatible_correspondences_mul (compatible_correspondences_mul m (k' σ' g')) m' :) (k σ g), t, t', show (ad D.L ℂ θ).map τ.toRingHom = _ from map_matrix_ad τ.toRingHom θ] at c
  exact lie_target_unique ((product_field_automorphism_of_compatible_levels m).1.map (u'.j.comp PadicInt.Coe.ringHom).mapMatrix) (map_ad_intertwining (u'.j.comp PadicInt.Coe.ringHom) (product_field_automorphism_of_compatible_levels m).2) c

omit hp in
theorem field_matrix_of_prime_integrality : polynomial_valuation_condition_81 := fun fn _ rep inr polynomial_valuation_of_continuity D C p _ S s => by
  have ex : ∀ (u : bounded_lattice_pairs_of_mem p) y, cartier_image_condition C u.K y → ∃ θ, Val C S u y θ := fun u y h => by
    obtain ⟨ρ, k, r⟩ := (rep D C p).2.2 _ y h
    have r' : u.SubmoduleLimitModel ∅ ρ := ⟨by simp [bounded_lattice_pairs_of_mem.is_dependent_over_set], r.1, fun σ g τ g' => r.2.1 σ g.2.1 τ g'.2.1, fun ε e =>
      (r.2.2 ε e).imp fun b h => ⟨h.1, fun σ g => h.2 σ g.2.1⟩⟩
    exact (aev_100 s r' fun σ g => (product_field_automorphism_of_compatible_levels (k σ g.2.1)).2).imp fun θ e => ⟨h, ρ, fun σ g => k σ g.2.1, r', e⟩
  refine ⟨fun u y h => existsUnique_of_exists_of_unique (ex u y h) fun θ θ' ⟨_, ρ, k, r, t⟩ ⟨_, ρ', k', r', t'⟩ => ad_injective_1 D.mem ?_,
    fun Q i => ⟨fun u u' τ y y' θ θ' a j m n v v' => ?_, fun u j α y θ θ' h n v v' => ?_, fun u y θ c η ⟨m, ρ, k, r, t⟩ n eta_pos => ?_⟩⟩
  · simpa [t, t'] using s.affine_relation_arithmetic_action u ∅ ρ ρ' 1 r r' fun σ g => by rw [compatible_level_correspondence_unique (k σ g) (k' σ g), one_mul, mul_one]
  · rw [coordinate_eq_transformed_vector s j m v v', n Q i, ← polynomial_intertwine_of_linear]; rfl
  · rw [pullback_vector_eq fn s h v v', n Q i]
  obtain ⟨π, hπ⟩ := (matrix_to_derivation_polynomial D.L ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (ad_injective_1 D.mem))
  obtain ⟨P, hP⟩ : ∃ P : GeneratedDegreeBound D.n ℂ, ∀ θ, eval (fun i => ad D.L ℂ θ i.1 i.2) P = aeval θ Q :=
    ⟨aeval (fun l => ∑ i, X i * .C (π (single i.1 i.2 1) l)) Q, fun θ => (polynomial_intertwine_of_linear _ _ _).trans (congrArg (aeval · Q) (funext fun l => by
      refine Eq.trans ?_ (congrFun ((congrArg π (matrix_eq_sum_single _).symm).trans (LinearMap.congr_fun hπ θ)) l)
      simp only [Function.comp_apply, map_sum, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C, Fintype.sum_prod_type, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrFun ((π.map_smul _ _).symm.trans
        (congrArg π ((smul_single _ _ _ _).trans (congrArg _ (mul_one _))))) l))⟩
  obtain ⟨ε, e0, he⟩ := fubini_study_form_identity u.v.ν P (fun i => ad D.L ℂ θ i.1 i.2) eta_pos
  obtain ⟨η', e1, h1⟩ := s.fubini_study_form_identity u ∅ ρ r ε e0
  obtain ⟨ε', e2, h2⟩ := polynomial_valuation_of_continuity D C p u.v y c η' m.1 n e1
  refine ⟨ε', e2, fun y' θ' v h => ?_⟩
  obtain ⟨γ, g, h3⟩ := h2 y' v.1.1 h
  obtain ⟨θ₁, v₁⟩ := ex u (arithmeticAction_1 γ y') ⟨rescaled_vector_mem g v.1.1, v.1.2.1, fun i j => (ratio_eq_of_homogeneous_elimination_1 (elimination_data_of_arithmetic_action (def_100 C) g v.1.1) j i).symm ▸ v.1.2.2 i j⟩
  have q := pullback_vector_eq (α := integral_matrix_polynomial_bound.pairing_condition_of_abs_det_le γ.1) fn s ⟨one_pos, (congruence_subgroup_decomposition g).2.2, _, (congruence_subgroup_decomposition (inv_mem g)).2.2, (lift_mul_inv_and_inv_mul γ).2, (lift_mul_inv_and_inv_mul γ).1, fun i j =>
    ⟨by simp, by simp [inv_height_bound_iff_mul_mem]⟩⟩ v ((eval_mul_arithmetic_action γ y').symm ▸ v₁ :)
  obtain ⟨-, ρ₁, k₁, r₁, t₁⟩ := v₁
  rw [← (inr D C p).1 γ g Q i _ (Rat.castHom ℂ) θ', ← q, ← hP, ← hP]
  exact he _ fun i => by simpa only [t, t₁, Matrix.sub_apply] using h1 ρ₁ r₁ (fun σ g => h3 σ _ _ g.1 (k σ g) (k₁ σ g)) i.1 i.2

end finite_scale_index.IntegralExtensions.M
