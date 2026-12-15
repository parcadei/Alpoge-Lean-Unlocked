import P.OperatorMulEqOfCommutators_M10720
import P.MapExpSubOfIntertwines_M53171

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.IntegralMatrix
open Matrix Finset ArithmeticRepresentations NumberFieldPrimes ModularMatrix_2 finite_scale_index.L NumberField
open E (Equ_100)
open polynomial_differentiation_condition_1 (com_124)
open W (aeval_eq_zero_iff_of_prime_relation)
section
variable {D D₁ : IsHypersurfacePresentation} {F : Equ_100} {ε : transform_compatible D.n ℂ} {q : ℕ} (b : Int_101 D D₁ F ε q) {A : growth_subalgebra D₁.n}
theorem mapped_matrix_intertwines {A₀ : transform_compatible D.n ℂ} (h : b.J' * com_124 A.1 = A₀ * b.J') {l : IntegralFieldRealization} (v : PadicComplexValuation l) (σ : ℂ ≃+* ℂ) :
    b.J'.map σ * (admissible_polynomial_family_estimate l A).1.map v.κ = A₀.map σ * b.J'.map σ := by
  rw [← Matrix.map_mul, ← h, Matrix.map_mul, complexify_map_aut]
  exact congrArg _ (ext fun _ _ => map_ratCast v.κ _)
theorem normalized_inverse_bound {k : GL (Fin D.n) ℂ} (h : b.bounded_lattice_pairs_of_mem A k.1) : b.J' * com_124 A⁻¹.1 = k⁻¹.1 * b.J' :=
  ope_100 (X := GeneralLinearGroup.map (Rat.castHom ℂ) A) h.2
theorem map_mul_eq_one_1 {n : ℕ} (A : transform_compatible n ℂ) (σ : ℂ ≃+* ℂ) : (A - 1).map σ = A.map σ - 1 := by
  rw [Matrix.map_sub _ (map_sub σ), Matrix.map_one _ (map_zero σ) (map_one σ)]
theorem padic_conjugate_estimate (pl : kernel_generator_valuation_condition_1) {k : GL (Fin D.n) ℂ} (h : b.bounded_lattice_pairs_of_mem A k.1) {l : IntegralFieldRealization} (v : PadicComplexValuation l) {r R : ℝ} (tendsto_inv_pow_at_top_zero : 0 ≤ r)
    (a : ∀ σ : ℂ ≃+* ℂ, SeparatingLevelCoordinates v.toVal r ((k.1 - 1).map σ) ∧ SeparatingLevelCoordinates v.toVal r ((k⁻¹.1 - 1).map σ))
    (e : (v.ν q)⁻¹ * (r * (v.ν q)⁻¹) ≤ R) (maximal_valuation_difference : 1 ≤ R) : has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) R (admissible_polynomial_family_estimate l A) :=
  normalized_inverse_mono ⟨power_series_map_of_derivations b pl v tendsto_inv_pow_at_top_zero fun σ => ⟨_, mapped_matrix_intertwines b h.2 v σ, map_mul_eq_one_1 _ σ ▸ (a σ).1⟩,
    power_series_map_of_derivations b pl v tendsto_inv_pow_at_top_zero fun σ => ⟨_, mapped_matrix_intertwines b (normalized_inverse_bound b h) v σ, map_mul_eq_one_1 _ σ ▸ (a σ).2⟩⟩ (max_le e maximal_valuation_difference)
theorem integral_conjugation_bound (prime_matrix_integrality : integral_field_condition) (e : ε ∈ exists_common_valuation_denominator D.L ℂ) {k : GL (Fin D.n) ℂ} (g : k ∈ G D.L ℂ) (h : b.bounded_lattice_pairs_of_mem A k.1) {𝔱 : RootCorootAxioms D.n} {x : complex_coordinate_condition D.n ℝ}
    (a : D.SmallRangeSequence 𝔱 x) (f : ∀ s ∈ exists_uniform_bound_of_small_sq_integral 𝔱, k.1 *ᵥ s = s) : A ∈ Q D₁ ∧ aeval_eq_zero_iff_of_prime_relation A.1 (aeval_eq_zero_iff_of_prime_relation (finite_type_countable_fibre_relations ℚ b.ι) x) = aeval_eq_zero_iff_of_prime_relation (finite_type_countable_fibre_relations ℚ b.ι) x := by
  have : aeval_eq_zero_iff_of_prime_relation A.1 (aeval_eq_zero_iff_of_prime_relation (finite_type_countable_fibre_relations ℚ b.ι) x) = aeval_eq_zero_iff_of_prime_relation (finite_type_countable_fibre_relations ℚ b.ι) x := by
    change exists_positive_trace_ratio _ *ᵥ exists_positive_trace_ratio _ *ᵥ _ = exists_positive_trace_ratio _ *ᵥ _
    rw [mulVec_mulVec, ← matrix_transform_mul_1]
    refine fib_100.MatrixNorm_1.mul_vec_eq_on_residue (fun s m => ?_) x a.2.2
    have := rat_subring_hom_eq_cast b (A := A.1 * finite_type_countable_fibre_relations ℚ b.ι * replicateCol Unit s) (B := finite_type_countable_fibre_relations ℚ b.ι * replicateCol Unit s) (by
      rw [of_real_matrix_mul_1, of_real_matrix_mul_1, of_real_matrix_mul_1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.2, Matrix.mul_assoc k.1, projection_mul_complexified_inclusion,
        ← mem_centralizer_iff_forall_mul_comm.1 g.2 ε e, Matrix.mul_assoc]
      exact congrArg _ (ext fun i _ => congrFun (f (fun i => (s i : ℂ)) (Submodule.subset_span ⟨s, m, funext fun _ =>
        Complex.ofReal_ratCast _⟩)) i))
    rw [lifted_matrix_mul_vec, lifted_matrix_mul_vec]
    exact congrArg cartier_operator_of_perfect_field (funext fun i => congrFun₂ this i ())
  exact ⟨((prime_matrix_integrality D₁).1 A h.1).2.2 ⟨_, b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1.2.2.2.1 x a.1, this.symm ▸ b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1.2.2.2.1 x a.1⟩, this⟩
end
theorem commute_ad_of_fixed {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] {k : GL (Fin n) K} (g : k ∈ G L K) {a : complex_coordinate_condition n K} (h : k.1 *ᵥ a = a) :
    k.1 * ad L K a = ad L K a * k.1 := by
  have : SurjectiveParabolicLieEndomorphism L k.1 := g.1.1
  rw [this a, h]
theorem map_matrix_ad {n : ℕ} {L : IntegralLieBracket n} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : complex_coordinate_condition n R) :
    ad L S (f ∘ x) = (ad L R x).map f := ext fun i j => by simp [ad, Matrix.sum_apply]
theorem map_matrix_mul_vec_1 {n : ℕ} {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (A : transform_compatible n R) (x : complex_coordinate_condition n R) :
    A.map f *ᵥ (f ∘ x) = f ∘ (A *ᵥ x) := funext fun i => (f.map_mulVec A x i).symm
theorem theta_level_projection_bound {l : IntegralFieldRealization} (v : PadicComplexValuation l) (N : ℕ) : v.ν N = ‖(N : ℚ_[l])‖ := by rw [← v.nm, map_natCast v.κ]
theorem frame_representative_same_block {x y m a : ℝ} (m0 : 0 < m) (a0 : 0 < a) (h : x ≤ 1) (k : m ≤ y * a) : x / y ≤ m⁻¹ * a := by
  have frame_residual : 0 < y := (mul_pos_iff_of_pos_right a0).1 (m0.trans_le k)
  rw [div_le_iff₀ frame_residual, mul_assoc, le_inv_mul_iff₀ m0, mul_comm a]
  exact (mul_le_of_le_one_right m0.le h).trans k

set_option maxHeartbeats 800000 in
theorem exists_uniform_fixed_space_bounds (cls : polynomial_method_condition) (ex : intermediate_field_matrix_condition_4) (prime_matrix_integrality : integral_field_condition) (pl : kernel_generator_valuation_condition_1) : period_lattice_pairing_1 := by
  intro c₁
  obtain ⟨cc, cls⟩ := cls (c₁ * c₁)
  refine ⟨(6 + 1 + 1) * cc + c₁ + 5, fun D D' D₁ i c q q₁ s τ b qq hn hF sp => ?_⟩
  have q0 := b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1
  have h_loc_23634 := s.mul_ad_eq_zero_of_weights.1.fa.2.2.1
  have ex := (ex _ _ _ _ _ b h_loc_23634).2.1
  have cm := AnalyticFieldExtensions_3.analytic_matrix_condition_sup s.definable_coordinate_bounds.1.pt.2.2 s.fl.1
  obtain ⟨_, padic_prime_ideal, inst_normalized_inverse_data_linear⟩ := s.fl.2.2.2.2.2.2
  obtain ⟨weierstrass_polynomial, hh⟩ := tor pl s.definable_coordinate_bounds.1 qq q0 τ.sum_vanishes_iff_on_uniqueness_sets.mem.1 τ.sum_vanishes_iff_on_uniqueness_sets.ty.conjugate_matrix_action_bound.1
  obtain ⟨exists_uniform_factorial_threshold, hx⟩ := tor pl s.definable_coordinate_bounds.1 qq q0 τ.sum_vanishes_iff_on_uniqueness_sets.mem.2.1 τ.sum_vanishes_iff_on_uniqueness_sets.ty.conjugate_matrix_action_bound.2.1
  obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4⟩ := s.un
  obtain ⟨tez_100, -, twm_100, -, analytic_tensor_entry, invariant_period_coefficient, h_le_6298, -⟩ := s.mul_ad_eq_zero_of_weights.1.ww
  have u0 := left_ne_zero_of_mul_eq_one mem_subfield_of_algebraic_sequence
  obtain ⟨co, f1, ⟨k₁, g1, e1, h_loc_19995⟩, ist_101, n1⟩ := hh _ u0
  obtain ⟨δ, h_loc_20604⟩ := ex k₁ g1 (e1 ▸ ist_101.2 _ s.fl.1 s.fl.2.1 ((le_sup_left : s.L ≤ _) u1) mem_subfield_of_algebraic_sequence)
  obtain ⟨w, distinguished_exponent_value⟩ := ex _ tez_100 fun x y => have := s.fl.1.1; AnalyticFieldExtensions_3.mem_subfield_of_fixed_by_aut fun σ a =>
    congrFun₂ (h_le_6298 σ (ext fun x y => a _ (s.fl.2.2.1 x y).2)) x y
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (i.p ^ q₁.factorization i.p * i.p' ^ q₁.factorization i.p') ^ 3 := ⟨_, rfl⟩
  obtain ⟨-, -, -, pp, h_loc_7498, -, exists_coordinate_slice_degree_lt_three, -⟩ := s.hy
  have entry_condition : 0 < Q := hQ ▸ pow_pos (mul_pos (pow_pos pp.pos _) (pow_pos h_loc_7498.pos _)) 3
  obtain ⟨π, m, rat_func_end, m0, hm, -, h_loc_14093, h_arg_6066⟩ := cls (s.L ⊔ i.F) Q τ.𝓛 τ.a τ.v ((IntermediateField.finrank_sup_le _ _).trans
    (Nat.mul_le_mul (by
      have := s.definable_coordinate_bounds.1.pt.2.2.1
      have := s.definable_coordinate_bounds.2.1.pt.2.2.1
      exact (IntermediateField.finrank_le_of_le_right le_sup_left).trans (s.definable_coordinate_bounds.2.2.trans (by omega))) hF)) entry_condition fun l scaled_det_eq_of_mem_span h =>
    (τ.pl l scaled_det_eq_of_mem_span).1 (((Nat.Prime.dvd_mul l.2).1 (l.2.dvd_of_dvd_pow (hQ ▸ h))).elim
      (fun h => (l.2.dvd_of_dvd_pow h).mul_right _) fun h => (l.2.dvd_of_dvd_pow h).mul_left _)
  have mp : ∀ l : IntegralFieldRealization, 0 < (τ.v l).ν m := fun l => (τ.v l).ν.pos (Nat.cast_ne_zero.2 m0.ne')
  have lp : ∀ (l : IntegralFieldRealization) k, (1 : ℝ) ≤ l.1 ^ k := fun l k => one_le_pow₀ (exists_quartic_decomposition l).le
  have h_loc_19508 : ∀ l σ, ¬ (l ∈ τ.𝓛 ∧ ∃ ρ, (τ.v l).DirectSumDecomposition ρ ∧ characters_agree_on_domain (s.L ⊔ i.F) σ ρ) → (τ.v l).ν m ≤ (τ.v l).ν (σ π) * 1 := fun l σ h =>
    pow_zero (l.1 : ℝ) ▸ (h_arg_6066 l σ 0 (Or.inr ⟨rfl, h⟩)).1
  have h_loc_1713 : ∀ l (σ : ℂ ≃+* ℂ), (τ.v l).ν (σ π) ≤ 1 ∧ (τ.v l).ν m ≤ (τ.v l).ν (σ π) * l.1 ^ τ.a l := fun l σ => by
    by_cases h : l ∈ τ.𝓛 ∧ ∃ ρ, (τ.v l).DirectSumDecomposition ρ ∧ characters_agree_on_domain (s.L ⊔ i.F) σ ρ
    · have := h_arg_6066 l σ _ (Or.inl ⟨rfl, h⟩)
      exact ⟨(le_mul_of_one_le_right ((τ.v l).ν.nonneg _) (lp l _)).trans this.2, this.1⟩
    · exact ⟨by simpa using (h_arg_6066 l σ 0 (Or.inr ⟨rfl, h⟩)).2, (h_loc_19508 l σ h).trans
        (mul_le_mul_of_nonneg_left (lp l _) ((τ.v l).ν.nonneg _))⟩
  have h_loc_21154 : π ≠ 0 := fun h => (mp ⟨2, Nat.prime_two⟩).not_ge (by simpa [h] using (h_loc_1713 ⟨2, Nat.prime_two⟩ (.refl ℂ)).2)
  have h_loc_1633 : π / star π ≠ 0 := div_ne_zero h_loc_21154 (star_ne_zero.2 h_loc_21154)
  obtain ⟨complex_of_rooted_direction_system, f2, ⟨k₂, g2, e2, h_loc_9570⟩, ite_101, -⟩ := hx _ h_loc_1633
  obtain ⟨t, invariant_form_period⟩ := ex k₂ g2 (e2 ▸ ite_101.2 _ s.fl.1 s.fl.2.1 (div_mem rat_func_end (cm.2.2 starRingAut π rat_func_end).1) (by
    rw [star_div₀, star_star, div_mul_div_cancel₀ (star_ne_zero.2 h_loc_21154), div_self h_loc_21154]))
  have mem_succ_of_bounded_iteration : ∀ (l : IntegralFieldRealization) (σ : ℂ ≃+* ℂ) ζ r, ζ ≠ 0 → 0 ≤ r → (∀ k : ℤ, |k| ≤ (2 : ℕ) → (τ.v l).ν (σ ζ ^ k - 1) ≤ r) →
      SeparatingLevelCoordinates (τ.v l).toVal (r * ((τ.v l).ν q₁)⁻¹) ((exists_uniform_factorial_threshold ζ - 1).map σ) ∧ SeparatingLevelCoordinates (τ.v l).toVal (r * ((τ.v l).ν q₁)⁻¹) ((exists_uniform_factorial_threshold ζ⁻¹ - 1).map σ) :=
    fun l σ ζ r z tendsto_inv_pow_at_top_zero h => ⟨(hx ζ z).2.2.2.2 _ σ r tendsto_inv_pow_at_top_zero h, (hx _ (inv_ne_zero z)).2.2.2.2 _ σ r tendsto_inv_pow_at_top_zero fun k a => by
      rw [map_inv₀, _root_.inv_zpow']; exact h _ (by rwa [abs_neg])⟩
  have h_loc_3898 : ∀ (l : IntegralFieldRealization) (σ : ℂ ≃+* ℂ) a, 1 ≤ a → (τ.v l).ν m ≤ (τ.v l).ν (σ π) * a → (τ.v l).ν m ≤ (τ.v l).ν (σ (star π)) * a →
      ∀ k : ℤ, |k| ≤ (2 : ℕ) → (τ.v l).ν (σ (π / star π) ^ k - 1) ≤ (((τ.v l).ν m)⁻¹ * a) ^ 2 := fun l σ a a1 h h' k =>
    valuation_zpow_sub_one_le_1 _ (one_le_mul_of_one_le_of_one_le (one_le_log_norm_discr_sum _ pl m0) a1) (by
      rw [map_div₀, map_div₀]; exact frame_representative_same_block (mp l) (one_pos.trans_le a1) (h_loc_1713 l σ).1 h') (by
      rw [map_div₀, inv_div, map_div₀]; exact frame_representative_same_block (mp l) (one_pos.trans_le a1) (h_loc_1713 l (starRingAut.trans σ)).1 h)
  have fin : ∀ (l : IntegralFieldRealization) (a : ℝ), 1 ≤ a → let R := ‖((q₁ * m : ℕ) : ℚ_[l]) ^ ((6 + 1 + 1) * cc + c₁ + 5)‖⁻¹ * a ^ 2
      ((τ.v l).ν q₁)⁻¹ * ((((τ.v l).ν m)⁻¹ * a) ^ 2 * ((τ.v l).ν q₁)⁻¹ * ((τ.v l).ν q₁)⁻¹) ≤ R ∧ 1 ≤ R := fun l a a1 => by
    have evr_100 := one_le_log_norm_discr_sum (τ.v l).toVal pl q0
    have blm_100 := one_le_log_norm_discr_sum (τ.v l).toVal pl m0
    have def_100 := one_le_mul_of_one_le_of_one_le evr_100 blm_100
    rw [norm_pow, ← inv_pow, ← theta_level_projection_bound (τ.v l), Nat.cast_mul, map_mul, mul_inv]
    generalize ((τ.v l).ν q₁)⁻¹ = x at *
    generalize ((τ.v l).ν m)⁻¹ = y at *
    refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ def_100 (by omega : 3 ≤ _)) (sq_nonneg a)),
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ def_100) (one_le_pow₀ a1)⟩
    exact (le_mul_of_one_le_right (by positivity) blm_100).trans_eq (by ring)
  have exi_145 : ∀ (A : growth_subalgebra D₁.n) (k : GL (Fin D.n) ℂ), b.bounded_lattice_pairs_of_mem A k.1 → (∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ), SeparatingLevelCoordinates v ((v.ν q₁)⁻¹ ^ (c + 1)) ((k.1 - 1).map σ) ∧
      SeparatingLevelCoordinates v ((v.ν q₁)⁻¹ ^ (c + 1)) ((k⁻¹.1 - 1).map σ)) → multivariate_polynomial_analytic_hypothesis.polynomial_ideal_point_set_condition (q₁ ^ ((6 + 1 + 1) * cc + c₁ + 5)) A.1 := fun A k h a =>
    ((prime_matrix_integrality D₁).2.1 _ A (pow_pos q0 _)).1.1 fun l => by
      have evr_100 := one_le_log_norm_discr_sum (τ.v l).toVal pl q0
      rw [Nat.cast_pow, norm_pow, ← inv_pow, ← theta_level_projection_bound (τ.v l)]
      exact padic_conjugate_estimate b pl h (τ.v l) (by positivity) (a _) (by
        rw [← pow_succ, ← pow_succ']; exact pow_le_pow_right₀ evr_100 (by omega)) (one_le_pow₀ evr_100)
  have valuation_matrix_approximation : ∀ (A : growth_subalgebra D₁.n) (k : GL (Fin D.n) ℂ), k ∈ G D.L ℂ → b.bounded_lattice_pairs_of_mem A k.1 → k.1 *ᵥ τ.x = τ.x → A.1 * t.1 = t.1 * A.1 :=
    fun A k g h f => rat_subring_hom_eq_cast b (by
      rw [of_real_matrix_mul_1, of_real_matrix_mul_1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.2, invariant_form_period.2, Matrix.mul_assoc, Matrix.mul_assoc, h.2, invariant_form_period.2,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, e2, commute_of_scalar_on_weight_spaces τ.sum_vanishes_iff_on_uniqueness_sets.ty.conjugate_matrix_action_bound.2.1 complex_of_rooted_direction_system (commute_ad_of_fixed g f)])
  have h_loc_14458 := integral_conjugation_bound b prime_matrix_integrality h_loc_23634 g1 h_loc_20604 s.definable_coordinate_bounds.1.pt.1 (e1 ▸ f1)
  have h_le_4971 := integral_conjugation_bound b prime_matrix_integrality h_loc_23634 tez_100 distinguished_exponent_value s.definable_coordinate_bounds.1.pt.1 fun a m => (twm_100 a m).1
  refine ⟨δ, w, t, _, m, ?_, distinguished_exponent_value, h_loc_20604, e1 ▸ co, m0, hm.trans ((pow_le_span_bounded_monomials (a := 6 + 1 + 1) ?_ _).trans
    (Nat.pow_le_pow_right (by omega) (by omega))), ?_, ⟨(integral_conjugation_bound b prime_matrix_integrality h_loc_23634 g2 invariant_form_period s.definable_coordinate_bounds.1.pt.1 (e2 ▸ f2)).1, mem_centralizer_iff_forall_mul_comm.2 ?_⟩, fun l => ?_⟩
  · rintro rfl
    have k := congrArg (· * b.J) h_loc_20604.2
    simp only [Units.val_one, theta_lattice_compatibility, Matrix.mul_one, Matrix.mul_assoc, b.sec_103.1, ← mem_centralizer_iff_forall_mul_comm.1 g1.2 _ h_loc_23634] at k
    refine τ.sum_vanishes_iff_on_uniqueness_sets.ty.mem.2.2.2.2.1 (eq_zero_of_ad_eq_zero D.mem ?_)
    rw [← τ.sum_vanishes_iff_on_uniqueness_sets.ty.mem.1, ← s.mul_ad_eq_zero_of_weights.1.fa.2.1, ← mulVec_mulVec, τ.sum_vanishes_iff_on_uniqueness_sets.ty.mem.1, adjoint_matrix_mul_vec h_loc_23634]
    refine matrix_ext_on_ad_eigenspaces τ.sum_vanishes_iff_on_uniqueness_sets.ty.conjugate_matrix_action_bound.1 fun j a y m => ?_
    have := congrArg (· *ᵥ y) k
    simp only [← mulVec_mulVec, e1, co j y m, mulVec_smul] at this
    rw [← mulVec_mulVec, fixed_or_fixed_iff_ad_eigenvalue.1 m, mulVec_smul, zero_mulVec, smul_eq_zero, Int.cast_eq_zero, or_iff_not_imp_left]
    refine fun eventually_eq_of_equal_invariants => (smul_eq_zero.1 (show (s.u ^ j - 1) • s.ε *ᵥ y = 0 by rw [sub_smul, one_smul, ← this, sub_self])).resolve_left
      (sub_ne_zero.2 fun e => u4 j.natAbs (Int.natAbs_pos.2 eventually_eq_of_equal_invariants) (by have := abs_le.1 a; omega) ?_)
    rcases j.natAbs_eq with h | h <;> rw [h] at e
    · rwa [zpow_natCast] at e
    · rwa [_root_.zpow_neg, inv_eq_one, zpow_natCast] at e
  · rw [add_assoc]
    refine add_le_pow_add_succ_1 (by omega) ?_ (by have := Nat.le_of_dvd q0 qq; rw [pow_one]; omega)
    rw [hQ]
    exact pow_le_span_bounded_monomials (a := 2) (sq (q₁ + 2) ▸ Nat.mul_le_mul ((Nat.ordProj_le _ q0.ne').trans (by omega))
      ((Nat.ordProj_le _ q0.ne').trans (by omega))) 3
  · have ub : ∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ), v.ν (σ s.u) ≤ (v.ν q₁)⁻¹ := fun v σ => valuation_le_inv_of_integral_mul v pl q0 σ (by
      obtain ⟨k, rfl⟩ := qq
      rw [Nat.cast_mul, mul_right_comm]; exact triple_sub_one_mul_eq_zero.mul (isIntegral_natCast k))
    have exists_diagonalizing_matrix : ∀ (v : Val ℂ) (σ : ℂ ≃+* ℂ) (A : transform_compatible D.n ℂ), inv_smul_labelled_row_array q A → SeparatingLevelCoordinates v ((v.ν q₁)⁻¹ ^ (c + 1)) ((A - 1).map σ) := fun v σ A h => by
      rw [map_mul_eq_one_1, sub_eq_add_neg]
      exact separating_level_coordinates_mono_1 ((separating_coordinates_map v pl q0 σ (matrix_integrality_of_dvd h qq)).add (separating_coordinates_neg (separating_level_coordinates_mono_1 separating_identity (one_le_log_norm_discr_sum v pl q0))))
        (le_self_pow₀ (one_le_log_norm_discr_sum v pl q0) (by omega))
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl)
    · refine ⟨h_loc_14458.1, exi_145 _ _ h_loc_20604 fun v σ => ?_, h_loc_14458.2⟩
      have p := pow_nonneg (inv_nonneg.2 (v.ν.nonneg q₁)) c
      have small_range_measure_transfer : v.ν (σ s.u)⁻¹ ≤ (v.ν q₁)⁻¹ := by rw [← map_inv₀ σ, ← eq_inv_of_mul_eq_one_right mem_subfield_of_algebraic_sequence]; exact ub v (starRingAut.trans σ)
      rw [e1, h_loc_19995, pow_succ]
      exact ⟨n1 v σ _ p fun k => valuation_zpow_sub_one_le_1 v (one_le_log_norm_discr_sum v pl q0) (ub v σ) small_range_measure_transfer, (hh _ (inv_ne_zero u0)).2.2.2.2 v σ _ p fun k =>
        valuation_zpow_sub_one_le_1 v (one_le_log_norm_discr_sum v pl q0) (map_inv₀ σ s.u ▸ small_range_measure_transfer) (by rw [map_inv₀ σ, inv_inv]; exact ub v σ)⟩
    · exact ⟨h_le_4971.1, exi_145 _ _ distinguished_exponent_value fun v σ => ⟨exists_diagonalizing_matrix v σ _ analytic_tensor_entry, exists_diagonalizing_matrix v σ _ invariant_period_coefficient⟩, h_le_4971.2⟩
  · rintro _ (rfl | rfl)
    exacts [valuation_matrix_approximation _ _ g1 h_loc_20604 (e1 ▸ f1 _ τ.sum_vanishes_iff_on_uniqueness_sets.mem.2.1), valuation_matrix_approximation _ _ tez_100 distinguished_exponent_value (twm_100 _ τ.sum_vanishes_iff_on_uniqueness_sets.mem.2.1).1]
  have tb : ∀ r R, 0 ≤ r → (∀ (σ : ℂ ≃+* ℂ) (k : ℤ), |k| ≤ (2 : ℕ) → (τ.v l).ν (σ (π / star π) ^ k - 1) ≤ r) →
      ((τ.v l).ν q₁)⁻¹ * (r * ((τ.v l).ν q₁)⁻¹ * ((τ.v l).ν q₁)⁻¹) ≤ R ∧ 1 ≤ R → has_normalized_inverse_data (exists_homogeneous_polynomial_over_algebra l) R (admissible_polynomial_family_estimate l t) := fun r R tendsto_inv_pow_at_top_zero h k =>
    padic_conjugate_estimate b pl invariant_form_period (τ.v l) (mul_nonneg tendsto_inv_pow_at_top_zero (inv_nonneg.2 ((τ.v l).ν.nonneg _))) (fun σ => e2 ▸ h_loc_9570 ▸ mem_succ_of_bounded_iteration l σ _ r h_loc_1633 tendsto_inv_pow_at_top_zero (h σ)) k.1 k.2
  refine ⟨fun h => ?_, fun h => by
    simpa only [one_pow, mul_one] using tb _ _ (sq_nonneg _) (fun σ => h_loc_3898 l σ 1 le_rfl (h_loc_19508 l σ fun k => h k.1)
      (h_loc_19508 l (starRingAut.trans σ) fun k => h k.1)) (fin l 1 le_rfl), fun scaled_det_eq_of_mem_span => ⟨pow_mul' (l.1 : ℝ) 2 _ ▸ tb _ _ (sq_nonneg _)
        (fun σ => h_loc_3898 l σ _ (lp l _) (h_loc_1713 l σ).2 (h_loc_1713 l (starRingAut.trans σ)).2) (fin l _ (lp l _)), fun β t₀ d transcendence_basis_specialization_step => ?_⟩⟩
  · have exi_122 := (τ.v l).ν.pos (Nat.cast_ne_zero.2 q0.ne')
    have evr_100 : (τ.v l).ν q₁ ^ 3 < 1 := pow_lt_one₀ exi_122.le (by
      rw [theta_level_projection_bound, isi_100 l q0]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (exists_quartic_decomposition l) (l.2.factorization_pos_of_dvd q0.ne' (h.trans (exists_coordinate_slice_degree_lt_three.trans qq))).ne')) three_ne_zero
    have blm_100 : ∀ σ : ℂ ≃+* ℂ, (τ.v l).ν (σ π - 1) ≤ (τ.v l).ν q₁ ^ 3 := fun σ => by
      have := (pl 2).2.1 (τ.v l).toVal _ (map_isIntegral_int σ h_loc_14093)
      rw [map_div₀, map_div₀, map_natCast, map_sub, map_one, div_le_one ((τ.v l).ν.pos (Nat.cast_ne_zero.2 entry_condition.ne'))] at this
      refine this.trans ?_
      rw [theta_level_projection_bound, theta_level_projection_bound, isi_100 l q0, isi_100 l entry_condition, inv_pow, ← pow_mul]
      refine inv_anti₀ (one_pos.trans_le (lp l _)) (pow_le_pow_right₀ (exists_quartic_decomposition l).le ((l.2.pow_dvd_iff_le_factorization entry_condition.ne').1 ?_))
      rw [hQ, pow_mul]
      refine pow_dvd_pow_of_dvd ?_ 3
      rcases (Nat.Prime.dvd_mul l.2).1 h with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq l.2 pp).1 h]; exact dvd_mul_right _ _
      · rw [(Nat.prime_dvd_prime_iff_eq l.2 h_loc_7498).1 h]; exact dvd_mul_left _ _
    have def_100 : ∀ σ σ' : ℂ ≃+* ℂ, (τ.v l).ν (σ π / σ' π - 1) ≤ (τ.v l).ν q₁ ^ 3 := fun σ σ' => by
      have k := (τ.v l).nonarchimedean_sum_le_one_mul (σ' π) (-(σ' π - 1))
      rw [(τ.v l).ν.map_neg, neg_sub, add_sub_cancel, map_one] at k
      replace k := (le_max_iff.1 k).resolve_right ((blm_100 σ').trans_lt evr_100).not_ge
      rw [div_sub_one ((map_ne_zero σ').2 h_loc_21154), map_div₀, show σ π - σ' π = σ π - 1 + -(σ' π - 1) by ring]
      exact (div_le_self ((τ.v l).ν.nonneg _) k).trans (((τ.v l).nonarchimedean_sum_le_one_mul _ _).trans
        (max_le (blm_100 σ) (((τ.v l).ν.map_neg _).trans_le (blm_100 σ'))))
    exact tb _ _ (by positivity) (fun σ k _ => valuation_zpow_sub_one_le_2 _ evr_100.le (by rw [map_div₀]; exact def_100 σ (starRingAut.trans σ)) (by
      rw [map_div₀, inv_div]; exact def_100 (starRingAut.trans σ) σ) k) ⟨by field_simp; rfl, le_rfl⟩
  have key : ∀ σ : ℂ ≃+* ℂ, ∃ (ρ : ℂ ≃+* ℂ) (ζ : ℂ), ζ ≠ 0 ∧ b.J'.map σ * (bounded_analytic_chart_of_prime (τ.v l) (d.t₀⁻¹ * admissible_polynomial_family_estimate l t)).1 = (exists_uniform_factorial_threshold ζ).map ρ * b.J'.map σ ∧
      ∀ k : ℤ, |k| ≤ (2 : ℕ) → (τ.v l).ν (ρ ζ ^ k - 1) ≤ (((τ.v l).ν m)⁻¹ * 1) ^ 2 := fun σ => by
    have h_loc_24242 : ∀ σ : ℂ ≃+* ℂ, b.J'.map σ * (bounded_analytic_chart_of_prime (τ.v l) (admissible_polynomial_family_estimate l t)).1 = k₂.1.map σ * b.J'.map σ := mapped_matrix_intertwines b invariant_form_period.2 (τ.v l)
    rw [map_mul, map_inv, Units.val_mul, ← Matrix.mul_assoc]
    by_cases h : ∃ ρ, (τ.v l).DirectSumDecomposition ρ ∧ characters_agree_on_domain i.F σ ρ
    · obtain ⟨ρ, bounded_polynomial_projection, integral_projection_criterion⟩ := h
      have analytic_at_of_local_condition : (l.1 : ℂ) ^ τ.a l ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 l.2.ne_zero)
      obtain ⟨cl, -, ⟨k₃, -, spe_100, h_loc_11365⟩, -⟩ := hx _ analytic_at_of_local_condition
      have adjoint_relation_of_local_coordinates : b.J' * (bounded_analytic_chart_of_prime (τ.v l) d.t₀).1 = k₃.1 * b.J' := homogeneous_relation_matrix fun j => by
        have := integral_realization_induction d.ty.1.conjugate_matrix_action_bound.2.1
          (f := (b.J' * d.t₀.1.map (τ.v l).κ).mulVecLin.toAddMonoidHom.comp ((τ.v l).κ.toAddMonoidHom.compLeft _))
          (g := (k₃.1 * b.J').mulVecLin.toAddMonoidHom.comp ((τ.v l).κ.toAddMonoidHom.compLeft _)) (fun i _ y m => by
            change _ *ᵥ ((τ.v l).κ ∘ y) = _ *ᵥ ((τ.v l).κ ∘ y)
            rw [← mulVec_mulVec, ← mulVec_mulVec, spe_100, cl i _ (fixed_or_fixed_iff_ad_eigenvalue.2 (by
              rw [← transcendence_basis_specialization_step.on.2.2.2, mulVec_mulVec, ← projection_intertwines_ad b h_loc_23634, ← mulVec_mulVec, map_matrix_ad, map_matrix_mul_vec_1, fixed_or_fixed_iff_ad_eigenvalue.1 m, ← mulVec_smul]
              exact congrArg _ (funext fun _ => by simp))), map_matrix_mul_vec_1, d.tt.2.2 i y m, ← mulVec_smul]
            exact congrArg _ (funext fun _ => by simp [_root_.zpow_mul])) (Pi.single j 1)
        rwa [show (Pi.single j 1 : _ → ℂ) = (τ.v l).κ ∘ Pi.single j 1 from funext fun k => by
          simp [Pi.single_apply, apply_ite (τ.v l).κ]]
      have z0 := mul_ne_zero (inv_ne_zero analytic_at_of_local_condition) h_loc_1633
      have o := h_loc_19508 l starRingAut fun ⟨_, ρ, bounded_polynomial_projection, integral_projection_criterion⟩ => by
        obtain ⟨a, ha, a0⟩ := s.definable_coordinate_bounds.1.pt.2.2.2.1
        exact a0 (Complex.conj_eq_iff_im.1 ((integral_projection_criterion a ((le_sup_left : s.L ≤ _) ha)).trans (sp l scaled_det_eq_of_mem_span ρ bounded_polynomial_projection (fun z hz =>
          (integral_projection_criterion z ((le_sup_right : i.F ≤ _) hz)).symm.trans (s.fl.1.2 z hz ρ).2) a ha)))
      have o' := h_arg_6066 l (.refl ℂ) _ (Or.inl ⟨rfl, scaled_det_eq_of_mem_span, .refl ℂ, fun _ => rfl, fun _ _ => rfl⟩)
      have e : (τ.v l).ν (((l.1 : ℂ) ^ τ.a l)⁻¹ * (π / star π)) = (τ.v l).ν π * l.1 ^ τ.a l / (τ.v l).ν (star π) := by
        rw [map_mul, map_inv₀, map_pow, map_div₀, theta_level_projection_bound, Padic.norm_p, inv_pow, inv_inv]; ring
      refine ⟨ρ, _, z0, ?_, fun k => valuation_zpow_sub_one_le_1 _ (by simpa using one_le_log_norm_discr_sum _ pl m0) (by
        rw [(τ.v l).iso ρ bounded_polynomial_projection, e]; exact frame_representative_same_block (mp l) one_pos o'.2 o) (by
        rw [map_inv₀, (τ.v l).iso ρ bounded_polynomial_projection, e, inv_div]; exact frame_representative_same_block (mp l) one_pos (h_loc_1713 l starRingAut).1 (o'.1.trans_eq (mul_one _).symm))⟩
      rw [show b.J'.map σ = b.J'.map ρ from ext fun x y => integral_projection_criterion _ (b.rat.2.1 x y), show (bounded_analytic_chart_of_prime (τ.v l) d.t₀)⁻¹.1 =
        (bounded_analytic_chart_of_prime (τ.v l) d.t₀)⁻¹.1.map ρ from ext fun _ _ => (bounded_polynomial_projection _).symm, ← Matrix.map_mul, ope_100 adjoint_relation_of_local_coordinates, Matrix.map_mul, Matrix.mul_assoc, h_loc_24242,
        ← Matrix.mul_assoc, ← Matrix.map_mul, e2, h_loc_11365, coefficient_eq_mul_exp τ.sum_vanishes_iff_on_uniqueness_sets.ty.conjugate_matrix_action_bound.2.1 (coefficient_mul_convolution (hx _ (inv_ne_zero analytic_at_of_local_condition)).1 complex_of_rooted_direction_system) (hx _ z0).1]
    · have k : (1 - d.e₁) * d.t₀.1 = 1 - d.e₁ := by
        rw [commute_of_scalar_on_weight_spaces d.ty.1.conjugate_matrix_action_bound.2.1 d.tt.2.2 (by rw [sub_mul, mul_sub, d.cut.1, one_mul, mul_one])]
        refine homogeneous_relation_matrix fun j => ?_
        rw [← mulVec_mulVec, d.tt.2.2 0 _ (fixed_or_fixed_iff_ad_eigenvalue.2 (by
          rw [mulVec_mulVec, mul_sub, ← d.cut.1, ← adjoint_matrix_mul_vec d.cut.1, d.cut.2.2.2.1, mul_one, sub_self, zero_mulVec, Int.cast_zero,
            zero_smul])), mul_zero, zpow_zero, one_smul]
      have adjoint_relation_of_local_coordinates : b.J'.map σ * (bounded_analytic_chart_of_prime (τ.v l) d.t₀).1 = (1 : GL _ ℂ).1 * b.J'.map σ := by
        have := congrArg (b.J'.map σ * (τ.v l).κ.mapMatrix ·) k
        simp only [map_mul, map_sub, map_one, ← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, RingHom.mapMatrix_apply,
          (transcendence_basis_specialization_step.off σ h).1, sub_zero] at this
        exact this.trans (Matrix.one_mul _).symm
      exact ⟨σ, _, h_loc_1633, by rw [ope_100 adjoint_relation_of_local_coordinates, inv_one, Units.val_one, Matrix.one_mul, h_loc_24242, e2], h_loc_3898 l σ 1 le_rfl
        (h_loc_19508 l σ fun ⟨_, ρ, bounded_polynomial_projection, integral_projection_criterion⟩ => h ⟨ρ, bounded_polynomial_projection, fun z hz => integral_projection_criterion z ((le_sup_right : i.F ≤ _) hz)⟩)
        (h_loc_19508 l (starRingAut.trans σ) fun ⟨_, ρ, bounded_polynomial_projection, integral_projection_criterion⟩ => h ⟨ρ, bounded_polynomial_projection, fun z hz =>
          (congrArg σ (s.fl.1.2 z hz ρ).2).symm.trans (integral_projection_criterion z ((le_sup_right : i.F ≤ _) hz))⟩)⟩
  have tendsto_inv_pow_at_top_zero := mul_nonneg (sq_nonneg (((τ.v l).ν m)⁻¹ * 1)) (inv_nonneg.2 ((τ.v l).ν.nonneg q₁))
  refine normalized_inverse_mono ⟨power_series_map_of_derivations b pl (τ.v l) tendsto_inv_pow_at_top_zero fun σ => ?_, power_series_map_of_derivations b pl (τ.v l) tendsto_inv_pow_at_top_zero fun σ => ?_⟩
    ((max_le (fin l 1 le_rfl).1 (fin l 1 le_rfl).2).trans_eq (by rw [one_pow, mul_one])) <;> obtain ⟨ρ, ζ, z0, e, h⟩ := key σ
  · exact ⟨_, e, map_mul_eq_one_1 _ ρ ▸ (mem_succ_of_bounded_iteration l ρ ζ _ z0 (sq_nonneg _) h).1⟩
  · obtain ⟨-, -, ⟨k₄, -, finite_prime_condition_of_max_valuation_diff, h_loc_12115⟩, -⟩ := hx _ z0
    exact ⟨k₄⁻¹.1.map ρ, ope_100 (Y := GeneralLinearGroup.map ρ.toRingHom k₄) (e.trans (by rw [← finite_prime_condition_of_max_valuation_diff]; rfl)),
      map_mul_eq_one_1 _ ρ ▸ h_loc_12115 ▸ (mem_succ_of_bounded_iteration l ρ ζ _ z0 (sq_nonneg _) h).2⟩

end finite_scale_index.finitary_prime_condition.IntegralMatrix
