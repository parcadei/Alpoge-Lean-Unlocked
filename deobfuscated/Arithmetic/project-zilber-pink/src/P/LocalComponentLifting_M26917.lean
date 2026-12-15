import P.DistLeOfRareResidueError_M63097
import P.AevalPderivPolynomialAeval_M59265
import P.AdMulResidueEqZero_M41786

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E.comm_ring_condition
open Matrix Filter Topology IsUltrametricDist finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Eqv)
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ}

theorem map_matrix_ad {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (x : complex_coordinate_condition n R) :
    f.mapMatrix (ad L R x) = ad L R' fun i => f (x i) := by
  ext p q; simp [ad, Matrix.sum_apply]
theorem map_scaled_matrix {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') : f.mapMatrix (scaled_mul_mem_filtration L R) = scaled_mul_mem_filtration L R' := by
  ext p q; simp [scaled_mul_mem_filtration]
theorem map_matrix_mul_vec_1 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (A : transform_compatible n R) (x : complex_coordinate_condition n R) :
    (f.mapMatrix A *ᵥ fun i => f (x i)) = fun i => f ((A *ᵥ x) i) := by
  ext p; simp [mulVec, dotProduct]

theorem eventually_neg_scaled_affine_pos_def {y : complex_coordinate_condition n ℝ} (h : y ∈ homogeneous_system_of_integral_extension L) : ∀ᶠ t in 𝓝 y, (-(scaled_mul_mem_filtration L ℝ * affine_map_intertwines L t)).PosDef := by
  have c0 : Continuous (ad L ℝ) := (matrix_to_derivation_polynomial L ℝ).continuous_on_pi
  have c1 : Continuous fun z : complex_coordinate_condition n ℝ × complex_coordinate_condition n ℝ => z.2 ⬝ᵥ (-(scaled_mul_mem_filtration L ℝ * affine_map_intertwines L z.1)) *ᵥ z.2 :=
    continuous_snd.dotProduct ((continuous_const.mul (continuous_const.add
      (((c0.comp continuous_fst).pow 2).const_smul (2 : ℝ)))).neg.matrix_mulVec continuous_snd)
  filter_upwards [(isCompact_sphere (0 : complex_coordinate_condition n ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun t x => 0 < x ⬝ᵥ (-(scaled_mul_mem_filtration L ℝ * affine_map_intertwines L t)) *ᵥ x) fun x hx => (c1.tendsto (y, x)).eventually (lt_mem_nhds (by
      simpa [affine_map_intertwines] using h.2.dotProduct_mulVec_pos (x := x) (by rintro rfl; simp at hx)))] with t ht
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x x0 => ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_neg, transpose_mul, scaled_mul_mem_filtration_transpose, affine_map_intertwines, transpose_add,
      transpose_one, transpose_smul, pow_two, transpose_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, transpose_ad_mul_eq_neg_mul_ad,
      mul_neg, ← mul_assoc, transpose_ad_mul_eq_neg_mul_ad, neg_mul, neg_neg, mul_assoc, one_mul, mul_one]
  · have p := norm_pos_iff.2 x0
    have := ht (‖x‖⁻¹ • x) (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ p.ne'])
    rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
    simpa using h_arg_9229 (h_arg_9229 this (inv_pos.2 p)) (inv_pos.2 p)
where h_arg_9229 {a b : ℝ} (h : 0 < a * b) (h' : 0 < a) : 0 < b := (mul_pos_iff_of_pos_left h').1 h

theorem exists_left_factor_of_ker_le {A B : transform_compatible n ℚ} (h : ∀ x, A *ᵥ x = 0 → B *ᵥ x = 0) : ∃ C, B = C * A := by
  obtain ⟨g, hg⟩ := A.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨G, hG⟩ := g.exists_extend
  refine ⟨B * LinearMap.toMatrix' G, exists_endomorphism_of_transcendence_basis fun u x => ?_⟩
  have e1 : G (A *ᵥ x) = g ⟨_, x, rfl⟩ := LinearMap.congr_fun hG ⟨_, x, rfl⟩
  have e2 : A *ᵥ g ⟨_, x, rfl⟩ = A *ᵥ x := congrArg Subtype.val (LinearMap.congr_fun hg ⟨_, x, rfl⟩)
  have spe_100 := h (x - g ⟨_, x, rfl⟩) (by rw [mulVec_sub, e2, sub_self])
  rw [mulVec_sub, sub_eq_zero] at spe_100
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, e1, spe_100]

theorem generated_algebra_pow {R : Type} [CommRing R] {S : Subring R} {A : transform_compatible n R} (h : GeneratedFunctionAlgebra S A) (k : ℕ) : GeneratedFunctionAlgebra S (A ^ k) := by
  induction k with
  | zero => intro i j; rw [pow_zero, one_apply]; split_ifs; exacts [S.one_mem, S.zero_mem]
  | succ k ih => rw [pow_succ]; exact ih.mul h

theorem eventually_exists_prime_power_lift {τ : transform_compatible n ℚ} (h : GeneratedFunctionAlgebra (lie_functional_bound l) τ) : ∀ᶠ j : ℕ in atTop, ∃ A, local_parameter ℚ A = ((l ^ j : ℕ) : ℚ) • τ := by
  have k : ∀ᶠ j : ℕ in atTop, ∀ a b, ∃ z : ℤ, (z : ℚ) = (l : ℚ) ^ j * τ a b := eventually_all.2 fun a => eventually_all.2 fun b => by
    obtain ⟨j, z, e⟩ := h a b
    refine eventually_atTop.2 ⟨j, fun j' hj => ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
    exact ⟨l ^ d * z, by push_cast; rw [← e]; ring⟩
  filter_upwards [k] with j hj
  choose A hA using hj
  exact ⟨of A, Matrix.ext fun a b => by simpa using hA a b⟩

theorem ideal_point_of_divisibility (analytic_at_of_local_condition : 0 < l) {τ τ' : transform_compatible n ℚ} (i : τ * τ' = 1) (h : GeneratedFunctionAlgebra (lie_functional_bound l) τ) (h' : GeneratedFunctionAlgebra (lie_functional_bound l) τ') : ∃ j, polynomial_ideal_point_set_condition (l ^ j) τ := by
  obtain ⟨j, ⟨A, a⟩, B, b⟩ := ((eventually_exists_prime_power_lift h).and (eventually_exists_prime_power_lift h')).exists
  exact ⟨j, by positivity, det_ne_zero_of_right_inverse i, A, B, a, by rw [inv_eq_right_inv i]; exact b⟩

theorem exists_positive_power_equiv_one {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {τ τ' : transform_compatible n ℚ} (i : τ * τ' = 1) (h : GeneratedFunctionAlgebra (lie_functional_bound l) τ) (h' : GeneratedFunctionAlgebra (lie_functional_bound l) τ') :
    ∃ m, 0 < m ∧ Eqv l M (τ ^ m) 1 := by
  obtain ⟨j, ⟨A, a⟩, B, b⟩ := ((eventually_exists_prime_power_lift h).and (eventually_exists_prime_power_lift h')).exists
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨E, hE⟩ : ∃ E : transform_compatible n ℤ, E = ((l ^ j : ℕ) : ℤ) • 1 := ⟨_, rfl⟩
  have e0 : ∀ (R : Type) [CommRing R], local_parameter R E = ((l ^ j : ℕ) : R) • 1 := fun R _ => by rw [hE, local_parameter_nsmul_1, map_one, Int.cast_natCast]
  have e1 : A * B = E * E := Matrix.map_injective (Int.cast_injective (α := ℚ)) (show local_parameter ℚ _ = local_parameter ℚ _ by
    rw [map_mul, map_mul, a, b, e0, smul_mul_smul_comm, smul_mul_smul_comm, i, one_mul])
  have successor_subspace : IsUnit (local_parameter (ZMod M) E) := by
    rw [e0, ← Algebra.algebraMap_eq_smul_one]
    exact ((ZMod.isUnit_iff_coprime _ M).2 (c.symm.pow_left j)).map _
  have eval_det_mul_det_mem : IsUnit (local_parameter (ZMod M) A) := by
    have := successor_subspace.mul successor_subspace
    rw [← map_mul, ← e1, map_mul, isUnit_iff_isUnit_det, det_mul] at this
    exact (isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left this)
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ X : transform_compatible n (ZMod M), IsUnit X → X ^ Nat.card (transform_compatible n (ZMod M))ˣ = 1 := by
    rintro _ ⟨u, rfl⟩
    rw [← Units.val_pow_eq_pow_val, pow_card_eq_one', Units.val_one]
  refine ⟨Nat.card (transform_compatible n (ZMod M))ˣ, Nat.card_pos, ?_⟩
  generalize Nat.card (transform_compatible n (ZMod M))ˣ = m at exists_uniform_valuation_bound_of_is_algebraic
  have e2 : local_parameter (ZMod M) (A ^ m - E ^ m) = 0 := by rw [map_sub, map_pow, map_pow, exists_uniform_valuation_bound_of_is_algebraic _ eval_det_mul_det_mem, exists_uniform_valuation_bound_of_is_algebraic _ successor_subspace, sub_self]
  choose C hC using fun p q => (ZMod.intCast_zmod_eq_zero_iff_dvd ((A ^ m - E ^ m) p q) M).1 (congrFun (congrFun e2 p) q)
  have spe_100 := congrArg (local_parameter ℚ) (show A ^ m - E ^ m = (M : ℤ) • (of C : transform_compatible n ℤ) from Matrix.ext hC)
  rw [map_sub, map_pow, map_pow, a, e0, local_parameter_nsmul_1, smul_pow, smul_pow, one_pow, ← smul_sub, Nat.cast_pow, ← pow_mul,
    Int.cast_natCast] at spe_100
  exact ⟨_, _, spe_100⟩

variable [Fact l.Prime]

theorem exists_nonarchimedean_approximation {y : complex_coordinate_condition n ℝ} {a : complex_coordinate_condition n ℚ_[l]} {U : Set (complex_coordinate_condition n ℝ)} {V : Set (complex_coordinate_condition n ℚ_[l])} (hU : U ∈ 𝓝 y) (hV : V ∈ 𝓝 a) :
    ∃ t : complex_coordinate_condition n ℚ, (fun i => (t i : ℝ)) ∈ U ∧ (fun i => (t i : ℚ_[l])) ∈ V := by
  have d1 : DenseRange fun (t : complex_coordinate_condition n ℚ) i => (t i : ℝ) := DenseRange.piMap fun _ => Rat.denseRange_cast
  have d2 : DenseRange fun (t : complex_coordinate_condition n ℚ) i => (t i : ℚ_[l]) := DenseRange.piMap fun _ => Padic.denseRange_ratCast l
  obtain ⟨t₁, m₁⟩ := d1.mem_nhds (interior_mem_nhds.2 hU)
  obtain ⟨t₂, m₂⟩ := d2.mem_nhds (interior_mem_nhds.2 hV)
  have r : Tendsto (fun k : ℕ => (1 + (l : ℝ) ^ k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_left _ _ (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : l.Prime).one_lt)))
  have r' : Tendsto (fun k : ℕ => (1 + (l : ℚ_[l]) ^ k)⁻¹) atTop (𝓝 1) := by
    simpa using ((weight_lt_of_forall_direction_lt (l := l)).const_add 1).inv₀ (by simp)
  have shifted_commutator_sandwich_eq_zero : Tendsto (fun (k : ℕ) i => ((t₁ i + (1 + (l : ℚ) ^ k)⁻¹ * (t₂ i - t₁ i) : ℚ) : ℝ)) atTop (𝓝 fun i => (t₁ i : ℝ)) :=
    tendsto_pi_nhds.2 fun i => by simpa using (r.mul_const ((t₂ i : ℝ) - t₁ i)).const_add (t₁ i : ℝ)
  have mul_106 : Tendsto (fun (k : ℕ) i => ((t₁ i + (1 + (l : ℚ) ^ k)⁻¹ * (t₂ i - t₁ i) : ℚ) : ℚ_[l])) atTop
      (𝓝 fun i => (t₂ i : ℚ_[l])) :=
    tendsto_pi_nhds.2 fun i => by simpa using (r'.mul_const ((t₂ i : ℚ_[l]) - t₁ i)).const_add (t₁ i : ℚ_[l])
  obtain ⟨k, h1, h2⟩ := ((shifted_commutator_sandwich_eq_zero.eventually (mem_interior_iff_mem_nhds.1 m₁)).and (mul_106.eventually (mem_interior_iff_mem_nhds.1 m₂))).exists
  exact ⟨_, h1, h2⟩

theorem tor {J : complex_coordinate_condition n ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L) {w : transform_compatible n ℚ_[l]} {t : complex_coordinate_condition n ℚ_[l]} (a : SurjectiveParabolicLieEndomorphism L w) (d : ‖w - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2)
    (f : w *ᵥ t = t) : ∃ y, ad L ℚ_[l] t *ᵥ y = 0 ∧ (∀ z, ad L ℚ_[l] y *ᵥ z = 0 → w *ᵥ z = z) ∧
      ∀ s, SurjectiveParabolicLieEndomorphism L s → s *ᵥ y = y → w * s = s * w := by
  obtain ⟨b, X, a1, a2, a3⟩ := eta_100 (l := l) d
  obtain ⟨y, rfl⟩ := ContinuousPrimeFamilies.aev_100 blo_104 X _ b (fun k => ⟨pow_ne_zero k analytic_at_of_local_condition, by rw [a1]; exact parabolic_lie_automorphism_pow a _⟩) weight_lt_of_forall_direction_lt a2
  refine ⟨y, ?_, fun z hz => ?_, fun s hs e => commute_of_commute_padic_limit d a1 a2 (by rw [hs y, e])⟩
  · have k : ∀ k, b k * (of fun i _ => t i : transform_compatible n ℚ_[l]) = 0 := fun k => by
      have := fixed_ideal_epsilon_pow f (l ^ k)
      rw [← a1, add_mulVec, one_mulVec, add_eq_left, smul_mulVec, smul_eq_zero_iff_right (pow_ne_zero k analytic_at_of_local_condition)] at this
      exact Matrix.ext fun i _ => congrFun this i
    have := tendsto_nhds_unique (a2.mul_const (of fun i _ => t i)) (tendsto_const_nhds.congr fun i => (k i).symm)
    rw [ad_mul_vec_eq_neg_swap, neg_eq_zero]
    exact funext fun i => congrFun (congrFun this i) i
  · have e1 := a3 (of fun i _ => z i) (Matrix.ext fun i _ => congrFun hz i)
    have e2 : (w - 1) *ᵥ z = 0 := funext fun i => congrFun (congrFun e1 i) i
    rwa [sub_mulVec, one_mulVec, sub_eq_zero] at e2

theorem hypersurface_stabilizer_condition (D : IsHypersurfacePresentation) (mk : extended_lie_algebra D.n) {M : ℕ} (M0 : 0 < M) (c : M.Coprime l) {t : complex_coordinate_condition D.n ℚ} {x : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X)
    (exists_nonarchimedean_product_approximation : (ad D.L ℝ fun i => (t i : ℝ)) *ᵥ x = 0) (pd : (-(scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L fun i => (t i : ℝ))).PosDef)
    {s s' : transform_compatible D.n ℚ_[l]} (i : s * s' = 1) (a : SurjectiveParabolicLieEndomorphism D.L s) (h : ∀ z, (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z = 0 → s *ᵥ z = z ∧
      ∀ z', (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z' = 0 → ad D.L ℚ_[l] z *ᵥ z' = 0) {ε : ℝ} (e : 0 < ε) :
    ∃ τ ∈ PeriodIsogenyData D l M, ∃ (j : ℕ) (w : transform_compatible D.n ℚ_[l]), 0 < j ∧ W.aeval_eq_zero_iff_of_prime_relation τ x = x ∧ SurjectiveParabolicLieEndomorphism D.L w ∧ ‖w - 1‖ < ε ∧ complex_linear_map_of_rational τ = s ^ j * w ∧
      s * w = w * s := by
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) t
  choose T hT using hd
  replace d0 := nonZeroDivisors.ne_zero d0
  have aeval_sum_eq_zero_iff : ∀ (K : Type) [Field K] [CharZero K], (fun i => (T i : K)) = (d : K) • fun i => (t i : K) := fun K _ _ =>
    funext fun i => by simpa using congrArg (Rat.cast : ℚ → K) (hT i)
  have h_loc_22139 : ∀ (K : Type) [Field K] [CharZero K], local_parameter K (-(scaled_mul_mem_filtration D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2))) =
      ((d : K) * d) • -(scaled_mul_mem_filtration D.L K * affine_map_intertwines D.L fun i => (t i : K)) := fun K _ _ => by
    have := map_matrix_ad (L := D.L) (Int.castRingHom K) T
    simp only [eq_intCast] at this
    rw [map_neg, map_mul, map_add, local_parameter_nsmul_1, local_parameter_nsmul_1, map_one, map_pow, map_scaled_matrix, this, aeval_sum_eq_zero_iff, ad_smul_of_comm_ring, affine_map_intertwines, smul_pow]
    simp only [mul_add, mul_smul_comm]
    push_cast
    module
  have st := (h _ (ad_mul_vec_self_1 _)).1
  have i' := mul_eq_one_comm.1 i
  have p2 : 0 < ‖(l : ℚ_[l])‖ ^ 2 := pow_pos tendsto_inv_pow_at_top_zero 2
  obtain ⟨τ, τ', k, j, w, eventually_eq_of_equal_invariants, exists_uniform_adjoint_residual_bound, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, h_loc_17664, h_le_4636, iterated_directional_deriv, weighted_idempotent_presentation⟩ := exists_quartic_duplication_matrix (l := l) mk
    (Q := -(scaled_mul_mem_filtration D.L ℤ * ((d * d) • 1 + (2 : ℤ) • ad D.L ℤ T ^ 2)))
    (by rw [h_loc_22139]; exact pd.smul (mul_self_pos.2 (Int.cast_ne_zero.2 d0))) T i' a (by rw [aeval_sum_eq_zero_iff, mulVec_smul, st]) (by
      have e1 := SurjectiveParabolicLieEndomorphism.affine_map_intertwines (y := fun i => (t i : ℚ_[l])) a i
      rw [st] at e1
      rw [h_loc_22139, mul_smul_comm, smul_mul_assoc, mul_neg, neg_mul]
      conv_lhs => rw [e1]
      rw [mul_assoc, mul_assoc, mul_assoc, i', mul_one, ← mul_assoc, ← mul_assoc, a.scaled_mul_mem_filtration i]) (lt_min e p2)
  have h_loc_12575 : (s' *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    conv_lhs => rw [← st, mulVec_mulVec, i', one_mulVec]
  have h_loc_20920 : τ *ᵥ t = t := by
    rw [aeval_sum_eq_zero_iff, mulVec_smul] at h_le_4636
    exact smul_right_injective _ (Int.cast_ne_zero.2 d0) h_le_4636
  have h_loc_4985 : (intermediate_field_of_polynomial_hypotheses ℚ_[l] τ *ᵥ fun i => (t i : ℚ_[l])) = fun i => (t i : ℚ_[l]) := by
    have := map_matrix_mul_vec_1 (Rat.castHom ℚ_[l]) τ t
    rwa [h_loc_20920] at this
  have localize_at_element : SurjectiveParabolicLieEndomorphism D.L w := weighted_idempotent_presentation ▸ ((parabolic_lie_automorphism_pow (a.exi_104 i) _).mul (parabolic_automorphism_map _ h_loc_17664)).mul (parabolic_lie_automorphism_pow a _)
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := tor D.mem localize_at_element (iterated_directional_deriv.trans_le (min_le_right _ _)).le (t := fun i => (t i : ℚ_[l])) (by
    rw [weighted_idempotent_presentation, ← mulVec_mulVec, ← mulVec_mulVec, fixed_ideal_epsilon_pow st, h_loc_4985, fixed_ideal_epsilon_pow h_loc_12575])
  have cm : Commute s w := (h_le_4472 s a (h y mixed_anticommutator_eq_scaled_delta).1).symm
  have h_loc_8968 : intermediate_field_of_polynomial_hypotheses ℚ_[l] τ = s ^ j * w := by
    have e1 : s ^ (k + j) * w * s' ^ k = intermediate_field_of_polynomial_hypotheses ℚ_[l] τ := by
      rw [weighted_idempotent_presentation, ← mul_assoc, ← mul_assoc, pow_mul_pow_eq_one _ i, one_mul, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
    rw [← e1, add_comm, pow_add, mul_assoc (s ^ j), (cm.pow_left k).eq, ← mul_assoc, mul_assoc, pow_mul_pow_eq_one _ i, mul_one]
  obtain ⟨C, hC⟩ := exists_left_factor_of_ker_le (A := ad D.L ℚ t) (B := τ - 1) fun z hz => by
    have shifted_commutator_sandwich_eq_zero := map_matrix_mul_vec_1 (Rat.castHom ℚ_[l]) (ad D.L ℚ t) z
    rw [hz, map_matrix_ad] at shifted_commutator_sandwich_eq_zero
    replace shifted_commutator_sandwich_eq_zero : ((ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ fun i => (z i : ℚ_[l])) = 0 := shifted_commutator_sandwich_eq_zero.trans (funext fun _ => map_zero _)
    have mul_106 : (intermediate_field_of_polynomial_hypotheses ℚ_[l] τ *ᵥ fun i => (z i : ℚ_[l])) = _ := map_matrix_mul_vec_1 (Rat.castHom ℚ_[l]) τ z
    rw [h_loc_8968, ← mulVec_mulVec, y2 _ ((h y mixed_anticommutator_eq_scaled_delta).2 _ shifted_commutator_sandwich_eq_zero), fixed_ideal_epsilon_pow (h _ shifted_commutator_sandwich_eq_zero).1] at mul_106
    rw [sub_mulVec, one_mulVec, sub_eq_zero]
    exact funext fun i => (Rat.castHom ℚ_[l]).injective (congrFun mul_106 i).symm
  have h_loc_20110 : intermediate_field_of_polynomial_hypotheses ℝ τ *ᵥ x = x := by
    have := congrArg (fun A => intermediate_field_of_polynomial_hypotheses ℝ A *ᵥ x) hC
    simp only [map_sub, map_mul, map_one, map_matrix_ad, ← mulVec_mulVec, sub_mulVec, one_mulVec, eq_ratCast, exists_nonarchimedean_product_approximation, mulVec_zero] at this
    exact sub_eq_zero.1 this
  obtain ⟨m, m0, hm⟩ := exists_positive_power_equiv_one M0 c exists_uniform_adjoint_residual_bound map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  have im := pow_mul_pow_eq_one m exists_uniform_adjoint_residual_bound
  have fx : intermediate_field_of_polynomial_hypotheses ℝ (τ ^ m) *ᵥ x = x := by rw [map_pow]; exact fixed_ideal_epsilon_pow h_loc_20110 m
  refine ⟨τ ^ m, ⟨⟨parabolic_lie_automorphism_pow h_loc_17664 m, fun z hz => ?_⟩, ideal_point_of_divisibility (Fact.out : l.Prime).pos im (generated_algebra_pow map_zeta_ratio_inv_action m) (generated_algebra_pow determinant_product_equations_of_fintype m), hm⟩, j * m, w ^ m,
    mul_pos eventually_eq_of_equal_invariants m0, fx, parabolic_lie_automorphism_pow localize_at_element m, (norm_pow_sub_one_le_2 ((iterated_directional_deriv.trans_le (min_le_right _ _)).le.trans (pow_le_one₀ tendsto_inv_pow_at_top_zero.le intertwine_and_conjugate_hom.le)) m).trans_lt
      (iterated_directional_deriv.trans_le (min_le_left _ _)), ?_, (cm.pow_right m).eq⟩
  · exact R.mul_vec_mem_of_preserves_relations (parabolic_automorphism_map (Rat.castHom ℝ) (parabolic_lie_automorphism_pow h_loc_17664 m)) (g' := intermediate_field_of_polynomial_hypotheses ℝ (τ' ^ m)) (by rw [← map_mul, im, map_one])
      (connectedComponentIn_subset _ _ hx) (fx.symm ▸ hx) (show z ∈ connectedComponentIn _ x from connectedComponentIn_eq hx ▸ hz)
  · show intermediate_field_of_polynomial_hypotheses ℚ_[l] (τ ^ m) = _
    rw [map_pow, h_loc_8968, (cm.pow_left j).mul_pow, ← pow_mul]

def prime_continuity_condition : Prop := ∀ (D : IsHypersurfacePresentation) (l : ℕ) [Fact l.Prime] (M : ℕ) (s : transform_compatible D.n ℚ_[l]) (a : complex_coordinate_condition D.n ℚ_[l]), 0 < M → M.Coprime l →
  Lie.ProductFieldAutomorphism D.L s → (∀ x, ad D.L ℚ_[l] a *ᵥ ad D.L ℚ_[l] a *ᵥ x = 0 → ad D.L ℚ_[l] a *ᵥ x = 0) →
  (∀ b, ad D.L ℚ_[l] a *ᵥ b = 0 → s *ᵥ b = b ∧
    ∀ b', ad D.L ℚ_[l] a *ᵥ b' = 0 → ad D.L ℚ_[l] b *ᵥ b' = 0) → ∀ ε > 0, ∃ τ ∈ PeriodIsogenyData D l M, ∃ (j : ℕ) (v v' : transform_compatible D.n ℚ_[l]),
      0 < j ∧ (∃ x ∈ D.X, W.aeval_eq_zero_iff_of_prime_relation τ x = x) ∧ Lie.ProductFieldAutomorphism D.L v ∧ Lie.ProductFieldAutomorphism D.L v' ∧ rational_matrix_point_condition ε v 1 ∧ rational_matrix_point_condition ε v' 1 ∧ complex_linear_map_of_rational τ * v = v * s ^ j * v' ∧
        s * v' = v' * s

omit [Fact l.Prime] in
theorem augmented_variable_weight (pow_100 : SiegelGeometry.valuation_reduction_principle) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) : prime_continuity_condition := by
  intro D l _ M s a M0 c as sp h ε e
  have e1 : 0 < min ε 1 := lt_min e one_pos
  have frame_residual : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have com_109 : Continuous fun t : complex_coordinate_condition D.n ℝ => (⟨t, trivial⟩ : (⊤ : Submodule ℝ (complex_coordinate_condition D.n ℝ))) := continuous_id.subtype_mk _
  obtain ⟨t, ⟨⟨x, -, hx, -, exists_nonarchimedean_product_approximation⟩, pd⟩, v, a', measure_estimate_of_continuous_graph, exists_monic_division_degree_bound, ta, exists_bounded_integer_kernel_generators⟩ := exists_nonarchimedean_approximation
    (((com_109.tendsto D.y₀).eventually (eventually_exists_nearby_commuting_point (V := ⊤) frame_residual (fun _ _ _ _ => trivial) trivial univ_mem)).and (eventually_neg_scaled_affine_pos_def D.mem))
    (affine_relation_arithmetic_action sp (fun b b' m m' => (h b m).2 b' m') e1)
  obtain ⟨v', exists_uniform_adjoint_residual_bound, integral_field_realization_norm_of_coords, h_le_1382⟩ := square_corner_bounds_inv (exists_monic_division_degree_bound.trans_le (min_le_right _ _))
  obtain ⟨s', is⟩ := as.1.exists_right_inv
  have translation_operator := mul_eq_one_comm.1 exists_uniform_adjoint_residual_bound
  have commuting_span_involution_bound : ∀ X : transform_compatible D.n ℚ_[l], v' * (v * X) = X := fun X => by rw [← mul_assoc, translation_operator, one_mul]
  have h_loc_15329 : ∀ X : transform_compatible D.n ℚ_[l], v * (v' * X) = X := fun X => by rw [← mul_assoc, exists_uniform_adjoint_residual_bound, one_mul]
  have exists_unimodular_congr_lower_bound_of_diag : ∀ z, (ad D.L ℚ_[l] fun i => (t i : ℚ_[l])) *ᵥ z = 0 → ad D.L ℚ_[l] a *ᵥ v' *ᵥ z = 0 := fun z hz => exists_bounded_integer_kernel_generators _ (by
    have := (measure_estimate_of_continuous_graph.exi_104 exists_uniform_adjoint_residual_bound).exists_integral_commutator_expansion (v *ᵥ a') z
    rwa [mulVec_mulVec a', translation_operator, one_mulVec, ← ta, hz, mulVec_zero, eq_comm] at this)
  obtain ⟨τ, h_mem_2458, j, w, eventually_eq_of_equal_invariants, fx, localize_at_element, iterated_directional_deriv, h_loc_8968, cm⟩ := hypersurface_stabilizer_condition D (R.invariant_subspace_isometry pow_100 exists_square_decomposition_of_quartic _) M0 c hx exists_nonarchimedean_product_approximation pd (s := v * s * v') (s' := v * s' * v')
    (by rw [mul_assoc, mul_assoc v s', commuting_span_involution_bound, mul_assoc, ← mul_assoc s, is, one_mul, exists_uniform_adjoint_residual_bound]) ((measure_estimate_of_continuous_graph.mul as.2).mul (measure_estimate_of_continuous_graph.exi_104 exists_uniform_adjoint_residual_bound))
    (fun z hz => ⟨by rw [← mulVec_mulVec, ← mulVec_mulVec, (h _ (exists_unimodular_congr_lower_bound_of_diag z hz)).1, mulVec_mulVec, exists_uniform_adjoint_residual_bound, one_mulVec], fun z' hz' => by
      have := measure_estimate_of_continuous_graph.exists_integral_commutator_expansion (v' *ᵥ z) (v' *ᵥ z')
      rwa [(h _ (exists_unimodular_congr_lower_bound_of_diag z hz)).2 _ (exists_unimodular_congr_lower_bound_of_diag z' hz'), mulVec_zero, mulVec_mulVec z, mulVec_mulVec z', exists_uniform_adjoint_residual_bound, one_mulVec, one_mulVec,
        eq_comm] at this⟩) e1
  have d' : ‖v' * w * v - 1‖ < min ε 1 := by
    rw [show v' * w * v - 1 = v' * (w - 1) * v by rw [mul_sub, sub_mul, mul_one, translation_operator]]
    exact ((galois_valuation_estimate integral_field_realization_norm_of_coords _).trans (padic_value_prime_zpow h_le_1382 _)).trans_lt iterated_directional_deriv
  obtain ⟨u, valuation_int_eq_one_of_not_dvd_1, -⟩ := square_corner_bounds_inv (d'.trans_le (min_le_right _ _))
  have pj : ∀ j : ℕ, (v * s * v') ^ j = v * s ^ j * v' := fun j => by
    induction j with
    | zero => rw [pow_zero, pow_zero, mul_one, exists_uniform_adjoint_residual_bound]
    | succ j ih => rw [pow_succ, pow_succ, ih]; simp only [mul_assoc, commuting_span_involution_bound]
  refine ⟨τ, h_mem_2458, j, v, v' * w * v, eventually_eq_of_equal_invariants, ⟨x, hx, fx⟩, ⟨IsUnit.of_mul_eq_one _ exists_uniform_adjoint_residual_bound, measure_estimate_of_continuous_graph⟩,
    ⟨IsUnit.of_mul_eq_one _ valuation_int_eq_one_of_not_dvd_1, ((measure_estimate_of_continuous_graph.exi_104 exists_uniform_adjoint_residual_bound).mul localize_at_element).mul measure_estimate_of_continuous_graph⟩, (matrix_norm_lt_iff e).1 (exists_monic_division_degree_bound.trans_le (min_le_left _ _)),
    (matrix_norm_lt_iff e).1 (d'.trans_le (min_le_left _ _)), ?_, ?_⟩
  · rw [h_loc_8968, pj]; simp only [mul_assoc]
  · have := congrArg (fun X => v' * (X * v)) cm
    simpa only [mul_assoc, commuting_span_involution_bound, translation_operator, mul_one] using this

omit [Fact l.Prime] in
theorem local_component_lifting (pow_100 : SiegelGeometry.valuation_reduction_principle) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) : continuous_analytic_bound_1 := fun D l _ M s a M0 c as sp =>
  augmented_variable_weight pow_100 exists_square_decomposition_of_quartic D l M s a M0 c as fun _ => mul_vec_eq_zero_of_square sp

end finite_scale_index.E.comm_ring_condition
