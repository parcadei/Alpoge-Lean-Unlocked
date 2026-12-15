import P.LocalComponentLifting_M26917
import P.NormSqMulPowLeSumOfSquares_M17573
import P.MulMemBoth_M98012
import P.AdSpanLeIff_M13170

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E.comm_ring_condition
open Matrix Filter Topology IsUltrametricDist finite_scale_index.L
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition Eqv)
open scoped Nat
variable {n : ℕ} {L : IntegralLieBracket n} {l : ℕ}

open LieAlgebra LieSubalgebra in
theorem independent_tuple_derivation_criterion {K 𝔤 : Type} [Field K] [CharZero K] [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] [IsKilling K 𝔤] (h : 𝔤) :
    ∃ a : 𝔤, (∀ b : 𝔤, ⁅a, ⁅a, b⁆⁆ = 0 → ⁅a, b⁆ = 0) ∧ ∀ b : 𝔤, ⁅a, b⁆ = 0 → (∃ k : ℕ, (LieAlgebra.ad K 𝔤 h ^ k) b = 0) ∧
      ∀ b' : 𝔤, ⁅a, b'⁆ = 0 → ⁅b, b'⁆ = 0 := by
  obtain ⟨_, ⟨x, le, rfl⟩, exi_136⟩ := (wellFounded_lt (α := Submodule K 𝔤)).has_min
    {V | ∃ x, engel K x ≤ engel K h ∧ V = (engel K x).toSubmodule} ⟨_, h, le_rfl, rfl⟩
  haveI : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  haveI : IsCartanSubalgebra (engel K x) := ⟨isNilpotent_of_forall_le_engel _ fun y hy =>
    engel_isBot_of_isMin (Cardinal.natCast_lt_aleph0.le.trans (Cardinal.aleph0_le_mk K)) (engel K x)
      ⟨engel K x, x, self_mem_engel _ _, rfl⟩ le_rfl (by
        rintro ⟨_, z, h_loc_8439, rfl⟩ hz
        have hz' : engel K z ≤ engel K x := hz
        have : (engel K z).toSubmodule = (engel K x).toSubmodule :=
          eq_of_le_of_not_lt hz' (exi_136 _ ⟨z, hz'.trans le, rfl⟩)
        exact (LieSubalgebra.toSubmodule_injective this).ge) ⟨engel K y, y, hy, rfl⟩, normalizer_engel _ _⟩
  have k : ∀ b : 𝔤, ⁅x, b⁆ = 0 → b ∈ engel K x := fun b e => (mem_engel_iff _ _ _).2 ⟨1, by simpa using e⟩
  exact ⟨x, fun b e => congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨x, self_mem_engel _ _⟩
    ⟨b, (mem_engel_iff _ _ _).2 ⟨2, by simpa [pow_two] using e⟩⟩), fun b e =>
    ⟨(mem_engel_iff _ _ _).1 (le (k b e)), fun b' e' =>
      congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨b, k b e⟩ ⟨b', k b' e'⟩)⟩⟩

section
variable {K : Type} [Field K] [CharZero K]
theorem derivation_frame_base_change {J : complex_coordinate_condition n ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L) (h : complex_coordinate_condition n K) : ∃ a : complex_coordinate_condition n K, (∀ b, ad L K a *ᵥ ad L K a *ᵥ b = 0 → ad L K a *ᵥ b = 0) ∧
    ∀ b, ad L K a *ᵥ b = 0 → (∃ k : ℕ, ad L K h ^ k *ᵥ b = 0) ∧ ∀ b', ad L K a *ᵥ b' = 0 → ad L K b *ᵥ b' = 0 := by
  letI := LT.mul_mem_both L K; letI := LT.la L K; haveI := LT.integral_system_member_spec L K blo_104
  obtain ⟨a, s, k⟩ := independent_tuple_derivation_criterion (K := K) h
  have e : ∀ x, LieAlgebra.ad K (complex_coordinate_condition n K) x = toLin' (ad L K x) := fun x => LinearMap.ext fun y => rfl
  refine ⟨a, s, fun b hb => ⟨(k b hb).1.imp fun j hj => ?_, (k b hb).2⟩⟩
  rwa [e, ← toLin'_pow, toLin'_apply] at hj

variable {A : transform_compatible n K}
abbrev DifferentialHeightData (A : transform_compatible n K) (k : ℤ) : Submodule K (complex_coordinate_condition n K) := Module.End.eigenspace (mulVecLin A) k
theorem analytic_over_ex_transfer (A : transform_compatible n K) (ψ : ℤ → K) : ∃ s : transform_compatible n K, ∀ k, ∀ w ∈ DifferentialHeightData A k, s *ᵥ w = ψ k • w := by
  classical
  have f := (Module.End.finite_hasEigenvalue (mulVecLin A)).preimage (Int.cast_injective (α := K)).injOn
  refine ⟨LinearMap.toMatrix' (Polynomial.aeval (R := K) (mulVecLin A : Module.End K (complex_coordinate_condition n K))
    (Lagrange.interpolate f.toFinset (Int.cast : ℤ → K) ψ)), fun k w m => ?_⟩
  by_cases z : w = 0
  · rw [z, mulVec_zero, smul_zero]
  · have v : Module.End.HasEigenvector (mulVecLin A) (k : K) w := ⟨m, z⟩
    rw [LinearMap.toMatrix'_mulVec, Module.End.aeval_apply_of_hasEigenvector v, Lagrange.eval_interpolate_at_node ψ
      Int.cast_injective.injOn (f.mem_toFinset.2 (Module.End.hasEigenvalue_of_hasEigenvector v))]
omit [CharZero K] in
theorem matrix_ext_of_spanning_weight_spaces (h : ⨆ k, DifferentialHeightData A k = ⊤) {B C : transform_compatible n K} (e : ∀ k, ∀ w ∈ DifferentialHeightData A k, B *ᵥ w = C *ᵥ w) : B = C :=
  mulVec_injective (funext fun w => (h.ge.trans (iSup_le (a := LinearMap.eqLocus B.mulVecLin C.mulVecLin) e)) (x := w) trivial)
omit [CharZero K] in
theorem fixed_or_fixed_iff_ad_eigenvalue {k : ℤ} {w : complex_coordinate_condition n K} : w ∈ DifferentialHeightData A k ↔ A *ᵥ w = (k : K) • w := Module.End.mem_eigenspace_iff

theorem exists_weight_scaling_automorphism {h : complex_coordinate_condition n K} (t : ⨆ k, DifferentialHeightData (ad L K h) k = ⊤) {u : K} (u0 : u ≠ 0) : ∃ s : transform_compatible n K, SurjectiveParabolicLieEndomorphism L s ∧
    ∀ k, ∀ w ∈ DifferentialHeightData (ad L K h) k, s *ᵥ w = u ^ k • w := by
  obtain ⟨s, hs⟩ := analytic_over_ex_transfer (ad L K h) (u ^ ·)
  refine ⟨s, fun x => matrix_ext_of_spanning_weight_spaces t fun j z prime_ideal_matrix_lift => ?_, hs⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap x, ad_mul_vec_eq_neg_swap (s *ᵥ x), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
  congr 2
  refine matrix_ext_of_spanning_weight_spaces t fun i x homogeneous_relation_matrix => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, hs _ _ prime_ideal_matrix_lift, hs _ _ homogeneous_relation_matrix, hs (j + i), ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, smul_smul,
    zpow_add₀ u0]
  rw [fixed_or_fixed_iff_ad_eigenvalue, exists_section_derivative_matrix, fixed_or_fixed_iff_ad_eigenvalue.1 prime_ideal_matrix_lift, fixed_or_fixed_iff_ad_eigenvalue.1 homogeneous_relation_matrix, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, Int.cast_add, add_smul]

theorem mem_generalized_kernel_of_pow_mul_vec_eq_zero (t : ⨆ k, DifferentialHeightData A k = ⊤) (k : ℕ) {b : complex_coordinate_condition n K} (e : A ^ k *ᵥ b = 0) : b ∈ DifferentialHeightData A 0 := by
  obtain ⟨r, hr⟩ := analytic_over_ex_transfer A fun k => (k : K)⁻¹
  have e1 : r * A * A = A := matrix_ext_of_spanning_weight_spaces t fun k w m => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, fixed_or_fixed_iff_ad_eigenvalue.1 m, mulVec_smul, fixed_or_fixed_iff_ad_eigenvalue.1 m, mulVec_smul, mulVec_smul, hr k w m, smul_smul,
      smul_smul, mul_self_mul_inv]
  have e2 : ∀ k : ℕ, r ^ k * A ^ k * A = A := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ' r, pow_succ A, mul_assoc r, ← mul_assoc (r ^ k), ih, e1]
  rw [fixed_or_fixed_iff_ad_eigenvalue, Int.cast_zero, zero_smul, ← e2 k, mul_assoc, ← pow_succ, pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, e,
    mulVec_zero, mulVec_zero]
end

theorem generated_algebra_of_prime_scaling (analytic_at_of_local_condition : 0 < l) {j : ℕ} {α : transform_compatible n ℚ} {A : transform_compatible n ℤ} (e : pairing_condition_of_abs_det_le A = (l : ℚ) ^ j • α) : GeneratedFunctionAlgebra (lie_functional_bound l) α := fun a b =>
  ⟨j, A a b, (congrFun (congrFun e a) b).symm⟩

theorem exists_generated_affine_relation (analytic_at_of_local_condition : 0 < l) {D : IsHypersurfacePresentation} {M : ℕ} {α : transform_compatible D.n ℚ} : α ∈ PeriodIsogenyData D l M ↔ D.Hom D α ∧
    ∃ α' B, α * α' = 1 ∧ GeneratedFunctionAlgebra (lie_functional_bound l) α ∧ GeneratedFunctionAlgebra (lie_functional_bound l) α' ∧ GeneratedFunctionAlgebra (lie_functional_bound l) B ∧ α = 1 + (M : ℚ) • B := by
  refine and_congr_right fun _ => ⟨fun ⟨⟨j, _, d, A, B, a, b⟩, i, C, c⟩ => ?_, fun ⟨α', B, i, a, a', b, e⟩ => ⟨ideal_point_of_divisibility analytic_at_of_local_condition i a a', ?_⟩⟩
  · have q : (l : ℚ) ^ i ≠ 0 := by positivity
    rw [Nat.cast_pow] at a b
    exact ⟨_, ((l : ℚ) ^ i)⁻¹ • pairing_condition_of_abs_det_le C, mul_nonsing_inv α d.isUnit, generated_algebra_of_prime_scaling analytic_at_of_local_condition a, generated_algebra_of_prime_scaling analytic_at_of_local_condition b, generated_algebra_of_prime_scaling analytic_at_of_local_condition (smul_inv_smul₀ q _).symm,
      by rw [smul_comm, ← c, inv_smul_smul₀ q, add_sub_cancel]⟩
  · obtain ⟨j, C, c⟩ := (eventually_exists_prime_power_lift b).exists
    exact ⟨j, C, by rw [e, add_sub_cancel_left, smul_comm, ← Nat.cast_pow, ← c]; rfl⟩

theorem mem_period_isogeny_data (analytic_at_of_local_condition : 0 < l) {D : IsHypersurfacePresentation} {M : ℕ} {γ : matrix_transformation_group D.n} (h : γ ∈ D.norm_kronecker_eq_mul M) : pairing_condition_of_abs_det_le γ.1 ∈ PeriodIsogenyData D l M := by
  obtain ⟨a, c⟩ := ((canonical_heights D M).1 γ).1 h
  choose B hB using c
  refine (exists_generated_affine_relation analytic_at_of_local_condition).2 ⟨((canonical_heights D M).2 γ a).2.2, _, local_parameter ℚ (of B), (lift_mul_inv_and_inv_mul γ).1, GeneratedFunctionAlgebra.int _, GeneratedFunctionAlgebra.int _, GeneratedFunctionAlgebra.int _, ?_⟩
  have := congrArg (local_parameter ℚ) (show γ.1 - 1 = (M : ℤ) • (of B : transform_compatible D.n ℤ) from Matrix.ext hB)
  rw [map_sub, map_one, local_parameter_nsmul_1, Int.cast_natCast] at this
  exact eq_add_of_sub_eq' this

theorem generated_le_of_subset {D : IsHypersurfacePresentation} {M M' : ℕ} (h : M ∣ M') : D.norm_kronecker_eq_mul M' ≤ D.norm_kronecker_eq_mul M :=
  Subgroup.closure_mono fun _ a => ⟨a.1, fun i j => (Int.natCast_dvd_natCast.2 h).trans (a.2 i j)⟩

theorem mem_span_level_differences (norm_sq_mul_pow_le_sum_of_squares : analytic_matrix_data.MatrixNorms_1.compact_domain_coordinate_bound) {D : IsHypersurfacePresentation} (h : UnitRatioConditions D) {M : ℕ} (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) (x : complex_coordinate_condition D.n ℚ) :
    ad D.L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ D.norm_kronecker_eq_mul M, A = pairing_condition_of_abs_det_le γ.1 - 1} := by
  obtain ⟨U, -, s, sp⟩ := norm_sq_mul_pow_le_sum_of_squares D M M0 lie_word_functional_list
  obtain ⟨o, def_101, ist_100⟩ := exists_involutive_orthogonal_complement (K := ℚ) D.mem
  refine Submodule.span_mono (by rintro _ ⟨γ, m, rfl⟩; exact ⟨γ, m, rfl⟩) (sp x ?_)
  rw [← ist_100 U, def_101]
  intro a map_tensor_action_1
  rw [h a (analytic_matrix_data.MatrixNorms_1.mem_common_denominator_of_commute fun y hy => ?_), zero_dotProduct]
  have m : y - D.y₀ ∈ derivation_residue_set U := (s.ge hy).2
  rw [scaled_pairing_comm]
  generalize y - D.y₀ = z at m
  induction m using Submodule.span_induction with
  | mem z m =>
    obtain ⟨z, m, rfl⟩ := m
    simpa [cartier_operator_of_perfect_field, scaled_mul_mem_filtration, mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) ((def_101 U a).1 map_tensor_action_1 z m)
  | zero => exact zero_dotProduct _
  | add _ _ _ _ a b => rw [add_dotProduct, a, b, add_zero]
  | smul _ _ _ a => rw [smul_dotProduct, a, smul_zero]

variable [Fact l.Prime]
variable (l) in
def bounded_doubled_coordinates (D : IsHypersurfacePresentation) (M : ℕ) : Submonoid (transform_compatible D.n ℚ_[l]) where
  carrier := {g | ∃ α ∈ PeriodIsogenyData D l M, g = intermediate_field_of_polynomial_hypotheses ℚ_[l] α}
  one_mem' := ⟨_, mem_period_isogeny_data (Fact.out : l.Prime).pos (one_mem _), ((ContinuousPrimeFamilies.map_integral_transform 1).trans matrix_lift_one).symm⟩
  mul_mem' := by
    rintro _ _ ⟨α, m, rfl⟩ ⟨β, m', rfl⟩
    have analytic_at_of_local_condition := (Fact.out : l.Prime).pos
    obtain ⟨a0, α', A, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := (exists_generated_affine_relation analytic_at_of_local_condition).1 m
    obtain ⟨exi_122, β', B, evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩ := (exists_generated_affine_relation analytic_at_of_local_condition).1 m'
    refine ⟨α * β, (exists_generated_affine_relation analytic_at_of_local_condition).2 ⟨⟨SurjectiveParabolicLieEndomorphism.mul a0.1 exi_122.1, fun y hy => ?_⟩, β' * α', A + α * B, ?_, a2.mul blm_100, def_100.mul a3,
      fun i j => add_mem (le_one_sub_inv_mul i j) (a2.mul par_102 i j), ?_⟩, (map_mul _ _ _).symm⟩
    · show intermediate_field_of_polynomial_hypotheses ℝ (α * β) *ᵥ y ∈ _
      rw [map_mul, ← mulVec_mulVec]
      exact a0.2 _ (exi_122.2 y hy)
    · rw [mul_assoc, ← mul_assoc β, evr_100, one_mul, a1]
    · rw [smul_add, ← add_assoc, ← iterate_two_pow_le_ack, auxiliary_height_bound, mul_add, mul_one, mul_smul_comm]

theorem conjugate_pow_3 {R : Type} [Monoid R] {v v' : R} (i : v * v' = 1) (i' : v' * v = 1) (s : R) (j : ℕ) :
    (v * s * v') ^ j = v * s ^ j * v' := by
  induction j with
  | zero => rw [pow_zero, pow_zero, mul_one, i]
  | succ j ih => rw [pow_succ, pow_succ, ih, mul_assoc _ v', ← mul_assoc v', ← mul_assoc v', i', one_mul]; simp only [mul_assoc]

theorem exp_conjugate_nilpotent {A v v' : transform_compatible n ℚ_[l]} (h : IsNilpotent A) (i : v * v' = 1) :
    NormedSpace.exp (v * A * v') = v * IsNilpotent.exp A * v' := by
  obtain ⟨N, e⟩ := h
  have i' := mul_eq_one_comm.1 i
  have e1 : NormedSpace.exp (v * A * v') = ∑' m : ℕ, ((m ! : ℚ_[l]))⁻¹ • (v * A * v') ^ m :=
    congrFun (NormedSpace.exp_eq_tsum (𝕂 := ℚ_[l])) _
  rw [e1, tsum_eq_sum (s := Finset.range N) fun m hm => by
    rw [conjugate_pow_3 i i', pow_eq_zero_of_le (by simpa using hm) e, mul_zero, zero_mul, smul_zero], IsNilpotent.exp_eq_sum e,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [conjugate_pow_3 i i', ← Rat.cast_smul_eq_qsmul ℚ_[l], mul_smul_comm, smul_mul_assoc, Rat.cast_inv, Rat.cast_natCast]

omit [Fact l.Prime] in
theorem analytic_polynomial_of_matrix_bounds (norm_sq_mul_pow_le_sum_of_squares : analytic_matrix_data.MatrixNorms_1.compact_domain_coordinate_bound) (pow_100 : SiegelGeometry.valuation_reduction_principle) (exists_square_decomposition_of_quartic : SiegelGeometry.nondegenerate_matrix_conditions) : graded_fraction_analytic_polynomial_bound := by
  have tau := augmented_variable_weight pow_100 exists_square_decomposition_of_quartic
  intro D l _ M Z not_countable_image_ball M0 c nil
  have p0 := (Fact.out : l.Prime).pos
  obtain ⟨C, hC, C0⟩ : ∃ C : Submonoid (transform_compatible D.n ℚ_[l]), (∀ g, g ∈ C ↔ ∀ ε > 0, ∃ α ∈ PeriodIsogenyData D l M, rational_matrix_point_condition ε (complex_linear_map_of_rational α) g) ∧
      ∀ α ∈ PeriodIsogenyData D l M, complex_linear_map_of_rational α ∈ C :=
    ⟨(bounded_doubled_coordinates l D M).topologicalClosure, fun g => Metric.mem_closure_iff.trans (forall₂_congr fun ε e =>
      ⟨fun ⟨_, ⟨α, m, e1⟩, d⟩ => ⟨α, m, (matrix_norm_lt_iff e).1 (by rwa [dist_comm, dist_eq_norm, e1] at d)⟩,
        fun ⟨α, m, d⟩ => ⟨_, ⟨α, m, rfl⟩, by rw [dist_comm, dist_eq_norm]; exact (matrix_norm_lt_iff e).2 d⟩⟩),
      fun α m => subset_closure ⟨α, m, rfl⟩⟩
  rw [← hC]
  by_cases z : Z = 0
  · rw [z, ad_zero_2, IsNilpotent.exp_zero]; exact C.one_mem
  obtain ⟨ε, e, e1, analytic_condition_of_polynomial_estimate⟩ : ∃ ε > 0, ε ≤ 1 ∧ ∀ g, SurjectiveParabolicLieEndomorphism D.L g → ‖g - 1‖ < ε → g ∈ C := by
    obtain ⟨ε, e, H⟩ := ContinuousPrimeFamilies.exists_finite_valuation_neighborhood D l (D.norm_kronecker_eq_mul (3 * M)) (generated_le_of_subset (dvd_mul_right 3 M))
      (mem_span_level_differences norm_sq_mul_pow_le_sum_of_squares not_countable_image_ball (by positivity) (dvd_mul_right 3 M))
    refine ⟨min ε 1, lt_min e one_pos, min_le_right _ _, fun g a d => (hC g).2 fun ε' e' => ?_⟩
    obtain ⟨g', i, -⟩ := square_corner_bounds_inv (d.trans_le (min_le_right _ _))
    obtain ⟨γ, m, d'⟩ := H g ⟨IsUnit.of_mul_eq_one _ i, a⟩ ((matrix_norm_lt_iff e).1 (d.trans_le (min_le_left _ _))) ε' e'
    exact ⟨_, mem_period_isogeny_data p0 (generated_le_of_subset (dvd_mul_left M 3) m), d'⟩
  have h_lt_745 : ∀ g, Lie.ProductFieldAutomorphism D.L g → rational_matrix_point_condition ε g 1 → g ∈ C ∧ ∃ g' ∈ C, g * g' = 1 := fun g a d => by
    replace d := (matrix_norm_lt_iff e).2 d
    obtain ⟨g', i, -, n'⟩ := square_corner_bounds_inv (d.trans_le e1)
    refine ⟨analytic_condition_of_polynomial_estimate g a.2 d, g', analytic_condition_of_polynomial_estimate g' (SurjectiveParabolicLieEndomorphism.exi_104 a.2 i) ?_, i⟩
    rw [norm_sub_rev, show 1 - g' = (g - 1) * g' by rw [sub_mul, i, one_mul]]
    exact (galois_valuation_estimate n' _).trans_lt d
  obtain ⟨h, t, int_109, -⟩ := lie_polynomial_identity D.n D.L ℚ_[l] ⟨_, D.mem⟩ (Submodule.span ℚ_[l] {Z}) (fun x a y b => by
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 a
      obtain ⟨c', rfl⟩ := Submodule.mem_span_singleton.1 b
      rw [Lie.exists_integral_commutator_expansion, ad_smul_of_comm_ring, smul_mulVec, mulVec_smul, ad_mul_vec_self_1, smul_zero, smul_zero]
      exact zero_mem _) (by simpa using z) fun x a => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 a
    rw [ad_smul_of_comm_ring]
    exact nil.smul c
  obtain ⟨a, sp, ha⟩ := derivation_frame_base_change (K := ℚ_[l]) D.mem h
  obtain ⟨s, as, hs⟩ := exists_weight_scaling_automorphism t (analytic_at_of_local_condition (l := l))
  obtain ⟨s', bounded_rational_sub, hs'⟩ := exists_weight_scaling_automorphism t (inv_ne_zero (analytic_at_of_local_condition (l := l)))
  have i : s * s' = 1 := matrix_ext_of_spanning_weight_spaces t fun k w m => by
    rw [← mulVec_mulVec, hs' k w m, mulVec_smul, hs k w m, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ analytic_at_of_local_condition, _root_.one_zpow, one_smul,
      one_mulVec]
  have i' := mul_eq_one_comm.1 i
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ (s s' : transform_compatible D.n ℚ_[l]) (u : ℚ_[l]), s * s' = 1 → SurjectiveParabolicLieEndomorphism D.L s → (∀ k, ∀ w ∈ DifferentialHeightData (ad D.L ℚ_[l] h) k, s *ᵥ w = u ^ k • w) →
      ∃ j, 0 < j ∧ s ^ j ∈ C := fun s s' u i as hs => by
    obtain ⟨τ, m, j, v, w, eventually_eq_of_equal_invariants, -, measure_estimate_of_continuous_graph, localize_at_element, exists_monic_division_degree_bound, iterated_directional_deriv, e1, -⟩ := tau D l M s a M0 c ⟨IsUnit.of_mul_eq_one _ i, as⟩ sp (fun b hb =>
      ⟨by obtain ⟨k, hk⟩ := (ha b hb).1; rw [hs 0 b (mem_generalized_kernel_of_pow_mul_vec_eq_zero t k hk), zpow_zero, one_smul], (ha b hb).2⟩) ε e
    obtain ⟨mv, v', h_mem_2556, exists_uniform_adjoint_residual_bound⟩ := h_lt_745 v measure_estimate_of_continuous_graph exists_monic_division_degree_bound
    obtain ⟨-, w', h_arg_6387, differential_subsystem_condition⟩ := h_lt_745 w localize_at_element iterated_directional_deriv
    refine ⟨j, eventually_eq_of_equal_invariants, ?_⟩
    have := C.mul_mem h_mem_2556 (C.mul_mem (C.mul_mem (C0 τ m) mv) h_arg_6387)
    rwa [e1, mul_assoc _ w, differential_subsystem_condition, mul_one, ← mul_assoc, mul_eq_one_comm.1 exists_uniform_adjoint_residual_bound, one_mul] at this
  obtain ⟨j, eventually_eq_of_equal_invariants, exists_uniform_theta_exponent⟩ := exists_uniform_valuation_bound_of_is_algebraic s s' _ i as hs
  obtain ⟨j', h_ne_zero_2, h_arg_4629⟩ := exists_uniform_valuation_bound_of_is_algebraic s' s _ i' bounded_rational_sub hs'
  let V : Submodule ℚ_[l] (complex_coordinate_condition D.n ℚ_[l]) :=
    { carrier := {z | Tendsto (fun k : ℕ => s ^ k *ᵥ z) atTop (𝓝 0)}
      add_mem' := fun a b => by simpa only [mulVec_add, add_zero, Set.mem_setOf_eq] using Tendsto.add a b
      zero_mem' := by simpa only [mulVec_zero, Set.mem_setOf_eq] using tendsto_const_nhds
      smul_mem' := fun c _ a => by simpa only [mulVec_smul, smul_zero, Set.mem_setOf_eq] using Tendsto.const_smul a c }
  have tendsto_padic_of_pow_dvd_sub : Z ∈ V := (int_109.trans (iSup₂_le fun k com_109 w m => by
    have e2 : ∀ i : ℕ, ((l : ℚ_[l]) ^ k) ^ i • w = s ^ i *ᵥ w := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ s, ← mulVec_mulVec, hs k w m, mulVec_smul, ← ih, smul_smul, pow_succ']
    have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (l : ℚ_[l]) ^ k) (by
      rw [norm_zpow]; exact zpow_lt_one₀ tendsto_inv_pow_at_top_zero intertwine_and_conjugate_hom com_109)).smul_const w
    rw [zero_smul] at this
    exact this.congr e2)) (Submodule.mem_span_singleton_self Z)
  have shifted_commutator_sandwich_eq_zero := Metric.tendsto_nhds.1 (exists_strict_derivative_rank_one_update (matrix_to_derivation_polynomial D.L ℚ_[l]) 0 0).1 ε e
  have mul_106 := Metric.tendsto_nhds.1 ((matrix_to_derivation_polynomial D.L ℚ_[l]).toContinuousLinearMap.continuous.tendsto 0) _ (pow_pos (tendsto_inv_pow_at_top_zero (l := l)) 2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Tendsto.eventually tendsto_padic_of_pow_dvd_sub (shifted_commutator_sandwich_eq_zero.and mul_106))
  obtain ⟨d1, d2⟩ := hN (j * j' * N) (Nat.le_mul_of_pos_left N (mul_pos eventually_eq_of_equal_invariants h_ne_zero_2))
  simp only [map_zero, NormedSpace.exp_zero, dist_eq_norm, sub_zero] at d1 d2
  have m1 := analytic_condition_of_polynomial_estimate _ (exp_nilpotent_intertwining (y := s ^ (j * j' * N) *ᵥ Z) d2.le) d1
  have integrable_fderiv_smul := pow_mul_pow_eq_one (j * j' * N) i
  rw [(parabolic_lie_automorphism_pow as _).adjoint_matrix_eq integrable_fderiv_smul, exp_conjugate_nilpotent nil integrable_fderiv_smul] at m1
  have dot_product_singleton_words := C.pow_mem exists_uniform_theta_exponent (j' * N)
  have ad_cube_apply_eq_ad_apply := C.pow_mem h_arg_4629 (j * N)
  rw [← pow_mul, ← mul_assoc] at dot_product_singleton_words ad_cube_apply_eq_ad_apply
  rw [mul_comm j'] at ad_cube_apply_eq_ad_apply
  have := C.mul_mem ad_cube_apply_eq_ad_apply (C.mul_mem m1 dot_product_singleton_words)
  rwa [mul_assoc _ (s' ^ _), mul_eq_one_comm.1 integrable_fderiv_smul, mul_one, ← mul_assoc, mul_eq_one_comm.1 integrable_fderiv_smul, one_mul] at this

end finite_scale_index.E.comm_ring_condition
