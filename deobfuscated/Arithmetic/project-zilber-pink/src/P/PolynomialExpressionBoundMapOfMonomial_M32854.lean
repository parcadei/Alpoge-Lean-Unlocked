import P.AckLowerBounds_M66202

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.E7
open Matrix Complex finite_scale_index.L finite_scale_index.indexed_polynomial_row finite_scale_index.E.ArithmeticCoordinates_2 finite_scale_index.Top.U Module Filter Topology finite_scale_index.fib_100 MvPolynomial
open finite_scale_index.E.comm_ring_condition hiding map_matrix_ad map_matrix_mul_vec_1
open scoped finite_scale_index.E.comm_ring_condition
open E (Equ_100 compatible_group_actions rational_matrix_point_condition complex_linear_map_of_rational PeriodIsogenyData)
variable {n : ℕ} {L : IntegralLieBracket n}
section
variable {K : Type} [Field K] {𝒮 : Set (transform_compatible n K)} {g g' ε H : transform_compatible n K} {z : K} {b : complex_coordinate_condition n K}
def hypersurface_coefficient_family (𝒮 : Set (transform_compatible n K)) (g : transform_compatible n K) : Prop := ∀ Q : MvPolynomial (Fin n × Fin n) K,
  (∀ a ∈ 𝒮, eval (fun i => a i.1 i.2) Q = 0) → eval (fun i => g i.1 i.2) Q = 0
theorem exists_polynomial_matrix_evaluation (φ : transform_compatible n K →ₗ[K] K) : ∃ Q : MvPolynomial (Fin n × Fin n) K, ∀ a : transform_compatible n K, eval (fun i => a i.1 i.2) Q = φ a :=
  ⟨∑ i, ∑ j, X (i, j) * C (φ (single i j 1)), fun a => by
    conv_rhs => rw [matrix_eq_sum_single a]
    simp only [map_sum, map_mul, eval_X, eval_C]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]⟩
theorem hypersurface_coefficient_family.polynomial_expression_bound_map_of_monomials (h : hypersurface_coefficient_family 𝒮 g) {W : Submodule K (transform_compatible n K)} (e : ∀ a ∈ 𝒮, a ∈ W) : g ∈ W :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W g).1 fun φ u => by
    obtain ⟨Q, q⟩ := exists_polynomial_matrix_evaluation φ
    exact (q g).symm.trans (h Q fun a m => (q a).trans ((Submodule.mem_dualAnnihilator φ).1 u a (e a m)))
theorem hypersurface_coefficient_family.map (h : hypersurface_coefficient_family 𝒮 g) (f : transform_compatible n K →ₗ[K] transform_compatible n K) (c : transform_compatible n K) {𝒯 : Set (transform_compatible n K)} (e : ∀ a ∈ 𝒮, f a + c ∈ 𝒯) :
    hypersurface_coefficient_family 𝒯 (f g + c) := fun Q u => by
  obtain ⟨Q', q⟩ : ∃ Q' : MvPolynomial (Fin n × Fin n) K, ∀ a : transform_compatible n K,
      eval (fun i => a i.1 i.2) Q' = eval (fun i => (f a + c) i.1 i.2) Q := by
    clear u
    induction Q using MvPolynomial.induction_on with
    | C t => exact ⟨C t, fun _ => by simp only [eval_C]⟩
    | add p q a b => exact a.elim fun p' a => b.elim fun q' b => ⟨p' + q', fun x => by rw [map_add, map_add, a, b]⟩
    | mul_X p i a =>
      obtain ⟨p', a⟩ := a
      obtain ⟨r, b⟩ := exists_polynomial_matrix_evaluation (entryLinearMap K K i.1 i.2 ∘ₗ f)
      exact ⟨p' * (r + C (c i.1 i.2)), fun x => by rw [map_mul, map_mul, map_add, a, b, eval_C, eval_X]; rfl⟩
  exact (q g).symm.trans (h Q' fun a m => (q a).trans (u _ (e a m)))
def f670928 (ε g : transform_compatible n K) : transform_compatible n K := ε * g + (1 - ε)
theorem compression_one : f670928 ε 1 = 1 := by rw [f670928, mul_one, add_sub_cancel]
theorem compression_mul (i : ε * ε = ε) (c : g * ε = ε * g) : f670928 ε (g * g') = f670928 ε g * f670928 ε g' := by
  have h : ε * g * ε = ε * g := by rw [mul_assoc, c, ← mul_assoc, i]
  simp only [f670928, mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, h, i, mul_one, one_mul]
  abel
theorem idempotent_mul_extension (i : ε * ε = ε) : ε * f670928 ε g = ε * g := by rw [f670928, mul_add, mul_sub, ← mul_assoc, i, mul_one, sub_self, add_zero]
theorem compression_mul_idempotent (i : ε * ε = ε) (c : g * ε = ε * g) : f670928 ε g * ε = ε * g := by
  rw [f670928, add_mul, sub_mul, mul_assoc, c, ← mul_assoc, i, one_mul, sub_self, add_zero]
theorem compression_preserves_automorphism (e : ε ∈ eval_two_relation_of_algebraic_coefficients L K) (i : ε * ε = ε) (h : SurjectiveParabolicLieEndomorphism L g) : SurjectiveParabolicLieEndomorphism L (f670928 ε g) := fun x => by
  have a : ∀ y, ε * ad L K y * ε = ε * ad L K y := fun y => by rw [mul_assoc, ← chain_matrix_conditions_iff_descends.1 e, ← mul_assoc, i]
  rw [f670928, add_mulVec, ← mulVec_mulVec, ad_add_3, ad_rat_cast e, ad_rat_cast (sub_mem (one_mem _) e), add_mul, mul_assoc, h]
  simp only [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, a, mul_one, one_mul, ← chain_matrix_conditions_iff_descends.1 e]
  abel
theorem matrix_complexity_le_dimension (g : transform_compatible n K) : (spectrum K g).ncard ≤ n := by
  classical
  refine (Set.ncard_le_ncard (t := g.charpoly.roots.toFinset) (fun a u => ?_) (Finset.finite_toSet _)).trans ?_
  · exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots g.charpoly_monic.ne_zero).2 (mem_spectrum_iff_isRoot_charpoly.1 u))
  · rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq (by simp))
variable [CharZero K]
def exists_bounded_conjugate_cocharacter (H : transform_compatible n K) (z : K) : transform_compatible n K := 1 + (z - 1) • (2 : K)⁻¹ • (H ^ 2 + H) + (z⁻¹ - 1) • (2 : K)⁻¹ • (H ^ 2 - H)
theorem i_sup_weight_spaces_eq_top (h : H ^ 3 = H) : ⨆ k, DifferentialHeightData H k = ⊤ := Submodule.eq_top_iff'.2 fun v => by
  have e : ∀ (k : ℤ) (M : transform_compatible n K), H * M = (k : K) • M → M *ᵥ v ∈ ⨆ k, DifferentialHeightData H k := fun k M e =>
    Submodule.mem_iSup_of_mem k (fixed_or_fixed_iff_ad_eigenvalue.2 (by rw [mulVec_mulVec, e, smul_mulVec]))
  have := add_mem (e 0 (1 - H ^ 2) (by rw [mul_sub, ← pow_succ', h]; simp)) (Submodule.smul_mem _ (2 : K)⁻¹ (add_mem
    (e 1 (H ^ 2 + H) (by rw [mul_add, ← pow_succ', h, ← sq, add_comm]; simp))
    (e (-1) (H ^ 2 - H) (by rw [mul_sub, ← pow_succ', h, ← sq]; simp))))
  rwa [← add_mulVec, ← smul_mulVec, ← add_mulVec, add_add_sub_cancel, ← two_smul K, inv_smul_smul₀ two_ne_zero, sub_add_cancel,
    one_mulVec] at this
theorem cocharacter_mul_vec_of_weight (h : H ^ 3 = H) (z : K) (k : ℤ) : ∀ w ∈ DifferentialHeightData H k, exists_bounded_conjugate_cocharacter H z *ᵥ w = z ^ k • w := fun w u => by
  have e := fixed_or_fixed_iff_ad_eigenvalue.1 u
  have e2 : H ^ 2 *ᵥ w = ((k : K) * k) • w := by rw [sq, ← mulVec_mulVec, e, mulVec_smul, e, smul_smul]
  have spe_100 : ((k * (k - 1) * (k + 1) : ℤ) : K) • w = 0 := by
    have := congrArg (· *ᵥ w) h
    simp only [pow_succ' H 2, ← mulVec_mulVec, e2, mulVec_smul, e, smul_smul] at this
    rw [← sub_eq_zero.2 this, ← sub_smul]
    congr 1
    push_cast
    ring
  rcases smul_eq_zero.1 spe_100 with spe_100 | rfl
  · simp only [exists_bounded_conjugate_cocharacter, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, e, e2]
    rcases mul_eq_zero.1 (Int.cast_eq_zero.1 spe_100) with spe_100 | spe_100
    · rcases mul_eq_zero.1 spe_100 with rfl | spe_100
      · simp
      · rw [sub_eq_zero.1 spe_100, zpow_one, Int.cast_one]; module
    · rw [eq_neg_of_add_eq_zero_left spe_100, _root_.zpow_neg_one, Int.cast_neg, Int.cast_one]; module
  · rw [mulVec_zero, smul_zero]
theorem cocharacter_mul_inv_1 (h : H ^ 3 = H) (z0 : z ≠ 0) : exists_bounded_conjugate_cocharacter H z * exists_bounded_conjugate_cocharacter H z⁻¹ = 1 := matrix_ext_of_spanning_weight_spaces (i_sup_weight_spaces_eq_top h) fun k w u => by
  rw [← mulVec_mulVec, cocharacter_mul_vec_of_weight h _ k w u, mulVec_smul, cocharacter_mul_vec_of_weight h _ k w u, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ z0,
    _root_.one_zpow, one_smul, one_mulVec]
theorem cocharacter_mul_inv (h : ad L K b ^ 3 = ad L K b) (z0 : z ≠ 0) : SurjectiveParabolicLieEndomorphism L (exists_bounded_conjugate_cocharacter (ad L K b) z) := by
  obtain ⟨s, a, e⟩ := exists_weight_scaling_automorphism (i_sup_weight_spaces_eq_top h) z0
  rwa [matrix_ext_of_spanning_weight_spaces (i_sup_weight_spaces_eq_top h) fun k w u => (cocharacter_mul_vec_of_weight h z k w u).trans (e k w u).symm]
omit [CharZero K] in
theorem cocharacter_commutes (c : Commute H g) : exists_bounded_conjugate_cocharacter H z * g = g * exists_bounded_conjugate_cocharacter H z :=
  ((Commute.one_left g).add_left ((((c.pow_left 2).add_left c).smul_left _).smul_left _)).add_left
    ((((c.pow_left 2).sub_left c).smul_left _).smul_left _)
omit [CharZero K] in
theorem projection_cocharacter (i : ε * ε = ε) (c : ε * H = H * ε) : f670928 ε (exists_bounded_conjugate_cocharacter H z) = exists_bounded_conjugate_cocharacter (ε * H) z := by
  rw [exists_bounded_conjugate_cocharacter, exists_bounded_conjugate_cocharacter, f670928, Commute.mul_pow c, sq ε, i]
  simp only [mul_add, mul_sub, mul_smul_comm, mul_one]
  abel
omit [CharZero K] in
theorem conjugate_cocharacter_mul (i : g * g' = 1) : g * exists_bounded_conjugate_cocharacter H z * g' = exists_bounded_conjugate_cocharacter (g * H * g') z := by
  rw [exists_bounded_conjugate_cocharacter, exists_bounded_conjugate_cocharacter, conjugate_pow_3 i (mul_eq_one_comm.1 i)]
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, i]
omit [CharZero K] in
theorem map_conjugate_cocharacter {K' : Type} [Field K'] (f : K →+* K') : (exists_bounded_conjugate_cocharacter H z).map f = exists_bounded_conjugate_cocharacter (H.map f) (f z) := Matrix.ext fun i j => by
  simp [exists_bounded_conjugate_cocharacter, one_apply, sq, mul_apply, apply_ite f, map_ofNat]
theorem substitution_mem_of_mem_span {s : Set (complex_coordinate_condition n ℚ)} {V : polynomial_base n K} (e : ∀ v ∈ s, exists_homogeneous_polynomial_over_algebra K v ∈ V) : ∀ v ∈ Submodule.span ℚ s, exists_homogeneous_polynomial_over_algebra K v ∈ V :=
  (Submodule.span_le (p := (V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ K).compLeft _))).2 e
theorem complex_coordinates_belong_to_neighborhood {V : polynomial_base n K} (e : ∀ v, exists_homogeneous_polynomial_over_algebra K v ∈ V) (y : complex_coordinate_condition n K) : y ∈ V := by
  rw [pi_eq_sum_univ' y]
  exact sum_mem fun i _ => V.smul_mem _ (substitution_single_one (R := K) i ▸ e _)
omit [CharZero K] in
theorem mem_adjoin_iff_exists_preimage (U : polynomial_base n K) : ∃ A : transform_compatible n K, (∀ a, A *ᵥ a ∈ U) ∧ ∀ a ∈ U, A *ᵥ a = a := by
  obtain ⟨f, e⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  have q := LinearMap.toMatrix'_mulVec (U.subtype ∘ₗ f)
  exact ⟨_, fun a => q a ▸ (f a).2, fun a u => (q a).trans (congrArg Subtype.val (LinearMap.congr_fun e ⟨a, u⟩))⟩
variable (L) in
def pow_100 (A : transform_compatible n K) : polynomial_base n K where
  carrier := {v | ∃ f : transform_compatible n K →ₗ[K] complex_coordinate_condition n K, ∀ g, (∀ X ∈ eval_two_relation_of_algebraic_coefficients L K, g * X = X * g) → f (g * A) = g *ᵥ v}
  add_mem' := fun ⟨f, a⟩ ⟨f', b⟩ => ⟨f + f', fun g c => by rw [LinearMap.add_apply, a g c, b g c, mulVec_add]⟩
  zero_mem' := ⟨0, fun g _ => (mulVec_zero g).symm⟩
  smul_mem' := fun t _ ⟨f, a⟩ => ⟨t • f, fun g c => by rw [LinearMap.smul_apply, a g c, mulVec_smul]⟩
omit [CharZero K] in
theorem mul_vec_mem_different_bound {A X : transform_compatible n K} (c : X ∈ eval_two_relation_of_algebraic_coefficients L K) (v : complex_coordinate_condition n K) : X *ᵥ A *ᵥ v ∈ pow_100 L A :=
  ⟨X.mulVecLin ∘ₗ (mulVecBilin K K).flip v, fun g e => show X *ᵥ (g * A) *ᵥ v = _ by
    rw [← mulVec_mulVec, mulVec_mulVec, ← e X c, ← mulVec_mulVec]⟩
end
theorem tendsto_cocharacter_difference_quotient {K : Type} [NormedField K] [CharZero K] (H : transform_compatible n K) {t : ℕ → K} (z : ∀ j, t j ≠ 0 ∧ 1 + t j ≠ 0)
    (h : Tendsto t atTop (𝓝 0)) : Tendsto (fun j => (t j)⁻¹ • (exists_bounded_conjugate_cocharacter H (1 + t j) - 1)) atTop (𝓝 H) := by
  have := ((((h.const_add 1).inv₀ (by simp)).neg.smul_const ((2 : K)⁻¹ • (H ^ 2 - H))).const_add ((2 : K)⁻¹ • (H ^ 2 + H))).congr
    (f₂ := fun j => (t j)⁻¹ • (exists_bounded_conjugate_cocharacter H (1 + t j) - 1)) fun j => by
      have := (z j).1
      have := (z j).2
      rw [exists_bounded_conjugate_cocharacter]
      match_scalars <;> field_simp <;> ring
  rwa [show (2 : K)⁻¹ • (H ^ 2 + H) + -(1 + 0 : K)⁻¹ • (2 : K)⁻¹ • (H ^ 2 - H) = H by rw [add_zero, inv_one]; module] at this

variable {l : ℕ} [Fact l.Prime] {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} {k : Equ_100} {S : DerivationEmbeddingInvariance}
theorem complex_kernel_iff_ad_zero : Continuous (ack_lower_bounds l) := continuous_algebraMap _ _
theorem tendsto_coeff_sum_smul (j : ℕ) : ack_lower_bounds l (l ^ (j + 1)) ≠ 0 ∧ 1 + ack_lower_bounds l (l ^ (j + 1)) ≠ 0 :=
  ⟨(map_ne_zero _).2 (pow_ne_zero _ analytic_at_of_local_condition), by
    have : ((1 + l ^ (j + 1) : ℕ) : weighted_integrality_condition l) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simpa using this⟩
theorem tendsto_prime_power_bound_zero : Tendsto (fun j : ℕ => ack_lower_bounds l (l ^ (j + 1))) atTop (𝓝 0) :=
  map_zero (ack_lower_bounds l) ▸ (complex_kernel_iff_ad_zero.tendsto 0).comp (weight_lt_of_forall_direction_lt.comp (tendsto_add_atTop_nat 1))
omit [Fact l.Prime] in
theorem prod_exp_mem {s : ℕ} {Z : Fin s → complex_coordinate_condition D.n ℂ} (h : ∀ i, ad D.L ℂ (Z i) ^ 3 = 0) {P : Submonoid (transform_compatible D.n ℂ)}
    (e : ∀ i, Lie.ProductFieldAutomorphism D.L (D.e2 (Z i)) → D.e2 (Z i) ∈ P) : (List.ofFn fun i => D.e2 (Z i)).prod ∈ P :=
  P.list_prod_mem (List.forall_mem_ofFn_iff.2 fun i => e i ⟨.of_mul_eq_one _ (scaled_matrix_mul_neg_eq_one (h i)), parabolic_automorphism_of_ad (h i)⟩)
def lie_matrix_submonoid {K : Type} [Field K] (L : IntegralLieBracket n) : Submonoid (transform_compatible n K) :=
  ⟨⟨{g | Lie.ProductFieldAutomorphism L g}, fun a b => ⟨a.1.mul b.1, SurjectiveParabolicLieEndomorphism.mul a.2 b.2⟩⟩, isUnit_one, fun x => by rw [one_mul, mul_one, one_mulVec]⟩
theorem exists_spanning_coordinates (ht : MatrixReduction.even_theta_valuation_condition_2 S) (h : (S.C D).GeneratedFunctionAlgebra k y) (σ : ℂ ≃+* weighted_integrality_condition l) : ∃ (s : ℕ) (Z : Fin s → complex_coordinate_condition D.n ℂ) (b : complex_coordinate_condition D.n (weighted_integrality_condition l)),
    (∀ i, Z i ∈ Submodule.span ℂ (block_mem_lie_algebra_iff '' (derivation_residue_set (D.subobject_of_weighted_submodule y) : Set (complex_coordinate_condition D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
    b = σ ∘ ((List.ofFn fun i => D.e2 (Z i)).prod *ᵥ (-I • block_mem_lie_algebra_iff y)) ∧ ad D.L _ b ^ 3 = ad D.L _ b ∧
    ∀ A : transform_compatible D.n ℚ, (∀ a, A *ᵥ a ∈ D.aev_100 (D.subobject_of_weighted_submodule y)) → ∀ z ≠ 0,
      hypersurface_coefficient_family {X | ∃ g ∈ eventual_transform_set l (S.C D) k y, X = g.map (ack_lower_bounds l) * minpoly_eq_of_monic_irreducible _ A} (exists_bounded_conjugate_cocharacter (ad D.L _ b) z * minpoly_eq_of_monic_irreducible _ A) := by
  obtain ⟨φ, f⟩ := E.IntegralBases.exists_arithmetic_frobenius l
  obtain ⟨s, Z, g, int_109, e, H⟩ := ht D y k h l ⟨(NormedField.toAbsoluteValue _).comp (f := σ.toRingHom) σ.injective,
    σ.trans (φ.toRingEquiv.trans σ.symm), fun a b => (congrArg norm (map_add σ a b)).trans_le (IsUltrametricDist.norm_add_le_max _ _),
    ⟨Fact.out, (congrArg norm ((map_natCast σ l).trans (map_natCast (ack_lower_bounds l) l).symm)).trans ((norm_algebraMap' _ _).trans Padic.norm_p)⟩,
    fun a => ⟨(congrArg norm (σ.apply_symm_apply _)).trans (E.IntegralBases.nor_200 l φ _), fun u => show ‖σ (σ.symm (φ (σ a)) - a ^ l)‖ < 1 by
      rw [map_sub, map_pow, σ.apply_symm_apply]; exact f _ u⟩⟩
  have integral_projection_criterion : Lie.ProductFieldAutomorphism D.L g := e ▸ prod_exp_mem (P := lie_matrix_submonoid D.L) (fun i => (int_109 i).2) fun _ a => a
  obtain ⟨i, i', -⟩ := product_automorphism_inv integral_projection_criterion
  have e1 : ad D.L _ (σ ∘ (g *ᵥ (-I • block_mem_lie_algebra_iff y))) = (g * (-I • D.complex_structure_intertwine y) * g⁻¹).map σ := by
    rw [IsHypersurfacePresentation.complex_structure_intertwine, ← ad_smul_of_comm_ring, ← SurjectiveParabolicLieEndomorphism.adjoint_matrix_eq integral_projection_criterion.2 i]
    exact (map_matrix_ad σ.toRingHom _).symm
  have q : ∀ (x : Fin D.n × Fin D.n → ℂ) (Q : MvPolynomial _ (weighted_integrality_condition l)), σ (eval x (map σ.symm.toRingHom Q)) = eval (σ ∘ x) Q :=
    fun x Q => by induction Q using MvPolynomial.induction_on <;> simp_all
  refine ⟨s, Z, _, int_109, rfl, ?_, fun A hA z z0 Q hQ => ?_⟩
  · rw [← e, e1]
    refine (map_pow σ.toRingHom.mapMatrix _ 3).symm.trans (congrArg σ.toRingHom.mapMatrix ?_)
    rw [conjugate_pow_3 i i', smul_pow, IsHypersurfacePresentation.complex_structure_intertwine, ad_cube_eq_neg (connectedComponentIn_subset _ _ h.1), neg_pow, I_pow_three]
    simp [show (-1 : ℂ) ^ 3 = -1 by norm_num]
  · have := congrArg σ (H A (map σ.symm.toRingHom Q) hA (fun τ u a m => by
      obtain ⟨g, t⟩ := exists_two_point_test_function (l := l) m
      have := (((continuous_eval Q).comp (continuous_pi fun i : Fin D.n × Fin D.n => ((continuous_id.matrix_map complex_kernel_iff_ad_zero).matrix_mul
        (continuous_const (y := minpoly_eq_of_monic_irreducible (weighted_integrality_condition l) A))).matrix_elem i.1 i.2)).norm.tendsto g).comp t
      simp only [Function.comp_apply, id, hQ _ ⟨g, ⟨u, ⟨τ, a, m⟩, t⟩, rfl⟩, norm_zero] at this
      refine this.congr fun j => congrArg norm (Eq.trans ?_ (q _ Q).symm)
      exact congrArg (eval · Q) (funext fun i => by simp [mul_apply, minpoly_eq_of_monic_irreducible, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le])) (σ.symm z) ((map_ne_zero _).2 z0))
    rw [q, map_zero, show 1 + (σ.symm z - 1) • D.exi_101 y + ((σ.symm z)⁻¹ - 1) • D.pm y = exists_bounded_conjugate_cocharacter (-I • D.complex_structure_intertwine y) (σ.symm z) by
      rw [exists_bounded_conjugate_cocharacter, IsHypersurfacePresentation.exi_101, IsHypersurfacePresentation.pm, smul_pow, neg_sq, I_sq]; module, conjugate_cocharacter_mul i] at this
    rw [← e, e1, ← σ.apply_symm_apply z, ← map_minpoly_matrix σ.toRingHom, ← show _ = exists_bounded_conjugate_cocharacter (Matrix.map _ σ) (σ _) from map_conjugate_cocharacter σ.toRingHom,
      ← Matrix.map_mul]
    exact this
end finite_scale_index.E7
