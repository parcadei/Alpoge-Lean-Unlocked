import P.IsTranscendenceBasisSumElim_M14667
import P.HomogeneousQuotientSpanEqIff_M98873

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.R
open Matrix Complex Module finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.E finite_scale_index.LT finite_scale_index.E.ArithmeticCoordinates_2
open polynomial_differentiation_condition_1 (com_124)

theorem exists_transcendence_basis_of_valuations {ι M : Type} [Fintype ι] [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M] (φ : (ι → ℚ) →ₗ[ℚ] End ℚ M)
    (h : ∀ c b, φ c (φ c b) = 0 → φ c b = 0) : ∃ c : ι → ℕ, (∀ i, c i ≤ finrank ℚ M) ∧
      ∀ a, (∀ b, φ a (φ (c ·) b) = φ (c ·) (φ a b)) → ∀ b, φ (c ·) b = 0 → φ a b = 0 := by
  classical
  have k : ∀ c, finrank ℚ (LinearMap.ker (φ c)) = (φ c).charpoly.natTrailingDegree := fun c => by
    have : ∀ (j : ℕ) b, (φ c ^ j) b = 0 → φ c b = 0 := fun j => Nat.rec (fun b (u : b = 0) => by rw [u, map_zero])
      (fun j ih b u => h c b (ih _ ((LinearMap.congr_fun (pow_succ _ j) b).symm.trans u))) j
    rw [← LinearMap.finrank_maxGenEigenspace_zero_eq, show (φ c).maxGenEigenspace 0 = LinearMap.ker (φ c) from Submodule.ext fun b => by
      simp only [End.mem_maxGenEigenspace, zero_smul, sub_zero]
      exact ⟨fun ⟨j, u⟩ => this j b u, fun u => ⟨1, u⟩⟩]
  obtain ⟨c, c1, c2⟩ : ∃ c : ι → ℕ, (∀ i, c i ≤ finrank ℚ M) ∧ φ.IsNilRegular (c ·) := by
    by_contra! z
    refine φ.polyCharpoly_coeff_nilRank_ne_zero (Pi.basisFun ℚ ι) (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _
      (fun _ => (Finset.range (finrank ℚ M + 1)).image Nat.cast) (fun i => ?_) fun x u => ?_)
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      exact Nat.lt_succ_of_le ((MvPolynomial.degreeOf_le_totalDegree _ i).trans ((φ.polyCharpoly_coeff_isHomogeneous _ _ _
        (Nat.add_sub_cancel' φ.nilRank_le_finrank)).totalDegree_le.trans (Nat.sub_le _ _)))
    · choose c c1 c2 using fun i => Finset.mem_image.1 (u i)
      obtain rfl := funext c2
      exact (φ.polyCharpoly_coeff_eval (Pi.basisFun ℚ ι) _ _).trans (not_not.1 (z c fun i =>
        Nat.le_of_lt_succ (Finset.mem_range.1 (c1 i))))
  refine ⟨c, c1, fun a u => ?_⟩
  generalize (fun i => (c i : ℚ)) = t at c2 u
  obtain ⟨g, g1⟩ := ((φ t).domRestrict (LinearMap.range (φ t))).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2
    fun ⟨_, b, rfl⟩ v => Subtype.ext (h t b v))
  obtain ⟨μ, m⟩ := (End.finite_hasEigenvalue (g.comp ((φ a).domRestrict _))).exists_notMem
  have e : ∀ b, b ∈ LinearMap.ker (φ (a - μ • t)) ↔ φ a b = μ • φ t b := fun b => by simp [sub_eq_zero]
  have l : LinearMap.ker (φ (a - μ • t)) ≤ LinearMap.ker (φ t) := fun b v => by_contra fun d => m
    (End.hasEigenvalue_of_hasEigenvector (x := ⟨_, b, rfl⟩) ⟨End.mem_eigenspace_iff.2 (show g (φ a (φ t b)) = _ by
      rw [u, (e b).1 v, map_smul, map_smul]; exact congrArg _ (LinearMap.congr_fun g1 ⟨_, b, rfl⟩)),
        fun z => d (congrArg Subtype.val z)⟩)
  refine fun b v => ((e b).1 ((Submodule.eq_of_le_of_finrank_le l ?_).ge v)).trans (by rw [v, smul_zero])
  rw [k, k, (φ.isNilRegular_iff_natTrailingDegree_charpoly_eq_nilRank t).1 c2]
  exact φ.nilRank_le_natTrailingDegree_charpoly _

variable {D : IsHypersurfacePresentation} {U V W 𝔱 : RootCorootAxioms D.n} {x y : complex_coordinate_condition D.n ℝ} {e : transform_compatible D.n ℂ}
theorem complexify_mem_iff {a : complex_coordinate_condition D.n ℚ} : rational_to_complex_linear D.n a ∈ exists_uniform_bound_of_small_sq_integral W ↔ a ∈ W := ⟨fun h => mem_residue_set_iff.1 (mem_real_span_of_rational_duals.2 fun φ => by
  rw [rational_coordinate_eq_block] at h; exact mem_cell_iff_scaled_bounds.1 h (φ.comp (reCLM.toLinearMap.restrictScalars ℚ))), ex_mem_closed_unit_ball⟩
theorem homogeneous_span_bound_of_nullstellensatz (h : x ∈ D.X) {a : complex_coordinate_condition D.n ℚ} (u : centralizes_rational_vector D x a) {z} (k : exists_integral_commutator_expansion D.L (rational_to_complex_linear D.n a) (exists_integral_commutator_expansion D.L (rational_to_complex_linear D.n a) z) = 0) :
    exists_integral_commutator_expansion D.L (rational_to_complex_linear D.n a) z = 0 := by
  rw [rational_coordinate_eq_block] at k ⊢
  exact (ad_kernel_stable (l := 0) (local_approximation_bound.mem_homogeneous_system h) u).2 k
theorem gen {ι : Type} [Fintype ι] (h : x ∈ D.X) {s : ι → complex_coordinate_condition D.n ℚ} (o : Submodule.span ℚ (Set.range s) = W) (k : ∀ a ∈ W, centralizes_rational_vector D x a) :
    ∃ c : ι → ℕ, (∀ i, c i ≤ D.n) ∧ ∀ t, t = ∑ i, (c i : ℚ) • s i → t ∈ W ∧ ∀ a ∈ W, ad D.L ℚ a *ᵥ t = 0 →
      ∀ b, ad D.L ℚ t *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := by
  have m : ∀ a, a ∈ W ↔ ∃ c : ι → ℚ, ∑ i, c i • s i = a := fun a => o ▸ Submodule.mem_span_range_iff_exists_fun ℚ
  obtain ⟨c, c1, c2⟩ := exists_transcendence_basis_of_valuations (toLin'.toLinearMap ∘ₗ matrix_to_derivation_polynomial D.L ℚ ∘ₗ Fintype.linearCombination ℚ s) fun c b
    (u : ad D.L ℚ (∑ i, c i • s i) *ᵥ ad D.L ℚ (∑ i, c i • s i) *ᵥ b = 0) => (complexify_mem_iff (W := ⊥)).1 (Set.mem_of_eq_of_mem
      ((complexify_ad_mul_vec_2 _ b).trans (homogeneous_span_bound_of_nullstellensatz h (k _ ((m _).2 ⟨c, rfl⟩)) (by rw [exists_integral_commutator_expansion, exists_integral_commutator_expansion, ← complexify_ad_mul_vec_2, ← complexify_ad_mul_vec_2, u, map_zero]))) (zero_mem (exists_uniform_bound_of_small_sq_integral ⊥)))
  refine ⟨c, by simpa using c1, fun t e => ⟨(m t).2 ⟨_, e.symm⟩, fun a u v => ?_⟩⟩
  obtain ⟨a, rfl⟩ := (m a).1 u
  subst e
  exact c2 a fun b => (exists_section_derivative_matrix (∑ i, a i • s i) (∑ i, (c i : ℚ) • s i) b).trans (by rw [v, ad_zero_2, zero_mulVec, zero_add]; rfl)
theorem derivation_space_le (h : U ≤ D.exists_common_valuation_denominator V) : V ≤ D.exists_common_valuation_denominator U := fun a u => mem_matrix_centralizer_iff.2 fun b v => by rw [ad_mul_vec_eq_neg_swap, mem_matrix_centralizer_iff.1 (h v) a u, neg_zero]
theorem exists_denominator_intersection (l : W ≤ V) (c : W ≤ D.exists_common_valuation_denominator W) : ∃ 𝔱, W ≤ 𝔱 ∧ 𝔱 ≤ V ∧ 𝔱 ≤ D.exists_common_valuation_denominator 𝔱 ∧ V ⊓ D.exists_common_valuation_denominator 𝔱 ≤ 𝔱 := by
  obtain ⟨𝔱, a, m⟩ := exists_maximal_ge_of_wellFoundedGT (fun A => A ≤ V ∧ A ≤ D.exists_common_valuation_denominator A) W ⟨l, c⟩
  refine ⟨𝔱, a, m.1.1, m.1.2, fun z u => ?_⟩
  have k := (Submodule.span_singleton_le_iff_mem z _).2 u.2
  exact m.2 (y := 𝔱 ⊔ .span ℚ {z}) ⟨sup_le m.1.1 ((Submodule.span_singleton_le_iff_mem z _).2 u.1), sup_le (derivation_space_le (sup_le m.1.2 k))
    (derivation_space_le (sup_le (derivation_space_le k) ((Submodule.span_singleton_le_iff_mem z _).2 (descends_to_subfield.mem_line_stabilizer_iff_adjoint_zero.2 (ad_mul_vec_self_1 z)))))⟩ le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))
theorem mem_complexification_mono (l : U ≤ V) : exists_uniform_bound_of_small_sq_integral U ≤ exists_uniform_bound_of_small_sq_integral V := linear_map_mem_of_span.2 fun _ u => ex_mem_closed_unit_ball (l u)
theorem orthogonal_iff_pairing_vanishes {z} : z ∈ exists_uniform_bound_of_small_sq_integral (D.exists_common_valuation_denominator W) ↔ ∀ t ∈ W, exists_integral_commutator_expansion D.L (rational_to_complex_linear D.n t) z = 0 := mem_cell_iff_scaled_bounds.trans ⟨fun k t u => funext fun i =>
  (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun ((ad_complexification_1 t ▸ linear_map_mul_vec φ _ z :).trans (mem_matrix_centralizer_iff.1 (k φ) t u)) i,
  fun k φ => mem_matrix_centralizer_iff.2 fun t u => by rw [← linear_map_mul_vec, ← ad_complexification_1, show _ *ᵥ z = 0 from k t u]; exact funext fun _ => φ.map_zero⟩
theorem matrix_reduction_of_auxiliary_bounds (h : x ∈ D.X) (m : x ∈ derivation_residue_set 𝔱) (h1 : ∀ t ∈ 𝔱, ∀ b ∈ W, ad D.L ℚ t *ᵥ b ∈ W) (h2 : 𝔱 ≤ D.exists_common_valuation_denominator 𝔱) (h3 : W ⊓ D.exists_common_valuation_denominator 𝔱 ≤ 𝔱) :
    OrthogonalParitySystem D.L (exists_uniform_bound_of_small_sq_integral W) (exists_uniform_bound_of_small_sq_integral 𝔱) :=
  ⟨fun t u => ⟨commutator_mem_of_ad_mem h1 t u, fun _ v => commutator_mem_scalar_extension (S := ⊥) (orthogonal_iff_pairing_vanishes.1 (mem_complexification_mono h2 v)) t u⟩, fun _ u k => mem_complexification_mono h3 (map_inf_eq_inf.ge
    ⟨u, orthogonal_iff_pairing_vanishes.2 fun t v => homogeneous_span_bound_of_nullstellensatz h (mem_centralizer_iff_ad_mul_vec_eq_zero.1 (rational_cast_mem_real_span (h2 v)) x m) (k _ (ex_mem_closed_unit_ball v))⟩)⟩
theorem orthogonal_system_of_normalizer (h : x ∈ D.X) (m : x ∈ derivation_residue_set 𝔱) (h2 : 𝔱 ≤ D.exists_common_valuation_denominator 𝔱) (h3 : ⊤ ⊓ D.exists_common_valuation_denominator 𝔱 ≤ 𝔱) : OrthogonalParitySystem D.L ⊤ (exists_uniform_bound_of_small_sq_integral 𝔱) :=
  (eq_top_iff.2 fun x _ => Top.U.top_coordinate_bound x : exists_uniform_bound_of_small_sq_integral (⊤ : RootCorootAxioms D.n) = ⊤) ▸ matrix_reduction_of_auxiliary_bounds h m (fun _ _ _ _ => trivial) h2 h3
theorem mem_span_complexified_matrices_1 {X : transform_compatible D.n ℂ} (h : X ∈ eval_two_relation_of_algebraic_coefficients D.L ℂ) : X ∈ Submodule.span ℂ (com_124 '' finite_scale_index.W.matrix_sequence_congruence D) := by
  let r := fun (K : Type) [Field K] => (⟨⟨fun v => of fun i j => v (finProdFinEquiv (i, j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩ :
    complex_coordinate_condition (D.n * D.n) K →ₗ[K] transform_compatible D.n K)
  obtain ⟨v, rfl⟩ : ∃ v, r ℂ v = X := ⟨fun k => X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2, Matrix.ext fun i j =>
    congrArg (fun p : _ × _ => X p.1 p.2) (finProdFinEquiv.symm_apply_apply (i, j))⟩
  refine (linear_map_mem_of_span (W := (eval_two_relation_of_algebraic_coefficients D.L ℚ).toSubmodule.comap (r ℚ)) (S := (Submodule.span ℂ (com_124 '' finite_scale_index.W.matrix_sequence_congruence D)).comap (r ℂ))).2
    (fun a u => Submodule.subset_span ⟨r ℚ a, chain_matrix_conditions_iff_descends.1 u, rfl⟩) (mem_cell_iff_scaled_bounds.2 fun φ => show (r ℂ v).map φ ∈ eval_two_relation_of_algebraic_coefficients D.L ℚ from ?_)
  generalize r ℂ v = X at h
  exact chain_matrix_conditions_iff_descends.2 fun a => Matrix.ext fun i j => by
    simpa only [ad_complexification_1, mul_apply, map_apply, map_sum, mul_comm (X _ _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm (φ _)]
      using congrArg φ (congrFun₂ (chain_matrix_conditions_iff_descends.1 h (rational_to_complex_linear D.n a)) i j)
theorem exi_112 (s : InvariantLieSubalgebra D.L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U))) (h : AuxiliaryHypotheses D.L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U)) e) : ∃ ε, AuxiliaryHypotheses D.L ⊤ ε ∧ ε * e = e ∧
    ε ∈ Submodule.span ℂ (com_124 '' finite_scale_index.W.matrix_sequence_congruence D) ∧ ∀ ω ∈ finite_scale_index.W.matrix_sequence_congruence D, ∃ z : ℂ, ε * com_124 ω = z • ε := by
  obtain ⟨T, -, t1, t2⟩ := s.top.exists_approx_of_decomposition_invariant
  obtain ⟨x, x1, deformed_anticommutator⟩ := h.ex
  obtain ⟨ε, u, d⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((t2 x trivial).trans_ne deformed_anticommutator)
  have f := (t1 ε).1 u
  have c : ε ∈ eval_two_relation_of_algebraic_coefficients D.L ℂ := chain_matrix_conditions_iff_descends.2 fun a => ext_iff_mulVec.2 fun b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]; exact f.commute_local_parameter_pow s.top (fun _ _ => trivial) b
  obtain ⟨z, k, -⟩ := h.exists_common_valuation_denominator s c fun a v => (Submodule.span_le (p := (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U)).comap ((mulVecBilin ℂ ℂ).flip a))).2
    (Set.image_subset_iff.2 fun _ w => complexified_image_mem_chart (chain_matrix_conditions_iff_descends.2 w) a v) (mem_span_complexified_matrices_1 c)
  have z0 : z ≠ 0 := fun q => d (by rw [← x1, mulVec_mulVec, k, q, zero_smul, zero_mulVec])
  refine ⟨ε, f, smul_right_injective _ z0 (show z • _ = z • e by rw [← mul_smul_comm, ← k, ← mul_assoc, f.id]), mem_span_complexified_matrices_1 c,
    fun ω w => (f.exists_common_valuation_denominator s.top (ω := com_124 ω) (special_dimension_map_mem (chain_matrix_conditions_iff_descends.2 w)) fun _ _ => trivial).imp fun _ => And.right⟩
theorem con_105 (h : x ∈ D.X) (m : x ∈ derivation_residue_set 𝔱) (σ : ℂ ≃+* ℂ) : σ ∘ (-I • block_mem_lie_algebra_iff x) ∈ exists_uniform_bound_of_small_sq_integral 𝔱 ∧ ∀ y, exists_integral_commutator_expansion D.L (σ ∘ (-I • block_mem_lie_algebra_iff x))
    (exists_integral_commutator_expansion D.L (σ ∘ (-I • block_mem_lie_algebra_iff x)) (exists_integral_commutator_expansion D.L (σ ∘ (-I • block_mem_lie_algebra_iff x)) y)) = exists_integral_commutator_expansion D.L (σ ∘ (-I • block_mem_lie_algebra_iff x)) y :=
  ⟨galois_comp_mem_root_set σ (Submodule.smul_mem _ _ (block_mem_of_residue m)), forall_of_comp_automorphism σ fun y => by
    simp only [exists_integral_commutator_expansion, ← comp_ad_mul_vec]
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', ad_smul_of_comm_ring, smul_pow, ad_cube_eq_neg (local_approximation_bound.mem_homogeneous_system h), smul_neg, ← neg_smul,
      show -(-I) ^ 3 = -I by rw [neg_pow, I_pow_three]; ring]⟩

theorem theta_valuation_of_matrix_condition (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (on : Sym_100.local_automorphism_compatibility_criterion) (S : DerivationEmbeddingInvariance) : number_field_valuation_of_ext S := fun X D U y ex => by
  have s := invariant_lie_subalgebra_of_reduction lie_normalizer_reduction_1 ex.1
  have key := fun e ε V x 𝔱 h_arg_2166 (h : AuxiliaryHypotheses D.L (exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U)) e) (h₀ : AuxiliaryHypotheses D.L ⊤ ε) (eval_product_coeff_relation : ε * e = e) (a : D.SmallRangeSequence V y)
    (o : ∀ a ∈ V, ∀ b ∈ map_aeval_eq_zero_of_ker_le D U, ad D.L ℚ a *ᵥ b ∈ map_aeval_eq_zero_of_ker_le D U) (w : x ∈ D.analytic_sequence_of_auxiliary_hypotheses V y) (m : x ∈ derivation_residue_set h_arg_2166) (l : h_arg_2166 ≤ 𝔱) (l' : h_arg_2166 ≤ V)
    (c1 : 𝔱 ≤ D.exists_common_valuation_denominator 𝔱) (c2 : ⊤ ⊓ D.exists_common_valuation_denominator 𝔱 ≤ 𝔱) (curve_point_vanishing_of_fiber_hypotheses : map_aeval_eq_zero_of_ker_le D U ⊓ D.exists_common_valuation_denominator h_arg_2166 ≤ h_arg_2166) =>
    conjugate_coordinate_bound X.lie.2.2.2.2.2.1 X.lie.2.2.1 s h h₀ eval_product_coeff_relation (orthogonal_system_of_normalizer w.1 (derivation_residue_set_le_iff.2 l m) c1 c2) (matrix_reduction_of_auxiliary_bounds w.1 m (fun t u => o t (l' u))
      (l.trans (derivation_space_le (l.trans c1))) curve_point_vanishing_of_fiber_hypotheses) (mem_complexification_mono l) (con_105 w.1 m) fun ι _ _ R r1 r2 add_le_mul_add_div => LinearMap.ext fun b =>
        have ho : analytic_image_condition D.L R (exists_uniform_bound_of_small_sq_integral V) := fun a u b _ => r2 a (commutator_mem_of_ad_mem o a u) b
        (h.exists_theta_mem_mul_with_smul_identity s b).elim fun c k => by
          rw [← r1, ← k.2, r1]
          exact compatible_level_operator_bound X count_le_succ_height_mul_pi polynomial_continuity_2 lie_normalizer_reduction_1 on ex (ex.2.1.trans (transform_subobject_le_lie a)) ho
            (CompatibleLevelOperators.move a w ho fun σ => (add_le_mul_add_div σ).imp fun _ u => ⟨u.1, fun b _ => u.2 b⟩) c k.1
  refine ⟨?_, fun e V x 𝔱 f a o w t c l => ?_⟩
  · have n := lie_compatible_chart ex.1.1
    have a := small_range_sequence_of_admissible n
    obtain ⟨x, w, cm⟩ := closure_nonempty_iff.1 ⟨y, (polynomial_continuity_condition_holds_1 D).2.2 _ y a⟩
    obtain ⟨h_arg_2166, a1, a2, a3, le_one_sub_inv_mul⟩ := exists_denominator_intersection (transform_subobject_le_lie ⟨w.1, a.2.1, sub_add_cancel x y ▸ add_mem w.2 a.2.2⟩) fun z v =>
      mem_matrix_centralizer_iff.2 fun b u => cm.2.le (Submodule.subset_span ⟨b, u, z, v, rfl⟩)
    obtain ⟨𝔱, evr_100, -, def_100, par_102⟩ := exists_denominator_intersection le_top a3
    have m := derivation_residue_set_le_iff.2 a1 (small_range_sequence_of_det w.1).2.2
    obtain ⟨k, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (map_aeval_eq_zero_of_ker_le D U ⊓ h_arg_2166))
    obtain ⟨c, -, hc⟩ := gen w.1 hg fun b u => mem_centralizer_iff_ad_mul_vec_eq_zero.1 (rational_cast_mem_real_span (a3 u.2)) x m
    obtain ⟨c1, c2⟩ := hc _ rfl
    obtain ⟨T, -, t1, t2⟩ := s.exists_approx_of_decomposition_invariant
    refine ⟨_, c1.1, fun b u => self_product_le_sup n (mem_centralizer_bot_iff.2 fun d v => complexify_mem_iff.1 ?_)⟩
    rw [complexify_ad_mul_vec_2, ← t2 _ (ex_mem_closed_unit_ball v), mulVec_sum]
    refine sum_mem fun e f => ?_
    replace f := (t1 e).1 f
    obtain ⟨ε, e1, e2, -⟩ := exi_112 s f
    obtain ⟨_, ⟨p, rfl⟩, q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := Submodule.mem_sup.1 ((key e ε _ x 𝔱 h_arg_2166 f e1 e2 a (fun _ => mem_centralizer_bot_iff.1) w m evr_100 a2 def_100 par_102
      fun z v => le_one_sub_inv_mul ⟨mem_centralizer_bot_iff.2 (n.2.1 z v.1), v.2⟩).1 (rational_to_complex_linear D.n b) fun t v v' => commutator_mem_scalar_extension (S := ⊥) (fun z k => (complexify_ad_mul_vec_2 z b).symm.trans (by
        rw [c2 z k (mem_matrix_centralizer_iff.1 (a3 c1.2) z k.2) b u, map_zero])) t (map_inf_eq_inf.ge ⟨v' ▸ f.le t, v⟩))
    rw [← definable_formula_exists_arrays, ad_add_3, add_mulVec, ad_mul_vec_eq_neg_swap q, show ad D.L ℂ (e *ᵥ rational_to_complex_linear D.n d) *ᵥ q = 0 from (Submodule.mem_iInf _).1
      ((Submodule.mem_iInf _).1 bracket_quadratic_form_le _) ⟨_, rfl⟩, neg_zero, add_zero]
    exact s.sub _ (f.le _) _ (f.le _)
  · obtain ⟨ε, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := exi_112 s (matrix_condition_iff_auxiliary.1 f)
    obtain ⟨-, shifted_commutator_sandwich_eq_zero, σ, ν, mul_106⟩ := key e ε V x 𝔱 𝔱 (matrix_condition_iff_auxiliary.1 f) e1 e2 a o w t.2.2 le_rfl l c.ge (inf_le_right.trans c.le)
      (inf_le_right.trans c.le)
    exact ⟨shifted_commutator_sandwich_eq_zero, ε, σ, _, ν, e1.id, e2, spe_100, finite_prime_condition_of_max_valuation_diff, rfl, mul_106⟩

end finite_scale_index.indexed_polynomial_row.R
