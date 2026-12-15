import P.MemOfCoordinateExtension_M19994
import P.IntegralBaseOfPositiveLevel_M95768
import P.CoordinateMapMulVec_M48485
import P.AevalPreservesCongruence_M95820

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.PlaneCurveParametrizationData
open Matrix Complex finite_scale_index.L finite_scale_index.ClosedProjectiveEmbedding W Ab Filter Topology PadicInt
open IntegralExtensions.M hiding map_matrix_ad map_matrix_mul_vec_1
open SiegelGeometry (upper_half_plane_relation exists_derivation_over_algebraic_extension complex_of_rooted_direction_system)
open IntegralExtensions (InvariantTensorStabilizer CompatibleLevelCorrespondences matrix_condition_quadratic_update)
open E (Equ_100)
open fib_100.coordinate_neighborhood (commute_or_bounded_common_multiple map_common_multiple)

variable {n g l : ℕ} [hl : Fact l.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
abbrev ideal_tuple_condition (G X : Matrix ι ι ℚ_[l]) : Prop := Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (G ^ l ^ k - 1)) atTop (𝓝 X)
theorem analytic_at_of_local_condition (k : ℕ) : (l : ℚ_[l]) ^ k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hl.out.ne_zero)
theorem tendsto_inv_pow_at_top_zero : Tendsto (fun k : ℕ => ((l : ℝ) ^ k)⁻¹) atTop (𝓝 0) :=
  (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hl.out.one_lt)).inv_tendsto_atTop
theorem tendsto_one_of_scaled_convergence {f : ℕ → Matrix ι ι ℚ_[l]} {X} (h : Tendsto (fun k : ℕ => ((l : ℚ_[l]) ^ k)⁻¹ • (f k - 1)) atTop (𝓝 X)) :
    Tendsto f atTop (𝓝 1) := by
  simpa only [smul_inv_smul₀ (analytic_at_of_local_condition _), sub_add_cancel, zero_smul, zero_add] using
    ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (l : ℚ_[l])) Padic.norm_p_lt_one).smul h).add_const 1
theorem matrix_abs_value_polynomial_direction {G X : transform_compatible n ℚ_[l]} {b Λ : Matrix ι ι ℚ_[l]} (p : ideal_tuple_condition G X) (q : ideal_tuple_condition b Λ) (r : complex_coordinate_condition n ℚ_[l] →ₗ[ℚ_[l]] Matrix ι ι ℚ_[l])
    {W : WeightedIrreducibilityBounds n ℚ_[l]} (k : ∀ x ∈ W, G *ᵥ x ∈ W ∧ b * r x = r (G *ᵥ x) * b) : ∀ x ∈ W, Λ * r x - r x * Λ = r (X *ᵥ x) := fun x m => by
  have e : ∀ j, G ^ j *ᵥ x ∈ W ∧ b ^ j * r x = r (G ^ j *ᵥ x) * b ^ j := fun j => by
    induction j with
    | zero => simpa using m
    | succ j h =>
      rw [pow_succ', pow_succ', ← mulVec_mulVec]
      exact ⟨(k _ h.1).1, by rw [mul_assoc, h.2, ← mul_assoc, (k _ h.1).2, mul_assoc]⟩
  refine (tendsto_nhds_unique ((q.mul_const _).sub (q.const_mul _)) (((((r ∘ₗ (mulVecBilin ℚ_[l] ℚ_[l]).flip x
    ).continuous_of_finiteDimensional.tendsto X).comp p).mul (tendsto_one_of_scaled_convergence q)).congr fun j => ?_)).trans (mul_one _)
  change r (_ *ᵥ x) * _ = _
  rw [smul_mulVec, sub_mulVec, one_mulVec, map_smul, map_sub, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← smul_sub, sub_mul,
    ← (e _).2]
  congr 1; noncomm_ring

variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} {τ : SiegelGeometry.WittCoordinateLift g} {σ : InvariantTensorStabilizer} {a : transform_compatible D.n ℤ_[l]}
  {b : upper_half_plane_relation g ℤ_[l]} {k : Equ_100} (P : PadicComplexValuation l)
theorem exists_primitive_root_and_splitting {G : transform_compatible D.n ℚ_[l]} {b Λ : upper_half_plane_relation g ℚ_[l]} {x} (p : ideal_tuple_condition G (ad D.L _ x)) (q : ideal_tuple_condition b Λ) (k : ∀ z ∈ exists_uniform_bound_of_small_sq_integral U, G.map P.j *ᵥ z ∈ exists_uniform_bound_of_small_sq_integral U ∧
    b.map P.j * matrix_lattice_of_coprime_level ρ ℂ z = matrix_lattice_of_coprime_level ρ ℂ (G.map P.j *ᵥ z) * b.map P.j) :
    ∀ z ∈ exists_uniform_bound_of_small_sq_integral U, Λ.map P.j * matrix_lattice_of_coprime_level ρ ℂ z - matrix_lattice_of_coprime_level ρ ℂ z * Λ.map P.j = matrix_lattice_of_coprime_level ρ ℂ (ad D.L ℂ (P.j ∘ x) *ᵥ z) :=
  mapped_action_on_span P.j fun z m => matrix_abs_value_polynomial_direction p q (matrix_lattice_of_coprime_level ρ _) (W := exists_simple_lie_algebra_realization P.j (exists_uniform_bound_of_small_sq_integral U)) (fun z m => ⟨mem_comap_of_comp_eq (map_matrix_mul_vec_1 _ _ _) (k _ m).1,
    Matrix.map_injective P.j.injective (by
      simp only [Matrix.map_mul, map_matrix_lattice, map_matrix_mul_vec_1]; exact (k _ m).2)⟩) _ (mem_comap_of_comp_eq (comp_rat_cast_eq _ z) (base_change_mem_complex_lie m))
theorem adjoin_image_of_compatible_maps {u : ℕ → transform_compatible D.n ℤ} (r : ∀ j, pow_100 j a = sum_mul_vec_smul _ (u (l ^ j))) : TwoPointTestFunction u (matrix_condition_quadratic_update a) :=
  fun j => (norm_bound_iff_reduction_eq (b := residue_factors_through_zmod _)).2 ((r j).trans (integral_matrix_residue_bound _).symm)
theorem bracket_quadratic_form_le : matrix_condition_quadratic_update (1 : transform_compatible n ℤ_[l]) = 1 := Matrix.map_one _ rfl rfl
theorem exists_adjoint_update (eta_100 : polynomial_relation_condition_18) (m : CompatibleLevelCorrespondences C σ y y a) (s : σ ∈ BoundedAnalyticChart k) (o : pow_100 2 a = pow_100 2 1) : ∃ x, ideal_tuple_condition (matrix_condition_quadratic_update a) (ad D.L _ x) ∧
    matrix_condition_quadratic_update a ∈ Algebra.adjoin ℚ_[l] {ad D.L _ x} ∧ P.j ∘ x ∈ lie_residual_commutes C k y P := by
  obtain ⟨A, h⟩ := (eta_100 l _ P.j).1 (matrix_condition_quadratic_update a) (bracket_quadratic_form_le (n := D.n) (l := l) ▸ norm_bound_iff_reduction_eq.2 o)
  obtain ⟨h1, -, h2⟩ := (eta_100 l _ P.j).2.1 _ _ h
  obtain ⟨x, rfl⟩ := exists_ad_eq_of_derivation D.mem fun x => (matrix_abs_value_polynomial_direction h2 h2 (matrix_to_derivation_polynomial D.L _) (W := ⊤)
    (fun x _ => ⟨trivial, map_ad_intertwining Coe.ringHom (product_field_automorphism_of_compatible_levels m).2 x⟩) x trivial).symm
  obtain ⟨w, m, r⟩ := mk_iff.1 m
  exact ⟨x, h2, h1 ▸ Algebra.self_mem_adjoin_singleton _ _, Submodule.subset_span ⟨w, _, x, ⟨σ, s, m⟩, adjoin_image_of_compatible_maps r, h, rfl⟩⟩
variable (l) in
theorem deep (fin : has_prescribed_valuation_exponents.complex_family_condition) (i : C.GeneratedFunctionAlgebra k y) : ∃ E : Equ_100, FiniteDimensional ℚ E ∧ ∀ σ ∈ BoundedAnalyticChart E, ∀ a : transform_compatible D.n ℤ_[l], CompatibleLevelCorrespondences C σ y y a →
    pow_100 2 a = pow_100 2 1 := (fin D C k y i _ weighted_derivative_sequence).2.imp fun _ h => ⟨h.1, fun σ s _ m => m.elim fun w q =>
      (level_reduction_eq_of_congruence m q.1 weighted_derivative_sequence dvd_rfl (h.2 σ w s q.1)).trans ((map_one _).trans (map_one _).symm)⟩
theorem finite_evaluation_comparison (eta_100 : polynomial_relation_condition_18) : indexed_polynomial_row.exists_simple_lie_retract l C k y ≤ exists_simple_lie_algebra_realization P.j (Submodule.span ℂ
    {b | ∃ ω ∈ finite_scale_index.W.matrix_sequence_congruence D, ∃ a ∈ lie_residual_commutes C k y P, b = ω.map (Rat.castHom ℂ) *ᵥ a}) := Submodule.span_le.2 (by
  rintro _ ⟨ω, o, u, G, x, ⟨σ, s, m⟩, t, ⟨N, is_compatible_lie_extension, h⟩, rfl⟩
  refine Submodule.subset_span ⟨ω, o, _, ?_, (map_matrix_mul_vec_1 _ _ _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_ratCast P.j _))⟩
  obtain ⟨a, r⟩ := exists_compatible_padic_lift (p := l) m
  obtain rfl : G = matrix_condition_quadratic_update a := tendsto_nhds_unique t (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
    tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun k => (norm_sub_rev _ _).trans_le (adjoin_image_of_compatible_maps r k i j)) tendsto_inv_pow_at_top_zero))
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ M, CompatibleLevelCorrespondences C (σ ^ (M + 1)) y y (a ^ (M + 1)) := fun M => by
    induction M with
    | zero => rw [zero_add, pow_one, pow_one]; exact mk_iff.2 ⟨u, m, r⟩
    | succ M h => rw [pow_succ σ, pow_succ a]; exact compatible_correspondences_mul (mk_iff.2 ⟨u, m, r⟩) h
  have h_le_4971 : ∀ M, matrix_condition_quadratic_update (a ^ M) = matrix_condition_quadratic_update a ^ M := map_pow (Coe.ringHom (p := l)).mapMatrix a
  obtain ⟨j, e⟩ := (eventually_all.2 fun i => eventually_all.2 fun i' => (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_pi_nhds.1
    (tendsto_pi_nhds.1 (tendsto_one_of_scaled_convergence h) i) i')).eventually_le_const (inv_pos.2 (pow_pos (Nat.cast_pos.2 hl.out.pos) 2))).exists
  obtain ⟨M, leibniz_defect_le_1⟩ := Nat.exists_eq_add_one.2 (Nat.mul_pos is_compatible_lie_extension (weighted_derivative_sequence (p := l) (j := j)))
  obtain ⟨z, map_zeta_ratio_inv_action, -, determinant_product_equations_of_fintype⟩ := exists_adjoint_update P eta_100 (exists_uniform_valuation_bound_of_is_algebraic M) (pow_mem (show σ ∈ BoundedAnalyticChart k from s) _) (norm_bound_iff_reduction_eq.1 (by rwa [h_le_4971, bracket_quadratic_form_le, ← leibniz_defect_le_1]))
  obtain rfl : z = (l : ℚ_[l]) ^ j • x := ad_injective_1 D.mem ((tendsto_nhds_unique map_zeta_ratio_inv_action (((h.comp (tendsto_add_atTop_nat j)).const_smul
    ((l : ℚ_[l]) ^ j)).congr fun i => by
      rw [Function.comp, h_le_4971, ← leibniz_defect_le_1, ← pow_mul, smul_smul, pow_add, pow_add, _root_.mul_inv_rev, mul_inv_cancel_left₀ (analytic_at_of_local_condition j),
        mul_comm (l ^ i), mul_assoc])).trans (ad_smul_of_comm_ring _ _).symm)
  exact ((exists_simple_lie_algebra_realization P.j _).smul_mem_iff (x := x) (analytic_at_of_local_condition j)).1 (mem_comap_of_comp_eq rfl determinant_product_equations_of_fintype))
open MvPolynomial in
theorem exc_101 {S : DerivationEmbeddingInvariance} (eta_100 : polynomial_relation_condition_18) (pl : valuation_conditions_comap_iff) (fin : has_prescribed_valuation_exponents.complex_family_condition) (ht : MatrixReduction.even_theta_valuation_condition_2 S) (i : (S.C D).GeneratedFunctionAlgebra k y) :
    ∀ W ≤ exists_uniform_bound_of_small_sq_integral (D.aev_100 (D.subobject_of_weighted_submodule y)), (∀ a ∈ lie_residual_commutes (S.C D) k y P, ∀ w ∈ W, ad D.L ℂ a *ᵥ w ∈ W) → ∀ t : InvariantTensorStabilizer, ∃ s : List (transform_compatible D.n ℂ),
      (∀ A ∈ s, ∃ Z ∈ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule y), ad D.L ℂ Z ^ 3 = 0 ∧ A = D.e2 Z) ∧
        ∀ w, t ∘ w ∈ W → t ∘ ((s.prod * corrected_block_apply D.L (block_mem_lie_algebra_iff y) * s.prod⁻¹) *ᵥ w) ∈ W := fun W le st t => by
  obtain ⟨E, even_coordinate_form, dp⟩ := deep l fin i
  have := i.2.1
  obtain ⟨v, wed_100⟩ := (pl l).2 P t.symm
  obtain ⟨s, Z, G, map_zeta_ratio_inv_action, rfl, determinant_product_equations_of_fintype⟩ := ht D y (k ⊔ E) ⟨i.1, inferInstance, le_sup_left (a := k) i.2.2.1,
    fun a b => le_sup_left (a := k) (i.2.2.2 a b)⟩ l v
  refine ⟨_, List.forall_mem_ofFn_iff.2 fun j => ⟨Z j, Submodule.span_le.2 (Set.image_subset_iff.2 fun _ => block_mem_of_residue.2) (map_zeta_ratio_inv_action j).1,
    (map_zeta_ratio_inv_action j).2, rfl⟩, fun w m => ?_⟩
  generalize (List.ofFn fun i => D.e2 (Z i)).prod = G at *
  obtain ⟨f, e⟩ := LinearMap.exists_extend (LinearMap.id (R := ℚ) (M := D.aev_100 (D.subobject_of_weighted_submodule y)))
  let A := LinearMap.toMatrix' ((D.aev_100 (D.subobject_of_weighted_submodule y)).subtype ∘ₗ f)
  have A1 : ∀ x, A *ᵥ x = f x := fun x => LinearMap.toMatrix'_mulVec _ x
  have A2 : A.map (Rat.castHom ℂ) *ᵥ w = w := linear_map_mem_of_span (W := LinearMap.eqLocus (mulVecLin _) .id) (fun x p => by
    change A.map _ *ᵥ _ = block_mem_lie_algebra_iff _
    rw [complex_coordinates_of_rat]
    exact (map_matrix_mul_vec_1 (Rat.castHom ℂ) A x).symm.trans (congrArg _ ((A1 x).trans (congrArg Subtype.val (LinearMap.congr_fun e ⟨x, p⟩)))))
      (auxiliary_polynomial_substitution_1 t.symm w ▸ comp_aut_mem t.symm (le m))
  have k : ∀ z : ℂ, z ≠ 0 → (G * (1 + (z - 1) • D.exi_101 y + (z⁻¹ - 1) • D.pm y) * G⁻¹) *ᵥ w ∈ exists_simple_lie_algebra_realization (t : ℂ →+* ℂ) W := fun z z0 =>
    (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ p => by
      have ev : ∀ M : transform_compatible D.n ℂ, φ (M *ᵥ w) = ∑ q : Fin D.n × Fin D.n, φ (Pi.single q.1 1) * w q.2 * M q.1 q.2 := fun M => by
        rw [pi_eq_sum_univ' (M *ᵥ w), map_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, smul_eq_mul, mulVec, dotProduct, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      have eval_sum_eq_zero_map : ∀ M : transform_compatible D.n ℂ, eval (fun q => (M * A.map (Rat.castHom ℂ)) q.1 q.2)
          (∑ q : Fin D.n × Fin D.n, MvPolynomial.C (φ (Pi.single q.1 1) * w q.2) * X q) = φ (M *ᵥ w) := fun M => by
        simp only [map_sum, eval_mul, eval_C, eval_X]
        rw [← ev, ← mulVec_mulVec, A2]
      refine (eval_sum_eq_zero_map _).symm.trans (determinant_product_equations_of_fintype A _ (fun x => A1 x ▸ (f x).2) (fun σ u s mu => ?_) z z0)
      obtain ⟨a, r⟩ := exists_compatible_padic_lift (p := l) mu
      have map_tensor_action_1 := mk_iff.2 ⟨u, mu, r⟩
      obtain ⟨x, -, x1, deformed_anticommutator⟩ := exists_adjoint_update P eta_100 map_tensor_action_1 (k := k) (fun c p => s c (le_sup_left (a := k) p)) (dp σ (fun c p => s c (le_sup_right (a := k) p)) a map_tensor_action_1)
      have o : φ (((matrix_condition_quadratic_update a).map P.j).map t.symm *ᵥ w) = 0 := (Submodule.mem_dualAnnihilator φ).1 p _ (mem_comap_of_comp_eq
        ((map_matrix_mul_vec_1 _ _ _).trans (congrArg (· *ᵥ (t ∘ w)) (Matrix.ext fun _ _ => t.apply_symm_apply _))) (trace_span_of_paired_scalars (s := {ad D.L ℂ (P.j ∘ x)})
          (fun _ e => e ▸ st _ deformed_anticommutator) (mul_vec_mem_of_mem_adjoin P.j (fun _ e => e ▸ Algebra.subset_adjoin (map_matrix_ad _ x)) x1) _ m))
      refine squeeze_zero (fun _ => v.ν.nonneg _) (fun j => ?_) (mul_zero (∑ q : Fin D.n × Fin D.n, v.ν (φ (Pi.single q.1 1) * w q.2)) ▸
        (tendsto_inv_pow_at_top_zero (l := l)).const_mul _)
      rw [show (fun q : Fin D.n × Fin D.n => ((multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le (u (l ^ j)) * A) q.1 q.2 : ℂ)) = fun q => ((u (l ^ j)).map (Int.cast : ℤ → ℂ) *
        A.map (Rat.castHom ℂ)) q.1 q.2 from funext fun q => by simp [mul_apply, multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le], eval_sum_eq_zero_map, ← v.ν.map_neg, ← zero_sub, ← o, ← map_sub,
        ← sub_mulVec, ev, Finset.sum_mul]
      refine (v.ν.sum_le _ _).trans (Finset.sum_le_sum fun q _ => (map_mul v.ν _ _).trans_le (mul_le_mul_of_nonneg_left
        (.trans (le_of_eq ?_) (adjoin_image_of_compatible_maps r j q.1 q.2)) (v.ν.nonneg _)))
      rw [← wed_100, map_sub, map_sub, map_intCast, map_intCast]; rfl
  refine Set.mem_of_eq_of_mem (congrArg (t ∘ ·) ?_) ((exists_simple_lie_algebra_realization (t : ℂ →+* ℂ) W).smul_mem (2 / 3) (sub_mem (k 2⁻¹ (by simp)) (k 2 (by simp))))
  rw [← sub_mulVec, ← smul_mulVec, ← sub_mul, ← mul_sub, ← smul_mul_assoc, ← mul_smul_comm, hypersurface_evaluation_eq, pm_eq_coordinate_eval, algebra_transform_2, algebra_transform_1]
  congr 3
  module

omit hl in
theorem scalar_of_preserves_annihilator {c : upper_half_plane_relation g ℂ} (h : ∀ A : upper_half_plane_relation g ℚ, SiegelGeometry.PlaceSpecialization A → Commute ((Rat.castHom ℂ).mapMatrix A) c) : ∃ r : ℂ, c = r • 1 := by
  have k : ∀ S : upper_half_plane_relation g ℚ, Sᵀ = S → Commute ((Rat.castHom ℂ).mapMatrix S) c := fun S e => by
    have := ((h (S * J _ ℚ) (by rw [SiegelGeometry.PlaceSpecialization, transpose_mul, e, J_transpose]; noncomm_ring)).mul_left (h _ fib_100.coordinate_neighborhood.symplectic_mul_transpose_eq_neg)).neg_left
    rwa [← map_mul, ← map_neg, mul_assoc, J_squared, mul_neg, neg_neg, mul_one] at this
  obtain ⟨r, e⟩ := mem_range_scalar_of_commute_single (M := c) fun i j d => by
    have := (k _ (transpose_single i i 1)).mul_left (k (single i j 1 + single j i 1) (by
      rw [transpose_add, transpose_single, transpose_single, add_comm]))
    rwa [← map_mul, mul_add, single_mul_single_same, single_mul_single_of_ne _ _ _ _ d, add_zero, mul_one, RingHom.mapMatrix_apply,
      map_single, map_one] at this
  exact ⟨r, by rw [← e, smul_one_eq_diagonal, scalar_apply]⟩
variable {π : SiegelGeometry.WittCoordinateLift g → complex_coordinate_condition D.n ℝ} (s : fib_100.hypersurface_coordinate_condition D ρ π)
include s
open fib_100 fib_100.int_102 in
theorem exists_different_witness (hk : siegel_uniformization_of_galois_compatibility) (zero_free_polydisc_iff_ring_bifiltration : fib_100.ClosedProjectiveEmbedding) (sk : valuation_extension_condition_9) (z : σ (C.ζ 3) = C.ζ 3) {v} (m : SiegelGeometry.GaloisLevelCompatibility σ τ τ v) (c : SiegelGeometry.congruent_at_prime 3 (v 3) 1)
    (hb : ∀ j, weierstrass_invariants_and_torsion_mem j b = SiegelGeometry.finite_place_chordal_distance_properties.pow_100 _ (v (l ^ j))) : ∃ a : transform_compatible D.n ℤ_[l], CompatibleLevelCorrespondences C σ (π τ) (π τ) a ∧
      ∀ x, b.map (automorphy_factor_norm_bounds P) * matrix_lattice_of_coprime_level ρ ℂ x = matrix_lattice_of_coprime_level ρ ℂ (a.map (automorphy_factor_norm_bounds P) *ᵥ x) * b.map (automorphy_factor_norm_bounds P) := by
  obtain ⟨T, t1, t2⟩ := sk g D ρ π s
  obtain ⟨w, monodromy_sup, hw⟩ := t2 σ τ τ v m c
  obtain ⟨y', u, mu, triple_sub_one_mul_eq_zero⟩ := (C.ex 3 σ three_pos dvd_rfl z).1 _ (T.wf _ _ _ _ monodromy_sup).1
  have o : ∀ x : complex_coordinate_condition D.n ℝ, exists_positive_trace_ratio (1 : transform_compatible D.n ℚ) *ᵥ x = x := fun x => by rw [trace_ratio_one, one_mulVec]
  obtain ⟨β, evr_100, blm_100, def_100, -⟩ := hk D D (graded_matrix_ring C) T σ 1 _ y' (π τ) u w (zero_free_polydisc_iff_ring_bifiltration g D ρ π s T t1 D C) ⟨by simp, rfl, fun x => by simp,
    fun x p => Set.mem_of_eq_of_mem (o x) p⟩ mu (by rwa [o])
  obtain ⟨u', p, -⟩ := (local_matrix_mul_vec_mem D (graded_matrix_ring C) _ _ _ _ mu).1
  obtain ⟨w', q, -⟩ := (local_matrix_mul_vec_mem D T _ _ _ _ monodromy_sup).1
  have eventually_one_le_weighted_norm_sq : representation_sequence_condition u := fun N N' a b => (p.cyclotomic_exponents_compatible N N' a b).1
  have bounded_weighted_family_estimate : representation_sequence_condition w := fun N N' a b => (q.cyclotomic_exponents_compatible N N' a b).1
  have valuation_int_eq_one_of_not_dvd_1 : rational_matrix_bound_base u * rational_matrix_bound_base u' = 1 := (surjective_intertwiner_comp_automorphism _ _).symm.trans ((map_ad_mul_transform fun N a => (p.inv N a).2).trans assemble_one_eq_one)
  have differential_subsystem_condition : rational_matrix_bound_base w * rational_matrix_bound_base w' = 1 := (surjective_intertwiner_comp_automorphism _ _).symm.trans ((map_ad_mul_transform fun N a => (q.inv N a).2).trans assemble_one_eq_one)
  rw [scaled_compatibility_iff_intertwines eventually_one_le_weighted_norm_sq bounded_weighted_family_estimate, fib_100.map_rat_matrix_one, mul_one] at blm_100
  obtain ⟨β', i, i'⟩ := exists_inverse_with_denominator_1 evr_100.1 evr_100.2.1
  obtain ⟨B, rfl⟩ := exists_integral_matrix_lift (β := β) (bounded_weighted_family_estimate.mul fun N N' a b => (p.cyclotomic_exponents_compatible N N' a b).2) (by rw [surjective_intertwiner_comp_automorphism, blm_100, mul_assoc, valuation_int_eq_one_of_not_dvd_1, mul_one])
  obtain ⟨B', rfl⟩ := exists_integral_matrix_lift (β := β') (eventually_one_le_weighted_norm_sq.mul fun N N' a b => (q.cyclotomic_exponents_compatible N N' a b).2) (by
    rw [surjective_intertwiner_comp_automorphism, ← mul_one (fib_100.map_mod_principal β'), ← differential_subsystem_condition, blm_100, ← mul_assoc, ← mul_assoc, ← fib_100.map_mod_principal_mul, i', fib_100.map_rat_matrix_one, one_mul])
  have gg : B * B' = 1 := representation_ext ((coordinate_map_mul_vec _ _).trans (i.trans (Matrix.map_one _ Int.cast_zero Int.cast_one).symm))
  have cg := (conjugate_period_lattice_iff_local ((representation_sequence_condition.const B).mul eventually_one_le_weighted_norm_sq) bounded_weighted_family_estimate).2 (by rw [surjective_intertwiner_comp_automorphism, parabolic_lie_automorphism_transform, blm_100])
  have ac : arithmeticAction_1 ⟨B, B', gg, mul_eq_one_comm.1 gg⟩ = (exists_positive_trace_ratio (pairing_condition_of_abs_det_le B)).mulVec := funext fun x => congrArg (· *ᵥ x)
    (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm)
  have mk := ((local_matrix_mul_vec_mem D (graded_matrix_ring C) _ _ _ _ mu).2.2.1 ⟨B, B', gg, mul_eq_one_comm.1 gg⟩ (((canonical_heights D 3).1 _).2 ⟨⟨fun x => representation_ext (by
    rw [coordinate_map_mul_vec, coordinate_map_mul_vec, map_ad_int_rat, map_ad_int_rat, int_mul_vec_cast_rat]; exact evr_100.2.2.1 _), ac ▸ (commute_local_parameter_pow D D _ evr_100).1⟩, conjugate_period_lattice_trans (is_symm_congr
      (by simpa only [mul_one] using congruent_mul_left B triple_sub_one_mul_eq_zero))
      (conjugate_period_lattice_trans (cg 3 three_pos) (T.wf _ _ _ _ monodromy_sup).2.2.1)⟩)).1
  rw [ac, ← def_100] at mk
  obtain ⟨a, r⟩ := exists_compatible_padic_lift (p := l) (C := C) mk
  refine ⟨a, mk_iff.2 ⟨_, mk, r⟩, fun x => ?_⟩
  obtain ⟨E, e1, e2⟩ := exists_kernel_vector_or_bounded_multiplier (U := ⊤) (ρ := ρ) (m := 1) fun a _ => ((s.2.2.1 _).1 ⟨a, rfl⟩).imp fun _ e => by rw [e, Nat.cast_one, one_smul]
  simp only [Nat.cast_one, one_smul] at e1 e2
  have sum_vanishes_iff_on_uniqueness_sets : ∀ x : complex_coordinate_condition D.n ℂ, x ∈ exists_uniform_bound_of_small_sq_integral ⊤ := fun x => mem_cell_iff_scaled_bounds.2 fun _ => trivial
  rw [← e2 _ (sum_vanishes_iff_on_uniqueness_sets _), ← e2 _ (sum_vanishes_iff_on_uniqueness_sets _)]
  refine (polynomial_embedding_mem (W := LinearMap.eqLocus (LinearMap.mulLeft ℂ (b.map (automorphy_factor_norm_bounds P)) ∘ₗ commute_or_bounded_common_multiple ℂ E) (LinearMap.mulRight ℂ (b.map (automorphy_factor_norm_bounds P)) ∘ₗ
    commute_or_bounded_common_multiple ℂ E ∘ₗ (a.map (automorphy_factor_norm_bounds P)).mulVecLin))).2 (fun x _ => ?_) (sum_vanishes_iff_on_uniqueness_sets x)
  have e : b * commute_or_bounded_common_multiple _ E (is_integrally_closed_mv_polynomial_fin _ x) = commute_or_bounded_common_multiple _ E (a *ᵥ is_integrally_closed_mv_polynomial_fin _ x) * b := weierstrass_data_injective fun j => by
    have := SiegelGeometry.finite_place_chordal_distance_properties.congruent_iff_reduction_eq_1.1 (hw _ (weighted_derivative_sequence (p := l) (j := j)) x _ _ (e1 _ trivial) (e1 _ trivial))
    have r₀ : ∀ x, weierstrass_invariants_and_torsion_mem j (commute_or_bounded_common_multiple _ E x) = commute_or_bounded_common_multiple _ E (toZModPow (p := l) j ∘ x) := fun x => map_common_multiple _ x
    have r' : ∀ x, SiegelGeometry.finite_place_chordal_distance_properties.pow_100 (l ^ j) (commute_or_bounded_common_multiple _ E x) = commute_or_bounded_common_multiple _ E (is_integrally_closed_mv_polynomial_fin _ x) := fun x => map_common_multiple _ x
    simp only [map_mul, r₀, r', hb, map_integer_coordinates] at this ⊢
    rwa [Ab.dist_le_of_rare_residue_error ((r j).trans (local_conjugacy_of_period_lattice.1 (cg _ weighted_derivative_sequence)))]
  change b.map (automorphy_factor_norm_bounds P) * commute_or_bounded_common_multiple ℂ E _ = commute_or_bounded_common_multiple ℂ E (_ *ᵥ _) * b.map (automorphy_factor_norm_bounds P)
  rw [automorphy_factor_comp, ← map_integer_coordinates (automorphy_factor_norm_bounds P), ← map_common_multiple, ← map_common_multiple, ← Matrix.map_mul, ← Matrix.map_mul, e]
omit hl in
theorem rational_descent_of_invariant_bounds (pair_eq_code_of_equality : ∀ c : ℂ, (∀ σ : InvariantTensorStabilizer, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (h : τ ∈ SiegelGeometry.exi_130 g) {N : Submodule ℂ (upper_half_plane_relation g ℂ)}
    (n1 : 1 ∈ N) (power_growth_estimate_of_le_pow : ∀ a ∈ N, ∀ b ∈ N, a * b - b * a ∈ N) (polynomial_bound_by_sixth_power : ∀ t : InvariantTensorStabilizer, ∀ a ∈ N, a.map t ∈ N) (eight_mul_sq_le_add_three_cube : (complex_of_rooted_direction_system τ).map ofReal ∈ N)
    {Λ : upper_half_plane_relation g ℂ} {x} (m : x ∈ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule (π τ))) (e : ∀ z ∈ exists_uniform_bound_of_small_sq_integral ⊤, Λ * matrix_lattice_of_coprime_level ρ ℂ z - matrix_lattice_of_coprime_level ρ ℂ z * Λ = matrix_lattice_of_coprime_level ρ ℂ (ad D.L ℂ x *ᵥ z)) : Λ ∈ N := by
  have sum_vanishes_iff_on_uniqueness_sets : ∀ x : complex_coordinate_condition D.n ℂ, x ∈ exists_uniform_bound_of_small_sq_integral ⊤ := fun x => mem_cell_iff_scaled_bounds.2 fun _ => trivial
  have hom := fun x z => level_matrix_product (U := ⊤) (fun x _ z _ => s.2.2.2.1 x z) x (sum_vanishes_iff_on_uniqueness_sets x) z (sum_vanishes_iff_on_uniqueness_sets z)
  obtain ⟨r, p⟩ := scalar_of_preserves_annihilator (c := Λ - matrix_lattice_of_coprime_level ρ ℂ x) fun A p => by
    obtain ⟨z, rfl⟩ := (s.2.1 A).1 p
    rw [RingHom.mapMatrix_apply, show (ρ z).map (Rat.castHom ℂ) = _ from (matrix_extension_rat_cast ρ ℂ z).symm]
    change _ * (_ - _) = (_ - _) * _
    linear_combination (norm := noncomm_ring) -((e _ (sum_vanishes_iff_on_uniqueness_sets fun i => z i)).trans (hom _ _))
  rw [eq_add_of_sub_eq p]
  refine add_mem (N.smul_mem r n1) (linear_map_mem_of_span (W := N.comap (matrix_lattice_of_coprime_level ρ ℂ)) (fun z p => complex_coordinates_of_rat z ▸ (sInf_le ⟨fun a p b q => ?_, block_mem_of_residue.1
    (bounded_generated_family_transfer pair_eq_code_of_equality (W := N.comap (matrix_lattice_of_coprime_level ρ ℂ)) (fun t w p =>
      Submodule.mem_comap.2 (Set.mem_of_eq_of_mem (map_matrix_lattice (t : ℂ →+* ℂ) ρ w).symm (polynomial_bound_by_sixth_power t _ p))) (fun q p => complex_coordinates_of_rat q ▸ base_change_mem_complex_lie p) ?_)⟩ :
        D.subobject_of_weighted_submodule (π τ) ≤ exists_simple_lie_algebra_realization (Rat.castHom ℂ) (N.comap (matrix_lattice_of_coprime_level ρ ℂ))) p) m)
  · exact mem_comap_of_comp_eq (map_commutator_expansion _ a b) (Submodule.mem_comap.2 (hom _ _ ▸ power_growth_estimate_of_le_pow _ p _ q))
  · refine (N.smul_mem_iff (two_ne_zero (α := ℂ))).1 (Set.mem_of_eq_of_mem ?_ eight_mul_sq_le_add_three_cube)
    rw [complex_matrix_lattice_eq_map_real, s.2.2.2.2.2 τ h]
    exact Matrix.ext fun _ _ => (ofReal_mul 2 _).symm

end finite_scale_index.BinaryPolynomial_1.PlaneCurveParametrizationData
