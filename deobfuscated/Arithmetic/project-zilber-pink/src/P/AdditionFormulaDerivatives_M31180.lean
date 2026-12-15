import P.TendstoOfFlatValuationTransfer_M17183
import P.TendstoInvPowAtTopZero_M58126
import P.TendstoOfFlatValuationTransfer_M53612

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.BinaryPolynomial_1.A
open Matrix Finset Filter Topology finite_scale_index.has_prescribed_valuation_exponents finite_scale_index.L Polynomial Complex
open RankedValueSpace (root_coordinate_condition_2 root_datum_compatible)
open RankedValueSpace.H (polynomial_relation_of_integral quadratic_form_eq_neg_trace)
open multivariate_polynomial_analytic_hypothesis (Pad_200 Eqv)

variable {n : ℕ} {U : RootCorootAxioms n}
theorem mul_vec_mem_of_span (σ : InvariantTensorStabilizer) {v : complex_coordinate_condition n ℂ} (h : v ∈ exists_uniform_bound_of_small_sq_integral U) : σ ∘ v ∈ exists_uniform_bound_of_small_sq_integral U := mem_cell_iff_scaled_bounds.2 fun φ => mem_cell_iff_scaled_bounds.1 h (φ ∘ₗ (exists_ring_realization_of_stabilizer σ).toLinearMap)
theorem block_mem_of_residue {x : complex_coordinate_condition n ℝ} : block_mem_lie_algebra_iff x ∈ exists_uniform_bound_of_small_sq_integral U ↔ x ∈ derivation_residue_set U := ⟨fun h => mem_real_span_of_rational_duals.2 fun φ => mem_cell_iff_scaled_bounds.1 h (φ ∘ₗ reLm.restrictScalars ℚ),
  fun h => mem_cell_iff_scaled_bounds.2 fun φ => mem_real_span_of_rational_duals.1 h (φ ∘ₗ ofRealHom.toRatAlgHom.toLinearMap)⟩
theorem linear_map_mem_of_span {W : WeightedIrreducibilityBounds n ℂ} (h : ∀ a ∈ U, eigenvalue_valuation_eq_of_integral_left_mul ℂ a ∈ W) : exists_uniform_bound_of_small_sq_integral U ≤ W := Submodule.span_le.2 (Set.forall_mem_image.2 h)
theorem theta_eq_iff_mem_orbit {δ : transform_compatible n ℚ} {b : ℂ} : b ∈ polynomial_relation_of_integral δ ↔ b ∈ definable_coordinate_bounds δ := RankedValueSpace.H.mem_polynomial_relation_iff_aeval_minpoly.trans (mem_rootSet_of_ne (RankedValueSpace.H.algebraic_independent_of_generation δ)).symm
theorem rel {ι : Type} [Fintype ι] {δ : transform_compatible n ℚ} {k : Top.BoundedLieFiltration} {wt : ℂ → ℤ} {q : ℕ} {w : Pad_200 q} {Q : ℚ[X]} {u : ℕ → transform_compatible n ℤ}
    (hr : ∀ b ∈ definable_coordinate_bounds δ, b ∈ k ∧ ‖b‖ = 1) (f : bou_100 k w.σ) (polynomial_bound_by_sixth_power : ¬ q ∣ 3) (h3 : ConjugatePeriodLattice 3 (u 3) 1)
    (h1 : ∀ b ∈ definable_coordinate_bounds δ, ‖aeval b Q‖ = 1 ∧ w.ν (aeval b Q) = w.ν q ^ wt b)
    (h2 : ∀ M, 0 < M → M.Coprime q → Eqv q M (aeval δ Q) (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le (u M))) (b : ι → ℂ) (hb : ∀ i, b i ∈ definable_coordinate_bounds δ) (m : ι → ℤ) :
    ((∀ σ : InvariantTensorStabilizer, ∑ i, m i * wt (σ (b i)) = 0) → ∏ i, aeval (b i) Q ^ m i = 1) ∧
      ∀ t, 0 < t → (∏ i, aeval (b i) Q ^ m i) ^ t = 1 → ∀ σ : InvariantTensorStabilizer, ∑ i, m i * wt (σ (b i)) = 0 := by
  classical
  have q0 := w.ν.pos (Nat.cast_ne_zero.2 w.hp.1.ne_zero : (q : ℂ) ≠ 0)
  have e : ∀ σ : InvariantTensorStabilizer, σ (∏ i, aeval (b i) Q ^ m i) = ∏ i, aeval (σ (b i)) Q ^ m i := fun σ => by simp only [map_prod, map_zpow₀, polynomial_intertwine_of_linear]
  have v : ∀ σ : InvariantTensorStabilizer, w.ν (σ (∏ i, aeval (b i) Q ^ m i)) = w.ν q ^ ∑ i, m i * wt (σ (b i)) := fun σ => by
    rw [e]
    induction (univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert i S a ih => rw [prod_insert a, sum_insert a, map_mul, ih, zpow_add₀ q0.ne', map_zpow₀, (h1 _ (factorization_residue_coordinates σ (hb i))).2,
        ← _root_.zpow_mul, mul_comm (m i)]
  have y := unit_evaluation_coordinate_estimate (wt := 0) (u := fun _ => u) (fun b m => ⟨(hr b m).1, (hr b m).2, rfl⟩) (fun _ _ => h3) w polynomial_bound_by_sixth_power f (fun b m => (h1 b m).1) h2
  refine ⟨fun h => exists_bounded_integer_kernel_generators (mem_algebraicClosure_iff.1 (prod_mem fun i _ => zpow_mem (IntermediateField.adjoin_simple_le_iff.2
    (mem_algebraicClosure_iff.2 ⟨_, mem_rootSet.1 (hb i)⟩) (IntermediateField.algebra_adjoin_le_adjoin _ _
      (aeval_mem_adjoin_singleton ℚ _))) _)) (fun r p => ?_) (fun σ => by simp [e, fun i => (h1 _ (factorization_residue_coordinates σ (hb i))).1, -map_prod])
    fun z => valuation_prod_sub_one_le (valuation_aeval_le_height_pow z) (z.ν.nonneg _) fun i => valuation_zpow_sub_one_le (valuation_aeval_le_height_pow z) ((y 3 z fun x => polynomial_bound_by_sixth_power x.symm.dvd).2 _ (hb i)).2 _, fun t t0 h σ =>
      (zpow_eq_one_iff_right₀ q0.le (valuation_aeval_le_height_pow w).ne).1 ((v σ).symm.trans (valuation_eq_one_of_pow_eq_one_1 t0.ne' (by rw [← map_pow, h, map_one])))⟩
  rcases eq_or_ne r q with rfl | x
  · exact ⟨w, fun σ => by rw [v, h, zpow_zero]⟩
  · exact (definable_formula_comp_1 p).imp fun z _ σ => by rw [e]; simp [map_prod, fun i => ((y r z x).2 _ (factorization_residue_coordinates σ (hb i))).1]

variable {D : IsHypersurfacePresentation} {𝔱 : RootCorootAxioms D.n} {x : complex_coordinate_condition D.n ℝ} {δ : transform_compatible D.n ℚ}
theorem exists_root_extension {U : RootCorootAxioms D.n} (h : x ∈ D.X) (m : x ∈ derivation_residue_set U) (a : U ≤ D.exists_common_valuation_denominator U) : ∃ 𝔱, root_coordinate_condition_2 D 𝔱 x ∧ U ≤ 𝔱 := by
  obtain ⟨M, ⟨l, c⟩, z⟩ := set_has_maximal_iff_noetherian.2 inferInstance {W : RootCorootAxioms D.n | U ≤ W ∧ W ≤ D.exists_common_valuation_denominator W} ⟨U, le_rfl, a⟩
  refine ⟨M, ⟨⟨h, fun a p b q => mem_matrix_centralizer_iff.1 (c q) a p ▸ zero_mem _, derivation_residue_set_le_iff.2 l m⟩, fun b => ⟨fun p => mem_matrix_centralizer_iff.1 (c p), fun p =>
    (le_sup_left.eq_of_not_lt (z (M ⊔ ℚ ∙ b) ⟨l.trans le_sup_left, fun s hs => mem_matrix_centralizer_iff.2 fun t ht => ?_⟩)).ge
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self b))⟩⟩, l⟩
  obtain ⟨s, hs', _, r, rfl⟩ := Submodule.mem_sup.1 hs
  obtain ⟨t, ht', _, r', rfl⟩ := Submodule.mem_sup.1 ht
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 r
  obtain ⟨r', rfl⟩ := Submodule.mem_span_singleton.1 r'
  simp [ad_add_3, ad_smul_of_comm_ring, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, ad_mul_vec_self_1, ad_mul_vec_eq_neg_swap b s, p s hs', p t ht',
    mem_matrix_centralizer_iff.1 (c hs') t ht']
theorem associated_subspace_eq_span_orbit (mt : root_coordinate_condition_2 D 𝔱 x) : exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule x) = .span ℂ (Set.range fun σ : InvariantTensorStabilizer => σ ∘ (I • block_mem_lie_algebra_iff x)) := by
  have c : ∀ U, x ∈ derivation_residue_set U → Submodule.span ℂ (Set.range fun σ : InvariantTensorStabilizer => σ ∘ (I • block_mem_lie_algebra_iff x)) ≤ exists_uniform_bound_of_small_sq_integral U := fun U h =>
    Submodule.span_le.2 (Set.forall_mem_range.2 fun σ => mul_vec_mem_of_span σ (Submodule.smul_mem _ _ (block_mem_of_residue.2 h)))
  refine le_antisymm (linear_map_mem_of_span fun a h => (sInf_le (s := {U | D.Sub U ∧ x ∈ derivation_residue_set U})
    (a := 𝔱 ⊓ ((Submodule.span ℂ (Set.range fun σ : InvariantTensorStabilizer => σ ∘ (I • block_mem_lie_algebra_iff x))).restrictScalars ℚ).comap
      ((Algebra.linearMap ℚ ℂ).compLeft _))
    ⟨fun a p b q => (mt.2 b).1 q.1 a p.1 ▸ zero_mem _, block_mem_of_residue.1 ((Submodule.smul_mem_iff _ I_ne_zero).1 (bounded_generated_family_transfer
      (V := .span ℂ (Set.range fun σ : InvariantTensorStabilizer => σ ∘ (I • block_mem_lie_algebra_iff x))) (fun σ v h => ?_)
      (fun m h => ?_) (Submodule.subset_span ⟨1, rfl⟩)))⟩ h).2) (c _ (small_range_sequence_of_det mt.1.1).2.2)
  · induction h using Submodule.span_induction with
    | mem _ h => obtain ⟨τ, rfl⟩ := h; exact Submodule.subset_span ⟨σ * τ, rfl⟩
    | zero => exact (_root_.funext fun _ => map_zero σ : σ ∘ (0 : complex_coordinate_condition D.n ℂ) = 0).symm ▸ zero_mem _
    | add a b _ _ p q => exact (_root_.funext fun _ => map_add σ _ _ : σ ∘ (a + b) = σ ∘ a + σ ∘ b) ▸ add_mem p q
    | smul c a _ p => exact (_root_.funext fun _ => map_mul σ _ _ : σ ∘ (c • a) = σ c • σ ∘ a) ▸ Submodule.smul_mem _ _ p
  · rw [show (Int.cast ∘ m : complex_coordinate_condition D.n ℂ) = block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m)) from _root_.funext fun i => by simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]] at h ⊢
    exact block_mem_of_residue.2 (rational_cast_mem_real_span ⟨mem_residue_set_iff.1 (block_mem_of_residue.1 (c _ mt.1.2.2 h)), h⟩)
theorem tor (mt : root_coordinate_condition_2 D 𝔱 x) (sp : FilteredValuationUnit D 𝔱 δ) : ∃ (ω : ℂ → complex_coordinate_condition D.n ℂ →ₗ[ℂ] ℂ) (wt : ℂ → ℤ), ∀ b ∈ polynomial_relation_of_integral δ, (∀ t ∈ exists_uniform_bound_of_small_sq_integral 𝔱, ∀ v,
    quadratic_form_eq_neg_trace ℂ δ *ᵥ v = b • v → ad D.L ℂ t *ᵥ v = ω b t • v) ∧ ∀ σ : InvariantTensorStabilizer, ω b (σ.symm ∘ (I • block_mem_lie_algebra_iff x)) = wt (σ b) := by
  have : ∀ b ∈ polynomial_relation_of_integral δ, ∃ ω : complex_coordinate_condition D.n ℂ →ₗ[ℂ] ℂ, ∀ t ∈ exists_uniform_bound_of_small_sq_integral 𝔱, ∀ v, quadratic_form_eq_neg_trace ℂ δ *ᵥ v = b • v → ad D.L ℂ t *ᵥ v = ω t • v := fun b m => by
    obtain ⟨z, z0, e⟩ := RankedValueSpace.H.exists_trace_eigenvector m
    obtain ⟨φ, p⟩ := Module.Projective.exists_dual_eq_one ℂ z0
    refine ⟨φ ∘ₗ toLin'.toLinearMap.flip z ∘ₗ matrix_to_derivation_polynomial D.L ℂ, fun t h v w => linear_map_mem_of_span (W := LinearMap.eqLocus
      (toLin'.toLinearMap.flip v ∘ₗ matrix_to_derivation_polynomial D.L ℂ) ((φ ∘ₗ toLin'.toLinearMap.flip z ∘ₗ matrix_to_derivation_polynomial D.L ℂ).smulRight v)) (fun a h => ?_) h⟩
    obtain ⟨c, k⟩ := (RankedValueSpace.H.exists_finite_coordinates_of_rel_prime sp.2.2.1 sp.1.2.2 sp.2.2.2).2 (ad D.L ℚ a + 1) (by
      rw [add_mul, mul_add, sp.1.1.1, sp.1.2.2 a h, one_mul, mul_one]) (fun s p => by
        rw [add_mulVec, (mt.2 s).1 p a h, zero_add, one_mulVec]) b m
    simp only [map_add, map_one, add_mulVec, one_mulVec, ← eq_sub_iff_add_eq, show quadratic_form_eq_neg_trace ℂ (ad D.L ℚ a) = ad D.L ℂ (eigenvalue_valuation_eq_of_integral_left_mul ℂ a) from
      valuation_bound_of_canonical_data (algebraMap ℚ ℂ) a] at k
    change ad D.L ℂ (eigenvalue_valuation_eq_of_integral_left_mul ℂ a) *ᵥ v = φ (ad D.L ℂ (eigenvalue_valuation_eq_of_integral_left_mul ℂ a) *ᵥ z) • v
    rw [k v w, k z e, map_sub, map_smul, p, smul_eq_mul, mul_one, sub_smul, one_smul]
  choose! ω h using this
  have μ : I • block_mem_lie_algebra_iff x ∈ exists_uniform_bound_of_small_sq_integral 𝔱 := Submodule.smul_mem _ _ (block_mem_of_residue.2 mt.1.2.2)
  have : ∀ b ∈ polynomial_relation_of_integral δ, ∃ w : ℤ, ω b (I • block_mem_lie_algebra_iff x) = w := fun b m => by
    obtain ⟨z, z0, e⟩ := RankedValueSpace.H.exists_trace_eigenvector m
    have c := congrArg (· *ᵥ z) (show ad D.L ℂ (I • block_mem_lie_algebra_iff x) ^ 3 = ad D.L ℂ (I • block_mem_lie_algebra_iff x) by
      rw [ad_smul_of_comm_ring, _root_.smul_pow, ad_cube_eq_neg (local_approximation_bound.mem_homogeneous_system mt.1.1), I_pow_three, neg_smul_neg])
    simp only [pow_three, ← mulVec_mulVec, h b m _ μ z e, mulVec_smul, smul_smul] at c
    replace c := smul_left_injective ℂ z0 c
    generalize ω b _ = s at c
    rcases mul_eq_zero.1 (show s * ((s - 1) * (s + 1)) = 0 by linear_combination c) with h | h
    · exact ⟨0, by simp [h]⟩
    exact (mul_eq_zero.1 h).elim (fun h => ⟨1, by simp [sub_eq_zero.1 h]⟩) fun h => ⟨-1, by simp [eq_neg_of_add_eq_zero_left h]⟩
  choose! wt hw using this
  refine ⟨ω, wt, fun b m => ⟨h b m, fun σ => ?_⟩⟩
  obtain ⟨z, z0, e⟩ := RankedValueSpace.H.exists_trace_eigenvector m
  have m' := theta_eq_iff_mem_orbit.2 (factorization_residue_coordinates σ (theta_eq_iff_mem_orbit.1 m))
  have := congrArg (σ.symm.toRingHom ∘ ·) (h _ m' _ μ (σ ∘ z) (((congrArg (· *ᵥ _) (Matrix.ext fun _ _ =>
    (map_ratCast σ _).symm)).trans (ring_hom_comp_mul_vec σ.toRingHom _ z).symm).trans (e ▸ _root_.funext fun _ => map_mul σ _ _)))
  simp only [ring_hom_comp_mul_vec, valuation_bound_of_canonical_data, hw _ m', show σ.symm.toRingHom ∘ σ ∘ z = z from _root_.funext fun _ => σ.symm_apply_apply _] at this
  exact smul_left_injective ℂ z0 ((h b m _ (mul_vec_mem_of_span σ.symm μ) z e).symm.trans (this.trans (_root_.funext fun i => by simp)))

theorem lie_word_functional_of_card_bound {l : ℕ} [Fact l.Prime] {F : Type} [NormedField F] (J : ℚ_[l] →+* F) (h : ∀ a, ‖J a‖ = ‖a‖)
    (nonarchimedean_sum_le_one_mul : IsNonarchimedean (norm : F → ℝ)) : IsUltrametricDist F ∧ Continuous J :=
  ⟨IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm nonarchimedean_sum_le_one_mul, (AddMonoidHomClass.isometry_of_norm J h).continuous⟩
section
variable {ω : ℂ → complex_coordinate_condition D.n ℂ →ₗ[ℂ] ℂ} {wt : ℂ → ℤ} (mt : root_coordinate_condition_2 D 𝔱 x) (hω : ∀ b ∈ polynomial_relation_of_integral δ, (∀ t ∈ exists_uniform_bound_of_small_sq_integral 𝔱, ∀ v,
  quadratic_form_eq_neg_trace ℂ δ *ᵥ v = b • v → ad D.L ℂ t *ᵥ v = ω b t • v) ∧ ∀ σ : InvariantTensorStabilizer, ω b (σ.symm ∘ (I • block_mem_lie_algebra_iff x)) = wt (σ b))
include mt hω
theorem addition_formula_derivatives {l : ℕ} [Fact l.Prime] (eta_100 : polynomial_relation_condition_18) (P : PadicComplexValuation l) {F : Type} [NormedField F] [CharZero F] (e : ℂ →+* F)
    (relation_idempotent_presentation : Continuous (e.comp P.j)) (Q : ℕ → ℚ[X]) (g : transform_compatible D.n ℚ_[l]) (y : complex_coordinate_condition D.n ℚ_[l]) (i : ∀ s, root_datum_compatible D 𝔱 (aeval δ (Q s)))
    (h : RationalMatrixFamilyBounds g (ad D.L _ y)) (t : Tendsto (fun s => (aeval δ (Q s)).map (Rat.castHom ℚ_[l])) atTop (𝓝 g)) : P.j ∘ y ∈ exists_uniform_bound_of_small_sq_integral 𝔱 ∧
      ∀ b ∈ polynomial_relation_of_integral δ, ∃ t, Tendsto (fun s => e (aeval b (Q s))) atTop (𝓝 t) ∧ iterated_ratio_closure l t (e (ω b (P.j ∘ y))) := by
  have mixed_anticommutator_eq_scaled_delta : P.j ∘ y ∈ exists_uniform_bound_of_small_sq_integral 𝔱 := comp_chart_mem_uniform_family _ (mem_rat_span_iff_forall_linear.2 fun φ => (mt.2 _).2 fun a m => _root_.funext fun c => by
    have f : g *ᵥ eigenvalue_valuation_eq_of_integral_left_mul ℚ_[l] a = eigenvalue_valuation_eq_of_integral_left_mul _ a := tendsto_nhds_unique
      (((continuous_id.matrix_mulVec (continuous_const (y := eigenvalue_valuation_eq_of_integral_left_mul ℚ_[l] a))).tendsto g).comp t) (tendsto_const_nhds.congr fun s =>
        (congrArg (eigenvalue_valuation_eq_of_integral_left_mul ℚ_[l]) ((i s).2.2 a m)).symm.trans (ring_hom_comp_mul_vec (Rat.castHom ℚ_[l]) (aeval δ (Q s)) a))
    have := congrArg φ (congrFun ((ad_mul_vec_eq_neg_swap (eigenvalue_valuation_eq_of_integral_left_mul ℚ_[l] a) y).trans (neg_eq_zero.2 ((coefficient_bound_of_algebraic_independence eta_100 P h).map_coefficients_of_algebra_compatibility f))) c)
    rw [← show (ad D.L ℚ a).map (Rat.castHom ℚ_[l]) = ad D.L _ (eigenvalue_valuation_eq_of_integral_left_mul ℚ_[l] a) from valuation_bound_of_canonical_data _ a] at this
    simpa [mulVec, dotProduct, ← Rat.smul_def] using this)
  refine ⟨mixed_anticommutator_eq_scaled_delta, fun b m => ?_⟩
  obtain ⟨z, z0, w⟩ := RankedValueSpace.H.exists_trace_eigenvector m
  obtain ⟨c, zc⟩ := Function.ne_iff.1 z0
  replace zc := (_root_.map_ne_zero e).2 zc
  have e1 : ∀ A : transform_compatible D.n ℚ, (A.map (Rat.castHom ℚ_[l])).map (e.comp P.j) *ᵥ (e ∘ z) = e ∘ (quadratic_form_eq_neg_trace ℂ A *ᵥ z) := fun A => by
    rw [ring_hom_comp_mul_vec]
    exact congrArg (· *ᵥ (e ∘ z)) (Matrix.ext fun a b => (map_ratCast (e.comp P.j) (A a b)).trans (map_ratCast e (A a b)).symm)
  have t' : ∀ c, Tendsto (fun s => e (aeval b (Q s)) * e (z c)) atTop (𝓝 ((g.map (e.comp P.j) *ᵥ (e ∘ z)) c)) := fun c =>
    (tendsto_pi_nhds.1 ((((continuous_id.matrix_map relation_idempotent_presentation).matrix_mulVec (continuous_const (y := e ∘ z))).tendsto g).comp t) c).congr
      fun s => (congrFun (e1 (aeval δ (Q s))) c).trans (by rw [RankedValueSpace.H.rat_aeval_mul_vec_of_eigenvector w]; exact map_mul e _ _)
  have t1 := ((t' c).div_const (e (z c))).congr fun s => mul_div_cancel_right₀ _ zc
  refine ⟨_, t1, eigenvalues_iterated_ratio (π := of fun i _ => e (z i)) ((coefficient_bound_of_algebraic_independence eta_100 P h).map relation_idempotent_presentation) (fun p => zc (congrFun (congrFun p c) c))
    (Matrix.ext fun i _ => tendsto_nhds_unique (t' i) (t1.mul_const _)) (Matrix.ext fun i _ => ?_)⟩
  show ((ad D.L _ y).map (e.comp P.j) *ᵥ (e ∘ z)) i = _
  rw [RingHom.coe_comp, ← Matrix.map_map, ← ring_hom_comp_mul_vec, valuation_bound_of_canonical_data, (hω b m).1 _ mixed_anticommutator_eq_scaled_delta z w]
  exact map_mul e _ _
theorem exists_bounded_integral_polynomial (sp : FilteredValuationUnit D 𝔱 δ) {y : complex_coordinate_condition D.n ℂ} (mixed_anticommutator_eq_scaled_delta : y ∈ exists_uniform_bound_of_small_sq_integral 𝔱) (r : ∀ c : polynomial_relation_of_integral δ → ℤ, (∀ σ : InvariantTensorStabilizer, ∑ b, c b * wt (σ b) = 0) →
    ∑ b, c b * ω b y = 0) : y ∈ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule x) := by
  classical
  have le : D.subobject_of_weighted_submodule x ≤ 𝔱 := sInf_le mt.1.2
  let Ω : complex_coordinate_condition D.n ℂ →ₗ[ℂ] polynomial_relation_of_integral δ → ℂ := LinearMap.pi fun b => ω b
  obtain ⟨y', m', z⟩ : Ω y ∈ (exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule x)).map Ω := by
    by_contra z
    obtain ⟨φ, p, p'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem z inferInstance
    obtain ⟨c, rfl⟩ := (dotProductEquiv ℂ (polynomial_relation_of_integral δ)).surjective φ
    refine p ((dotProduct_comm _ _).trans (bounded_generated_family_transfer (V := ⨅ σ : InvariantTensorStabilizer, LinearMap.ker (dotProductEquiv ℂ _ fun b : polynomial_relation_of_integral δ => (wt (σ b) : ℂ)))
      (W := LinearMap.ker (dotProductEquiv ℂ _ (Ω y))) (fun τ v h => (Submodule.mem_iInf _).2 fun σ => by
        simpa [dotProduct] using congrArg τ ((Submodule.mem_iInf _).1 h σ)) (fun c h => ?_)
      ((Submodule.mem_iInf _).2 fun σ => (dotProduct_comm _ _).trans ((congrArg (c ⬝ᵥ ·) (_root_.funext fun b =>
        ((hω b b.2).2 σ).symm)).trans (p'.le ⟨_, ⟨_, (associated_subspace_eq_span_orbit mt).ge (Submodule.subset_span ⟨σ.symm, rfl⟩), rfl⟩, rfl⟩)))))
    simpa [dotProduct, mul_comm, Ω] using r c fun σ => Int.cast_injective (α := ℂ) (by
      simpa [dotProduct, mul_comm] using (Submodule.mem_iInf _).1 h σ)
  obtain rfl : y' = y := ad_injective_1 (local_approximation_bound.mem_homogeneous_system mt.1.1) (toLin'.injective (LinearMap.ext ((RankedValueSpace.H.spectral_condition_of_separable_minpoly sp.2.2.1).ext fun b m v w =>
    ((hω b m).1 _ (Submodule.span_mono (Set.image_mono le) m') v w).trans ((congrArg (· • v) (congrFun z ⟨b, m⟩)).trans
      ((hω b m).1 _ mixed_anticommutator_eq_scaled_delta v w).symm))))
  exact m'
theorem differential_bound_of_chart_power (sp : FilteredValuationUnit D 𝔱 δ) {w : complex_coordinate_condition D.n ℂ} {χ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] ℂ} (hw : w ≠ 0 ∧ ∀ z ∈ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule x), Lie.exists_integral_commutator_expansion D.L ℂ z w = χ z • w) :
    ∃ b ∈ polynomial_relation_of_integral δ, ∀ z ∈ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule x), χ z = ω b z := by
  have le : D.subobject_of_weighted_submodule x ≤ 𝔱 := sInf_le mt.1.2
  have K := RankedValueSpace.H.spectral_condition_of_separable_minpoly sp.2.2.1
  obtain ⟨b, combine_algebra_blocks, p⟩ := exists_ne_zero_of_sum_ne_zero ((sum_mulVec _ _ _).symm.trans_ne (by rw [K.tendsto_of_flat_valuation_transfer, one_mulVec]; exact hw.1))
  refine ⟨b, combine_algebra_blocks, fun z a => smul_left_injective ℂ p ?_⟩
  have a' := Submodule.span_mono (Set.image_mono le) a
  have c : ad D.L ℂ z * quadratic_form_eq_neg_trace ℂ δ = quadratic_form_eq_neg_trace ℂ δ * ad D.L ℂ z := toLin'.injective (LinearMap.ext <| K.ext fun c m v w => by
    simp only [toLin'_apply, ← mulVec_mulVec, w, mulVec_smul, (hω c m).1 z a' v w, smul_comm c])
  simp only [← mulVec_smul, ← hw.2 z a, Lie.exists_integral_commutator_expansion]
  rw [mulVec_smul, ← (hω b combine_algebra_blocks).1 z a' _ (K.isolate_weight_component b _), mulVec_mulVec, mulVec_mulVec]
  exact congrArg (· *ᵥ _) (intertwine_aeval_2 c _).symm
end

theorem prime_valuation_of_theta_relations (eta_100 : polynomial_relation_condition_18) (pl : valuation_conditions_comap_iff) (integral_base_of_positive_level : fib_100.multivariate_polynomial_condition_29) (abs_charpoly_coeff_le : integral_polynomial_condition_9) (sep : integer_polynomial_root_and_separation_bounds) (weighted_projectors_mul_inverse : field_extension_polynomial_condition) (fin : complex_family_condition) (S : DerivationEmbeddingInvariance) (ord : even_theta_compatibility S) : even_theta_relations_condition S :=
    fun D x k l _ P combine_arithmetic_bounds complexity_select_option cm => by
  classical
  have norm_bound_operator_action : D.subobject_of_weighted_submodule x ≤ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule x) := fun a p => mem_matrix_centralizer_iff.2 fun b q => cm.2.le (Submodule.subset_span ⟨b, q, a, p, rfl⟩)
  obtain ⟨𝔱, mt, le⟩ := exists_root_extension cm.1 (small_range_sequence_of_det cm.1).2.2 norm_bound_operator_action
  obtain ⟨k₁, _, ord⟩ := ord D complexity_select_option
  obtain ⟨δ, sp, cont_diff_and_polynomial_of_linear_generators, -⟩ := sep D 𝔱 x mt
  obtain ⟨N, is_compatible_lie_extension, ord⟩ := ord 𝔱 x δ mt sp
  obtain ⟨ω, wt, hω⟩ := tor mt sp
  obtain ⟨E₀, _, exists_kernel_vector_detecting_rows, dp⟩ := deep eta_100 P integral_base_of_positive_level fin combine_arithmetic_bounds
  have := (finite_coordinate_estimates δ).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := definable_coordinate_bounds δ) fun b h => IsAlgebraic.isIntegral ⟨_, mem_rootSet.1 h⟩
  obtain ⟨E, _, analytic_at_of_local_condition, l1⟩ : ∃ E : Top.BoundedLieFiltration, FiniteDimensional ℚ E ∧ E₀ ≤ E ∧ k₁ ⊔ IntermediateField.adjoin ℚ (definable_coordinate_bounds δ) ≤ E :=
    ⟨E₀ ⊔ _, inferInstance, le_sup_left, le_sup_right⟩
  rw [← residual_independent_of_field eta_100 P (exists_kernel_vector_detecting_rows.trans analytic_at_of_local_condition), weighted_coordinate_condition, adjoint_conjugate_bracket_coordinates, inf_eq_left.2 norm_bound_operator_action]
  have nm : ∀ ψ, root_datum_compatible D 𝔱 ψ → ∀ b ∈ definable_coordinate_bounds ψ, ‖b‖ = 1 := fun ψ h => (weighted_projectors_mul_inverse D x mt.1.1 ψ h.1.1 h.2.1 (mul_vec_mem_of_generators (W := LinearMap.eqLocus
    (exists_positive_trace_ratio ψ).mulVecLin LinearMap.id).2 (fun a m => (lifted_matrix_mul_vec ψ a).trans (congrArg cartier_operator_of_perfect_field (h.2.2 a m))) mt.1.2.2)).2.2.1
  have H : ∀ q (w : Pad_200 q) u, ¬ q ∣ 3 * N * l → One w E → (S.C D).GaloisLevelCompatibility w.σ x x u → ∃ Q : ℚ[X], root_datum_compatible D 𝔱 (aeval δ Q) ∧
      (∀ s, ∃ q, l.Coprime q ∧ Eqv q (l ^ s) (aeval δ Q) (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le (u (l ^ s)))) ∧ ∀ (ι : Type) [Fintype ι] (b : ι → ℂ),
        (∀ i, b i ∈ definable_coordinate_bounds δ) → ∀ m : ι → ℤ, ((∀ σ : InvariantTensorStabilizer, ∑ i, m i * wt (σ (b i)) = 0) → ∏ i, aeval (b i) Q ^ m i = 1) ∧
          ∀ t, 0 < t → (∏ i, aeval (b i) Q ^ m i) ^ t = 1 → ∀ σ : InvariantTensorStabilizer, ∑ i, m i * wt (σ (b i)) = 0 := fun q w u nd o m => by
    obtain ⟨ψ, i, e, s⟩ := ord q w u (fun z => nd ((z.mul_left 3).mul_right l)) (o.mono l1) m
    obtain ⟨Q, rfl⟩ := cont_diff_and_polynomial_of_linear_generators ψ i
    have c := (w.hp.1.coprime_iff_not_dvd.2 fun z => nd (z.mul_left _)).symm
    refine ⟨Q, i, fun s => ⟨q, c, e _ (transcendence_basis_specialization_step s) (c.pow_left s)⟩, fun ι _ => rel (fun b m => ⟨l1 (le_sup_right (a := k₁)
      (IntermediateField.subset_adjoin _ _ m)), nm δ sp.1 b m⟩) o.exists_base_coordinates_of_galois_stable_line (fun z => nd ((z.mul_right N).mul_right l))
      ((S.C D).wf _ _ _ _ m).2.2.1 (fun b m => ?_) e⟩
    obtain ⟨z, z0, h⟩ := RankedValueSpace.H.exists_trace_eigenvector (theta_eq_iff_mem_orbit.2 m)
    exact ⟨nm _ i _ (mem_rootSet.2 ⟨RankedValueSpace.H.algebraic_independent_of_generation _, (smul_eq_zero.1 ((RankedValueSpace.H.rat_aeval_mul_vec_of_eigenvector (RankedValueSpace.H.rat_aeval_mul_vec_of_eigenvector h Q) _).symm.trans (by
      rw [minpoly.aeval, map_zero, zero_mulVec]))).resolve_right z0⟩), s z _ _ z0 (((hω b (theta_eq_iff_mem_orbit.2 m)).1 _ (Submodule.smul_mem _ _
        (block_mem_of_residue.2 mt.1.2.2)) z h).trans (congrArg (· • z) ((hω b (theta_eq_iff_mem_orbit.2 m)).2 1))) (RankedValueSpace.H.rat_aeval_mul_vec_of_eigenvector h Q)⟩
  obtain ⟨F, _, e, _, relation_idempotent_presentation, n1⟩ : ∃ (F : Type) (_ : NormedField F) (e : ℂ →+* F), IsUltrametricDist F ∧ Continuous (e.comp P.j) ∧
      ‖(l : F)‖ < 1 := by
    obtain ⟨v, wed_100⟩ := (pl l).2 P (.refl ℂ)
    have := @lie_word_functional_of_card_bound l _ ℂ v.ν.toNormedField P.j wed_100 v.nonarchimedean_sum_le_one_mul
    exact ⟨ℂ, v.ν.toNormedField, RingHom.id ℂ, this.1, this.2, valuation_aeval_le_height_pow v⟩
  have := charZero_of_injective_ringHom e.injective
  have key := addition_formula_derivatives mt hω eta_100 P e relation_idempotent_presentation
  have h1 : lie_residual_commutes (S.C D) E x P ≤ exists_uniform_bound_of_small_sq_integral (D.subobject_of_weighted_submodule x) := parametrization_le_iff.2 fun σ g y f ⟨⟨u, m, t⟩, h⟩ => by
    have : ∀ s, ∃ Q : ℚ[X], root_datum_compatible D 𝔱 (aeval δ Q) ∧ (∃ q, l.Coprime q ∧ Eqv q (l ^ s) (aeval δ Q) (multivariate_polynomial_analytic_hypothesis.pairing_condition_of_abs_det_le (u (l ^ s)))) ∧
        ∀ c : polynomial_relation_of_integral δ → ℤ, (∀ σ : InvariantTensorStabilizer, ∑ b, c b * wt (σ b) = 0) → ∏ b, aeval b.1 Q ^ c b = 1 := fun s => by
      obtain ⟨E', _, hE⟩ := (fin D _ k x combine_arithmetic_bounds _ (transcendence_basis_specialization_step (l := l) s)).2
      obtain ⟨q, w, nd, o, a⟩ := abs_charpoly_coeff_le E (E ⊔ E') σ (3 * N * l) inferInstance le_sup_left f (mul_pos (by omega) (transcendence_basis_specialization_step 1 |>.trans_eq (pow_one l)))
      have f' : bou_100 (E ⊔ E') (σ⁻¹ * w.σ) := fun b m => σ.symm_apply_eq.2 (a b m)
      obtain ⟨u₁, m₁⟩ := (integral_base_of_positive_level D _ k x combine_arithmetic_bounds).2.1 _ fun b m => f' b (le_sup_left (b := E') (analytic_at_of_local_condition (exists_kernel_vector_detecting_rows m)))
      obtain ⟨Q, i, v, r⟩ := H q w (fun N => u N * u₁ N) nd o
        ((congrArg ((S.C D).GaloisLevelCompatibility · x x _) (mul_inv_cancel_left σ w.σ)).mp ((S.C D).mul _ _ _ _ _ _ _ m₁ m))
      exact ⟨Q, i, (v s).imp fun _ v => ⟨v.1, period_equiv_of_conjugate dvd_rfl (prime_power_sum_eq_sum_components.1 (by
        rw [map_mul, prime_power_sum_eq_sum_components.2 (hE _ _ (fun b m => f' b (le_sup_right (a := E) m)) m₁), map_one, mul_one])) v.2⟩,
        fun c => (r _ _ (fun b : polynomial_relation_of_integral δ => theta_eq_iff_mem_orbit.1 b.2) c).1⟩
    choose Q i v r using this
    obtain ⟨mixed_anticommutator_eq_scaled_delta, p⟩ := key Q g y i h (t.map_sub_sum_zsmul v)
    choose τ p1 p2 using fun b : polynomial_relation_of_integral δ => p b b.2
    refine exists_bounded_integral_polynomial mt hω sp mixed_anticommutator_eq_scaled_delta fun c h => e.injective ?_
    have a := ratio_closure_prod_zpow n1 p2 c
    have t0 : ∀ b, τ b ≠ 0 := fun b z => one_ne_zero (tendsto_nhds_unique ((p2 b).tendsto_of_flat_valuation_transfer n1) (by
      simp only [z, zero_pow (transcendence_basis_specialization_step _).ne']; exact tendsto_const_nhds))
    rw [tendsto_nhds_unique (tendsto_finset_prod univ fun b _ => (p1 b).zpow₀ (c b) (.inl (t0 b))) (tendsto_const_nhds.congr fun s => by
      simpa only [map_prod, map_zpow₀, map_one] using congrArg e (r s c h).symm)] at a
    simpa using tendsto_nhds_unique a ratio_closure_one
  refine ⟨h1, fun s m w χ hw h => ?_⟩
  choose b combine_algebra_blocks hb using fun i => differential_bound_of_chart_power mt hω sp (hw i)
  obtain ⟨q, v, nd, o, -⟩ := abs_charpoly_coeff_le E E 1 (3 * N * l) ‹_› le_rfl (fun _ _ => rfl) (mul_pos (by omega) (transcendence_basis_specialization_step 1 |>.trans_eq (pow_one l)))
  obtain ⟨g, y, ⟨u, mu, t⟩, lo⟩ := dp _ (o.mono analytic_at_of_local_condition).exists_base_coordinates_of_galois_stable_line
  obtain ⟨Q, i, ev, r⟩ := H q v u nd o mu
  have frame_residual := parametrization_le_iff.1 (le_refl (lie_residual_commutes (S.C D) E x P)) _ g y o.exists_base_coordinates_of_galois_stable_line ⟨⟨u, mu, t⟩, lo⟩
  choose τ p1 p2 using fun i' => (key (fun _ => Q) g y (fun _ => i) lo (t.map_sub_sum_zsmul ev)).2 _ (combine_algebra_blocks i')
  have a := ratio_closure_prod_zpow n1 p2 m
  rw [show ∑ i, m i * e (ω (b i) (P.j ∘ y)) = 0 by
    simpa [fun i => hb i _ (h1 frame_residual)] using congrArg e (h _ ⟨h1 frame_residual, Submodule.mem_sup_left frame_residual⟩)] at a
  obtain ⟨c, c0, a⟩ := a.fin n1
  have := (r _ b (fun i => theta_eq_iff_mem_orbit.1 (combine_algebra_blocks i)) m).2 c c0 (e.injective (by
    simpa only [map_pow, map_prod, map_zpow₀, map_one, fun i => tendsto_nhds_unique tendsto_const_nhds (p1 i)] using a))
  intro z prime_ideal_matrix_lift
  simp only [fun i => hb i z prime_ideal_matrix_lift]
  simpa using ((associated_subspace_eq_span_orbit mt).le.trans (Submodule.span_le.2 (Set.forall_mem_range.2 fun σ => by
    simpa [← fun i => (hω _ (combine_algebra_blocks i)).2 σ.symm] using congrArg (Int.cast : ℤ → ℂ) (this σ.symm))) :
      _ ≤ LinearMap.ker (∑ i, (m i : ℂ) • ω (b i))) prime_ideal_matrix_lift

end finite_scale_index.BinaryPolynomial_1.A
