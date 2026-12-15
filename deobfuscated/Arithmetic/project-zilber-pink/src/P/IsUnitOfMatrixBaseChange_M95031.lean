import P.BoundedLatticePairs_M83427
import P.CoefficientBoundOfAlgebraicIndependenc_M80729
import P.ExistsKernelVectorOrBoundedMultiplier_M24816
import P.PowerBasisDifferentBound_M82393
import P.MemAlgebraicNumbersIff_M58772

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.Top.IntegralMatrices_2
open Module Matrix finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.fib_100.descends_to_subfield

theorem is_unit_of_matrix_base_change (fib : analytic_continuation_hypothesis_1) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (pd : matrix_function_bound) (lp : analytic_polynomial_condition_17) (canonical_height_estimate : even_theta_number_field_differential_condition) (sp : tagged_matrix_inverse_separation_condition) (affine_lie_morphism_of_torsion_fixed : matrix_extension_hypothesis) (S : DerivationEmbeddingInvariance) : E.arithmetic_point_bound_under_hom S := by
  intro D D' α h
  have l : D'.subobject_of_weighted_submodule 0 ≤ ⊥ := sInf_le ⟨(local_approximation_bound.bot_lie_subspace_properties (mem_connectedComponentIn D'.mem)).2.1, zero_mem _⟩
  obtain ⟨c, hc⟩ := IntegralPolynomialMatrices.graded_family_intertwining (z := 0) fib polynomial_continuity_condition_holds_1 pd lp canonical_height_estimate sp affine_lie_morphism_of_torsion_fixed (S.C D) (S.C D') h.1 ⟨by rw [ad_zero_2, Matrix.zero_mul],
    mem_centralizer_iff_forall_mul_comm.2 (l.trans bot_le)⟩ fun y hy => by rw [add_zero]; exact h.2 y hy
  refine ⟨c + 1, fun y k η a b => ?_⟩
  obtain ⟨k', c1, c2, curve_point_vanishing_of_fiber_hypotheses, -, s, s0, integer_ring_criterion_of_saturation⟩ := hc y k η a b
  rw [add_zero] at curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation
  have h0 := b.1
  have d0 : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
  have e : (c : ℝ) ≤ (finrank ℚ k + η + 2) ^ c :=
    (show (c : ℝ) ≤ 2 ^ c by exact_mod_cast Nat.lt_two_pow_self.le).trans (pow_le_pow_left₀ two_pos.le (by linarith) c)
  exact ⟨k', c1, c2.trans (Nat.mul_le_mul_right _ c.le_succ), curve_point_vanishing_of_fiber_hypotheses, by positivity, s, s0, fun i => ⟨(integer_ring_criterion_of_saturation i).1, (integer_ring_criterion_of_saturation i).2.1,
    fun σ => ((integer_ring_criterion_of_saturation i).2.2 σ).trans (Real.exp_le_exp.2 ((mul_le_mul e (by linarith) (by linarith) (by positivity)).trans_eq
      (pow_succ _ c).symm))⟩⟩

variable {D D₁ : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {y : complex_coordinate_condition D.n ℝ}
theorem eq_bot_of_ad_annihilates_residues (t : D.ultrafilter_bounded U y) (k : ∀ w ∈ derivation_residue_set U, ad D.L ℝ y *ᵥ w = 0) : U = ⊥ :=
  le_bot_iff.1 (t.2 ⊥ (local_approximation_bound.bot_lie_subspace_properties t.1.1).2.1 fun w hw => by
    have := ad_sq_eq_neg t.1.1 hw.2
    rw [k w hw.1, mulVec_zero, eq_comm, neg_eq_zero] at this
    exact this ▸ zero_mem _)

theorem valuation_approximation_of_dedekind (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (sp : tagged_matrix_inverse_separation_condition) (h : Minimal (fun V => D.ultrafilter_bounded V y ∧ V ≠ ⊥) U) {V : RootCorootAxioms D.n}
    (le : V ≤ U) (id : ∀ x ∈ U, ∀ v ∈ V, ad D.L ℚ x *ᵥ v ∈ V) : V = ⊥ ∨ V = U := by
  have t := h.1.1
  have ir := ad_mem_of_rational_generators (L := D.L) (W := derivation_residue_set V) fun x a v b => rational_cast_mem_real_span (id x a v b)
  have n : D.lie_subspace_compatible V y := ⟨t.1.1, fun x a => id x (le a), fun v b => by
    obtain ⟨a, a1, a2⟩ := (count_le_succ_height_mul_pi D U y t.1).2.2.1
    have := mem_centralizer_iff_ad_mul_vec_eq_zero.1 a2 _ (rational_cast_mem_real_span (le b))
    rw [ad_mul_vec_eq_neg_swap, neg_eq_zero, ad_sub_1, sub_mulVec, sub_eq_zero] at this
    exact this ▸ ir a a1 _ (rational_cast_mem_real_span b)⟩
  obtain ⟨V₀, a1, a2, a3⟩ := (lie_normalizer_reduction_1 D V y).1 n
  by_cases e : V₀ = ⊥
  swap
  · exact .inr (le.antisymm ((h.2 ⟨a2, e⟩ (a1.trans le)).trans a1))
  subst e
  have m := ((polynomial_continuity_2 D V y n).2.1 ⊥ a2.1 a3.ge).1
  have z : derivation_residue_set V ⊓ D.pp y = ⊥ := Submodule.finrank_eq_zero.1 (by
    have := finrank_residue_inf_plane a2.1
    rw [show derivation_residue_set (⊥ : RootCorootAxioms D.n) ⊓ D.pp y = ⊥ from le_bot_iff.1 fun w a => finite_family_element.eq_zero_of_mem_bot_residue a.1, finrank_bot] at this
    rw [finrank_residue_inf_plane n]
    omega)
  have k : ∀ v ∈ derivation_residue_set V, ad D.L ℝ y *ᵥ v = 0 := fun v a => z.le ⟨ad_mem_of_mem_derivation_residue n.2.2 v a, v, rfl⟩
  have c : U ≤ D.exists_common_valuation_denominator V := t.2 _ (count_le_succ_height_mul_pi D V y n).2.2.2.1.2.1 fun w a => mem_centralizer_iff_ad_mul_vec_eq_zero.2 fun v b => by
    have j := exists_section_derivative_matrix (L := D.L) y v (ad D.L ℝ y *ᵥ w)
    rw [ad_sq_eq_neg t.1.1 a.2, k v b, ad_zero_2, zero_mulVec, zero_add, ad_mul_vec_eq_neg_swap v, mulVec_neg, k _ (ir _ (ad_mem_of_mem_derivation_residue t.1.2.2 w a.1) v b),
      mulVec_neg, neg_inj] at j
    exact j.symm
  refine .inl (le_bot_iff.1 fun v a => ?_)
  have := eq_zero_of_mem_both_residue_sets sp t.1 ((lie_normalizer_reduction_1 D U y).2 t).2.1 (rational_cast_mem_real_span (le a)) (rational_cast_mem_real_span (mem_matrix_centralizer_iff.2 fun x b => by
    rw [ad_mul_vec_eq_neg_swap, mem_matrix_centralizer_iff.1 (c b) v a, neg_zero]))
  exact funext fun i => Rat.cast_eq_zero.1 (congrFun this i)

theorem lie_102 : {x | ∃ β : InvolutionPreservingRepresentation D.n D₁.n ℚ, β.rank = D₁.n ∧ CanonicalAnticommutationRelations D₁ D ⊤ β x y}.Countable := by
  have : Countable (InvolutionPreservingRepresentation D.n D₁.n ℚ) := inferInstanceAs (Countable (Fin D.n → Fin D₁.n → ℚ))
  rw [Set.setOf_exists]
  refine Set.countable_iUnion fun β => Set.Subsingleton.countable fun x a x' b => ?_
  have r := β.mulVecLin.finrank_range_add_finrank_ker
  rw [show finrank ℚ (LinearMap.range β.mulVecLin) = _ from a.1, finrank_fin_fun, add_eq_left, Submodule.finrank_eq_zero] at r
  refine sub_eq_zero.1 (eq_zero_of_ad_eq_zero D₁.mem (ext_iff_mulVec.2 fun v => (ad_mem_of_mem_derivation_residue (W := ⊥) (fun z _ => ?_) v mem_derivation_residue_set_top).trans
    (zero_mulVec v).symm))
  rw [ad_sub_1, sub_mulVec, Submodule.mem_bot, sub_eq_zero]
  exact real_mul_vec_injective_of_full_rank r ((a.2.2.2 z trivial).2.symm.trans (b.2.2.2 z trivial).2)

theorem commute_local_parameter_pow (map_ring_bifiltration_exp_mul_exp : binary_cubic_value_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (m0 : integer_exponent_data) (k : K) (matrix_reduction_of_auxiliary_bounds : differential_continuity_condition_35) (canonical_height_estimate : even_theta_number_field_differential_condition) {T₁ : CompatibleLevelSystem D₁} {T : CompatibleLevelSystem D} (p : Pair T₁ T)
    {φ : InvolutionPreservingRepresentation D.n D₁.n ℤ} {y₁ σ u u₁} (partial_derivative_relations : CanonicalAnticommutationRelations D₁ D ⊤ (pairing_condition_of_abs_det_le φ) y₁ y) (m₁ : T₁.GaloisLevelCompatibility σ y₁ y₁ u₁) (m : T.GaloisLevelCompatibility σ y y u) (N : ℕ)
    (hN : 0 < N) : ConjugatePeriodLattice N (u N * φ) (φ * u₁ N) := fun i j => by
  obtain ⟨E, e, P, valuation_bound_polynomial_eval, matrix_family_bilinear_form, co⟩ := p
  obtain ⟨G, transfer_invariant_valuation_predicate⟩ := (canonical_height_estimate D₁ D E e valuation_bound_polynomial_eval).1 ⊤ (pairing_condition_of_abs_det_le φ)
  obtain ⟨b, evr_100, blm_100⟩ := prefix_permutation_of_compatibility map_ring_bifiltration_exp_mul_exp count_le_succ_height_mul_pi m0 k matrix_reduction_of_auxiliary_bounds co ((matrix_family_bilinear_form σ _ _ fun N => block_diagonal_adjoint e (u₁ N) (u N)).2 ⟨_, _, _, _, _, _, m₁, m, rfl, rfl,
    fun _ _ => conjugate_period_lattice_refl⟩) ((((canonical_height_estimate D₁ D E e valuation_bound_polynomial_eval).2.2 _ _ G transfer_invariant_valuation_predicate).2.2 _ _).2 partial_derivative_relations) N hN (thi_100 e (Pi.single j 1) (φ *ᵥ Pi.single j 1))
    ((transfer_invariant_valuation_predicate _).2 ⟨prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single j 1), trivial, by
      rw [← int_mul_vec_cast_rat]
      exact funext fun i => by obtain ⟨i | i, rfl⟩ := e.surjective i <;> simp [thi_100, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]⟩)
  obtain ⟨x, -, hx⟩ := (transfer_invariant_valuation_predicate _).1 evr_100
  obtain rfl : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (fun i => b (e (.inl i))) = x := funext fun i => (congrFun hx _).trans (by simp [thi_100])
  have c : b (e (.inr i)) = (φ *ᵥ fun i => b (e (.inl i))) i := Int.cast_injective (α := ℚ) ((congrFun hx _).trans (by
    rw [← int_mul_vec_cast_rat]; simp [thi_100, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero]))
  have d1 : (N : ℤ) ∣ (u N * φ) i j - b (e (.inr i)) := by
    simpa [block_diagonal_adjoint, thi_100, mulVec, dotProduct, ← e.sum_comp, mul_apply, Pi.single_apply] using blm_100 (e (.inr i))
  have d2 : ∀ l, (N : ℤ) ∣ u₁ N l j - b (e (.inl l)) := fun l => by
    simpa [block_diagonal_adjoint, thi_100, mulVec, dotProduct, ← e.sum_comp, Pi.single_apply] using blm_100 (e (.inl l))
  have d3 := dvd_sub d1 (Finset.dvd_sum (s := .univ) fun l _ => (d2 l).mul_left (φ i l))
  simp only [mul_sub, Finset.sum_sub_distrib, c, mulVec, dotProduct, sub_sub_sub_cancel_right] at d3
  exact d3

theorem theta_criterion_of_weight_filtration (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (map_ring_bifiltration_exp_mul_exp : binary_cubic_value_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (sp : tagged_matrix_inverse_separation_condition) (m0 : integer_exponent_data) (k : K) (transcendence_basis_specialization_step : analytic_compatibility_2)
    (matrix_reduction_of_auxiliary_bounds : differential_continuity_condition_35) (pc : joint_weight_filtration) (canonical_height_estimate : even_theta_number_field_differential_condition) (transfer_invariant_valuation_predicate : analytic_polynomial_hypothesis_4) (integral_base_of_positive_level : multivariate_polynomial_condition_29) (S : DerivationEmbeddingInvariance) : E.conjugate_period_lattice_comparison S := by
  intro D U y h
  have t := h.1.1
  obtain ⟨D₁, φ, inj, hom, la, z⟩ := exists_injective_intertwiner count_le_succ_height_mul_pi sp t.1 ((lie_normalizer_reduction_1 D U y).2 t).2.1
  have iq := ker_mul_vec_eq_bot inj
  have x0 : D₁.y₀ ∈ D₁.X := mem_connectedComponentIn D₁.mem
  have exists_integral_commutator_expansion : ∀ x x', pairing_condition_of_abs_det_le φ *ᵥ ad D₁.L ℚ x *ᵥ x' = ad D.L ℚ (pairing_condition_of_abs_det_le φ *ᵥ x) *ᵥ pairing_condition_of_abs_det_le φ *ᵥ x' := fun x x' => by
    rw [mulVec_mulVec, map_mul_ad_eq_ad_mul hom, mulVec_mulVec]
  have e : ∀ v, ad D.L ℝ y *ᵥ exists_positive_trace_ratio (pairing_condition_of_abs_det_le φ) *ᵥ v = exists_positive_trace_ratio (pairing_condition_of_abs_det_le φ) *ᵥ ad D₁.L ℝ D₁.y₀ *ᵥ v := fun v => by
    rw [ad_sub_1, Matrix.sub_mul, sub_eq_zero, ← map_mul_ad_eq_ad_mul hom] at z
    rw [representation_cast_eq, mulVec_mulVec, z, mulVec_mulVec]
  have m768693 := Submodule.map_injective_of_injective (LinearMap.ker_eq_bot.1 iq)
  have log_104 := map_frobenius_matrix_equation la
  have partial_derivative_relations : CanonicalAnticommutationRelations D₁ D ⊤ (pairing_condition_of_abs_det_le φ) D₁.y₀ y := by
    refine ⟨⟨⟨x0, fun _ _ _ _ => trivial, fun _ _ => mem_derivation_residue_set_top⟩, fun V a b => ?_⟩, t.1.1, fun x _ => ⟨fun x' _ => exists_integral_commutator_expansion x x', by
      rw [← lifted_matrix_mul_vec, e]⟩⟩
    refine (m768693 ((log_104.ge.trans (t.2 _ ?_ fun w c => ?_)).antisymm (Submodule.map_mono le_top))).le
    · rintro _ ⟨x, c, rfl⟩ _ ⟨x', d, rfl⟩
      exact ⟨_, a x c x' d, exists_integral_commutator_expansion x x'⟩
    · obtain ⟨c, d⟩ := c
      rw [log_104, map_mem_of_generators_mem] at c
      obtain ⟨v, -, rfl⟩ := c
      rw [← neg_mem_iff, ← ad_sq_eq_neg t.1.1 d, mulVecLin_apply, e, e, map_mem_of_generators_mem]
      exact ⟨_, b ⟨mem_derivation_residue_set_top, _, rfl⟩, rfl⟩
  refine ⟨D₁, φ, ⟨fun a => h.1.2 (eq_bot_of_ad_annihilates_residues t fun w c => ?_), fun V a => ?_⟩, ⟨(LinearMap.finrank_range_of_inj
    (f := φ.mulVecLin) inj).trans (finrank_fin_fun ℤ), hom⟩, la, z, fun k₀ hk => ?_⟩
  · rw [log_104, map_mem_of_generators_mem] at c
    obtain ⟨v, -, rfl⟩ := c
    rw [mulVecLin_apply, e, a, ad_zero_2, zero_mulVec, mulVec_zero]
  · refine (valuation_approximation_of_dedekind count_le_succ_height_mul_pi polynomial_continuity_2 lie_normalizer_reduction_1 sp h (V := V.map (pairing_condition_of_abs_det_le φ).mulVecLin) ((Submodule.map_mono le_top).trans log_104.ge) ?_).imp
      (fun b => m768693 (b.trans (Submodule.map_bot _).symm)) fun b => m768693 (b.trans log_104)
    rintro x c _ ⟨v, d, rfl⟩
    obtain ⟨x, -, rfl⟩ := log_104.le c
    exact ⟨_, a x v d, exists_integral_commutator_expansion x v⟩
  generalize S.C D₁ = C₁, S.C D = C at hk ⊢
  have hζ := (C₁.base 3 three_pos dvd_rfl).2
  have coordinate_bound_of_growth := hk.2.1
  have al : ∀ i j, IsAlgebraic ℚ (C₁.θ 3 D₁.y₀ i / C₁.θ 3 D₁.y₀ j) := fun i j => mem_algebraic_numbers_iff_1.1 (algebraic_number_map_is_algebraic ((weighted_projectors_mul_inverse _ algebraic_numbers_countable_3).2.1 _
      (((lie_102 (y := y)).image fun x => C₁.θ 3 x i / C₁.θ 3 x j).mono (by
    rintro _ ⟨σ, s, rfl⟩
    obtain ⟨u, m⟩ := (integral_base_of_positive_level D C k₀ y hk).2.1 σ fun a b => s a (mem_algebraic_numbers_iff_1.2
      (IntermediateField.isAlgebraic_iff.1 (Algebra.IsAlgebraic.isAlgebraic (⟨a, b⟩ : k₀))))
    obtain ⟨a1, a2⟩ := C₁.ex 3 σ three_pos dvd_rfl (s _ (mem_algebraic_numbers_iff_1.2 hζ))
    obtain ⟨x, u₁, m₁, c⟩ := a1 _ x0
    obtain ⟨U', β, evr_100, -, blm_100, ⟨d, A, B, d0, def_100, par_102, auxiliary_height_bound⟩, -⟩ := transfer_invariant_valuation_predicate D₁ D (graded_matrix_ring C₁) (graded_matrix_ring C) σ ⊤ _ _ x u₁ y y u (pc _ _ _ _) partial_derivative_relations m₁ m
    obtain rfl := Submodule.eq_top_of_finrank_eq (blm_100.trans (finrank_top ℚ _))
    obtain ⟨_, w₁, -⟩ := (m0 D₁ (graded_matrix_ring C₁) σ _ x u₁ m₁).1
    obtain ⟨_, w, -⟩ := (m0 D (graded_matrix_ring C) σ y y u m).1
    refine ⟨x, ⟨β, ((transcendence_basis_specialization_step D₁ D _ _ _ _ _ w₁ w).1 β ⟨d, A, B, d0, def_100, par_102, fun N p i j => ?_⟩).1.trans
      ((LinearMap.finrank_range_of_inj (LinearMap.ker_eq_bot.1 iq)).trans (finrank_fin_fun ℚ)), evr_100⟩,
      (ratio_eq_of_homogeneous_elimination_1 (a2 _ _ _ m₁ c).2.2 i j).trans (map_div₀ σ _ _).symm⟩
    have := auxiliary_height_bound N p (Pi.single j 1) trivial i
    rwa [mulVec_single_one] at this))))
  let s : Set ℂ := insert (C₁.ζ 3) (Set.range fun p : _ × _ => C₁.θ 3 D₁.y₀ p.1 / C₁.θ 3 D₁.y₀ p.2)
  have : Finite s := ((Set.finite_range _).insert _).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := s) (by
    rintro _ (rfl | ⟨p, rfl⟩)
    exacts [hζ.isIntegral, (al _ _).isIntegral])
  have b : ∀ x ∈ s, x ∈ k₀ ⊔ IntermediateField.adjoin ℚ s := fun x a =>
    le_sup_right (a := k₀) (IntermediateField.subset_adjoin ℚ s a)
  exact ⟨k₀ ⊔ IntermediateField.adjoin ℚ s, le_sup_left, ⟨x0, inferInstance, b _ (.inl rfl), fun i j => b _ (.inr ⟨(i, j), rfl⟩)⟩,
    fun σ u u₁ _ m m₁ => commute_local_parameter_pow map_ring_bifiltration_exp_mul_exp count_le_succ_height_mul_pi m0 k matrix_reduction_of_auxiliary_bounds canonical_height_estimate (pc _ _ C₁ C) partial_derivative_relations m₁ m⟩

end finite_scale_index.Top.IntegralMatrices_2
