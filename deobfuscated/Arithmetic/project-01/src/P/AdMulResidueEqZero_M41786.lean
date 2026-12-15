import P.ValuationBoundLeOfCompatible_M24189
import P.ExpMulExpNeg_M62028

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.L
open Matrix Module
open Filter Topology
open NormedSpace (exp)
variable {D : IsHypersurfacePresentation} {U : RootCorootAxioms D.n} {x y : complex_coordinate_condition D.n ℝ}

theorem lie_compatible_common_denominator (h : D.lie_subspace_compatible U y) : D.lie_subspace_compatible (D.exists_common_valuation_denominator U) y :=
  ⟨h.1, fun z a w b => mem_matrix_centralizer_iff.2 fun x c => by rw [exists_section_derivative_matrix, mem_matrix_centralizer_iff.1 a x c, mem_matrix_centralizer_iff.1 b x c, ad_zero_2, zero_mulVec,
    mulVec_zero, add_zero], fun z a => mem_centralizer_iff_ad_mul_vec_eq_zero.2 fun x c => by
      rw [exists_section_derivative_matrix, mem_centralizer_iff_ad_mul_vec_eq_zero.1 (rational_cast_mem_real_span a) x c, mulVec_zero, add_zero, ad_mul_vec_eq_neg_swap x, ad_neg_2, neg_mulVec,
        mem_centralizer_iff_ad_mul_vec_eq_zero.1 (rational_cast_mem_real_span a) _ (ad_mem_of_mem_derivation_residue h.2.2 x c), neg_zero]⟩
theorem ad_mul_residue_eq_zero (h : D.aev_100 U = ⊥) : ∀ x ∈ derivation_residue_set U, ∀ z ∈ derivation_residue_set U, ad D.L ℝ x *ᵥ z = 0 :=
  fun x a z b => mem_centralizer_iff_ad_mul_vec_eq_zero.1 (derivation_residue_set_le_iff.2 (fun w c => mem_matrix_centralizer_iff.2 fun v e =>
    h.le (Submodule.subset_span ⟨v, e, w, c, rfl⟩)) b) x a
theorem residue_condition_iff_inf_eq_bot (h : y ∈ D.X) : D.complex_matrix_function_condition y ↔ derivation_residue_set (D.subobject_of_weighted_submodule y) ⊓ D.pp y = ⊥ := by
  have M := small_range_sequence_of_det h
  refine ⟨fun c => eq_bot_iff.2 fun w a => neg_eq_zero.1 (by
    rw [← ad_sq_eq_neg h a.2, ad_mul_residue_eq_zero c.2 y M.2.2 w a.1, mulVec_zero]), fun c => ⟨h, Submodule.span_eq_bot.2 ?_⟩⟩
  rintro _ ⟨x, a, z, b, rfl⟩
  refine mem_matrix_centralizer_iff.1 (sInf_le (s := {U | D.Sub U ∧ y ∈ derivation_residue_set U}) ⟨(lie_compatible_common_denominator (lie_compatible_of_small_range M)).2.1, mem_centralizer_iff_ad_mul_vec_eq_zero.2 fun w e => ?_⟩ b) x a
  rw [ad_mul_vec_eq_neg_swap, neg_eq_zero]
  exact c.le ⟨ad_mem_of_mem_derivation_residue (lie_compatible_of_small_range M).2.2 w e, w, rfl⟩

section
open scoped Matrix.Norms.Operator
theorem exp_mul_vec_mem_of_invariant {n : ℕ} {V : Submodule ℝ (complex_coordinate_condition n ℝ)} {A : transform_compatible n ℝ} (h : ∀ v ∈ V, A *ᵥ v ∈ V) : ∀ v ∈ V, exp A *ᵥ v ∈ V := by
  let S : Subalgebra ℝ (transform_compatible n ℝ) := ⟨⟨⟨⟨{A | ∀ v ∈ V, A *ᵥ v ∈ V}, fun a b v c => by
    rw [← mulVec_mulVec]; exact a _ (b v c)⟩, fun v c => (one_mulVec v).symm ▸ c⟩, fun a b v c =>
    (add_mulVec _ _ v).symm ▸ add_mem (a v c) (b v c), fun v _ => (zero_mulVec v).symm ▸ zero_mem V⟩, fun r v c => by
      rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem r c⟩
  exact NormedSpace.exp_mem (R := ℝ) (s := S) S.toSubmodule.closed_of_finiteDimensional h
theorem exists_strict_deriv_exp_action {n : ℕ} (a : complex_coordinate_condition n ℝ →ₗ[ℝ] transform_compatible n ℝ) (P : transform_compatible n ℝ) (y : complex_coordinate_condition n ℝ) : ∃ f : complex_coordinate_condition n ℝ →L[ℝ] complex_coordinate_condition n ℝ,
    (∀ v, f v = P *ᵥ v + a v *ᵥ y) ∧ HasStrictFDerivAt (fun v => exp (a v) *ᵥ (y + P *ᵥ v)) f 0 := by
  let B : transform_compatible n ℝ →L[ℝ] complex_coordinate_condition n ℝ →L[ℝ] complex_coordinate_condition n ℝ := (toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  have h1 : HasStrictFDerivAt exp (1 : transform_compatible n ℝ →L[ℝ] transform_compatible n ℝ) (a.toContinuousLinearMap 0) :=
    (map_zero a.toContinuousLinearMap).symm ▸ hasStrictFDerivAt_exp_zero
  exact ⟨_, fun v => by simp [B, add_comm]; rfl, ((B.hasStrictFDerivAt.comp 0 (h1.comp 0
    a.toContinuousLinearMap.hasStrictFDerivAt)).clm_apply ((B P).hasStrictFDerivAt.const_add y) :)⟩
end

theorem eventually_exists_nearby_commuting_point {V : Submodule ℝ (complex_coordinate_condition D.n ℝ)} (h : y ∈ D.X) (s : Lie.Sub D.L V) (m : y ∈ V) {O} (o : O ∈ 𝓝 y) :
    ∀ᶠ t : V in 𝓝 ⟨y, m⟩, ∃ x ∈ O, x ∈ D.X ∧ x ∈ V ∧ ad D.L ℝ t *ᵥ x = 0 := by
  obtain ⟨π, hπ⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
  replace hπ : ∀ v (a : v ∈ V), π v = ⟨v, a⟩ := fun v a => LinearMap.congr_fun hπ ⟨v, a⟩
  obtain ⟨f, f1, f2⟩ := exists_strict_deriv_exp_action (matrix_to_derivation_polynomial D.L ℝ ∘ₗ (ad D.L ℝ y).mulVecLin) (1 + ad D.L ℝ y ^ 2) y
  obtain ⟨g, -, g2⟩ := exists_strict_deriv_exp_action (matrix_to_derivation_polynomial D.L ℝ ∘ₗ (ad D.L ℝ y).mulVecLin) 0 y
  simp only [LinearMap.comp_apply, mulVecLin_apply, ← ad_eq_structure_matrix, zero_mulVec, add_zero, add_mulVec, one_mulVec, pow_two,
    ← mulVec_mulVec, ad_mul_vec_eq_neg_swap (_ *ᵥ _) y, add_neg_cancel_right] at f1 f2 g2
  have e := (π.toContinuousLinearMap.hasStrictFDerivAt.comp (0 : V) (HasStrictFDerivAt.comp (f := V.subtypeL) (0 : V) f2
    V.subtypeL.hasStrictFDerivAt)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun v =>
      ⟨v, (congrArg π (f1 v)).trans (hπ v v.2)⟩)
  have e0 : exp (ad D.L ℝ (ad D.L ℝ y *ᵥ 0)) = 1 := by rw [mulVec_zero, ad_zero_2, NormedSpace.exp_zero]
  simp only [map_zero, e0, mulVec_zero, add_zero, one_mulVec, LinearMap.coe_toContinuousLinearMap', hπ y m, ad_zero_2,
    NormedSpace.exp_zero] at e
  rw [← e, eventually_map]
  refine ((ContinuousAt.comp (f := V.subtypeL) (x := 0) g2.continuousAt V.subtypeL.continuous.continuousAt).eventually_mem
    (by simpa [ad_zero_2] using o)).mono fun v a => ?_
  have k := exp_mul_vec_mem_of_invariant (s _ (s y m v v.2))
  refine ⟨_, a, exp_ad_mem _ h, k y m, ?_⟩
  rw [hπ _ (by exact k _ (add_mem m (add_mem v.2 (s y m _ (s y m v v.2)))))]
  refine ((map_exp_ad_eq_conj _).exists_integral_commutator_expansion _ _).symm.trans ?_
  rw [ad_mul_vec_eq_neg_swap (_ + _), mulVec_add, mulVec_add, ad_mul_vec_self_1, ad_sq_eq_neg (x := ad D.L ℝ y *ᵥ _) h ⟨_, rfl⟩]
  simp

theorem polynomial_continuity_of_matrix_extension (hc : Lie.bounded_convex_lie_chart_laws) (co : Lie.matrix_extension_property) : F.polynomial_continuity_condition_4 := by
  refine fun D => ⟨?_, fun y h => (residue_condition_iff_inf_eq_bot h).trans (by
    rw [← Submodule.finrank_eq_zero, finrank_residue_inf_plane (lie_compatible_of_small_range (small_range_sequence_of_det h)), IsHypersurfacePresentation.sd]; omega), fun U y h =>
      mem_closure_iff_nhds.2 fun O o => ?_⟩
  · have : Countable (RootCorootAxioms D.n) := Function.Surjective.countable
      (f := fun s : Finset (complex_coordinate_condition D.n ℚ) => Submodule.span ℚ (s : Set (complex_coordinate_condition D.n ℚ))) fun U => IsNoetherian.noetherian U
    refine Set.MapsTo.countable_of_injOn (Set.mapsTo_univ D.subobject_of_weighted_submodule _) (fun x a y b e => ?_) Set.countable_univ
    obtain ⟨c, c1, c2⟩ := exists_geometric_bound_of_generators hc co b.1 a.1
    have M := small_range_sequence_of_det b.1
    exact sub_eq_zero.1 ((c2 ⊥ (fun _ _ z k => (congrArg _ k).trans (mulVec_zero _)) fun z k =>
      (congrArg _ k).trans (mulVec_zero _)).2 (((residue_condition_iff_inf_eq_bot b.1).1 b).le ⟨(c2 _ (lie_sub_of_sub M.2.1) (lie_sub_of_sub M.2.1 y M.2.2)).1
        (sub_mem (e ▸ (small_range_sequence_of_det a.1).2.2) M.2.2), c1⟩))
  have c : Continuous (ad D.L ℝ) := (matrix_to_derivation_polynomial D.L ℝ).continuous_of_finiteDimensional
  obtain ⟨p, p1, q, bracket_quadratic_form_le, exists_coordinate_slice_degree_lt_three⟩ := eventually_prod_iff.1 (nhds_prod_eq.ge ((((c.comp continuous_fst).add (continuous_const.add
    ((c.comp continuous_snd).pow 2))).matrix_det.continuousAt (x := (y, y))).eventually_ne (det_ne_zero_of_right_inverse
      (A := ad D.L ℝ y + (1 + ad D.L ℝ y ^ 2)) (B := 1 + ad D.L ℝ y ^ 2 - ad D.L ℝ y) (by
        linear_combination (norm := noncomm_ring) ad D.L ℝ y * (connectedComponentIn_subset _ _ h.1).1))))
  have d : y ∈ closure (cartier_operator_of_perfect_field '' (U : Set (complex_coordinate_condition D.n ℚ))) := by
    refine Submodule.span_induction (fun _ a => subset_closure a) (subset_closure ⟨0, U.zero_mem,
      funext fun _ => Rat.cast_zero⟩) (fun _ _ _ _ a b => map_mem_closure₂ continuous_add a b ?_)
      (fun t _ _ a => map_mem_closure₂ continuous_smul (Rat.denseRange_cast t) a ?_) h.2.2
    · rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, add_mem a b, perfect_field_map_add u v⟩
    · rintro _ ⟨t, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, U.smul_mem t b, funext fun _ => Rat.cast_mul _ _⟩
  have f := eventually_exists_nearby_commuting_point h.1 (lie_sub_of_sub h.2.1) h.2.2 (inter_mem o bracket_quadratic_form_le)
  rw [nhds_subtype_eq_comap, eventually_comap] at f
  obtain ⟨_, ⟨t1, t2⟩, t, matrix_submodule_bound_combined, rfl⟩ := mem_closure_iff_nhds.1 d _ (p1.and f)
  obtain ⟨x, ⟨x0, x1⟩, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two⟩ := t2 ⟨_, rational_cast_mem_real_span matrix_submodule_bound_combined⟩ rfl
  refine ⟨x, x0, ⟨deformed_anticommutator, sub_mem cubic_parameter_bound h.2.2⟩, (residue_condition_iff_inf_eq_bot deformed_anticommutator).2 (eq_bot_iff.2 fun w a => eq_zero_of_mulVec_eq_zero (exists_coordinate_slice_degree_lt_three t1 x1) ?_)⟩
  have z : ∀ w, w ∈ derivation_residue_set (Submodule.comap (ad D.L ℚ t).mulVecLin ⊥) ↔ ad D.L ℝ (cartier_operator_of_perfect_field t) *ᵥ w = 0 := fun w => by
    rw [mem_residue_set_comap, ad_rat_cast_2, eq_bot_iff.2 (mul_vec_mem_of_generators.2 fun v (e : v = 0) => e ▸ funext fun _ => Rat.cast_zero),
      Submodule.mem_bot]
  show (ad D.L ℝ (cartier_operator_of_perfect_field t) + (1 + ad D.L ℝ x ^ 2)) *ᵥ w = 0
  rw [add_mulVec, add_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, ad_sq_eq_neg deformed_anticommutator a.2, add_neg_cancel, add_zero]
  refine (z w).1 (derivation_residue_set_le_iff.2 (sInf_le (s := {U | D.Sub U ∧ x ∈ derivation_residue_set U}) ⟨fun u b v e => ?_, (z x).2 delta_le_initial_mul_pow_two⟩) a.1)
  replace b : ad D.L ℚ t *ᵥ u = 0 := b
  replace e : ad D.L ℚ t *ᵥ v = 0 := e
  show ad D.L ℚ t *ᵥ ad D.L ℚ u *ᵥ v = 0
  rw [exists_section_derivative_matrix, b, e, ad_zero_2, zero_mulVec, mulVec_zero, add_zero]

end finite_scale_index.L
