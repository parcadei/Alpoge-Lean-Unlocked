import P.TendstoOfFlatValuationTransfer_M60517
import P.MulMemBoth_M98012
import P.IntegralBaseOfPositiveLevel_M95768

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.admissible_weight
open finite_scale_index.fib_100 hiding k
open Matrix finite_scale_index.L finite_scale_index.fib_100.int_102 finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization finite_scale_index.dist_le_of_observable_family_close.T
open finite_scale_index.integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials filtered_action_condition PadicComplexValuation admissible_real_coordinates ScaledLaurentMonomialData GermExpressionBound)

open LieAlgebra LieModule in
theorem exists_finite_coordinates_of_rel_prime {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℂ 𝔤] [FiniteDimensional ℂ 𝔤] [IsKilling ℂ 𝔤] (H : LieSubalgebra ℂ 𝔤)
    (a : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0) (a' : ∀ y, (∀ x ∈ H, ⁅y, x⁆ ∈ H) → y ∈ H) (S : Set (Module.End ℂ 𝔤))
    (h : ∀ A ∈ S, ∀ x ∈ H, A x = 0 ∧ ∀ y, A ⁅x, y⁆ = ⁅x, A y⁆) : ∀ A ∈ S, ∀ B ∈ S, A * B = B * A := by
  have : IsLieAbelian H := ⟨fun x y => Subtype.ext (a _ x.2 _ y.2)⟩
  have : H.IsCartanSubalgebra := ⟨inferInstance, le_antisymm (fun y m => a' y ((H.mem_normalizer_iff y).1 m)) H.le_normalizer⟩
  have k : ∀ χ : Weight ℂ H 𝔤, ∀ A ∈ S, ∀ y ∈ genWeightSpace 𝔤 χ, ∃ c : ℂ, c • y = A y := fun χ A m y q => by
    by_cases frame_residual : y = 0
    · exact ⟨0, by simp [frame_residual]⟩
    by_cases z : χ.IsZero
    · exact ⟨0, (zero_smul ℂ y).trans (h A m y ((rootSpace_zero_eq ℂ 𝔤 H).le (z.eq ▸ q))).1.symm⟩
    have e : ∀ x : H, ⁅x.1, y⁆ = χ x • y := IsKilling.lie_eq_smul_of_mem_rootSpace q
    exact ((finrank_eq_one_iff_of_nonzero' (⟨y, q⟩ : rootSpace H χ) fun w => frame_residual (congrArg Subtype.val w)).1
      (IsKilling.finrank_rootSpace_eq_one χ z) ⟨A y, (mem_genWeightSpace _ _ _).2 fun x => ⟨1, by
        simpa [sub_eq_zero, e] using ((h A m x x.2).2 y).symm⟩⟩).imp fun c => congrArg Subtype.val
  refine fun A m B m' => LinearMap.ext fun y => ?_
  refine LieSubmodule.iSup_induction _ (motive := fun y => (A * B) y = (B * A) y) ((iSup_genWeightSpace_eq_top' ℂ H 𝔤).ge trivial)
    (fun χ y q => ?_) (by simp) fun y z i j => by simp only [map_add, i, j]
  obtain ⟨c, e⟩ := k χ A m y q
  obtain ⟨c', e'⟩ := k χ B m' y q
  simp only [Module.End.mul_apply, ← e, ← e', map_smul, smul_comm c]
theorem coordinate_derivative_of_simple_root (sp : tagged_matrix_inverse_separation_condition) : continuous_differential_condition := by
  intro D y cm A B h
  have hd := fun a => descends_to_subfield.mem_iff_centralizes (a := a) cm.1
  have scaled_det_eq_of_mem_span : D.subobject_of_weighted_submodule y ≤ D.exists_common_valuation_denominator (D.subobject_of_weighted_submodule y) := fun a m => mem_matrix_centralizer_iff.2 fun x k => cm.2.le (Submodule.subset_span ⟨x, k, a, m, rfl⟩)
  obtain ⟨U, ⟨u1, mem_subfield_of_algebraic_sequence⟩, homogeneous_relation_matrix⟩ := set_has_maximal_iff_noetherian.2 (inferInstance : IsNoetherian ℚ (complex_coordinate_condition D.n ℚ))
    {U | D.subobject_of_weighted_submodule y ≤ U ∧ U ≤ D.exists_common_valuation_denominator U} ⟨_, le_rfl, scaled_det_eq_of_mem_span⟩
  have hU : ∀ a ∈ D.exists_common_valuation_denominator U, centralizes_rational_vector D y a := fun a m => (hd a).1 (mem_matrix_centralizer_iff.2 fun x k => mem_matrix_centralizer_iff.1 m x (u1 k))
  have n : ∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x ∈ U) → a ∈ U := fun a k => by
    have c : ∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0 := fun x m => funext fun i => Rat.cast_eq_zero.1 (congrFun (((sp D).2 y cm.1).2.1 _
      (hU _ (mem_subfield_of_algebraic_sequence (k x m))) (by
        rw [killing_pairing_ne_zero, local_approximation_bound.real_cast_bilinear_form, congrArg₂ dotProduct (ad_mul_vec_eq_neg_swap a x) rfl, neg_dotProduct, ad_skew_adjoint, mem_matrix_centralizer_iff.1 (mem_subfield_of_algebraic_sequence (k x m)) x m]; simp)) i)
    by_contra q
    refine homogeneous_relation_matrix (U ⊔ .span ℚ {a}) ⟨le_sup_of_le_left u1, fun z i => mem_matrix_centralizer_iff.2 fun w j => ?_⟩ (Submodule.lt_sup_iff_notMem.2 q)
    obtain ⟨z, i', _, ⟨s, rfl⟩, rfl⟩ := by simpa only [Submodule.mem_sup, Submodule.mem_span_singleton] using i
    obtain ⟨w, j', _, ⟨t, rfl⟩, rfl⟩ := by simpa only [Submodule.mem_sup, Submodule.mem_span_singleton] using j
    simp [ad_add_3, ad_smul_of_comm_ring, add_mulVec, mulVec_add, smul_mulVec, mulVec_smul, mem_matrix_centralizer_iff.1 (mem_subfield_of_algebraic_sequence i') w j', ad_mul_vec_self_1, ad_mul_vec_eq_neg_swap w a, c w j', c z i']
  letI := LT.mul_mem_both D.L ℂ; letI := LT.la D.L ℂ
  haveI := LT.integral_system_member_spec D.L ℂ D.mem
  let κ := Rat.castHom ℂ
  have e1 : ∀ (M : transform_compatible D.n ℚ) x, M.map κ *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x) = block_mem_lie_algebra_iff (cartier_operator_of_perfect_field (M *ᵥ x)) := fun M x => funext fun i => by
    simp [κ, block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, mulVec, dotProduct]
  have e2 : ∀ x, ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x)) = (ad D.L ℚ x).map κ := fun x => (congrArg _ (funext fun i => by simp [κ, block_mem_lie_algebra_iff, cartier_operator_of_perfect_field])).trans
    (map_ad_integral_lie_bracket D.L κ x).symm
  have ext : ∀ {E : Type} [AddCommGroup E] [Module ℂ E] (f : complex_coordinate_condition D.n ℂ →ₗ[ℂ] E), (∀ x ∈ U, f (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x)) = 0) → ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, f x = 0 :=
    fun f k => (Submodule.span_le (p := LinearMap.ker f)).2 (Set.image_subset_iff.2 k)
  have norm_bound_operator_action : ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, ∀ z ∈ exists_uniform_bound_of_small_sq_integral U, ad D.L ℂ x *ᵥ z = 0 := fun x i => ext (mulVecLin _) fun z j => (ad_mul_vec_eq_neg_swap _ _).trans (neg_eq_zero.2
    (ext (mulVecLin _) (fun w k => by rw [mulVecLin_apply, e2, e1, mem_matrix_centralizer_iff.1 (mem_subfield_of_algebraic_sequence k) z j]; ext; simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field]) x i))
  have k : ∀ M : transform_compatible D.n ℚ, (∀ a, centralizes_rational_vector D y a → M *ᵥ a = 0 ∧ Commute M (ad D.L ℚ a)) → ∀ x ∈ exists_uniform_bound_of_small_sq_integral U, M.map κ *ᵥ x = 0 ∧
      ∀ z, M.map κ *ᵥ ad D.L ℂ x *ᵥ z = ad D.L ℂ x *ᵥ M.map κ *ᵥ z := fun M q x i =>
    ⟨ext (mulVecLin _) (fun w j => by rw [mulVecLin_apply, e1, (q w (hU w (mem_subfield_of_algebraic_sequence j))).1]; ext; simp [block_mem_lie_algebra_iff, cartier_operator_of_perfect_field]) x i, fun z => by
      rw [mulVec_mulVec, mulVec_mulVec]
      exact congrArg (· *ᵥ z) (sub_eq_zero.1 (ext ((LinearMap.mulLeft ℂ (M.map κ) - LinearMap.mulRight ℂ (M.map κ)) ∘ₗ matrix_to_derivation_polynomial D.L ℂ)
        (fun w j => sub_eq_zero.2 (show M.map κ * ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field w)) = ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field w)) * M.map κ by
          rw [e2, ← Matrix.map_mul, ← Matrix.map_mul, (q w (hU w (mem_subfield_of_algebraic_sequence j))).2]) ) x i))⟩
  have := exists_finite_coordinates_of_rel_prime ⟨exists_uniform_bound_of_small_sq_integral U, fun i j => (norm_bound_operator_action _ i _ j).symm.subst (motive := (· ∈ exists_uniform_bound_of_small_sq_integral U)) (zero_mem _)⟩ norm_bound_operator_action (fun z q => mem_cell_iff_scaled_bounds.2 fun φ => n _ fun x i => by
      have := mem_cell_iff_scaled_bounds.1 (q _ (Submodule.subset_span ⟨x, i, rfl⟩)) φ
      rw [ad_mul_vec_eq_neg_swap, neg_mem_iff]
      convert neg_mem this using 1
      change _ = -(φ ∘ (ad D.L ℂ z *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field x)))
      rw [ad_mul_vec_eq_neg_swap z, e2]
      ext j; simp [κ, mulVec, dotProduct, ← Rat.smul_def]) {toLin' (A.map κ), toLin' (B.map κ)} (by
      rintro _ (rfl | rfl)
      exacts [k A fun a i => ⟨(h a i).1, (h a i).2.2.1⟩, k B fun a i => ⟨(h a i).2.1, (h a i).2.2.2⟩]) _ (.inl rfl) _ (.inr rfl)
  exact Matrix.map_injective κ.injective (toLin'.injective (by simp only [Matrix.map_mul, toLin'_mul]; exact this))

theorem map_mul_rational {n : ℕ} (φ : period_map_absolute_value_bound →ₗ[ℚ] ℚ) (A : transform_compatible n ℚ) (g : transform_compatible n period_map_absolute_value_bound) : (map_mod_principal A * g).map φ = A * g.map φ ∧ (g * map_mod_principal A).map φ = g.map φ * A := by
  constructor <;> ext i j <;> simp [mul_apply, map_mod_principal, mul_comm (g _ _), ← Algebra.smul_def, mul_comm (φ _)]
theorem commute_of_linear_images {n : ℕ} {g g' : transform_compatible n period_map_absolute_value_bound} (h : ∀ φ ψ : period_map_absolute_value_bound →ₗ[ℚ] ℚ, Commute (g.map φ) (g'.map ψ)) : Commute g g' := by
  classical
  let b := Module.Basis.ofVectorSpace ℚ period_map_absolute_value_bound
  have e : ∀ g : transform_compatible n period_map_absolute_value_bound, ∃ s : Finset _, g = ∑ i ∈ s, b i • map_mod_principal (g.map (b.coord i)) := fun g =>
    ⟨Finset.univ.biUnion fun a : Fin n × Fin n => (b.repr (g a.1 a.2)).support, Matrix.ext fun i j => by
      rw [← b.linearCombination_repr (g i j), Finsupp.linearCombination_apply, Matrix.sum_apply]
      exact (Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun a : Fin n × Fin n => (b.repr (g a.1 a.2)).support)
        (Finset.mem_univ (i, j))) (fun k c => c • b k) fun _ _ => zero_smul _ _).trans (Finset.sum_congr rfl fun k _ => by
          rw [Matrix.smul_apply, smul_eq_mul, mul_comm, Algebra.smul_def]; rfl)⟩
  obtain ⟨s, e1⟩ := e g
  obtain ⟨t, e2⟩ := e g'
  rw [e1, e2]
  exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => (Commute.smul_left (show _ * _ = _ * _ by
    rw [← map_mod_principal_mul, ← map_mod_principal_mul, h]) _).smul_right _
theorem valuation_matrix_approximation (cartan_sum_bracket_generators : polynomial_family_property_1) (transformed_chart_value : continuous_differential_condition) {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {σ τ y u v} (cm : D.complex_matrix_function_condition y) (m : C.GaloisLevelCompatibility σ y y u) (m' : C.GaloisLevelCompatibility τ y y v) :
    ∀ N, 0 < N → ConjugatePeriodLattice N (u N * v N) (v N * u N) := by
  have k : ∀ σ u, C.GaloisLevelCompatibility σ y y u → ∀ (φ : period_map_absolute_value_bound →ₗ[ℚ] ℚ) a, centralizes_rational_vector D y a → (rational_matrix_bound_base u - 1).map φ *ᵥ a = 0 ∧ Commute ((rational_matrix_bound_base u - 1).map φ) (ad D.L ℚ a) :=
    fun σ u m φ a h => by
    obtain ⟨u', w, -⟩ := (local_matrix_mul_vec_mem D (graded_matrix_ring C) σ _ _ u m).1
    obtain ⟨d, A, -, p, e, -⟩ := exists_common_denominator_pair a a
    have f := (mul_vec_skew_adjoint_eq w.c).1 ⟨d, A, A, p, e, e, fun N q i => cartan_sum_bracket_generators D C σ y u m A (by
      rw [e, show cartier_operator_of_perfect_field ((d : ℚ) • a) = (d : ℝ) • cartier_operator_of_perfect_field a from funext fun i => by simp [cartier_operator_of_perfect_field], mulVec_smul, show _ *ᵥ cartier_operator_of_perfect_field a = 0 from h,
        smul_zero]) N i q⟩
    refine ⟨funext fun i => ?_, show _ * _ = _ * _ by
      rw [← (map_mul_rational φ _ _).1, ← (map_mul_rational φ _ _).2, ← adjoint_reduction_eq, sub_mul, mul_sub, w.h, f, one_mul, mul_one]⟩
    have : (rational_matrix_bound_base u - 1) *ᵥ skew_adjoint_of_hermitian_contraction a = 0 := by rw [sub_mulVec, f, one_mulVec, sub_self]
    generalize rational_matrix_bound_base u - 1 = g at this
    simpa [mulVec, dotProduct, skew_adjoint_of_hermitian_contraction, mul_comm (g _ _), ← Algebra.smul_def, mul_comm (φ _)] using congrArg φ (congrFun this i)
  have := commute_of_linear_images fun φ ψ => transformed_chart_value D y cm _ _ fun a h => ⟨(k σ u m φ a h).1, (k τ v m' ψ a h).1, (k σ u m φ a h).2, (k τ v m' ψ a h).2⟩
  rw [conjugate_period_lattice_iff_local ((cyclotomic_exponents_compatible m).mul (cyclotomic_exponents_compatible m')) ((cyclotomic_exponents_compatible m').mul (cyclotomic_exponents_compatible m)), surjective_intertwiner_comp_automorphism, surjective_intertwiner_comp_automorphism]
  simpa only [sub_add_cancel] using ((this.add_left (Commute.one_left _)).add_right (Commute.one_right _)).eq
theorem exists_bounded_conjugate_fields (s : Finset ℂ) : ∃ (k : IntermediateField ℚ ℂ) (_ : NumberField k), ∀ σ : ℂ ≃+* ℂ,
    (∀ a ∈ k, σ a = a) ↔ ∀ a ∈ s, IsAlgebraic ℚ a → σ a = a :=
  haveI := (s.finite_toSet.sep (IsAlgebraic ℚ)).to_subtype
  haveI := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := {a ∈ (s : Set ℂ) | IsAlgebraic ℚ a}) fun _ m => m.2.isIntegral
  ⟨.adjoin ℚ {a ∈ (s : Set ℂ) | IsAlgebraic ℚ a}, {}, fun σ => ⟨fun h a i j => h a (IntermediateField.subset_adjoin _ _ ⟨i, j⟩), fun h =>
    (Subfield.closure_le (t := σ.toRingHom.eqLocusField (.id ℂ))).2 (by
      rintro a (⟨q, rfl⟩ | ⟨i, j⟩); exacts [map_ratCast σ q, h a i j])⟩⟩
theorem parametric_data_of_analytic_matrix (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (polynomial_continuity_condition_holds_1 : F.polynomial_continuity_condition_4) (polynomial_elimination_of_local_criteria : F.polynomial_elimination_condition_11) {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) {y} (cm : D.complex_matrix_function_condition y) : NaturalScalarFamilyCondition C y :=
  ⟨cm.1, fun i j => mem_algebraicClosure_iff.1 (theta_ratio_algebraic weighted_projectors_mul_inverse polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria C three_pos dvd_rfl cm i j)⟩

theorem number_field_polynomial_valuation_1 : valuation_polynomial_bound_of_elimination := by
  classical
  intro weighted_projectors_mul_inverse polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria fr cartan_sum_bracket_generators transformed_chart_value D C y p v cm hp
  have al := parametric_data_of_analytic_matrix weighted_projectors_mul_inverse polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria C cm
  obtain ⟨k, _, hk⟩ := exists_bounded_conjugate_fields (scale_separation_estimates_1 C 3 y)
  obtain ⟨t, ta, norm_bound_operator_action⟩ := fixed_of_commutator_condition hp v.V v.lt k
  refine ⟨insert t (scale_separation_estimates_1 C 3 y), fun Q q => ⟨al, fun σ i f => ?_⟩⟩
  have f' := fun a m => f a (Finset.mem_insert_of_mem m)
  obtain ⟨u, m, -⟩ := exists_galois_compatible_lattice weighted_projectors_mul_inverse three_pos dvd_rfl al f'
  refine ⟨u, m, fun j => ?_⟩
  have q' := is_dependent_over_set_pow q j
  generalize Q ^ j = M at q'
  have o : C.GaloisLevelCompatibility (1 : ℂ ≃ₐ[k] ℂ).toRingEquiv y y fun _ => 1 := (C.one y cm.1 _ _).2 ⟨1, one_mem _, (local_approximation_bound.one_matrix_action y).symm, fun _ _ => conjugate_period_lattice_refl⟩
  have mu : ∀ {g g' : ℂ ≃ₐ[k] ℂ} {u u'}, C.GaloisLevelCompatibility g.toRingEquiv y y u → C.GaloisLevelCompatibility g'.toRingEquiv y y u' →
      C.GaloisLevelCompatibility (g * g').toRingEquiv y y fun N => u N * u' N := fun a b => C.mul _ _ _ _ _ _ _ b a
  have mk : ∀ g : ℂ ≃ₐ[k] ℂ, ∃ u u', C.GaloisLevelCompatibility g.toRingEquiv y y u ∧ C.GaloisLevelCompatibility g⁻¹.toRingEquiv y y u' ∧ ConjugatePeriodLattice M (u M * u' M) 1 := fun g =>
    let ⟨u, a, _⟩ := exists_galois_compatible_lattice weighted_projectors_mul_inverse three_pos dvd_rfl al ((hk g.toRingEquiv).1 fun a m => g.commutes ⟨a, m⟩)
    let ⟨u', b, c⟩ := C.inv _ _ _ _ a
    ⟨u, u', a, b, reverse_mul_congruent_one (c M q'.1)⟩
  obtain ⟨u', m', c⟩ := norm_bound_operator_action ⟨⟨⟨{g | ∃ u, C.GaloisLevelCompatibility g.toRingEquiv y y u ∧ ConjugatePeriodLattice M (u M) 1}, fun ⟨_, a, b⟩ ⟨_, c, d⟩ =>
    ⟨_, mu a c, by simpa using conjugate_period_lattice_mul b d⟩⟩, _, o, conjugate_period_lattice_refl⟩, fun ⟨_, a, b⟩ => let ⟨u', c, d⟩ := C.inv _ _ _ _ a
      ⟨u', c, period_lattice_of_mul_left b (reverse_mul_congruent_one (d M q'.1))⟩⟩ (scale_separation_estimates_1 C (3 * M) y) (fun g => by
      obtain ⟨u, u', a, a', b⟩ := mk g
      have projection_eq_of_bracket_eq_zero := Nat.mul_pos three_pos q'.1
      refine ⟨fun h => (exists_galois_compatible_lattice weighted_projectors_mul_inverse projection_eq_of_bracket_eq_zero (Dvd.intro _ rfl) al h).imp fun w e => ⟨e.1, (pullback_matrix_congruence (cyclotomic_exponents_compatible e.1) projection_eq_of_bracket_eq_zero (Dvd.intro_left _ rfl)).2
        (conjugate_period_lattice_of_dvd_1 (Dvd.intro_left _ rfl) e.2)⟩, (valuation_pow_degree_le_of_total_degree_le hp q' b).imp fun n e => ⟨e.1, fun N => u N ^ n, ?_, e.2⟩, fun τ => ?_⟩
      · clear e
        induction n with
        | zero => simpa only [pow_zero] using o
        | succ n i => simpa only [pow_succ] using mu i a
      · obtain ⟨w, w', c, c', d⟩ := mk τ
        refine ⟨_, mu (mu (mu a c) a') c', conjugate_period_lattice_trans (conjugate_period_lattice_mul (conjugate_period_lattice_trans (conjugate_period_lattice_mul (valuation_matrix_approximation cartan_sum_bracket_generators transformed_chart_value cm a c M q'.1) conjugate_period_lattice_refl) ?_) conjugate_period_lattice_refl) d⟩
        simpa only [mul_assoc, mul_one] using conjugate_period_lattice_mul (conjugate_period_lattice_refl (A := w M)) b)
    (.ofRingEquiv (f := σ) fun a => (hk σ).2 f' a a.2) (f t (Finset.mem_insert_self _ _) ta) i
  exact conjugate_period_lattice_trans (conjugate_period_lattice_of_compatible_1 fr m' m q'.1) c

theorem derivation_tower_empty_tail {T : CompatibleLevelOperators} {D : IsHypersurfacePresentation} {o : ProjectiveRealization T D} {g : T.G} {γ : matrix_transformation_group D.n} (h : 1 * o.mat g = pairing_condition_of_abs_det_le γ.1 * 1) (x : T.X) :
    field_range_le_of_ratios_generate (D' := D) o 1 (g • x) = arithmeticAction_1 γ (field_range_le_of_ratios_generate (D' := D) o 1 x) := (coordinate_smul_equivariant h x).trans (matrix_action_eq_arithmetic_action _ _)
theorem signed_level_realization_map {T : CompatibleLevelOperators} {D : IsHypersurfacePresentation} {o : ProjectiveRealization T D} {g : T.G} {γ : matrix_transformation_group D.n} {N : ℕ} {A} (l : Sig_100 (D' := D) o 1 N A) (h : 1 * o.mat g = pairing_condition_of_abs_det_le γ.1 * 1)
    (a : g ∈ A) : γ ∈ D.norm_kronecker_eq_mul N :=
  let ⟨_, b, c⟩ := (l g).1 a; (Units.ext (representation_ext (by simpa only [Matrix.mul_one] using h.symm.trans c)) : γ = _) ▸ b
theorem number_field_coefficient_valuation : valuation_polynomial_compatibility_of_bound := by
  classical
  intro weighted_projectors_mul_inverse polynomial_elimination_of_local_criteria polynomial_continuity_condition_holds_1 differential_system_pairing sg fr ta st sp exists_integral_commutator_expansion transform_polynomial_pair exists_injective_matrix_extension D C
  obtain ⟨T, o, m, is⟩ := tower_1 differential_system_pairing C
  obtain ⟨evr_100, blm_100, -, -, auxiliary_height_bound⟩ := exists_integral_commutator_expansion T D D o 1 C m (val_151 D) is
  obtain ⟨ζ, norm_sub_real_le_one_add_im, transform_polynomial_pair⟩ := transform_polynomial_pair T D D o 1 C m (val_151 D) is
  obtain ⟨c, -, cm⟩ := closure_nonempty_iff.1 ⟨_, (polynomial_continuity_condition_holds_1 D).2.2 ⊤ _ ⟨mem_connectedComponentIn D.mem, fun _ _ _ _ => trivial, mem_derivation_residue_set_top⟩⟩
  obtain ⟨x₀, rfl, r₀⟩ := evr_100 c cm.1
  replace r₀ := r₀ (parametric_data_of_analytic_matrix weighted_projectors_mul_inverse polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria C cm)
  refine valuation_prime_mono (valuation_property_and (sg T m o.can.1) (valuation_property_and ((sp T m m).2 x₀ r₀) (eventually_mem_of_pos D.n three_pos))) ?_
  rintro p V hp - ⟨g_of_lefschetz_and_symmetric_operators, p₀, a3⟩ h y al it
  obtain ⟨s, us⟩ := exists_injective_matrix_extension D C _ p ⟨V, h⟩ cm hp
  obtain ⟨x, rfl, r, base_bound_of_witness⟩ : ∃ x, field_range_le_of_ratios_generate o 1 x = y ∧ m.cartier_image_condition Alg_100 x ∧ m.WittCoordinateLift V x := by
    obtain ⟨x, rfl, r⟩ := evr_100 y al.1
    obtain ⟨t, a, b⟩ := smul_lift_and_cartier_image (r al) (((blm_100 x).2.2.2 p _).2 it).choose_spec
    exact ⟨_, exists_smul_projective_repr t x, b, a⟩
  refine ⟨insert ζ (s ∪ scale_separation_estimates_1 C 3 (field_range_le_of_ratios_generate o 1 x) ∪ (Finset.univ.image (fun i => T.ev x (m.z i)) ∪ Finset.univ.image fun i => T.ev x₀ (m.z i))),
    fun Q q => ⟨al, fun σ i f => ?_⟩⟩
  obtain ⟨u, k, -⟩ := exists_galois_compatible_lattice weighted_projectors_mul_inverse three_pos dvd_rfl al fun a t => f a (by simp [t])
  refine ⟨u, k, fun j => ?_⟩
  have eva_104 := dependent_mul a3 (is_dependent_over_set_pow q j)
  have h_loc_2431 := dependent_mul a3 eva_104
  obtain ⟨A, lv, l, reindex_sigma_of_admissible⟩ := auxiliary_height_bound _ eva_104.1 (Dvd.intro _ rfl)
  have exists_unique_adic_variable_lift := ta T m V p g_of_lefschetz_and_symmetric_operators A l (reindex_sigma_of_admissible p hp eva_104)
  obtain ⟨u₀, k₀, c₀⟩ := (us _ h_loc_2431).2 σ i fun a t => f a (by simp [t])
  replace c₀ := c₀ 1
  rw [pow_one] at c₀
  obtain ⟨Φ, matrix_transform_bound_mono_1, finite_of_separating_valuations, co, mv⟩ := transform_polynomial_pair σ _ _ u₀ _ A (f ζ (by simp) norm_sub_real_le_one_add_im) k₀ eva_104.1 lv l c₀
  obtain ⟨_, w, k', c'⟩ := (graded_matrix_ring C).tot _ σ _ _ u₀ h_loc_2431.1 (Dvd.intro _ rfl) k₀ _ al.1
  obtain ⟨β, b, rfl, e⟩ := exists_action_and_conjugate_lattices k k'
  obtain ⟨g, hg⟩ := (exists_integral_commutator_expansion T D D o 1 C m (val_151 D) is).2.2.1 _ _ (exists_weighted_pullback_2 b).choose_spec
  have a := (is.norm_kronecker_eq_mul g).2 ⟨β, b, hg⟩
  have m1 := mv x (g • x) w (derivation_tower_empty_tail hg x ▸ k') (conjugate_period_lattice_trans c' c₀) fun i => (eval_smul_action a i).trans (f _ (by simp) (is_algebraic_eval_of_cartier_image r _)).symm
  have := exists_entry_sub_one_eq_mul (signed_level_realization_map lv hg ((fr T m V p g_of_lefschetz_and_symmetric_operators A).1 l.op l.le exists_unique_adic_variable_lift g a x ⟨base_bound_of_witness.smul a, base_bound_of_witness, fun b t => by
    have := Valuation.map_sub_lt _ (i _ (is_algebraic_eval_of_cartier_image r b) (eval_mem_of_generators_mem base_bound_of_witness.1 t)) ((st T m V p g_of_lefschetz_and_symmetric_operators A σ Φ x₀ l exists_unique_adic_variable_lift matrix_transform_bound_mono_1 i finite_of_separating_valuations co p₀ r₀
      (mv x₀ x₀ u₀ k₀ c₀ fun i => (f _ (by simp) (is_algebraic_eval_of_cartier_image r₀ _)).symm) b t).2.2 _ (base_bound_of_witness.smul a))
    rwa [map_sub (T.ev _), m1 b (m.sum_smul_div_pow_mem.1 t).1, sub_sub_sub_cancel_left] at this⟩))
  have h_le_4104 : Q ^ j ∣ 3 * (3 * Q ^ j) := (Dvd.intro_left _ rfl).mul_left 3
  exact (pullback_matrix_congruence (cyclotomic_exponents_compatible k) h_loc_2431.1 h_le_4104).2 (period_lattice_of_mul_left (conjugate_period_lattice_of_dvd_1 (Dvd.intro_left _ rfl) this) (conjugate_period_lattice_of_dvd_1 h_le_4104 (conjugate_period_lattice_trans (is_symm_congr (e _ h_loc_2431.1)) (conjugate_period_lattice_trans c' c₀))))

theorem number_field_evaluation_valuation : valuation_polynomial_estimate_of_extension := by
  classical
  intro weighted_projectors_mul_inverse local_congruence_of_intertwining sp D C
  obtain ⟨q, q0, sp⟩ := sp D C
  have eva_104 := Nat.mul_pos three_pos q0
  refine ⟨3 * q, eva_104, valuation_prime_mono sp fun p V hp _ sp h s y un => by_contra fun integral_matrix_hypotheses_of_growth => ?_⟩
  obtain ⟨k, _, hk⟩ := exists_bounded_conjugate_fields (insert (C.ζ 3) s)
  obtain ⟨π, exists_integral_regular_representation, p0, p1, hπ⟩ := eventually_norm_sub_fderiv_le_second_variable hp V h k
  have z : 0 < V.valuation π := by simpa [zero_lt_iff] using p0
  have al : ∀ y a, NaturalScalarFamilyCondition C y → Gen_100 (p := p) ⟨V, h⟩ C y a → IsAlgebraic ℚ a := fun y a u ⟨i, _, _, A, _, e⟩ =>
    mem_algebraicClosure_iff.1 (e ▸ prod_mem fun j _ => mem_algebraicClosure_iff.2 (u.2 j i))
  have key : ∀ n y a, PeriodIsogenyData V C (3 * q) (insert (C.ζ 3) s) y → ¬ admissible_real_coordinates (p := p) ⟨V, h⟩ C y → Gen_100 (p := p) ⟨V, h⟩ C y a →
      V.valuation a ≤ V.valuation π ^ 2 ^ n := fun n => by
    induction n with
    | zero =>
      intro y a u integral_matrix_hypotheses_of_growth dp
      have a1 := al y a u.1 dp
      obtain ⟨i, n, w, A, hA, rfl⟩ := dp
      have lt := lt_of_le_of_ne ((V.valuation_le_one_iff _).2 (prod_mem fun j (_ : j ∈ A) => w j)) fun e => integral_matrix_hypotheses_of_growth ⟨i, u.1.1, n, w, A, hA,
        (Finset.prod_eq_one_iff_of_le_one fun j _ => (V.valuation_le_one_iff _).2 (w j)).1 ((map_prod _ _ _).symm.trans e)⟩
      by_contra! c
      obtain ⟨σ, f, j, ne⟩ := SiegelGeometry.ArithmeticMatrixTheory.derivation_of_leibniz_1 k (SiegelGeometry.ArithmeticMatrixTheory.transformation_condition_of_mem SiegelGeometry.F.siegel_zilber_pink_height_bound_1) V hp.ne_zero h a1 fun b m e => by
        obtain ⟨t, e'⟩ := hπ b m fun o => by rw [← e, o, map_zero] at c; exact not_lt_zero c
        rw [← e, e', zpow_lt_one_iff_right_of_lt_one₀ z p1] at lt
        rw [← e, e', ← zpow_natCast, zpow_lt_zpow_iff_right_of_lt_one₀ z p1] at c
        simp at c; omega
      obtain ⟨w, m, -⟩ := u.2 σ j ((hk σ).1 f)
      exact ne ((map_prod σ _ _).trans (Finset.prod_congr rfl fun l _ => galois_theta_div three_pos dvd_rfl ((hk σ).1 f _
        (Finset.mem_insert_self _ _) (C.base 3 three_pos dvd_rfl).2) m (C.wf _ _ _ _ m).2.2.1 l i))
    | succ n ih =>
      intro y a u integral_matrix_hypotheses_of_growth dp
      obtain ⟨α, b, k, pulled_back_operator_condition, le, bilinear_operation_bound⟩ := sp h y u.1.1 a dp
      have d : 3 * q ^ 2 ∣ (3 * q) ^ 2 := ⟨3, by ring⟩
      rw [pow_succ, pow_mul]
      exact le.trans (pow_le_pow_left₀ zero_le (ih _ b (galois_compatibility_prime_tower weighted_projectors_mul_inverse local_congruence_of_intertwining k eva_104 (Finset.mem_insert_self _ _) u fun σ w _ m c =>
        (pullback_matrix_congruence (cyclotomic_exponents_compatible m) (pow_pos eva_104 2) d).2 (conjugate_period_lattice_of_dvd_1 d (c 2))) (mt bilinear_operation_bound integral_matrix_hypotheses_of_growth) pulled_back_operator_condition) 2)
  obtain ⟨j, n, w⟩ := exists_nonzero_maximal_coordinate V.valuation.toMonoidWithZeroHom ((C.base 3 three_pos dvd_rfl).1.model.ne y un.1.1)
  obtain ⟨A, hA, ne⟩ := (C.base 3 three_pos dvd_rfl).1.model.exists_bounded_eliminant_of_invariant_family y un.1.1
  have dp : Gen_100 (p := p) ⟨V, h⟩ C y _ := ⟨j, n, fun l => (V.valuation_le_one_iff _).1 (w l), A, hA, rfl⟩
  obtain ⟨e, l⟩ := embedding_norm_bound_of_galois_bounds hp V h (al _ _ un.1 dp) (SiegelGeometry.ArithmeticMatrixTheory.is_algebraic_of_mem_1 k exists_integral_regular_representation) (Finset.prod_ne_zero_iff.2 fun i t =>
    div_ne_zero (Finset.prod_ne_zero_iff.1 ne i t) n) p1
  exact l.not_ge ((key e y _ (first_factor_comparison (Finset.subset_insert _ _) un) integral_matrix_hypotheses_of_growth dp).trans
    (pow_le_pow_of_le_one zero_le p1.le Nat.lt_two_pow_self.le))

end finite_scale_index.admissible_weight
