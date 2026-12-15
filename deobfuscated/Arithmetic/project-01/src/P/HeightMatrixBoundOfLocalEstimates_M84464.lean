import P.ExistsValuationComparisonFamily_M61986
import P.AffineRelationSystem_M41489
import P.ExistsUniformBoundOfRadicalIdeal_M14994
set_option autoImplicit false

open MvPolynomial Matrix CanonicalHeights_1.P.NumberFieldPolynomialValuation in
open ValuedFieldExtensions_6 (eval_eq_zero_of_mapped_theta_vanishing affineHeight_1 translated_modular_norm) in
open ValuedFieldExtensions_3 (cont_diff_at_complex_linear_apply) in
theorem CanonicalHeights_1.P.height_matrix_bound_of_local_estimates (mat_110 : AlgebraicCoordinates.nonsingular_matrix_subspace_bound) (he : CanonicalHeights_1.weighted_polynomial_atlas_transform) (hk : CanonicalHeights_1.siegel_uniformization_of_galois_compatibility) (ql : CanonicalHeights_1.quadratic_scaling_and_torsion_invariance) (mod : CanonicalHeights_1.uniform_valuative_condition) (height_estimate_of_valuation_family : CanonicalHeights_1.height_bound_by_coordinate_with_error) : CanonicalHeights_1.exists_linear_equiv_with_height_bound := by
  intro ι T D _ _ _ k R β x ξ τ m g k₁ _ F κ ω h_loc_23867 valuation_tuple_relation hF dg exi_145 lo
  classical
  obtain ⟨L, G, E, -⟩ := mod ι T D k R β x ξ τ m
  obtain ⟨period_lattice_transform, up⟩ := height_estimate_of_valuation_family ι T D k R β x ξ τ m L G E
  obtain ⟨l1, -, exists_square_decomposition_of_quartic⟩ := m.le
  obtain ⟨M, hM⟩ : ∃ M, Fintype.card ι = M + 1 := ⟨Fintype.card ι - 1, by omega⟩
  have n1 : 1 ≤ M := by omega
  have power_growth_estimate_of_le_pow : M + 4 ≤ κ := by omega
  have polynomial_bound_by_sixth_power : β ≤ κ := by omega
  have eight_mul_sq_le_add_three_cube : 2 ≤ κ := by omega
  obtain ⟨ε⟩ : Nonempty (ι ≃ Fin (M + 1)) := ⟨Fintype.equivFinOfCardEq hM⟩
  obtain ⟨A, hA⟩ : ∃ A : (ι → Q) ≃ₗ[Q] Fin (M + 1) → Q, ∀ v, A v = g v ∘ ε.symm := ⟨g.trans (LinearEquiv.funCongrLeft Q Q ε.symm), fun _ => rfl⟩
  have hh : ∀ z : Fin (M + 1) → Q, affineHeight_1 z = ht z := fun z =>
    (ValuedFieldExtensions_6.affine_height_embedding_1 (translated_modular_norm.gen z) fun i => ⟨z i, translated_modular_norm.coordinate_mem_generated_field z i⟩).trans (he _ _ (algebraMap (translated_modular_norm.gen z).F Q) fun i => ⟨z i, translated_modular_norm.coordinate_mem_generated_field z i⟩).symm
  obtain ⟨F', f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := exists_limit_polynomial_system ε (y := fun a => g (x a)) valuation_tuple_relation hF
  simp only [← hA] at f2
  replace f2 : ∀ a, ∃ c' ≠ (0 : Q), ∀ c : Q, cont_diff_at_complex_linear_apply F' (c • A (x a)) = (c ^ 4 * c') • A (x (2 • a)) := f2
  have frame_residual : ∀ a, A (x a) ≠ 0 := fun a => A.map_ne_zero_iff.2 (E.mem_of_coordinate_extension.ne a)
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ := cont_diff_and_polynomial_of_linear_generators A m.cont_diff_and_polynomial_of_linear_generators
  obtain ⟨I, hI, v⟩ : ∃ I : Ideal (ValuedFieldExtensions_3.OrthogonalTripotentDecomposition M Q), ValuedFieldExtensions_6.Hom I ∧ ∀ P, P ∈ I ↔ padic_matrix_polynomial_condition (A ∘ x) P :=
    ⟨ValuedFieldExtensions_3.CompatibleValuationFamily.exists_computable_phase_bound (Set.range (A ∘ x)), ValuedFieldExtensions_3.CompatibleValuationFamily.homogeneous_component_mem _, fun P => ValuedFieldExtensions_3.CompatibleValuationFamily.mem_cone_ideal_iff_1.trans Set.forall_mem_range⟩
  have def_101 : ∀ a (c : Q), I ≤ eval_eq_zero_of_mapped_theta_vanishing Q (c • A (x a)) := fun a c P b => (v P).1 b a c
  have ist_100 : ∀ z, (∀ P ∈ I, P.totalDegree ≤ κ → eval z P = 0) → ∃ a, ∃ c : Q, z = c • A (x a) := fun z h =>
    mat_100 A m.cut 0 z fun P a b => h P ((v P).2 a) (b.totalDegree_le.trans polynomial_bound_by_sixth_power)
  have matrix_criterion_of_valuation_reduction : ∀ z, I ≤ eval_eq_zero_of_mapped_theta_vanishing Q z → ∃ a, ∃ c : Q, z = c • A (x a) := fun z h => ist_100 z fun P a _ => h a
  have li : ∀ P ∈ I, P.IsHomogeneous 1 → P = 0 := fun P a => p2 P ((v P).1 a)
  have pr : I.IsPrime := ⟨fun t => X_ne_zero 0 (li _ (t.ge trivial) (isHomogeneous_X _ _)), fun a => by simp only [v] at a ⊢; exact p1 _ _ a⟩
  obtain ⟨d, d0, mollify_support_and_fderiv⟩ := exists_uniform_bound_of_radical_ideal hI n1 li fun P a => (v P).2 fun z c => a _ (def_101 z c)
  have nd : ∀ z : ValuedPolynomialAlgebra.number_field_coordinates M, I ≤ eval_eq_zero_of_mapped_theta_vanishing Q z → cont_diff_at_complex_linear_apply F' z = 0 → z = 0 := fun z h u => by
    obtain ⟨a, c, rfl⟩ := matrix_criterion_of_valuation_reduction z h
    obtain ⟨c', c0, e⟩ := f2 a
    rw [e, smul_eq_zero, mul_eq_zero] at u
    rw [(pow_eq_zero_iff four_ne_zero).1 ((u.resolve_right (frame_residual _)).resolve_right c0), zero_smul]
  obtain ⟨S, rfl, rfl⟩ : ∃ S : AlgebraicCoordinates.OrthogonalMatrixSplitting M d 4, S.I = I ∧ S.F = F' := ⟨⟨by decide, d0, I, pr, hI, mollify_support_and_fderiv, F', f1, fun P a => (v _).2 fun z c => by
    obtain ⟨c', -, e⟩ := f2 z
    exact (aeval_bind₁ (c • A (x z)) F' P).trans ((congrArg (aeval · P) (e c)).trans (def_101 _ _ a)), nd⟩, rfl, rfl⟩
  have homogeneous_relation_matrix : S.InvolutionPreservingRepresentation := ⟨li, fun L _ _ x φ V hx t _ b _ a m => by
    obtain ⟨n, c, c1, c2⟩ := CanonicalHeights_1.P.NumberFieldPolynomialValuation.exists_homogeneous_monic_relation (b a m)
    obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_range_iff _ _ _).1 (t.ge (IntermediateField.mem_top (x := a)))
    by_cases entry_condition : aeval x Q = 0
    · rw [entry_condition, div_zero]; exact zero_mem _
    obtain ⟨T, t1, t2⟩ := projection_eq_of_bracket_eq_zero P Q n c (fun u => entry_condition (hx.ge ((v Q).2 u))) c1 ((v _).1 (hx.le (by
      rw [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, ← zero_mul (aeval x Q ^ n), ← c2, add_mul, Finset.sum_mul, ← mul_pow, div_mul_cancel₀ _ entry_condition]
      simp only [map_add, map_pow, map_sum, map_mul]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [← pow_mul_pow_sub (aeval x Q) i.2.le, mul_assoc (aeval x (c i)) ((_ / _) ^ _), ← mul_assoc ((_ / _) ^ i.1), ← mul_pow,
        div_mul_cancel₀ _ entry_condition, ← mul_assoc])))
    rw [(div_eq_iff entry_condition).2 (show _ = aeval x T * _ by simpa [sub_eq_zero] using RingHom.mem_ker.1 (hx.ge ((v _).2 t2)))]
    exact ValuedFieldExtensions_3.EmbeddingParameters.aeval_mem_span_of_homogeneous_one t1 x⟩
  let π : AlgebraicCoordinates.lie_coordinate_transform := ⟨⟨k₁, inferInstance⟩, ω, NumberFieldPolynomialValuation.tendsto_of_flat_valuation_transfer k₁ dg⟩
  have H := @mat_110 π M d 4 κ S eight_mul_sq_le_add_three_cube
  generalize ack 7 κ = B at H exi_145 lo ⊢
  have s : ∀ a {c : Q}, c ≠ 0 → ∀ l : ℕ, AlgebraicCoordinates.EvenHeightInequalities (cont_diff_at_complex_linear_apply S.F) 4 l (c • A (x a)) ↔ l * exists_ring_realization_of_stabilizer (ht ∘ x) a ≤ ω := fun a c c0 l => by
    rw [← height_estimate_of_quartic_duplication A hk ql period_lattice_transform up f2 a c0 l ω]
    exact exists_congr fun C => forall_congr' fun n => (congrArg (fun t => (l : ℝ) * t ≤ ω * (4 : ℕ) ^ n + C) (hh _)).to_iff
  have pt : ∀ a (l : ℕ), LocalAutomorphismCompatibility k₁ (g (x a)) → l * exists_ring_realization_of_stabilizer (ht ∘ x) a ≤ ω → ∃ c ≠ (0 : Q), c • A (x a) ∈ S.P l := fun a l ⟨y, hy, c, c0, e⟩ h =>
    ⟨c⁻¹, inv_ne_zero c0, smul_ne_zero (inv_ne_zero c0) (frame_residual a), def_101 _ _, fun j => ⟨⟨_, hy (ε.symm j)⟩, by
      rw [hA, e]
      exact inv_mul_cancel_left₀ c0 _⟩, (s a (inv_ne_zero c0) l).2 h⟩
  obtain ⟨u, u0, hu⟩ := H ⟨power_growth_estimate_of_le_pow, fun z h => by obtain ⟨a, c, rfl⟩ := ist_100 z h; exact def_101 a c, fun z a => ⟨1, by
      rw [one_smul]
      exact ⟨mt (nd z a.2.1) a.1, ValuedFieldExtensions_3.coordinate_valuation_1.annihilation_of_stable_ideal S.maps a.2.1, fun j => ⟨⟨_, map_ring_bifiltration_exp_mul_exp z (fun i => (a.2.2.1 i).elim fun q e => e ▸ q.2) j⟩, rfl⟩, AlgebraicCoordinates.EvenHeightInequalities.exists_bounded_local_ideal_expansion⟩⟩,
    fun P ⟨a, e, b, c⟩ => by
      by_contra! n
      have sc : ∀ (t : Q) z, eval (t • z) P = t ^ e * eval z P := fun t z => ValuedFieldExtensions_3.CompatibleValuationFamily.ev_algebra_map_mul c t z
      refine a ((v P).2 fun z t => (sc t _).trans (mul_eq_zero_of_right _ (den A E.mem_of_coordinate_extension.ne exi_145 b c (fun w o => ?_) z)))
      obtain ⟨t, t0, h⟩ := pt w B o.1 o.2
      exact (mul_eq_zero.1 ((sc t _).symm.trans (n _ h))).resolve_left (pow_ne_zero _ t0), dg⟩ homogeneous_relation_matrix fun z a => by
    obtain ⟨b, c, rfl⟩ := matrix_criterion_of_valuation_reduction z a.2.1
    have c0 := left_ne_zero_of_smul a.1
    rw [one_mulVec, ValuedFieldExtensions_6.affine_height_smul _ c0, hh, hA, NumberFieldPolynomialValuation.chain_of_injective_reindexing hk]
    exact lo b (by simpa only [Nat.cast_one, one_mul] using (s b c0 1).1 a.2.2.2)
  obtain ⟨g', hg⟩ := adjoin_generator_comparison A hk ε u0
  refine ⟨g', fun a o h => ?_⟩
  obtain ⟨c, c0, w⟩ := pt a 1 o (by rwa [Nat.cast_one, one_mul])
  rw [hg _ c c0, ← hh]
  exact hu _ w
