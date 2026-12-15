import P.ThetaLevelHypotheses_M21750
import P.EvalBinaryFormSmul_M73925

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.ConePolynomialRelations
open SiegelGeometry Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

theorem arithmetic_action_mul_and_mem (hL2 : nondegenerate_matrix_conditions) (γ δ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 (γ * δ).1 τ = arithmeticAction_1 γ.1 (arithmeticAction_1 δ.1 τ) ∧ arithmeticAction_1 δ.1 τ ∈ exi_130 g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hmul : exists_derivation_over_algebraic_extension (γ * δ).1 = exists_derivation_over_algebraic_extension γ.1 * exists_derivation_over_algebraic_extension δ.1 := by
    ext i j
    simp [exists_derivation_over_algebraic_extension, Matrix.mul_apply]
  obtain ⟨h_mem_15, hcomp⟩ := (h4 _ (h2 δ).1).2 τ hτ
  refine ⟨?_, by rw [h1]; exact h_mem_15⟩
  rw [h1, h1, h1, hmul, hcomp.2 _ (h2 γ).1]

theorem arithmetic_action_one_1 (hL2 : nondegenerate_matrix_conditions) (τ : WittCoordinateLift g) : arithmeticAction_1 (1 : GermExpressionBound g).1 τ = τ := by
  have bounded_field_representation_one : exists_derivation_over_algebraic_extension (1 : GermExpressionBound g).1 = 1 := by
    ext i j
    simp [exists_derivation_over_algebraic_extension, Matrix.one_apply]
  rw [(hL2 g).1, bounded_field_representation_one, ((hL2 g).2.2.1 τ).1]

theorem inverse_arithmetic_action (hL2 : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 γ⁻¹.1 (arithmeticAction_1 γ.1 τ) = τ := by
  rw [← (arithmetic_action_mul_and_mem hL2 _ _ hτ).1, inv_mul_cancel, arithmetic_action_one_1 hL2]

theorem action_image_mul_stabilizer (hL2 : nondegenerate_matrix_conditions) {M : ℕ} {V : Set (WittCoordinateLift g)} (hV : Closed_1 (level_function_space M) V)
    (hinv : mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) V = V) (γ h : GermExpressionBound g) (hh : h ∈ trace_span_of_paired_scalars g M) :
    arithmeticAction_1 (γ * h).1 '' V = arithmeticAction_1 γ.1 '' V := by
  have hVs : V ⊆ exi_130 g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have hmem : ∀ k ∈ trace_span_of_paired_scalars g M, ∀ τ ∈ V, arithmeticAction_1 k.1 τ ∈ V := fun k hk τ hτ => by
    rw [← hinv]
    exact ⟨k, hk, τ, hτ, rfl⟩
  ext y
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨arithmeticAction_1 h.1 τ, hmem h hh τ hτ, ((arithmetic_action_mul_and_mem hL2 γ h (hVs hτ)).1).symm⟩
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨arithmeticAction_1 h⁻¹.1 τ, hmem _ (inv_mem hh) τ hτ, ?_⟩
    rw [← (arithmetic_action_mul_and_mem hL2 _ _ (hVs hτ)).1, mul_inv_cancel_right]

theorem exists_compatible_lie_element (hL2 : nondegenerate_matrix_conditions) (group_module_condition_3 : continuous_polynomial_condition_36) (γ : GermExpressionBound g) {p : WittCoordinateLift g} (hp : p ∈ exi_130 g)
    {𝔥 : Lie g} {N : ℕ} (hA : SmallRangeSequence 𝔥 p) (h_le_3771 : dyadic_quadratic_valuation_bound 𝔥 p = sd p) (hD : subalgebra_compatibility (𝔥 : Set (upper_half_plane_relation g ℚ)) N) :
    ∃ h_arg_9587 : Lie g, SmallRangeSequence h_arg_9587 (arithmeticAction_1 γ.1 p) ∧ dyadic_quadratic_valuation_bound h_arg_9587 (arithmeticAction_1 γ.1 p) = sd (arithmeticAction_1 γ.1 p) ∧ subalgebra_compatibility (h_arg_9587 : Set (upper_half_plane_relation g ℚ)) N := by
  have hα := ((hL2 g).2.1 γ).1
  obtain ⟨hcj, exists_ad_nilpotent_eigenvector_of_row_pairings, h_mem_588⟩ := group_module_condition_3 g _ hα
  obtain ⟨h_arg_9587, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hτ⟩ := h_mem_588 𝔥 h_arg_9587 h'
  obtain ⟨-, -, hadm, -, h_loc_18453⟩ := hτ p hp
  rw [(hL2 g).1]
  exact ⟨h_arg_9587, hadm hA, by rw [h_loc_18453, h_le_3771, (exists_ad_nilpotent_eigenvector_of_row_pairings p hp).2.1], hden γ rfl N hD⟩

theorem degree_arithmetic_action (hL2 : nondegenerate_matrix_conditions) (group_module_condition_3 : continuous_polynomial_condition_36) (γ : GermExpressionBound g) {p : WittCoordinateLift g} (hp : p ∈ exi_130 g) :
    sd (arithmeticAction_1 γ.1 p) = sd p := by
  rw [(hL2 g).1]
  exact ((group_module_condition_3 g _ ((hL2 g).2.1 γ).1).2.1 p hp).2.1

theorem homogeneous_metric_cone_condition (polynomial_continuity_10 : polynomial_continuity_condition_17) (polynomial_matrix_data_4 : small_range_lie_subspace_laws) (h_loc_9697 : average_norm_continuous_polynomial_condition) {𝔥 : Lie g} {N : ℕ} {v : HomogeneousDerivationPolynomial g ℤ}
    {p q : WittCoordinateLift g} (hA : SmallRangeSequence 𝔥 p) (h_le_3771 : dyadic_quadratic_valuation_bound 𝔥 p = sd p) (wed_100 : HomogeneousMetricData 𝔥 N v) (hq : q ∈ exi_130 g)
    (hk : weighted_witt_matrix_condition (v.map (Int.cast : ℤ → ℂ)) q) (hs : sd q = sd p) : SmallRangeSequence 𝔥 q ∧ dyadic_quadratic_valuation_bound 𝔥 q = sd q := by
  obtain ⟨h_loc_12790, hdom, hdn, hda, -⟩ := (polynomial_matrix_data_4 g p).2.1 𝔥 hA
  have hnq : lie_subspace_compatible 𝔥 q := (h_loc_9697 g 𝔥 N v p h_loc_12790 wed_100 q hq).1 hk
  have hdi_100 : q ∈ exists_uniform_specialization_bounds 𝔥 := (hdn q).2 hnq
  refine ⟨(hda q).1 hdi_100, ?_⟩
  rw [((polynomial_continuity_10 g 𝔥 p h_loc_12790).2.1 q (hdom ▸ hdi_100)).2.2, h_le_3771, hs]

theorem bounded_lie_equations (polynomial_matrix_data_4 : small_range_lie_subspace_laws) (h_loc_9697 : average_norm_continuous_polynomial_condition) {c C K : ℝ} (hC : ∀ (𝔩 : Lie g) τ N, Med_100 c τ → lie_subspace_compatible 𝔩 τ →
      subalgebra_compatibility (𝔩 : Set (upper_half_plane_relation g ℚ)) N → ∃ v : HomogeneousDerivationPolynomial g ℤ, (∀ a b, |(v a b : ℝ)| ≤ C * N ^ 2) ∧
        ∀ A : upper_half_plane_relation g ℤ, exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply v A) ∈ 𝔩 ∧ ∀ Y ∈ 𝔩, (((N : ℚ) • exists_derivation_over_algebraic_extension A - exists_derivation_over_algebraic_extension (cont_diff_at_complex_linear_apply v A)) * Y).trace = 0)
    (hK : C ≤ K) (hK0 : 0 ≤ K) {T : ℕ} {τ : WittCoordinateLift g} (hτ : Med_100 c τ) {𝔥 : Lie g} {N : ℕ} (h_loc_17465 : N ≤ T)
    (hA : SmallRangeSequence 𝔥 τ) (hD : subalgebra_compatibility (𝔥 : Set (upper_half_plane_relation g ℚ)) N) :
    ∃ v : HomogeneousDerivationPolynomial g ℤ, HomogeneousMetricData 𝔥 N v ∧ weighted_witt_matrix_condition (v.map (Int.cast : ℤ → ℂ)) τ ∧
      ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
  have h_loc_12790 : lie_subspace_compatible 𝔥 τ := ((polynomial_matrix_data_4 g τ).2.1 𝔥 hA).1
  obtain ⟨v, hb, wed_100⟩ := hC 𝔥 τ N hτ h_loc_12790 hD
  have hp : HomogeneousMetricData 𝔥 N v := ⟨hD.1, wed_100⟩
  refine ⟨v, hp, (h_loc_9697 g 𝔥 N v τ h_loc_12790 hp τ hA.1).2 h_loc_12790, fun a b => (hb a b).trans ?_⟩
  have hN : (N : ℝ) ≤ T := by exact_mod_cast h_loc_17465
  have lie_103 : (0 : ℝ) ≤ N := N.cast_nonneg
  have h2 : (N : ℝ) ^ 2 ≤ (T : ℝ) ^ 2 := by gcongr
  calc C * (N : ℝ) ^ 2 ≤ K * (N : ℝ) ^ 2 := by gcongr
    _ ≤ K * (T : ℝ) ^ 2 := by gcongr

theorem germ_value_mul (A B : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (A * B) = exists_derivation_over_algebraic_extension A * exists_derivation_over_algebraic_extension B := by
  simpa [exists_derivation_over_algebraic_extension] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

theorem arithmetic_action_one_eq_id (hL2 : nondegenerate_matrix_conditions) (τ : WittCoordinateLift g) : arithmeticAction_1 (1 : GermExpressionBound g).1 τ = τ := by
  rw [(hL2 g).1, show exists_derivation_over_algebraic_extension ((1 : GermExpressionBound g) : upper_half_plane_relation g ℤ) = 1 by simp [exists_derivation_over_algebraic_extension]]
  exact ((hL2 g).2.2.1 τ).1

theorem matrix_action_mem_of_maps_le (hL2 : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 γ.1 τ ∈ exi_130 g := by
  obtain ⟨hq, commuting_matrix_polynomial_relation, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (commuting_matrix_polynomial_relation γ).1).2 τ hτ).1

theorem arithmetic_action_mul_1 (hL2 : nondegenerate_matrix_conditions) (δ γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 (δ * γ).1 τ = arithmeticAction_1 δ.1 (arithmeticAction_1 γ.1 τ) := by
  obtain ⟨hq, commuting_matrix_polynomial_relation, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, germ_value_mul]
  exact ((hα _ (commuting_matrix_polynomial_relation γ).1).2 τ hτ).2.2 _ (commuting_matrix_polynomial_relation δ).1

theorem arithmetic_action_neg (hL2 : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 (-γ.1) τ = arithmeticAction_1 γ.1 τ := by
  obtain ⟨hq, commuting_matrix_polynomial_relation, h1, hα⟩ := hL2 g
  have hm : (-1 : upper_half_plane_relation g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : exists_derivation_over_algebraic_extension (-γ.1) = -1 * exists_derivation_over_algebraic_extension γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (commuting_matrix_polynomial_relation γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

theorem iterate_relation_of_nondegenerate (hL2 : nondegenerate_matrix_conditions) {M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (hl : Sig_100 g M 𝒯)
    {Γ : Subgroup (GermExpressionBound g)} (hΓ : Over Γ M) {D : Set (WittCoordinateLift g)} (hD : D ⊆ exi_130 g) :
    mem_of_iterate_smul_relation Γ (mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) D) = mem_of_iterate_smul_relation Γ D := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  have h2 : (M : ℤ) ∣ ((2 * M : ℕ) : ℤ) := ⟨2, by push_cast; ring⟩
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ₁, ⟨s, hs, τ', hτ', rfl⟩, rfl⟩
    rcases hB.symplectic_phase_eq s hs with h | h
    · refine ⟨γ * s, Γ.mul_mem hγ (hΓ s fun i j => h2.trans (h i j)), τ', hτ', ?_⟩
      exact (arithmetic_action_mul_1 hL2 γ s (hD hτ')).symm
    · let t : GermExpressionBound g := ⟨-s.1, SymplecticGroup.neg_mem s.2⟩
      have ht : t ∈ Γ := hΓ t fun i j => by
        have e : (t.1 - 1) i j = -((s.1 - -1) i j) := by
          show (-s.1 - 1) i j = -((s.1 - -1) i j)
          simp only [Matrix.sub_apply, Matrix.neg_apply]
          ring
        rw [e]
        exact dvd_neg.2 (h2.trans (h i j))
      refine ⟨γ * t, Γ.mul_mem hγ ht, τ', hτ', ?_⟩
      rw [arithmetic_action_mul_1 hL2 γ t (hD hτ')]
      exact congrArg (arithmeticAction_1 γ.1) (arithmetic_action_neg hL2 s (hD hτ')).symm
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', ⟨1, (trace_span_of_paired_scalars g M).one_mem, τ', hτ', (arithmetic_action_one_eq_id hL2 τ').symm⟩, rfl⟩

theorem orbit_of_closed_set (hL2 : nondegenerate_matrix_conditions) {M : ℕ} (hst : (trace_span_of_paired_scalars g M).FiniteIndex)
    (hinv : ∀ W, Closed_1 (level_function_space M) W → mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) W = W) (Γ : Subgroup (GermExpressionBound g))
    {W : Set (WittCoordinateLift g)} (hW : Closed_1 (level_function_space M) W) :
    {Y | ∃ γ ∈ Γ, Y = (fun τ => arithmeticAction_1 γ.1 τ) '' W}.Finite := by
  have hWs : W ⊆ exi_130 g := by
    obtain ⟨T, -, rfl⟩ := hW
    exact fun τ h => h.1
  have sub : ∀ s ∈ trace_span_of_paired_scalars g M, (fun τ => arithmeticAction_1 s.1 τ) '' W ⊆ W := by
    rintro s hs _ ⟨τ, hτ, rfl⟩
    rw [← hinv W hW]
    exact ⟨s, hs, τ, hτ, rfl⟩
  have eq : ∀ s ∈ trace_span_of_paired_scalars g M, (fun τ => arithmeticAction_1 s.1 τ) '' W = W := by
    intro s hs
    refine subset_antisymm (sub s hs) fun τ hτ =>
      ⟨arithmeticAction_1 (s⁻¹).1 τ, sub _ (inv_mem hs) ⟨τ, hτ, rfl⟩, ?_⟩
    show arithmeticAction_1 s.1 (arithmeticAction_1 (s⁻¹).1 τ) = τ
    rw [← arithmetic_action_mul_1 hL2 s s⁻¹ (hWs hτ), mul_inv_cancel, arithmetic_action_one_eq_id hL2]
  have := hst
  refine (Set.finite_range fun q : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M => (fun τ => arithmeticAction_1 q.out.1 τ) '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (trace_span_of_paired_scalars g M) γ
  refine ⟨(γ : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M), ?_⟩
  simp only [hs]
  conv_rhs => rw [← eq s s.2]
  rw [Set.image_image]
  exact Set.image_congr fun τ hτ => arithmetic_action_mul_1 hL2 γ s (hWs hτ)

theorem exists_trace_span_transform (hL2 : nondegenerate_matrix_conditions) {M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}
    (hl : Sig_100 g M 𝒯) {Γ : Subgroup (GermExpressionBound g)} (hΓ : Over Γ M) (S' : Set (WittCoordinateLift g)) :
    dyadic_derivation_condition Γ S' ↔ ∃ S, dyadic_derivation_condition (trace_span_of_paired_scalars g M) S ∧ S' = F.exists_nsmul_mem_lattice_span (fun (γ : GermExpressionBound g) τ => arithmeticAction_1 γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, exists_uniform_specialization_bounds 𝔥 ⊆ exi_130 g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, eva_108, rfl⟩
    exact ⟨mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (exists_uniform_specialization_bounds 𝔥), ⟨𝔥, eva_108, rfl⟩, (iterate_relation_of_nondegenerate hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, eva_108, rfl⟩, rfl⟩
    exact ⟨𝔥, eva_108, iterate_relation_of_nondegenerate hL2 hl hΓ (hdom 𝔥)⟩

theorem exists_homogeneous_elimination (hA2 : binary_lie_comparison_property) (hL2 : nondegenerate_matrix_conditions) {M : ℕ} {𝒯} (hl : Sig_100 g M 𝒯) (γ : GermExpressionBound g) : ∃ (π : FiniteRelationWitnesses g M → FiniteRelationWitnesses g M) (ζ : FiniteRelationWitnesses g M → ℂ),
    (∀ i, ζ i ^ (8 * M ^ 2) = 1) ∧ ∀ τ ∈ exi_130 g, HomogeneousEliminationData (fun i => ζ i * number_field_evaluation_estimate M τ (π i)) (number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ)) := by
  have h0 := (hA2 g M 𝒯 hl).2.2.2.1
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  obtain ⟨π, ζ, h1, -, h2⟩ := hB.mono γ
  refine ⟨π.symm, fun i => ζ (π.symm i), fun i => h1 _, fun τ hτ => ?_⟩
  obtain ⟨s, -, hs⟩ := h2 τ hτ
  have e : number_field_evaluation_estimate M (arithmeticAction_1 γ.1 τ) = s • fun i => ζ (π.symm i) * number_field_evaluation_estimate M τ (π.symm i) := funext fun i => by
    simpa [mul_assoc] using hs (π.symm i)
  exact ⟨s, fun h => h0 _ (matrix_action_mem_of_maps_le hL2 γ hτ) (by rw [e, h, zero_smul]), e⟩

theorem witt_substitution_bound (hA2 : binary_lie_comparison_property) (hL2 : nondegenerate_matrix_conditions) {M : ℕ} {𝒯} (hl : Sig_100 g M 𝒯) :
    (trace_span_of_paired_scalars g M).index ≤ (M ^ (2 * g) * (8 * M ^ 2)) ^ M ^ (2 * g) := by
  classical
  choose π ζ h1 h2 using exists_homogeneous_elimination hA2 hL2 hl
  obtain ⟨hst, hn, -⟩ := hA2 g M 𝒯 hl
  have hM : 0 < 8 * M ^ 2 := by have := hl.1; positivity
  have hc : Fintype.card (FiniteRelationWitnesses g M) = M ^ (2 * g) := by simp [two_mul]
  have := Nat.card_le_card_of_injective (β := FiniteRelationWitnesses g M → FiniteRelationWitnesses g M × Polynomial.nthRootsFinset (8 * M ^ 2) (1 : ℂ))
    (fun (q : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M) i => (π q.out i, ⟨ζ q.out i, (Polynomial.mem_nthRootsFinset hM _).2 (h1 _ _)⟩))
    fun q q' h => by
      have e1 : π q.out = π q'.out := funext fun i => congrArg Prod.fst (congrFun h i)
      have e2 : ζ q.out = ζ q'.out := funext fun i => congrArg (fun p => p.2.1) (congrFun h i)
      rw [← q.out_eq', ← q'.out_eq', QuotientGroup.eq]
      refine hn.mem_comm ((hst _).2 fun τ hτ => ?_)
      obtain ⟨s, hs, a⟩ := h2 q.out _ (matrix_action_mem_of_maps_le hL2 q.out⁻¹ hτ)
      obtain ⟨s', hs', a'⟩ := h2 q'.out _ (matrix_action_mem_of_maps_le hL2 q.out⁻¹ hτ)
      rw [← arithmetic_action_mul_1 hL2 _ _ hτ, mul_inv_cancel, arithmetic_action_one_eq_id hL2] at a
      refine ⟨s' / s, div_ne_zero hs' hs, ?_⟩
      rw [arithmetic_action_mul_1 hL2 _ _ hτ, a', a, e1, e2, smul_smul, div_mul_cancel₀ _ hs]
  refine this.trans_eq ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, Fintype.card_coe, hc,
    (Complex.isPrimitiveRoot_exp _ hM.ne').card_nthRootsFinset]

theorem eval_smul_of_homogeneous {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) {x y : κ → ℂ} (h : HomogeneousEliminationData x y) :
    eval y P = 0 ↔ eval x P = 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  rw [show s • x = fun i => s * x i from rfl, local_approximation_bound.eval_binary_form_smul hP, mul_eq_zero, or_iff_right (pow_ne_zero _ hs)]

theorem bounded_ideal_action_image (hA2 : binary_lie_comparison_property) (hL2 : nondegenerate_matrix_conditions) {M δ : ℕ} {𝒯} (hl : Sig_100 g M 𝒯) (γ : GermExpressionBound g) {V : Set (WittCoordinateLift g)}
    (hV : is_bounded_polynomial_ideal Set.univ M δ V) : is_bounded_polynomial_ideal Set.univ M δ (arithmeticAction_1 γ.1 '' V) := by
  obtain ⟨π, ζ, -, h2⟩ := exists_homogeneous_elimination hA2 hL2 hl γ⁻¹
  obtain ⟨𝒢, h1, rfl⟩ := hV
  have key : ∀ τ ∈ exi_130 g, ∀ P ∈ 𝒢, eval (number_field_evaluation_estimate M τ) (bind₁ (fun i => C (ζ i) * X (π i)) P) = 0 ↔
      eval (number_field_evaluation_estimate M (arithmeticAction_1 γ⁻¹.1 τ)) P = 0 := fun τ hτ P hP => by
    obtain ⟨⟨k, -, hk⟩, -⟩ := h1 P hP
    rw [eval_smul_of_homogeneous hk (h2 τ hτ), ← aeval_eq_eval, ← aeval_eq_eval, aeval_bind₁]
    simp only [map_mul, aeval_C, aeval_X, Algebra.algebraMap_self_apply]
  refine ⟨bind₁ (fun i => C (ζ i) * X (π i)) '' 𝒢, ?_, ?_⟩
  · rintro _ ⟨P, hP, rfl⟩
    obtain ⟨⟨k, hk, hk'⟩, -⟩ := h1 P hP
    exact ⟨⟨k, hk, by simpa using! hk'.aeval _ fun i => isHomogeneous_C_mul_X (ζ i) (π i)⟩, fun _ => trivial⟩
  · ext τ
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨matrix_action_mem_of_maps_le hL2 γ hτ.1, ?_⟩
      rintro _ ⟨P, hP, rfl⟩
      rw [key _ (matrix_action_mem_of_maps_le hL2 γ hτ.1) P hP, inverse_arithmetic_action hL2 γ hτ.1]
      exact hτ.2 P hP
    · exact fun hτ => ⟨_, ⟨matrix_action_mem_of_maps_le hL2 γ⁻¹ hτ.1, fun P hP => (key τ hτ.1 P hP).1 (hτ.2 _ ⟨P, hP, rfl⟩)⟩,
        by rw [← arithmetic_action_mul_1 hL2 _ _ hτ.1, mul_inv_cancel, arithmetic_action_one_eq_id hL2]⟩

theorem theta_bound_of_reduced_periods (f : ThetaLevelHypotheses) {M : ℕ} {𝒯} {𝔉 : WittCoordinateLift g → Prop} {c K B ε : ℝ} (hl : Sig_100 g M 𝒯) (h_le_13 : lie_witness_of_nonvanishing_on_ball g M)
    (h_loc_10644 : ∀ τ ∈ exi_130 g, ∃ γ : GermExpressionBound g, 𝔉 (arithmeticAction_1 γ.1 τ)) (h_arg_12677 : ∀ τ, 𝔉 τ → Med_100 c τ) (hCS : matrix_transform_bounds g c K) (hK1 : 1 ≤ K)
    {V : Set (WittCoordinateLift g)} (hV : Closed_1 (level_function_space M) V)
    (hC : ∀ (γ : GermExpressionBound g) (T : ℝ) (S : Finset (WittCoordinateLift g)) (v : WittCoordinateLift g → HomogeneousDerivationPolynomial g ℤ), 1 ≤ T →
      (∀ p ∈ S, p ∈ arithmeticAction_1 γ.1 '' V ∧ 𝔉 p ∧ weighted_witt_matrix_condition ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ a b, |(v p a b : ℝ)| ≤ T) →
      B * T ^ (ε / 2) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (τ : ℂ → WittCoordinateLift g) (w : ℂ → HomogeneousDerivationPolynomial g ℂ),
        PowerSeriesIntegralModel τ ∧ DifferentiablePointGerm (exists_uniform_residue_bound w) ∧ τ 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ complex_family_growth 1 (exists_uniform_residue_bound w) ∧
          ∀ t ∈ Metric.ball (0 : ℂ) 1, τ t ∈ arithmeticAction_1 γ.1 '' V ∧ weighted_witt_matrix_condition (w t) (τ t))
    (r T : ℕ) (S : Finset (WittCoordinateLift g)) (hT : 1 ≤ T)
    (hS : ∀ p ∈ S, p ∈ V ∧ F.dim (exi_130 g) (F.exists_valuation_comparison_family (number_field_evaluation_estimate M)) (witt_lift_neighborhood M p) = r ∧ ∃ N ≤ T, bounded_witt_lifts M (witt_lift_neighborhood M p) N)
    (to_homogeneous_elimination_data : ∀ p ∈ S, ∀ q ∈ S, HomogeneousEliminationData (number_field_evaluation_estimate M p) (number_field_evaluation_estimate M q) → p = q)
    (hcard : ((trace_span_of_paired_scalars g M).index : ℝ) * B * K ^ (ε / 2) * (T : ℝ) ^ ε < S.card) :
    ∃ p ∈ S, F.theta_locus_at (exi_130 g) (number_field_evaluation_estimate M) (witt_lift_neighborhood M) V p := by
  classical
  have hL2 := f.matrix_nondegenerate
  have polynomial_continuity_10 := f.siegel_polynomial_continuity
  have polynomial_matrix_data_4 := f.siegel_matrix_data
  have group_module_condition_3 := f.siegel_group_condition
  have h_loc_9697 := f.siegel_integer_condition
  have h_loc_3925 := f.siegel_polynomial_condition_8
  have polynomial_relation_iff := f.adjoint_translation
  have combined_bound_eq := f.adjoint_generators
  obtain ⟨hstab, -, hfin, -, hclosed, h_mem_439, -, -⟩ := f.binary_map_property_1 g M 𝒯 hl
  have hVs : V ⊆ exi_130 g := by
    obtain ⟨T, -, rfl⟩ := hV
    exact fun τ hτ => hτ.1
  have := hfin
  let Q := GermExpressionBound g ⧸ trace_span_of_paired_scalars g M
  let _ : Fintype Q := Fintype.ofFinite Q
  have h_loc_16694 := fun x : Q => hC (Quotient.out x)
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  rw [show (trace_span_of_paired_scalars g M).index = Fintype.card Q from Nat.card_eq_fintype_card] at hcard
  have hγ : ∀ τ, ∃ γ : GermExpressionBound g, τ ∈ exi_130 g → 𝔉 (arithmeticAction_1 γ.1 τ) := by
    intro τ
    by_cases h : τ ∈ exi_130 g
    · obtain ⟨γ, hγ⟩ := h_loc_10644 τ h
      exact ⟨γ, fun _ => hγ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose h_arg_10919 h_loc_4771 using hγ
  let cls : WittCoordinateLift g → Q := fun p => (h_arg_10919 p : Q)
  have hout : ∀ p, arithmeticAction_1 (Quotient.out (cls p)).1 '' V = arithmeticAction_1 (h_arg_10919 p).1 '' V := by
    intro p
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul (trace_span_of_paired_scalars g M) (h_arg_10919 p)
    change arithmeticAction_1 (Quotient.out (QuotientGroup.mk (h_arg_10919 p) : Q)).1 '' V = _
    rw [hh]
    exact action_image_mul_stabilizer hL2 hV (h_mem_439 V hV) _ _ h.2
  have h_loc_8922 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have ten_101 : ((T : ℝ) ^ ε) = ((T : ℝ) ^ 2) ^ (ε / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
    ring_nf
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to (s := S)
    (t := Finset.univ) (f := cls) (b := B * K ^ (ε / 2) * (T : ℝ) ^ ε) (fun _ _ => Finset.mem_univ _) (by
      rw [nsmul_eq_mul, Finset.card_univ]
      calc _ = (Fintype.card Q : ℝ) * B * K ^ (ε / 2) * (T : ℝ) ^ ε := by ring
        _ < _ := hcard)
  set induced_specialization := S.filter fun p => cls p = x with h_le_2334
  have h_mem_51 : ∀ p ∈ induced_specialization, p ∈ S ∧ cls p = x := fun p hp => Finset.mem_filter.1 hp
  have h_mem_328 : ∀ p ∈ S, sd p = r ∧ ∃ 𝔥 : Lie g, ∃ N ≤ T, SmallRangeSequence 𝔥 (arithmeticAction_1 (h_arg_10919 p).1 p) ∧
      dyadic_quadratic_valuation_bound 𝔥 (arithmeticAction_1 (h_arg_10919 p).1 p) = sd (arithmeticAction_1 (h_arg_10919 p).1 p) ∧ subalgebra_compatibility (𝔥 : Set (upper_half_plane_relation g ℚ)) N := by
    intro p hp
    obtain ⟨hpV, hr, N, h_loc_17465, hN⟩ := hS p hp
    have hps := hVs hpV
    have h0 := (h_loc_3925 g M 𝒯 hl).2.2 p hps
    refine ⟨h0.2.1.symm.trans hr, ?_⟩
    obtain ⟨𝔥, hA, h_le_3771, hD⟩ := (h0.2.2 N).1 hN
    obtain ⟨h_arg_9587, h'⟩ := exists_compatible_lie_element hL2 group_module_condition_3 (h_arg_10919 p) hps hA h_le_3771 hD
    exact ⟨h_arg_9587, N, h_loc_17465, h'⟩
  have wed_100 : ∀ τ : WittCoordinateLift g, ∃ v : HomogeneousDerivationPolynomial g ℤ, (∃ p ∈ S, τ = arithmeticAction_1 (h_arg_10919 p).1 p) → ∃ 𝔥 : Lie g, ∃ N,
      SmallRangeSequence 𝔥 τ ∧ dyadic_quadratic_valuation_bound 𝔥 τ = sd τ ∧ HomogeneousMetricData 𝔥 N v ∧ weighted_witt_matrix_condition (v.map (Int.cast : ℤ → ℂ)) τ ∧
        ∀ a b, |(v a b : ℝ)| ≤ K * (T : ℝ) ^ 2 := by
    intro τ
    by_cases h : ∃ p ∈ S, τ = arithmeticAction_1 (h_arg_10919 p).1 p
    · obtain ⟨p, hp, rfl⟩ := h
      obtain ⟨-, 𝔥, N, h_loc_17465, hA, h_le_3771, hD⟩ := h_mem_328 p hp
      obtain ⟨v, hv1, polynomial_span_condition_holds, h_le_6051⟩ := bounded_lie_equations polynomial_matrix_data_4 h_loc_9697 hCS le_rfl hK0
        (h_arg_12677 _ (h_loc_4771 p (hVs (hS p hp).1))) h_loc_17465 hA hD
      exact ⟨v, fun _ => ⟨𝔥, N, hA, h_le_3771, hv1, polynomial_span_condition_holds, h_le_6051⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose complex_differentiable_iff_antilinear_zero hvf using wed_100
  set S' := induced_specialization.image fun p => arithmeticAction_1 (h_arg_10919 p).1 p with hS'
  have hinj : Set.InjOn (fun p => arithmeticAction_1 (h_arg_10919 p).1 p) induced_specialization := by
    intro p hp q hq hpq
    obtain ⟨hpS, hpx⟩ := h_mem_51 p hp
    obtain ⟨h_mem_1460, h_loc_6467⟩ := h_mem_51 q hq
    have hps := hVs (hS p hpS).1
    have hqs := hVs (hS q h_mem_1460).1
    have nonvanishing_on_closed_ball_of_frequently : ((h_arg_10919 p)⁻¹ * h_arg_10919 q) ∈ trace_span_of_paired_scalars g M := QuotientGroup.eq.1 (hpx.trans h_loc_6467.symm)
    have hpq' : p = arithmeticAction_1 ((h_arg_10919 p)⁻¹ * h_arg_10919 q).1 q := by
      rw [(arithmetic_action_mul_and_mem hL2 _ _ hqs).1, ← show arithmeticAction_1 (h_arg_10919 p).1 p = arithmeticAction_1 (h_arg_10919 q).1 q from hpq,
        inverse_arithmetic_action hL2 _ hps]
    have := (hstab _).1 nonvanishing_on_closed_ball_of_frequently q hqs
    rw [← hpq'] at this
    exact (to_homogeneous_elimination_data q h_mem_1460 p hpS this).symm
  have h_loc_11129 : S'.card = induced_specialization.card := Finset.card_image_of_injOn hinj
  obtain ⟨p₁, hp₁, p₂, hp₂, τ, w, h_loc_16116, h_loc_22819, h_le_4907, hw0, hrk, h_arg_9225⟩ := h_loc_16694 x (K * (T : ℝ) ^ 2) S' complex_differentiable_iff_antilinear_zero
    (by nlinarith) (by
      intro p' hp'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
      obtain ⟨hpS, hpx⟩ := h_mem_51 p hp
      obtain ⟨𝔥, N, -, -, -, hk, hb⟩ := hvf _ ⟨p, hpS, rfl⟩
      refine ⟨?_, h_loc_4771 p (hVs (hS p hpS).1), hk, hb⟩
      rw [← hpx, hout p]
      exact ⟨p, (hS p hpS).1, rfl⟩) (by
      rw [h_loc_11129]
      refine lt_of_le_of_lt ?_ hx
      rw [Real.mul_rpow hK0 (by positivity), ← ten_101]
      exact (mul_assoc _ _ _).ge)
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp₁
  obtain ⟨h_mem_1460, h_loc_6467⟩ := h_mem_51 q hq
  obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hp₂
  obtain ⟨h_arg_9052, -⟩ := h_mem_51 q' hq'
  have hqs := hVs (hS q h_mem_1460).1
  obtain ⟨𝔥, N, hA, h_le_3771, h_loc_10773, -, -⟩ := hvf _ ⟨q', h_arg_9052, rfl⟩
  have matrix_comparison_of_local_data : weighted_witt_matrix_condition ((complex_differentiable_iff_antilinear_zero (arithmeticAction_1 (h_arg_10919 q').1 q')).map (Int.cast : ℤ → ℂ)) (arithmeticAction_1 (h_arg_10919 q).1 q) := by
    have := (h_arg_9225 0 (Metric.mem_ball_self one_pos)).2
    rwa [h_le_4907, hw0] at this
  have module_condition_of_valuation_and_aut : sd (arithmeticAction_1 (h_arg_10919 q).1 q) = sd (arithmeticAction_1 (h_arg_10919 q').1 q') := by
    rw [degree_arithmetic_action hL2 group_module_condition_3 _ hqs, degree_arithmetic_action hL2 group_module_condition_3 _ (hVs (hS q' h_arg_9052).1), (h_mem_328 q h_mem_1460).1,
      (h_mem_328 q' h_arg_9052).1]
  obtain ⟨hA₁, h_arg_11385⟩ := homogeneous_metric_cone_condition polynomial_continuity_10 polynomial_matrix_data_4 h_loc_9697 hA h_le_3771 h_loc_10773
    (arithmetic_action_mul_and_mem hL2 1 (h_arg_10919 q) hqs).2 matrix_comparison_of_local_data module_condition_of_valuation_and_aut
  have hA₀ : SmallRangeSequence 𝔥 (τ 0) := by rw [h_le_4907]; exact hA₁
  have h_loc_9403 : dyadic_quadratic_valuation_bound 𝔥 (τ 0) = sd (τ 0) := by rw [h_le_4907]; exact h_arg_11385
  have blo_104 := polynomial_relation_iff g M 𝒯 hl h_le_13 (arithmeticAction_1 (Quotient.out x).1 '' V) 𝔥 N (complex_differentiable_iff_antilinear_zero (arithmeticAction_1 (h_arg_10919 q').1 q')) τ w
    (hclosed _ V hV) h_loc_16116 h_loc_22819 hrk hw0 h_loc_10773 hA₀ h_loc_9403 h_arg_9225
  have hVx : arithmeticAction_1 (Quotient.out x).1 '' V = arithmeticAction_1 (h_arg_10919 q).1 '' V := by rw [← h_loc_6467]; exact hout q
  rw [h_le_4907, hVx] at blo_104
  exact ⟨q, h_mem_1460, combined_bound_eq g M 𝒯 hl (h_arg_10919 q) V q hVs hqs blo_104⟩

theorem reduction_of_period_matrix (f : ThetaLevelHypotheses) {M b δ n : ℕ} {𝒯} {𝔉 : WittCoordinateLift g → Prop} {c : ℝ} {C : ℕ → ℕ → ℕ} (hl : Sig_100 g M 𝒯) (h_le_13 : lie_witness_of_nonvanishing_on_ball g M)
    (h_loc_10644 : ∀ τ ∈ exi_130 g, ∃ γ : GermExpressionBound g, 𝔉 (arithmeticAction_1 γ.1 τ)) (h_arg_12677 : ∀ τ, 𝔉 τ → Med_100 c τ) (hCS : matrix_transform_bounds g c b) (hb : 1 ≤ b)
    (hn : 0 < n) (hC : coordinate_polynomial_complexity g M 𝔉 C) :
    span_complexity_bound (exi_130 g) (number_field_evaluation_estimate M) (witt_lift_neighborhood M) (bounded_witt_lifts M) δ n ((trace_span_of_paired_scalars g M).index * C δ (2 * n) * b) := by
  intro V hV r T S hT hS to_homogeneous_elimination_data hj
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e : (1 : ℝ) / (2 * n : ℕ) = (n : ℝ)⁻¹ / 2 := by
    push_cast
    field_simp
  have h1 := not_lt.1 fun h => by
    obtain ⟨p, hp, h'⟩ := theta_bound_of_reduced_periods f (B := C δ (2 * n)) (ε := (n : ℝ)⁻¹) hl h_le_13 h_loc_10644 h_arg_12677 hCS hb' (hV.ofl_100 subset_rfl)
      (fun γ => e ▸ hC δ (2 * n) _ (by omega) (bounded_ideal_action_image f.binary_map_property_1 f.matrix_nondegenerate hl γ hV)) r T S hT hS to_homogeneous_elimination_data h
    exact hj p hp h'
  have h2 : (b : ℝ) ^ ((n : ℝ)⁻¹ / 2) ≤ b :=
    Real.rpow_le_self_of_one_le hb' (by linarith [inv_le_one_of_one_le₀ hn'])
  have h3 : (S.card : ℝ) ^ n ≤ ((trace_span_of_paired_scalars g M).index * C δ (2 * n) * b * (T : ℝ) ^ (n : ℝ)⁻¹) ^ n := by
    gcongr
    refine h1.trans ?_
    gcongr
  rw [mul_pow, Real.rpow_inv_natCast_pow (by positivity) hn.ne'] at h3
  exact_mod_cast h3

end PolynomialMatrix_4.ConePolynomialRelations
