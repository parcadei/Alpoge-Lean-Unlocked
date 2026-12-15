import P.ResidueBasisLifts_M35447
import P.ConjugateDerivationApply_M15039
import P.PolynomialFilterEmbeddingCondition_M17168

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

open w_arith.IntermediateFieldIndependence_2 FieldPolynomials IntermediateField

theorem integer_polynomial_field_condition : polynomial_field_extension_condition_1 := by
  intro L Ω F _ _ _ _ hC hg σ hσ
  choose τ hτ using hσ
  obtain ⟨x, hx, -⟩ := hC.group_scheme_of_fiber_conditions
  have hnc : ∀ c : Ω, x ≠ algebraMap Ω F c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := L.continuous_polynomial_eq Ω F x hnc
  let X : Frame Ω F := ⟨x, D, hD⟩
  have : FiniteDimensional Ω (X.R 3 0) := L.field_algebra_condition_18 Ω F _
  let b := Module.finBasis Ω (X.R 3 0)
  have hrep : ∀ v ∈ X.R 3 0, ∃ c : Fin (Module.finrank Ω (X.R 3 0)) → Ω,
      v = ∑ k, algebraMap Ω F (c k) * (b k : F) := by
    intro v wed_100
    refine ⟨b.repr ⟨v, wed_100⟩, ?_⟩
    have := congrArg Subtype.val (b.sum_repr ⟨v, wed_100⟩)
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Algebra.smul_def] at this
    exact this.symm
  have hτi : ∀ n c, (τ n).symm (algebraMap Ω F c) = algebraMap Ω F ((σ n).symm c) := fun n c => by
    apply (τ n).injective
    simp [hτ]
  have exi_200 := fun n => automorphism_preserves_cubic_differentials L X (σ n).toRingEquiv (τ n) (hτ n)
  have scale_dominates_trace_sum_mul := fun n => automorphism_preserves_cubic_differentials L X (σ n).toRingEquiv.symm (τ n).symm (hτi n)
  have h_loc_12721 : ∀ (ρ : F ≃+* F) (d q q' : F), d ≠ 0 → q' ≠ 0 →
      ρ (q / q') = (ρ q * d ^ 3) / (ρ q' * d ^ 3) := fun ρ d q q' hd hq' => by
    rw [map_div₀, mul_div_mul_right _ _ (pow_ne_zero 3 hd)]
  have hT := L.integer_condition_1 Ω F X 3 (Or.inr ⟨rfl, hg⟩)
  let ρ : polynomial_filter_index Ω →+* polynomial_filter_index F := map_polynomial_filter fun _ => algebraMap Ω F
  let : Algebra (polynomial_filter_index Ω) (AlgebraicClosure (polynomial_filter_index F)) :=
    ((algebraMap (polynomial_filter_index F) (AlgebraicClosure (polynomial_filter_index F))).comp ρ).toAlgebra
  let lift : AlgebraicClosure (polynomial_filter_index Ω) →ₐ[polynomial_filter_index Ω] AlgebraicClosure (polynomial_filter_index F) := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure (polynomial_filter_index Ω)) (AlgebraicClosure (polynomial_filter_index F)) := lift.toRingHom.toAlgebra
  have : IsScalarTower (polynomial_filter_index Ω) (AlgebraicClosure (polynomial_filter_index Ω)) (AlgebraicClosure (polynomial_filter_index F)) :=
    IsScalarTower.of_algebraMap_eq fun a => (lift.commutes a).symm
  let κ : polynomial_filter_index Ω →+* AlgebraicClosure (polynomial_filter_index Ω) := algebraMap _ _
  let G : polynomial_filter_index F →+* AlgebraicClosure (polynomial_filter_index F) := algebraMap _ _
  have hG : ∀ w, G (map_polynomial_filter (fun _ => algebraMap Ω F) w) =
      algebraMap (AlgebraicClosure (polynomial_filter_index Ω)) (AlgebraicClosure (polynomial_filter_index F)) (κ w) :=
    fun w => (lift.commutes w).symm
  let map_symplectic_matrix : F →+* AlgebraicClosure (polynomial_filter_index F) := G.comp (exists_rational_shift_diagonal F)
  let h_loc_24151 : F →+* AlgebraicClosure (polynomial_filter_index F) := G.comp ((map_polynomial_filter fun n => (τ n).toRingHom).comp (exists_rational_shift_diagonal F))
  have h_loc_17870 : ∀ f, map_symplectic_matrix f = G ((fun _ => f : ℕ → F) : polynomial_filter_index F) := fun f => rfl
  have h_loc_1299 : ∀ f, h_loc_24151 f = G ((fun n => τ n f : ℕ → F) : polynomial_filter_index F) := fun f => rfl
  set S := adjoin (AlgebraicClosure (polynomial_filter_index Ω)) (Set.range map_symplectic_matrix) with hS
  set S' := adjoin (AlgebraicClosure (polynomial_filter_index Ω)) (Set.range h_loc_24151) with hS'
  have h_mem_164 : ∀ f, h_loc_24151 f ∈ S := by
    refine map_mem_of_adjoin_eq_top _ hT h_loc_24151 S (fun c => ?_) ?_
    · rw [h_loc_1299]
      have e1 : (fun n => τ n (algebraMap Ω F c) : ℕ → F) =
          fun n => algebraMap Ω F (σ n c) := funext fun n => hτ n c
      rw [e1, ← polynomial_filter_map_apply, hG]
      exact S.algebraMap_mem _
    · rintro t ⟨q, hq, q', hq', h_ne_zero_1227, rfl⟩
      have e1 : (fun n => τ n (q / q') : ℕ → F) = fun n =>
          (τ n q * X.D (τ n X.x) ^ 3) / (τ n q' * X.D (τ n X.x) ^ 3) :=
        funext fun n => h_loc_12721 (τ n) _ q q' (exi_200 n).1 h_ne_zero_1227
      rw [h_loc_1299, e1, coe_pointwise_div, map_div₀]
      have hb : ∀ k, G ((fun _ => RingHom.id F (b k : F)) : ℕ → F) ∈ S :=
        fun k => subset_adjoin _ _ ⟨(b k : F), rfl⟩
      exact S.div_mem
        (polynomial_filter_embedding_condition (fun k => (b k : F)) (fun _ => RingHom.id F) (fun _ => RingHom.id Ω)
          (fun _ _ => rfl) G κ hG S hb _ fun n => hrep _ ((exi_200 n).2 q hq))
        (polynomial_filter_embedding_condition (fun k => (b k : F)) (fun _ => RingHom.id F) (fun _ => RingHom.id Ω)
          (fun _ _ => rfl) G κ hG S hb _ fun n => hrep _ ((exi_200 n).2 q' hq'))
  have h_mem_1052 : ∀ f, map_symplectic_matrix f ∈ S' := by
    refine map_mem_of_adjoin_eq_top _ hT map_symplectic_matrix S' (fun c => ?_) ?_
    · have h1 := hG ((fun _ => c : ℕ → Ω) : polynomial_filter_index Ω)
      rw [polynomial_filter_map_apply] at h1
      rw [h_loc_17870, h1]
      exact S'.algebraMap_mem _
    · rintro t ⟨q, hq, q', hq', h_ne_zero_1227, rfl⟩
      have e1 : (fun _ => q / q' : ℕ → F) = fun n =>
          τ n ((τ n).symm q * X.D ((τ n).symm X.x) ^ 3) /
            τ n ((τ n).symm q' * X.D ((τ n).symm X.x) ^ 3) := by
        funext n
        rw [← map_div₀, ← h_loc_12721 (τ n).symm _ q q' (scale_dominates_trace_sum_mul n).1 h_ne_zero_1227, RingEquiv.apply_symm_apply]
      rw [h_loc_17870, e1, coe_pointwise_div, map_div₀]
      have hb : ∀ k, G ((fun n => (τ n).toRingHom (b k : F)) : ℕ → F) ∈ S' :=
        fun k => subset_adjoin _ _ ⟨(b k : F), rfl⟩
      exact S'.div_mem
        (polynomial_filter_embedding_condition (fun k => (b k : F)) (fun n => (τ n).toRingHom)
          (fun n => (σ n).toRingEquiv.toRingHom) (fun n c => hτ n c) G κ hG S' hb _
          fun n => hrep _ ((scale_dominates_trace_sum_mul n).2 q hq))
        (polynomial_filter_embedding_condition (fun k => (b k : F)) (fun n => (τ n).toRingHom)
          (fun n => (σ n).toRingEquiv.toRingHom) (fun n c => hτ n c) G κ hG S' hb _
          fun n => hrep _ ((scale_dominates_trace_sum_mul n).2 q' hq'))
  have analytic_condition_12 : S' = S := le_antisymm
    (adjoin_le_iff.mpr (by rintro _ ⟨f, rfl⟩; exact h_mem_164 f))
    (adjoin_le_iff.mpr (by rintro _ ⟨f, rfl⟩; exact h_mem_1052 f))
  let j : F →+* S := map_symplectic_matrix.codRestrict S fun f => subset_adjoin _ _ ⟨f, rfl⟩
  let j' : F →+* S := h_loc_24151.codRestrict S h_mem_164
  let algebra_map_constant : Algebra ℂ (AlgebraicClosure (polynomial_filter_index Ω)) :=
    (κ.comp ((exists_rational_shift_diagonal Ω).comp (algebraMap ℂ Ω))).toAlgebra
  let i : Ω →ₐ[ℂ] AlgebraicClosure (polynomial_filter_index Ω) :=
    { toRingHom := κ.comp (exists_rational_shift_diagonal Ω), commutes' := fun c => rfl }
  let e : Ω →ₐ[ℂ] AlgebraicClosure (polynomial_filter_index Ω) :=
    { toRingHom := κ.comp ((map_polynomial_filter fun n => (σ n).toRingEquiv.toRingHom).comp (exists_rational_shift_diagonal Ω))
      commutes' := fun c => by
        show κ ((fun n => σ n (algebraMap ℂ Ω c) : ℕ → Ω) : polynomial_filter_index Ω) =
          κ ((fun _ => algebraMap ℂ Ω c : ℕ → Ω) : polynomial_filter_index Ω)
        simp only [AlgEquiv.commutes] }
  have trace_bound_of_entry_bounds : ∀ t : ℕ → F, (∀ n, Transcendental Ω (t n)) →
      Transcendental (AlgebraicClosure (polynomial_filter_index Ω)) (G (t : polynomial_filter_index F)) := fun t ht =>
    (Algebra.IsAlgebraic.transcendental_iff (polynomial_filter_index Ω) (AlgebraicClosure (polynomial_filter_index Ω))).mp
      (transcendental_filter_image G rfl t ht)
  refine ⟨AlgebraicClosure (polynomial_filter_index Ω), S, inferInstance, inferInstance, algebra_map_constant, inferInstance,
    inferInstance, i, e, j, j', ⟨fun a => Subtype.ext (hG (exists_rational_shift_diagonal Ω a)), compositum_tower_compatibility S j rfl,
      ⟨x, (transcendental_algebraMap_iff (algebraMap S _).injective).mp (trace_bound_of_entry_bounds _ fun _ => hx)⟩⟩,
    ⟨fun a => Subtype.ext ?_, compositum_tower_compatibility S j' analytic_condition_12,
      ⟨x, (transcendental_algebraMap_iff (algebraMap S _).injective).mp
        (trace_bound_of_entry_bounds _ fun n => transcendental_map (σ n).toRingEquiv (τ n) (hτ n) hx)⟩⟩, ?_⟩
  · show h_loc_24151 (algebraMap Ω F a) = _
    rw [h_loc_1299, show (fun n => τ n (algebraMap Ω F a) : ℕ → F) = fun n => algebraMap Ω F (σ n a)
      from funext fun n => hτ n a]
    exact hG ((fun n => σ n a : ℕ → Ω) : polynomial_filter_index Ω)
  · intro μ μ' h
    exact infinite_eq_set_of_filter_eq (a := fun n => σ n μ) (b := fun _ => μ') (κ.injective h)

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle
