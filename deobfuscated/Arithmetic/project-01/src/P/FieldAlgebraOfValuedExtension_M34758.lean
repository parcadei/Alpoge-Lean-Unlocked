import P.IntegralValuationPresentation_M93984
import P.DependentMap_M12390
import P.ExistsUniformValuationBoundOfIsAlgebra_M04660
set_option autoImplicit false

open Set
namespace ProjectiveVarieties_1.B
open obs_100 TensorIndependence

theorem field_algebra_of_valued_extension : ArithmeticAtlasHypotheses → field_extension_and_tuple_algebraicity → field_tower_of_compatible_maps := by
  intro o bounded_complexity_of_uniform_implication n p E Ω R R' _ _ _ _ _ _ _ _ _ _ j₀ τ _ tb exists_congruent_lift_of_small_coordinates hn l₀ le r ψ homogeneous_descent_of_ratio_generation
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap Alg_100 E).injective
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap E R).injective
  obtain ⟨m, w₀, hw⟩ : ∃ (m : ℕ) (w : Fin m → R), IntermediateField.adjoin E (range w) = ⊤ := by
    obtain ⟨m, g, e⟩ := ((finite_range fun u : Fin r × Fin r => ψ u.1 / ψ u.2).subset (t := {a | ∃ i i', a = ψ i / ψ i'})
      fun _ ⟨i, i', h⟩ => ⟨(i, i'), h.symm⟩).fin_embedding
    exact ⟨m, g, by rw [e]; exact homogeneous_descent_of_ratio_generation.2.2⟩
  have fg : UniformBounds_1.extension_valuation_condition E R := by rw [UniformBounds_1.extension_valuation_condition, ← hw]; exact IntermediateField.fg_adjoin_of_finite (finite_range _)
  have fg' : UniformBounds_1.extension_valuation_condition Ω R' := by rw [UniformBounds_1.extension_valuation_condition, ← top l₀.1 l₀.2.1 hw]; exact IntermediateField.fg_adjoin_of_finite (finite_range _)
  obtain ⟨η, hη⟩ : ∃ η : Fin n → R, IsTranscendenceBasis E η := by
    obtain ⟨ι, t, b⟩ := exists_isTranscendenceBasis' E R
    obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (b.cardinalMk_eq_trdeg.trans hn)
    exact ⟨_, b.comp_equiv e.symm⟩
  obtain ⟨s₁, exists_ring_maps_with_nilpotent_images⟩ := o.curve_field_twist_criterion E R r ψ exists_congruent_lift_of_small_coordinates homogeneous_descent_of_ratio_generation
  refine ⟨s₁ + 4, fun L _ _ _ _ ι exists_uniform_valuation_bound_of_is_algebraic w => by_contra fun h => ?_⟩
  let _ : Algebra Alg_100 R := ((algebraMap E R).comp (algebraMap Alg_100 E)).toAlgebra
  have : IsScalarTower Alg_100 E R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have tendsto_inv_pow_at_top_zero := homogeneous_descent_of_ratio_generation.1
  obtain ⟨e⟩ : Nonempty (Option (Fin r) ↪ Fin (s₁ + 4) × Fin r) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    nlinarith [Nat.zero_le (s₁ * r)])
  obtain ⟨M, M0, -, hM⟩ := (o.associated_valuation Alg_100 E R fg exists_congruent_lift_of_small_coordinates r ψ homogeneous_descent_of_ratio_generation (Fin (s₁ + 4)) L ι exists_uniform_valuation_bound_of_is_algebraic).2.2 (by simp) e
  obtain ⟨F, _, _, _, j, hj, t⟩ : ∃ (F : Type) (_ : Field F) (_ : IsAlgClosed F) (_ : Algebra L F) (j : L →+* F),
      (∀ c ∈ UniformBounds_1.Φ Alg_100 ψ ι, j c = algebraMap L F c) ∧ Transcendental L (j (algebraMap E L w)) := by
    obtain ⟨F, _, _, j, hj, t⟩ := exists_embedding_transcendental_image (K := UniformBounds_1.Φ Alg_100 ψ ι) h
    exact ⟨AlgebraicClosure F, inferInstance, inferInstance, inferInstance, (algebraMap F _).comp j, fun c a =>
      (congrArg (algebraMap F _) (hj ⟨c, a⟩)).trans (IsScalarTower.algebraMap_apply L F _ c).symm,
      (transcendental_algebraMap_iff (algebraMap F (AlgebraicClosure F)).injective).2 t⟩
  obtain ⟨g, symmetric_shear_conjugation, hg⟩ := exists_invertible_matrix_of_embeddings (algebraMap L F) j M0
  obtain ⟨T, _, _, i', j', li, euler_derivation_extension⟩ := exists_ring_maps_with_nilpotent_images L F _ ι (algebraMap L F) j g (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.le_add_right _ 4).trans (Nat.le_mul_of_pos_right _ tendsto_inv_pow_at_top_zero)) exists_uniform_valuation_bound_of_is_algebraic symmetric_shear_conjugation fun z => by
      obtain ⟨c, ν, m, q⟩ := hM z
      exact hg c ν _ (fun a => hj _ (m a)) q
  let _ : Algebra E F := ((algebraMap L F).comp (algebraMap E L)).toAlgebra
  have : IsScalarTower E L F := .of_algebraMap_eq fun _ => rfl
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
  have : CharZero T := charZero_of_injective_algebraMap (algebraMap F T).injective
  let _ : Algebra E T := ((algebraMap F T).comp (algebraMap E F)).toAlgebra
  have : IsScalarTower E F T := .of_algebraMap_eq fun _ => rfl
  let _ : Algebra E R' := ((algebraMap Ω R').comp (algebraMap E Ω)).toAlgebra
  have : IsScalarTower E Ω R' := .of_algebraMap_eq fun _ => rfl
  obtain ⟨s⟩ : Nonempty (Ω →ₐ[E] F) := ⟨IsAlgClosed.lift⟩
  obtain ⟨α, a1, a2⟩ := (o.exists_ring_model_of_product_independence.1 E Ω R' R ⟨j₀, l₀.1⟩ fg exists_congruent_lift_of_small_coordinates l₀.2).2.2 F T ⟨i', li.1⟩ s li.2
  let _ : Algebra Ω F := s.toRingHom.toAlgebra
  have : IsScalarTower E Ω F := .of_algebraMap_eq fun c => (s.commutes c).symm
  have k := (bounded_complexity_of_uniform_implication Ω F R' T α.toRingHom fg' ⟨a2, top_unique (li.2.1.ge.trans (IntermediateField.adjoin.mono _ _ _
    (range_subset_iff.2 fun a => ⟨j₀ a, a1 a⟩))), li.2.2.trans l₀.2.2.symm⟩ n p).2 (j.comp (algebraMap E L) ∘ τ) le
    ⟨m, j' ∘ w₀, j' ∘ η, top euler_derivation_extension.1 euler_derivation_extension.2.1 hw, fun l => (dependent_map j' (dependent_over_transcendence_basis hη (w₀ l))).trans (by
      rintro _ ⟨_, ⟨c, rfl⟩ | ⟨b, rfl⟩, rfl⟩
      · refine (dependent_map (j'.comp (algebraMap E R)) (dependent_over_algebraic_closure_basis tb c)).trans ?_
        rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
        exact dependent_of_mem_1 (.inl ⟨a, (euler_derivation_extension.1 _).symm⟩)
      · exact dependent_of_mem_1 (.inr ⟨b, rfl⟩))⟩
  refine t (dependent_range_iff_algebraic.1 ((dependent_map (j.comp (algebraMap E L)) (dependent_over_algebraic_closure_basis tb w)).trans ?_))
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  exact dependent_range_iff_algebraic.2 (((k a).restrictScalars E).tower_top L)

end ProjectiveVarieties_1.B
