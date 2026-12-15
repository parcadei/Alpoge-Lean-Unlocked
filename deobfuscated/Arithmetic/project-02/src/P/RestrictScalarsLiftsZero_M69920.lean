import P.ResidueBasisLifts_M35447
import P.ValuationEqExpNegOrder_M32220

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.FinsuppRange

open w_arith.IntermediateFieldIndependence_2

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F'] [Algebra k' F']

theorem eq_zero_of_local_bounds (hL : Bou_101) [IsCurveFunctionField k' F'] (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry k' F')
    (b : Derivation ℤ F' F') (hb : ∀ c, b (algebraMap k' F' c) = 0)
    (hreg : ∀ P : Place_1 k' F', P.finrank_le_sum_local_contributions 0 (b P.exists_bounded_homogeneous_reduction)) : b = 0 := by
  obtain ⟨x, hx, -⟩ := (inferInstance : IsCurveFunctionField k' F').group_scheme_of_fiber_conditions
  have hnc : ∀ c : k', x ≠ algebraMap k' F' c := by
    rintro c rfl
    exact hx (isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := hL.continuous_polynomial_eq k' F' x hnc
  let X : Frame k' F' := ⟨x, D, hD⟩
  let b' : Derivation k' F' F' :=
    { toFun := b
      map_add' := b.map_add
      map_smul' := fun c f => by
        show b (c • f) = c • b f
        rw [Algebra.smul_def, Algebra.smul_def, b.leibniz, hb, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := b.map_one_eq_zero
      leibniz' := b.leibniz }
  have hmul : ∀ f, b f = b x * D f := by
    intro f
    have h := congrArg (fun e : Derivation k' F' F' => e f) (hL.field_algebra_condition_10 k' F' D b' x hD)
    simpa [b'] using h
  have hh : b x = 0 := by
    by_contra eva_108
    have hmem : b x ∈ galois_double_theta_translate k' (-X.K) := by
      rw [hL.algebraic_extension_condition_1 k' F']
      intro P
      have hz := P.rec_101 hL.algebraic_extension_condition_3
      obtain ⟨hDz, hK⟩ := X.canonical_order_of_uniformizer hL.field_algebra_condition hL.continuous_polynomial_eq hL.field_algebra_condition_10 hL.field_extension_condition_11 P hz
      have height_bound_prod : b x * D P.exists_bounded_homogeneous_reduction ≠ 0 := mul_ne_zero eva_108 hDz
      have hr := hreg P
      rw [hmul] at hr
      have h0 := (P.filtration_iff_le_valuation height_bound_prod).mp hr
      rw [hL.intermediate_field_polynomial_condition_holds_6 k' F' P _ _ eva_108 hDz] at h0
      refine Or.inr ?_
      simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg, hK]
      change 0 ≤ P.valuation_pow_degree_le_of_total_degree_le (b x) + P.valuation_pow_degree_le_of_total_degree_le (X.D P.exists_bounded_homogeneous_reduction) at h0
      omega
    have exists_weighted_homogeneous_monic_relation : (-X.K).finrank_adjoin_le_card_of_galois_labels < 0 := by
      rw [CartierDivisor.neg_label_value, hL.algebraic_extension_condition_2 k' F' X]
      omega
    rw [hL.field_algebra_compatibility k' F' _ exists_weighted_homogeneous_monic_relation, Submodule.mem_bot] at hmem
    exact eva_108 hmem
  ext f
  rw [hmul, hh, zero_mul, Derivation.zero_apply]

theorem restrict_scalars_lifts_zero : CompatibleReductionLift (0 : Derivation ℤ k k) (0 : Derivation ℤ F F) := by
  intro c
  simp

theorem parameter_identities_of_trdeg (hL : Bou_101) (hE : intermediate_equation_condition) [IsCurveFunctionField k F] [IsAlgClosed k']
    (i₁ i₂ : k →+* k') (j₁ j₂ : F →+* F') (h₁ : GeneratingFieldBaseChange i₁ j₁) (h₂ : GeneratingFieldBaseChange i₂ j₂)
    (hi : ∀ c, ∃ c₀, i₂ c = i₁ c₀) (hg : 2 ≤ prime_matrix_condition_of_siegel_geometry k F) (f : F) : j₂ f ∈ Set.range j₁ := by
  obtain ⟨hA, -, hC, hD⟩ := hE
  obtain ⟨h_loc_11649, hgen, -, -, -, -, -, -⟩ := hA k F k' F' i₁ j₁ h₁
  have h_loc_17158 := (hA k F k' F' i₂ j₂ h₂).2.2.2.2.2.2.2
  have := h_loc_11649
  apply hD k F k' F' i₁ j₁ h₁
  intro d' a' ha' h_loc_5765
  have hd₁ : ∀ c, d' (i₁ c) = 0 := by
    intro c
    have h := ha' (i₁ c)
    rw [← h₁.comm, h_loc_5765] at h
    exact (map_eq_zero_iff (algebraMap k' F') (algebraMap k' F').injective).mp h.symm
  have hd₂ : ∀ c, d' (i₂ c) = i₂ ((0 : Derivation ℤ k k) c) := by
    intro c
    obtain ⟨c₀, hc⟩ := hi c
    rw [hc, hd₁, Derivation.zero_apply, map_zero]
  obtain ⟨a₂, ha₂, hk₂⟩ := h_loc_17158 0 0 d' restrict_scalars_lifts_zero hd₂
  have house_zero_2 : ∀ P : Place_1 k F, P.finrank_le_sum_local_contributions 0 ((0 : Derivation ℤ F F) P.exists_bounded_homogeneous_reduction) := fun P => by
    rw [Derivation.zero_apply]
    exact Or.inl rfl
  have h_loc_21990 := (hC k F k' F' i₁ j₁ h₁ 0 0 d' a' restrict_scalars_lifts_zero ha'
    (fun f => by rw [h_loc_5765, Derivation.zero_apply, map_zero])).1.mp house_zero_2
  have h_loc_20233 := (hC k F k' F' i₂ j₂ h₂ 0 0 d' a₂ restrict_scalars_lifts_zero ha₂ hk₂).1.mp house_zero_2
  have hb : ∀ c, (a' - a₂) (algebraMap k' F' c) = 0 := by
    intro c
    rw [Derivation.sub_apply, ha' c, ha₂ c, sub_self]
  have hreg : ∀ P : Place_1 k' F', P.finrank_le_sum_local_contributions 0 ((a' - a₂) P.exists_bounded_homogeneous_reduction) := fun P => by
    rw [Derivation.sub_apply]
    exact P.local_bound_sub hL.intermediate_field_polynomial_condition_holds_6 hL.to_add_valuation_1 (h_loc_21990 P) (h_loc_20233 P)
  have heq : a' = a₂ :=
    sub_eq_zero.mp (eq_zero_of_local_bounds hL (hgen ▸ hg) _ hb hreg)
  rw [heq, hk₂, Derivation.zero_apply, map_zero]

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle.FinsuppRange

namespace w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle

open FinsuppRange

theorem polynomial_submodule_criterion_1 : intermediate_field_polynomial_elimination := by
  intro hL _ hE k F k' F' _ _ _ _ _ _ _ _ i j hj hg σ j' hj'
  have h₁ : ∀ f, j' f ∈ Set.range j :=
    parameter_identities_of_trdeg hL hE i (i.comp σ.toRingHom) j j' hj hj' (fun c => ⟨σ c, rfl⟩) hg
  have h₂ : ∀ f, j f ∈ Set.range j' :=
    parameter_identities_of_trdeg hL hE (i.comp σ.toRingHom) i j' j hj' hj (fun c => ⟨σ.symm c, by simp⟩) hg
  have hrange : j'.range = j.range := by
    ext y
    simp only [RingHom.mem_range]
    constructor
    · rintro ⟨f, rfl⟩
      exact h₁ f
    · rintro ⟨f, rfl⟩
      exact h₂ f
  let e : F ≃+* j.range := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun a b h => j.injective (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  let e' : F ≃+* j'.range := RingEquiv.ofBijective j'.rangeRestrict
    ⟨fun a b h => j'.injective (congrArg Subtype.val h), j'.rangeRestrict_surjective⟩
  let J : F ≃+* F := (e'.trans (RingEquiv.subringCongr hrange)).trans e.symm
  have key : ∀ f, j (J f) = j' f := by
    intro f
    have h := congrArg Subtype.val (e.apply_symm_apply (RingEquiv.subringCongr hrange (e' f)))
    exact h
  refine ⟨J, fun c => j.injective ?_⟩
  rw [key, hj'.comm, hj.comm]
  rfl

end w_arith.IntermediateFieldIndependence_2.indexed_field_extension_principle
