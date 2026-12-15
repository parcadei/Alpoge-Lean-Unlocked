module
public import P.Sized_M66245
public import P.SumSmulDerivationApply_M09180

@[expose] public section

namespace w_arith.V.EffectiveForm_1.Field

open w_arith.V.FieldExtensionData w_arith.V.FieldExtensionData.valued_extension_condition_2

private theorem exists_transcendence_basis_of_generators_1 {K γ : Type} [Field K] [CharZero K]
    [Finite γ] (κ : IntermediateField ℚ K) (c : γ → K) (hκ : κ = gen c) :
    ∃ (m : ℕ) (j : Fin m → γ) (τ : Fin m → κ), (∀ b, (τ b : K) = c (j b)) ∧
      IsTranscendenceBasis ℚ τ := by
  classical
  let s : Set κ := Subtype.val ⁻¹' Set.range c
  have hc : Set.range c ⊆ κ := hκ ▸ IntermediateField.subset_adjoin ℚ _
  have htop : IntermediateField.adjoin ℚ s = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
    rw [Set.image_preimage_eq_of_subset fun x hx => ⟨⟨x, hc hx⟩, rfl⟩, hκ]
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ s) κ := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, polynomial_criterion_of_level_bounds, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) s
  have hfin : t.Finite := ((Set.finite_range c).preimage Subtype.val_injective.injOn).subset polynomial_criterion_of_level_bounds
  let : Fintype t := hfin.fintype
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  have hj : ∀ b, ∃ g, c g = (e b : K) := fun b => polynomial_criterion_of_level_bounds (e b).2
  exact ⟨Fintype.card t, fun b => (hj b).choose, fun b => e b, fun b => (hj b).choose_spec.symm,
    ht.comp_equiv e⟩

theorem compare_integral_absolute_values : absolute_value_comparison_7 := by
  intro dual ext X γ _ c hκ K₀ _ _ hK₀ ι n aev_100 T₀ hT
  classical
  obtain ⟨t0, exc_101⟩ := exists_isTranscendenceBasis (⊥ : IntermediateField ℚ K₀) K₀
  obtain ⟨d, hd⟩ := dual K₀ ⊥ t0 Subtype.val exc_101
  have h_linIndep_8 : LinearIndependent K₀ d := by
    refine linearIndependent_iff'.2 fun S g hg i hi => ?_
    have h := congrArg (fun padic_field_derivation : Derivation ℚ K₀ K₀ => padic_field_derivation (i : K₀)) hg
    simpa [sum_smul_derivation_apply_1, hd.2, hi] using h
  have : Module.Finite K₀ (Derivation ℚ K₀ K₀) := Module.Finite.of_basis aev_100
  have : Finite t0 := h_linIndep_8.finite
  let : Fintype t0 := Fintype.ofFinite t0
  have hcard : Fintype.card t0 = n := by
    refine le_antisymm ?_ ?_
    · simpa [Module.finrank_eq_card_basis aev_100] using h_linIndep_8.fintype_card_le_finrank
    · have commuting_matrix_polynomial_relation : Submodule.span K₀ (Set.range d) = ⊤ := by
        refine Submodule.eq_top_iff'.2 fun padic_field_derivation => ?_
        have hD0 : padic_field_derivation = ∑ l : t0, padic_field_derivation (l : K₀) • d l := Derivation.ext fun x => by
          rw [sum_smul_derivation_apply_1]
          simpa using exists_derivations_of_transcendence_basis_1 ext (RingHom.id K₀) Subtype.val exc_101 d hd padic_field_derivation x
        rw [hD0]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      have h := finrank_range_le_card (R := K₀) (b := d)
      rwa [Set.finrank, commuting_matrix_polynomial_relation, finrank_top, Module.finrank_eq_card_basis aev_100, Fintype.card_fin] at h
  obtain ⟨m, j, τ, h_loc_6168, hτ⟩ := exists_transcendence_basis_of_generators_1 X.κ c hκ
  have hτ' := (transcendence_basis_bot_iff _).2 hτ
  obtain ⟨h_loc_9719, h_le_7366⟩ := dual X.κ ⊥ (Fin m) τ hτ'
  let B : Fin X.s ⊕ Fin m → X.K := Sum.elim X.T (algebraMap X.κ X.K ∘ τ)
  have h_loc_10351 : IsTranscendenceBasis ℚ B := hτ.sumElim_comp X.basis
  have hB : IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) B :=
    (transcendence_basis_bot_iff _).2 h_loc_10351
  obtain ⟨D2, analytic_norm_bound_eq⟩ := dual X.K ⊥ (Fin X.s ⊕ Fin m) B hB
  have hTi : ∀ i, ι (T₀ i) = X.T i := fun i => (congrFun hT i).symm
  have h_loc_22874 : ∀ i, D2 (Sum.inl i) = X.D i := fun i => Derivation.ext fun x => by
    have h := exists_derivations_of_transcendence_basis_1 ext (RingHom.id X.K) B hB D2 analytic_norm_bound_eq (X.D i) x
    rw [Fintype.sum_sum_type] at h
    simpa [B, X.dual, X.vertical] using h.symm
  have h_loc_6567 : ∀ b g, D2 (Sum.inr b) (B g) = if Sum.inr b = g then 1 else 0 :=
    fun b => analytic_norm_bound_eq.2 (Sum.inr b)
  have hpres : ∀ b, derivation_compatible_with_field X.κ (D2 (Sum.inr b)) := fun b x hx => by
    have h := exists_derivations_of_transcendence_basis_1 ext (algebraMap X.κ X.K) τ hτ' h_loc_9719 h_le_7366 (D2 (Sum.inr b)) ⟨x, hx⟩
    have hb : ∀ b', D2 (Sum.inr b) (algebraMap X.κ X.K (τ b')) = if b = b' then 1 else 0 :=
      fun b' => by simpa [B] using h_loc_6567 b (Sum.inr b')
    simp only [hb, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    have hx' : algebraMap X.κ X.K ⟨x, hx⟩ = x := rfl
    rw [hx'] at h
    rw [h]
    exact (h_loc_9719 b ⟨x, hx⟩).2
  have hti : AlgebraicIndependent ℚ (fun l : t0 => ι l) :=
    ((transcendence_basis_bot_iff _).1 exc_101).1.map' (f := ι.toRatAlgHom) ι.injective
  obtain ⟨B', h_arg_9344, hB'⟩ :=
    exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range fun l : t0 => ι l)
      hti.to_subtype_range
  obtain ⟨DerivationPlaceConditions, h_le_3797⟩ := dual X.K ⊥ B' Subtype.val ((transcendence_basis_bot_iff _).2 hB')
  let HasComplexityBound : t0 → Derivation ℚ X.K X.K := fun l => DerivationPlaceConditions ⟨ι l, h_arg_9344 ⟨l, rfl⟩⟩
  have h_loc_1938 : ∀ l l' : t0, HasComplexityBound l (ι l') = if l = l' then 1 else 0 := fun l l' => by
    have h := h_le_3797.2 ⟨ι l, h_arg_9344 ⟨l, rfl⟩⟩ ⟨ι l', h_arg_9344 ⟨l', rfl⟩⟩
    by_cases hlm : l = l'
    · subst hlm
      simpa using h
    · have h_loc_2077 : (⟨ι l, h_arg_9344 ⟨l, rfl⟩⟩ : B') ≠ ⟨ι l', h_arg_9344 ⟨l', rfl⟩⟩ := fun h' =>
        hlm (Subtype.ext (ι.injective (congrArg Subtype.val h')))
      simp only [hlm, h_loc_2077, ↓reduceIte] at h ⊢
      exact h
  let V : Derivation ℚ X.K X.K → t0 → X.K := fun E l => E (ι l)
  let W : Fin X.s ⊕ Fin m → t0 → X.K := fun g => V (D2 g)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ E : Derivation ℚ X.K X.K, V E = ∑ g, E (B g) • W g := fun E => funext fun l => by
    have h := exists_derivations_of_transcendence_basis_1 ext (RingHom.id X.K) B hB D2 analytic_norm_bound_eq E (ι l)
    simpa [V, W, Finset.sum_apply] using h
  have hlo_136 : Submodule.span X.K (Set.range W) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    have wed_100 : v = ∑ l, v l • V (HasComplexityBound l) := by
      funext l
      simp [V, h_loc_1938, Finset.sum_apply]
    rw [wed_100]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
    exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  have hWl : LinearIndependent X.K (W ∘ Sum.inl) := by
    refine linearIndependent_iff'.2 fun S a ha i hi => ?_
    have h1 : ∀ l : t0, ∑ i' ∈ S, a i' * X.D i' (ι l) = 0 := fun l => by
      have := congrFun ha l
      simpa [W, V, h_loc_22874, Finset.sum_apply] using this
    have h2 : ∑ i' ∈ S, a i' * X.D i' (ι (T₀ i)) = 0 := by
      have hc : ∀ i', X.D i' (ι (T₀ i)) = ∑ l : t0, X.D i' (ι l) * ι (d l (T₀ i)) := fun i' =>
        exists_derivations_of_transcendence_basis_1 ext ι Subtype.val exc_101 d hd (X.D i') (T₀ i)
      simp_rw [hc, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, h1]
    simpa [hTi, X.dual, hi] using h2
  obtain ⟨k, σ, galois_compatibility_of_surjective_hom, hli⟩ := exists_spanning_minor W hWl hlo_136
  rw [Module.finrank_fintype_fun_eq_card, hcard] at galois_compatibility_of_surjective_hom
  let δ : Fin k → Derivation ℚ X.K X.K := fun a => D2 (Sum.inr (σ a))
  let e : Fin k ⊕ Fin X.s ≃ Fin n := finSumFinEquiv.trans (finCongr galois_compatibility_of_surjective_hom)
  let M : Fin k ⊕ Fin X.s → Fin n → X.K := fun r i =>
    ∑ l : t0, Sum.elim δ X.D r (ι l) * ι (aev_100.repr (d l) i)
  have hdx : ∀ l x, d l x = ∑ i, aev_100.repr (d l) i * aev_100 i x := fun l x => by
    conv_lhs => rw [← aev_100.sum_repr (d l)]
    exact sum_smul_derivation_apply_1 _ _ _ x
  have hM : ∀ r x, Sum.elim δ X.D r (ι x) = ∑ i, M r i * ι (aev_100 i x) := fun r x => by
    rw [exists_derivations_of_transcendence_basis_1 ext ι Subtype.val exc_101 d hd (Sum.elim δ X.D r) x]
    simp only [M, hdx, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hV : LinearIndependent X.K fun r (l : t0) => Sum.elim δ X.D r (ι l) := by
    convert hli using 1
    funext r
    rcases r with a | i
    · rfl
    · simp [W, V, h_loc_22874]
  have hcj : ∀ b, B (Sum.inr b) = c (j b) := h_loc_6168
  refine ⟨k, m, e, δ, _, j, derivation_family_independence ι e aev_100 _ M hM Subtype.val hV, ?_,
    fun a => ⟨hpres _, fun i => ?_, fun b => ?_⟩, fun u => derivation_linear_independence ι e aev_100 _ M hM u⟩
  · convert h_loc_10351.comp_equiv (Equiv.sumComm (Fin m) (Fin X.s)) using 1
    funext g
    rcases g with b | i
    · exact (hcj b).symm
    · rfl
  · simpa [B] using h_loc_6567 (σ a) (Sum.inl i)
  · rw [← hcj]
    by_cases hb : σ a = b <;> simp [δ, h_loc_6567, hb]

end w_arith.V.EffectiveForm_1.Field
