module
public import P.Sized_M66245
public import P.SumSmulDerivationApply_M09180

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Field
open FieldExtensionData FieldExtensionData.valued_extension_condition_2

namespace absolute_value_comparison_7

theorem exists_transcendence_basis_of_generators {K γ : Type} [Field K] [CharZero K] [Fintype γ]
    (κ : IntermediateField ℚ K) (c : γ → K) (hκ : κ = gen c) :
    ∃ (m : ℕ) (j : Fin m → γ) (x : Fin m → κ), (∀ b, (x b : K) = c (j b)) ∧ IsTranscendenceBasis ℚ x := by
  classical
  subst hκ
  let h_loc_9676 : γ → gen c := fun g => ⟨c g, IntermediateField.subset_adjoin ℚ _ ⟨g, rfl⟩⟩
  have is_unit_of_matrix_base_change : (IntermediateField.adjoin ℚ (Set.range h_loc_9676)).map (gen c).val = gen c := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  have htop : IntermediateField.adjoin ℚ (Set.range h_loc_9676) = ⊤ := by
    refine eq_top_iff.2 fun y _ => ?_
    have hy : (y : K) ∈ (IntermediateField.adjoin ℚ (Set.range h_loc_9676)).map (gen c).val := by
      rw [is_unit_of_matrix_base_change]
      exact y.2
    obtain ⟨y', hy', he⟩ := hy
    have h_loc_7969 : y' = y := Subtype.ext he
    exact h_loc_7969 ▸ hy'
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range h_loc_9676)) (gen c) := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, polynomial_criterion_of_level_bounds, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) (Set.range h_loc_9676)
  have := ((Set.finite_range h_loc_9676).subset polynomial_criterion_of_level_bounds).fintype
  let e := (Fintype.equivFin t).symm
  refine ⟨Fintype.card t, fun b => (polynomial_criterion_of_level_bounds (e b).2).choose, fun b => (e b : gen c), fun b => ?_,
    (isTranscendenceBasis_equiv e).2 ht⟩
  exact (congrArg Subtype.val (polynomial_criterion_of_level_bounds (e b).2).choose_spec).symm

end absolute_value_comparison_7

open absolute_value_comparison_7 in
theorem compare_integral_absolute_values : absolute_value_comparison_7 := by
  intro dual ext X γ _ c hκ K₀ _ _ _ ι n aev_100 T₀ hT
  classical
  obtain ⟨m, j, x, hx, hτ⟩ := exists_transcendence_basis_of_generators X.κ c hκ
  have hτ' := (transcendence_basis_bot_iff _).2 hτ
  obtain ⟨h_loc_9719, h_le_7366⟩ := dual X.κ ⊥ (Fin m) x hτ'
  let B : Fin m ⊕ Fin X.s → X.K := Sum.elim (c ∘ j) X.T
  have hB : IsTranscendenceBasis ℚ B := by
    have hsum := hτ.sumElim_comp X.basis
    refine (isTranscendenceBasis_equiv' (Equiv.sumComm (Fin m) (Fin X.s)) ?_).2 hsum
    funext g
    rcases g with b | i
    · simp [B, hx]
    · rfl
  have hB' := (transcendence_basis_bot_iff _).2 hB
  obtain ⟨D2, analytic_norm_bound_eq⟩ := dual X.K ⊥ (Fin m ⊕ Fin X.s) B hB'
  have h_mem_738 : ∀ g, c g ∈ X.κ := fun g => hκ ▸ IntermediateField.subset_adjoin ℚ _ ⟨g, rfl⟩
  have h_loc_9241 : ∀ i g, X.D i (c g) = 0 := fun i g => X.vertical i _ (h_mem_738 g)
  have h_loc_6567 : ∀ i, D2 (Sum.inr i) = X.D i := fun i => Derivation.ext fun y => by
    have h := exists_derivations_of_transcendence_basis_1 ext (RingHom.id X.K) B hB' D2 analytic_norm_bound_eq (X.D i) y
    rw [Fintype.sum_sum_type] at h
    simpa [B, h_loc_9241, X.dual] using h.symm
  have hpres : ∀ b, derivation_compatible_with_field X.κ (D2 (Sum.inl b)) := fun b y hy => by
    have h := exists_derivations_of_transcendence_basis_1 ext (algebraMap X.κ X.K) x hτ' h_loc_9719 h_le_7366 (D2 (Sum.inl b)) ⟨y, hy⟩
    have hb : ∀ b', D2 (Sum.inl b) (algebraMap X.κ X.K (x b')) = if b = b' then 1 else 0 := fun b' => by
      have h' := analytic_norm_bound_eq.2 (Sum.inl b) (Sum.inl b')
      simpa [B, hx] using h'
    simp only [hb, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    have hy' : algebraMap X.κ X.K ⟨y, hy⟩ = y := rfl
    rw [hy'] at h
    rw [h]
    exact (h_loc_9719 b ⟨y, hy⟩).2
  have h_mem_2153 : ∀ b i, D2 (Sum.inl b) (X.T i) = 0 := fun b i => by
    simpa [B] using analytic_norm_bound_eq.2 (Sum.inl b) (Sum.inr i)
  have h_loc_302 : ∀ b b', D2 (Sum.inl b) (c (j b')) = 0 ∨ D2 (Sum.inl b) (c (j b')) = 1 := fun b b' => by
    have h := analytic_norm_bound_eq.2 (Sum.inl b) (Sum.inl b')
    simp only [B, Sum.elim_inl, Function.comp_apply] at h
    rw [h]
    split_ifs <;> simp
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
        have hD0 : padic_field_derivation = ∑ l : t0, padic_field_derivation (l : K₀) • d l := Derivation.ext fun y => by
          rw [sum_smul_derivation_apply_1]
          simpa using exists_derivations_of_transcendence_basis_1 ext (RingHom.id K₀) Subtype.val exc_101 d hd padic_field_derivation y
        rw [hD0]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      have h := finrank_range_le_card (R := K₀) (b := d)
      rwa [Set.finrank, commuting_matrix_polynomial_relation, finrank_top, Module.finrank_eq_card_basis aev_100, Fintype.card_fin] at h
  have hti : AlgebraicIndependent ℚ (fun l : t0 => ι l) :=
    ((transcendence_basis_bot_iff _).1 exc_101).1.map' (f := ι.toRatAlgHom) ι.injective
  obtain ⟨h_arg_585, hsub, hsup⟩ :=
    exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range fun l : t0 => ι l) hti.to_subtype_range
  obtain ⟨DerivationPlaceConditions, h_le_3797⟩ := dual X.K ⊥ h_arg_585 Subtype.val ((transcendence_basis_bot_iff _).2 hsup)
  let HasComplexityBound : t0 → Derivation ℚ X.K X.K := fun l => DerivationPlaceConditions ⟨ι l, hsub ⟨l, rfl⟩⟩
  have h_loc_1938 : ∀ l l' : t0, HasComplexityBound l (ι l') = if l = l' then 1 else 0 := fun l l' => by
    have h := h_le_3797.2 ⟨ι l, hsub ⟨l, rfl⟩⟩ ⟨ι l', hsub ⟨l', rfl⟩⟩
    by_cases hll : l = l'
    · subst hll
      simpa using h
    · have eva_108 : (⟨ι l, hsub ⟨l, rfl⟩⟩ : h_arg_585) ≠ ⟨ι l', hsub ⟨l', rfl⟩⟩ :=
        fun h' => hll (Subtype.ext (ι.injective (congrArg Subtype.val h')))
      simp only [hll, eva_108, ↓reduceIte] at h ⊢
      exact h
  let V : Derivation ℚ X.K X.K → t0 → X.K := fun E l => E (ι l)
  let W : Fin X.s ⊕ Fin m → t0 → X.K := Sum.elim (fun i => V (X.D i)) fun b => V (D2 (Sum.inl b))
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ E : Derivation ℚ X.K X.K, V E = ∑ g, E (B g) • V (D2 g) := fun E => funext fun l => by
    have h := exists_derivations_of_transcendence_basis_1 ext (RingHom.id X.K) B hB' D2 analytic_norm_bound_eq E (ι l)
    simpa [V, Finset.sum_apply] using h
  have hmem : ∀ g, V (D2 g) ∈ Submodule.span X.K (Set.range W) := fun g => by
    rcases g with b | i
    · exact Submodule.subset_span ⟨Sum.inr b, rfl⟩
    · rw [h_loc_6567]
      exact Submodule.subset_span ⟨Sum.inl i, rfl⟩
  have hlo_136 : Submodule.span X.K (Set.range W) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    have wed_100 : v = ∑ l, v l • V (HasComplexityBound l) := by
      funext l'
      simp [V, h_loc_1938, Finset.sum_apply]
    rw [wed_100]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
    exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (hmem g)
  have h_loc_10976 : ∀ i i', X.D i (ι (T₀ i')) = if i = i' then 1 else 0 := fun i i' => by
    simpa [hT] using X.dual i i'
  have hme_105 : ∀ i y, y ∈ X.κ → X.D i y = 0 := fun i y hy => X.vertical i y hy
  have hWl : LinearIndependent X.K (W ∘ Sum.inl) := by
    refine linearIndependent_iff'.2 fun S a ha i hi => ?_
    have h1 : ∀ l : t0, ∑ i' ∈ S, a i' * X.D i' (ι l) = 0 := fun l => by
      have := congrFun ha l
      simpa [W, V, Finset.sum_apply] using this
    have h2 : ∑ i' ∈ S, a i' * X.D i' (ι (T₀ i)) = 0 := by
      have hc : ∀ i', X.D i' (ι (T₀ i)) = ∑ l : t0, X.D i' (ι l) * ι (d l (T₀ i)) := fun i' =>
        exists_derivations_of_transcendence_basis_1 ext ι Subtype.val exc_101 d hd (X.D i') (T₀ i)
      simp_rw [hc, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, h1]
    simpa [h_loc_10976, hi] using h2
  obtain ⟨k, σ, galois_compatibility_of_surjective_hom, hli⟩ := exists_spanning_minor W hWl hlo_136
  rw [Module.finrank_fintype_fun_eq_card, hcard] at galois_compatibility_of_surjective_hom
  let δ : Fin k → Derivation ℚ X.K X.K := fun a => D2 (Sum.inl (σ a))
  let e : Fin k ⊕ Fin X.s ≃ Fin n := finSumFinEquiv.trans (finCongr galois_compatibility_of_surjective_hom)
  let M : Fin k ⊕ Fin X.s → Fin n → X.K := fun r i => ∑ l : t0, Sum.elim δ X.D r (ι l) * ι (aev_100.repr (d l) i)
  have hdx : ∀ l y, d l y = ∑ i, aev_100.repr (d l) i * aev_100 i y := fun l y => by
    conv_lhs => rw [← aev_100.sum_repr (d l)]
    exact sum_smul_derivation_apply_1 _ _ _ y
  have hM : ∀ r y, Sum.elim δ X.D r (ι y) = ∑ i, M r i * ι (aev_100 i y) := fun r y => by
    rw [exists_derivations_of_transcendence_basis_1 ext ι Subtype.val exc_101 d hd (Sum.elim δ X.D r) y]
    simp only [M, hdx, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hV : LinearIndependent X.K fun r (l : t0) => Sum.elim δ X.D r (ι l) := by
    convert hli using 1
    funext r
    rcases r with a | i <;> rfl
  exact ⟨k, m, e, δ, _, j, derivation_family_independence ι e aev_100 _ M hM Subtype.val hV, hB,
    fun a => ⟨hpres _, h_mem_2153 _, h_loc_302 _⟩, fun u => derivation_linear_independence ι e aev_100 _ M hM u⟩

end w_arith.V.EffectiveForm_1.Field
