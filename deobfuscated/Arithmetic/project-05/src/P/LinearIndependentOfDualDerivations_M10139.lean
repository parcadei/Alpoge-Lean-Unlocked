module
public import P.InjectiveCommutingContraction_M77983
public import P.TranscendenceBasisBotIff_M22356

@[expose] public section
namespace w_arith.MonotoneChainCompleteness.valuation_support_bound_1

private def eval_nested_mv_polynomial {K : Type} [Field K] [CharZero K] (y : K) : Derivation ℚ K K →ₗ[K] K where
  toFun d := d y
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem linear_independent_of_dual_derivations_1 {K : Type} [Field K] [CharZero K] {ι : Type} [DecidableEq ι]
    {D : ι → Derivation ℚ K K} {x : ι → K} (hD : ∀ i j, D i (x j) = if i = j then 1 else 0) :
    LinearIndependent K D := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (eval_nested_mv_polynomial (x i)) hg
  rw [map_sum, map_zero, Finset.sum_eq_single i] at h
  · simpa [eval_nested_mv_polynomial, hD] using h
  · intro j _ hji
    simp [eval_nested_mv_polynomial, hD, hji]
  · intro h'
    exact absurd hi h'

theorem exists_basis_of_algebraic_independent {K : Type} [Field K] [CharZero K] {n : ℕ} (b : Module.Basis (Fin n) K (Derivation ℚ K K))
    (hD : w_arith.V.FieldExtensionData.valuation_compatibility_with_absolute_values) (τ : Fin n → K) (hτ : AlgebraicIndependent ℚ τ) :
    IsTranscendenceBasis ℚ τ ∧
      ∃ aev_100 : Module.Basis (Fin n) K (Derivation ℚ K K), ∀ a c, aev_100 c (τ a) = if a = c then 1 else 0 := by
  classical
  have : Module.Finite K (Derivation ℚ K K) := Module.Finite.of_basis b
  have hrank : Module.finrank K (Derivation ℚ K K) = n := by
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  obtain ⟨T, hsub, hT⟩ := exists_isTranscendenceBasis_superset hτ.to_subtype_range
  obtain ⟨D, -, h_loc_10976⟩ := hD K ⊥ T (↑) ((transcendence_basis_bot_iff _).mpr hT)
  have coefficient_linear_map_3 : LinearIndependent K D := linear_independent_of_dual_derivations_1 (x := (↑)) h_loc_10976
  have hrange : Set.range τ = T := by
    refine hsub.antisymm fun t ht => ?_
    by_contra hnot
    let f : Option (Fin n) → T := fun o => o.elim ⟨t, ht⟩ fun i => ⟨τ i, hsub ⟨i, rfl⟩⟩
    have hf : Function.Injective f := by
      rintro (_ | i) (_ | j) hij <;> simp only [f, Option.elim, Subtype.mk.injEq] at hij
      · rfl
      · exact absurd ⟨j, hij.symm⟩ hnot
      · exact absurd ⟨i, hij⟩ hnot
      · rw [hτ.injective hij]
    have hle := (coefficient_linear_map_3.comp f hf).fintype_card_le_finrank
    rw [hrank, Fintype.card_option, Fintype.card_fin] at hle
    omega
  have h_loc_24018 : IsTranscendenceBasis ℚ τ := by
    refine ⟨hτ, fun s hs h_mem_2368 => ?_⟩
    rw [hrange] at h_mem_2368 ⊢
    simpa using hT.2 s hs (by simpa using h_mem_2368)
  obtain ⟨E, -, hE⟩ := hD K ⊥ (Fin n) τ ((transcendence_basis_bot_iff _).mpr h_loc_24018)
  refine ⟨h_loc_24018, basisOfLinearIndependentOfCardEqFinrank' E (linear_independent_of_dual_derivations_1 hE)
    (by rw [Fintype.card_fin, hrank]), fun a c => ?_⟩
  rw [coe_basisOfLinearIndependentOfCardEqFinrank', hE]
  exact if_congr eq_comm rfl rfl

end w_arith.MonotoneChainCompleteness.valuation_support_bound_1
