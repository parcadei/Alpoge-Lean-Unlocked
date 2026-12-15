module
public import P.UltrafilterBoxFamily_M11172
public import P.SpecializationComparison_M44924

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.growth_duality_lift.Fra_100
open Module MvPolynomial w_arith.V.EffectiveForm_1

private theorem is_algebraic_adjoin_of_alg_of_size {τ L : Type} [Field L] [CharZero L] {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : L} (hx : Alg_102 g y x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, hH, -, h_ne_zero_173⟩ := hx
  have hn : ¬AlgebraicIndependent ℚ fun o : Option τ => o.elim x y := by
    intro h
    refine hH (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int ?_)
    rw [map_zero]
    refine algebraicIndependent_iff.1 h _ ?_
    rw [MvPolynomial.aeval_map_algebraMap]
    exact h_ne_zero_173
  rw [hy.option_iff_transcendental] at hn
  exact IntermediateField.isAlgebraic_adjoin_iff.2 (not_not.1 hn)

private theorem derivation_eq_zero_of_alg_of_size {τ L M : Type} [Field L] [CharZero L] [Field M] [CharZero M] [Algebra L M] {y : τ → L}
    (hy : AlgebraicIndependent ℚ y) (D : Derivation ℚ L M) (hD : ∀ i, D (y i) = 0) {g : ℕ} {x : L}
    (hx : Alg_102 g y x) : D x = 0 :=
  IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin D (by rintro _ ⟨i, rfl⟩; exact hD i) (is_algebraic_adjoin_of_alg_of_size hy hx)

variable {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.GeneratingPointData o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))} {g : ℕ}

theorem chart_dimension_eq_card (hΦ : Φ.homogeneous_chart_data g c U T) : Φ.n = T.card := by
  classical
  obtain ⟨hgen, -, -, -, wed_100, hc, hξ⟩ := hΦ
  have hinj : ∀ D : Derivation k K K, (∀ t : T, D (ξ t) = 0) → D = 0 := by
    intro D hD
    have h_mem_640 : ∀ l, D (ξ l) = 0 := fun l =>
      derivation_eq_zero_of_alg_of_size (M := K) wed_100 (D.restrictScalars ℚ) (by
        rintro (j | t)
        · exact D.map_algebraMap (c j)
        · exact hD t) (hξ l).1
    ext x
    have hx : x ∈ IntermediateField.adjoin k (Set.range ξ) := Φ.adjoin ▸ IntermediateField.mem_top
    exact IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin D (by rintro _ ⟨l, rfl⟩; exact h_mem_640 l)
      (isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin k (Set.range ξ)))
  have h_loc_16134 : ∀ t : T, ∃ D : Derivation k K K, ∀ s : T, D (ξ s) = if s = t then 1 else 0 := by
    intro t
    obtain ⟨δ, hδ⟩ := IntegralExtensions_2.exists_derivation_of_algebraic_independent (E := ℚ) (C := K) (K := K) wed_100
      fun a => if a = Sum.inr t then 1 else 0
    have hU : ∀ j : U, (δ.compAlgebraMap k) (c j) = 0 := fun j => by
      simpa [combine_selected_coordinates, Derivation.compAlgebraMap_apply] using hδ (Sum.inl j)
    have hcU : AlgebraicIndependent ℚ fun j : U => c j :=
      AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ k K) (wed_100.comp Sum.inl Sum.inl_injective)
    have szp_100 : ∀ j, (δ.compAlgebraMap k) (c j) = 0 := fun j => derivation_eq_zero_of_alg_of_size (M := K) hcU _ hU (hc j)
    obtain ⟨D, hD⟩ := IntegralExtensions_2.specialization_comparison (E := ℚ) (C := k) (K := K) δ fun f => by
      have hf : f ∈ gen c := hgen ▸ IntermediateField.mem_top
      simpa [Derivation.compAlgebraMap_apply] using IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin
        (δ.compAlgebraMap k) (by rintro _ ⟨j, rfl⟩; exact szp_100 j) (isAlgebraic_algebraMap (⟨f, hf⟩ : gen c))
    refine ⟨D, fun s => ?_⟩
    rw [hD]
    simpa [combine_selected_coordinates] using hδ (Sum.inr s)
  choose δ hδ using h_loc_16134
  let φ : Derivation k K K →ₗ[K] (T → K) :=
    { toFun := fun D t => D (ξ t)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hφ : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun D hD => hinj D fun t => congrFun hD t
  have hli : LinearIndependent K δ := by
    rw [Fintype.linearIndependent_iff]
    intro a ha t
    have h := congrArg (fun D : Derivation k K K => D (ξ t)) ha
    simpa [Finset.sum_apply, hδ] using h
  have : Module.Finite K (Derivation k K K) := Module.Finite.of_basis Φ.D
  have hn : finrank K (Derivation k K K) = Φ.n := by simpa using finrank_eq_card_basis Φ.D
  have hle := LinearMap.finrank_le_finrank_of_injective hφ
  have has_independent_restrictions := hli.fintype_card_le_finrank
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at hle has_independent_restrictions
  omega

end Corollaries_1.LogCotangent_1.growth_duality_lift.Fra_100
