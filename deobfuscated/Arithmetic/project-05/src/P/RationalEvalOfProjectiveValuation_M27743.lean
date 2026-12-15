module
public import P.UniformBoundOfParameterBounds_M70835
public import P.ExistsRatioOfLinearCombinations_M08212
public import P.PoleBoundData_M68380

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.uniform_bombieri_lang_height_bound

open AbcStatement_1 MvPolynomial w_arith.V w_arith.V.EffectiveForm_1

private theorem aeval_alg_hom_int {σ A F : Type} [CommRing A] [CommRing F] [Algebra ℚ A] [Algebra ℚ F]
    (φ : A →ₐ[ℚ] F) (y : σ → A) (p : MvPolynomial σ ℤ) :
    aeval (fun i => φ (y i)) p = φ (aeval y p) :=
  (comp_aeval_apply y φ.toRingHom.toIntAlgHom p).symm

private theorem coe_aeval_intermediate_field {σ K : Type} [CommRing K] [Algebra ℚ K] {S : Subalgebra ℚ K} (y : σ → S)
    (p : MvPolynomial σ ℤ) : ((aeval y p : S) : K) = aeval (fun i => (y i : K)) p :=
  (aeval_alg_hom_int S.val y p).symm

private theorem map_ne_zero_of_mul_eq_one {A F : Type} [CommRing A] [Field F] [Algebra ℚ A] [Algebra ℚ F]
    (φ : A →ₐ[ℚ] F) {a b : A} (hab : a * b = 1) : φ a ≠ 0 := by
  intro h
  have := congrArg φ hab
  rw [map_mul, h, zero_mul, map_one] at this
  exact zero_ne_one this

theorem point_specialization_of_base_change (P : Pair) {N : ℕ} {f : Fin N → P.K} (U : P.CoordinateSubalgebra f) {F : Type}
    [CommRing F] [Algebra ℚ F] (φ : U.A →ₐ[ℚ] F) :
    Specialises_1 P.x fun i => φ ⟨P.x i, U.coordinate_mem_linear_filtration i⟩ := by
  intro p hp
  rw [aeval_alg_hom_int φ (fun i => (⟨P.x i, U.coordinate_mem_linear_filtration i⟩ : U.A)) p]
  have h0 : aeval (fun i => (⟨P.x i, U.coordinate_mem_linear_filtration i⟩ : U.A)) p = 0 := by
    apply Subtype.val_injective
    rw [coe_aeval_intermediate_field]
    exact hp
  rw [h0, map_zero]

private theorem rational_eval_of_projective_valuation {σ K : Type} [Field K] [CharZero K] {y : σ → K}
    (hy : AlgebraicIndependent ℚ y) {H : MvPolynomial σ ℤ} (hH : H ≠ 0) : aeval y H ≠ 0 := by
  rw [← aeval_map_algebraMap ℚ]
  intro h
  refine hH (map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _) ?_)
  exact hy (by rw [h, map_zero, map_zero])

theorem exists_coordinate_subalgebra (P : Pair) {N : ℕ} (f : Fin N → P.K) {n : ℕ}
    (T : Fin n → Fin (P.M + 1))
    (hT : AlgebraicIndependent ℚ (P.x ∘ T)) (e : ℕ) {q : P.K} (hq : q ≠ 0) :
    ∃ (U : P.CoordinateSubalgebra f) (h_mem_2319 : q ∈ U.A), ∀ (F : Type) [Field F] [Algebra ℚ F] (φ : U.A →ₐ[ℚ] F),
      φ ⟨q, h_mem_2319⟩ ≠ 0 ∧ ¬ Exceptional_1 e fun i => φ ⟨P.x (T i), U.coordinate_mem_linear_filtration (T i)⟩ := by
  classical
  set S := {H : MvPolynomial (Fin n) ℤ | Bounded_1 e H}
  have hS : S.Finite := finite_bounded_integer_mv_polynomials (Fin n) e
  set v : MvPolynomial (Fin n) ℤ → P.K := fun H => aeval (P.x ∘ T) H
  set G : Set P.K := {q, q⁻¹} ∪ Set.range f ∪ v '' S ∪ (fun H => (v H)⁻¹) '' S
  have hG : G.Finite :=
    (((Set.toFinite _).union (Set.finite_range f)).union (hS.image v)).union (hS.image _)
  obtain ⟨g, -, hle⟩ := w_arith.V.Bounded_1.multivariate_polynomial_relation_8 P (Algebra.adjoin ℚ G) ⟨hG.toFinset, by simp⟩
  have mem : ∀ a ∈ G, a ∈ P.localization_relation_of_weighted_sum_eq_zero g := fun a ha => hle (Algebra.subset_adjoin ha)
  refine ⟨Pair.CoordinateSubalgebra.coordinate_subalgebra_of_mem P g fun i => mem _ (by simp [G]), mem q (by simp [G]),
    fun F _ _ φ => ⟨?_, ?_⟩⟩
  · exact map_ne_zero_of_mul_eq_one φ (b := ⟨q⁻¹, mem _ (by simp [G])⟩) (Subtype.ext (mul_inv_cancel₀ hq))
  · rintro ⟨H, h_ne_zero_173, h_mem_1351, hH⟩
    have h_mem_40 : v H ∈ P.localization_relation_of_weighted_sum_eq_zero g := mem _ (Or.inl (Or.inr ⟨H, h_mem_1351, rfl⟩))
    have h_mem_1037 : (v H)⁻¹ ∈ P.localization_relation_of_weighted_sum_eq_zero g := mem _ (Or.inr ⟨H, h_mem_1351, rfl⟩)
    have hy : aeval (fun i => (⟨P.x (T i), P.coordinate_mem_localization g (T i)⟩ : P.localization_relation_of_weighted_sum_eq_zero g)) H = ⟨v H, h_mem_40⟩ := by
      apply Subtype.val_injective
      rw [coe_aeval_intermediate_field]
      rfl
    refine map_ne_zero_of_mul_eq_one φ (a := ⟨v H, h_mem_40⟩) (b := ⟨(v H)⁻¹, h_mem_1037⟩)
      (Subtype.ext (mul_inv_cancel₀ (rational_eval_of_projective_valuation hT h_ne_zero_173))) ?_
    exact (congrArg φ hy.symm).trans ((aeval_alg_hom_int φ _ H).symm.trans hH)

end w_arith.NumberFieldProjectiveHeights.uniform_bombieri_lang_height_bound
