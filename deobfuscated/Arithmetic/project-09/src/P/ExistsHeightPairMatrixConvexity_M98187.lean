module
public import P.ExistsQuotientOfAdjoinEqTop_M00204
public import P.ExistsAlgOfSizeOfBasis_M63242
public import P.RatioCoverCoordinateCondition_M06974
public import P.ExistsChartDenominatorOutsidePrime_M22727

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.pole_bound_height_hypothesis
open AbcStatement_1 MvPolynomial w_arith.V w_arith.V.EffectiveForm_1

theorem exists_height_pair_matrix_convexity (P : Pair) (m k N : ℕ) (f : Fin N → P.K)
    (hf : ∀ i, P.is_regular_differential m k (f i)) :
    ∃ g T, height_pair_condition_1 g P T m k f ∧ MatrixNormConvexity g P m k f := by
  classical
  obtain ⟨𝒞⟩ := AffineRatioCover.number_field_specialization_holds P m k N f hf
  obtain ⟨T, hT⟩ := exists_transcendence_basis_subfamily P P.x P.integral_comparison_eq
  let ι : Type :=
    (Fin 𝒞.compact_product_measure_estimate × Fin 𝒞.valuation_monomial_lt_comparison × Fin m × Fin P.n) ⊕ (Fin (P.M + 1) × Fin (P.M + 1) × Bool)
  let v : ι → P.K := Sum.elim (fun q => 𝒞.u q.1 q.2.1 q.2.2.1 q.2.2.2)
    fun q => if q.2.2 then 1 + P.x q.1 / P.x q.2.1 else P.x q.1 / P.x q.2.1
  let e := Fintype.equivFin ι
  let u := v ∘ e.symm
  have h_le_6850 : analytic_frame_condition P m k u f := ratio_cover_coordinate_condition 𝒞 u
    (fun p a l i => ⟨e (.inl (p, a, l, i)), by simp [u, v]⟩)
    fun i b => ⟨⟨e (.inr (i, b, false)), by simp [u, v]⟩, ⟨e (.inr (i, b, true)), by simp [u, v]⟩⟩
  obtain ⟨g₁, hg₁⟩ := exists_uniform_quot_size P u
  obtain ⟨g₂, hg₂⟩ := exists_uniform_quot_size P fun i => f i / P.der_117 (P.x ∘ T) ^ m
  choose g₃ hg₃ using exists_alg_of_size_of_basis P hT
  choose g₄ hg₄ using fun j => exists_bounded_coordinate_polynomial (P.g j)
  have h₃ : ∀ b, g₃ b ≤ ∑ b, g₃ b := fun b =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ b)
  have h₄ : ∀ j, g₄ j ≤ ∑ j, g₄ j := fun j =>
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  obtain ⟨G, hM, hN, ht, hG₁, hG₂, h_loc_14710, h_arg_4258⟩ : ∃ G, P.M + P.r ≤ G ∧ m + k + N ≤ G ∧
      Fintype.card ι ≤ G ∧ g₁ ≤ G ∧ g₂ ≤ G ∧ (∀ b, g₃ b ≤ G) ∧ ∀ j, g₄ j ≤ G :=
    ⟨P.M + P.r + (m + k + N) + Fintype.card ι + g₁ + g₂ + ∑ b, g₃ b + ∑ j, g₄ j,
      by omega, by omega, by omega, by omega, by omega,
      fun b => by have := h₃ b; omega, fun j => by have := h₄ j; omega⟩
  refine ⟨G, T, ⟨⟨hM, hT.1, fun b => alg_111 (h_loc_14710 b) (hg₃ b),
    fun j => effective_form_bound_mono (h_arg_4258 j) (hg₄ j)⟩, hN, fun i => quot_of_size_mono hG₂ (hg₂ i)⟩, _, ht, u,
    fun l => quot_of_size_mono hG₁ (hg₁ l), h_le_6850⟩

end w_arith.NumberFieldProjectiveHeights.pole_bound_height_hypothesis
