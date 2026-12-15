module
public import P.InjectiveCommutingContraction_M77983

@[expose] public section

namespace w_arith.V.FieldExtensionData

namespace siegel_family_integral_extension_condition

variable {K : Type} [Field K]

theorem is_integral_trans {P Q : Subring K} (h : P ≤ Q) {x : K} (hx : IsIntegral P x) : IsIntegral Q x := by
  simpa using hx.map_of_comp_eq (Subring.inclusion h) (RingHom.id K) (by ext; rfl)

theorem exists_valuation_subring_at_infinity {P : Subring K} {x : K} (hx : ¬ IsIntegral P x) :
    ∃ O : ValuationSubring K, P ≤ O.toSubring ∧ x ∉ O := by
  have h1 : x ∉ (integralClosure (Subring.closure (P : Set K)) K).toSubring := by
    intro h
    apply hx
    have h2 : IsIntegral (Subring.closure (P : Set K)) x := h
    exact is_integral_trans (Subring.closure_eq P).le h2
  rw [← iInf_valuationSubring_superset, Subring.mem_iInf] at h1
  simp only [not_forall] at h1
  obtain ⟨V, hV⟩ := h1
  exact ⟨V, fun y hy => V.2 hy, hV⟩

theorem mem_of_integral_fraction {O : ValuationSubring K} {P : Subring K} (hP : P ≤ O.toSubring) {x : K}
    (hx : IsIntegral P x) : x ∈ O := by
  have h1 : x ∈ (integralClosure (Subring.closure (O : Set K)) K).toSubring := by
    have h2 : IsIntegral (Subring.closure (O : Set K)) x :=
      is_integral_trans (fun y hy => Subring.subset_closure (hP hy)) hx
    exact h2
  rw [← iInf_valuationSubring_superset, Subring.mem_iInf] at h1
  exact h1 ⟨O, subset_rfl⟩

end siegel_family_integral_extension_condition

open siegel_family_integral_extension_condition in
theorem integral_extension_condition_iterate_jump : siegel_family_integral_extension_condition := by
  intro K _ _ κ hK A hA ρ hρ
  classical
  obtain ⟨O, h_loc_7295, h_loc_22068⟩ := exists_valuation_subring_at_infinity (P := A.toSubring) (x := ρ) (fun h => hρ h)
  obtain ⟨t, ht⟩ := hK
  obtain ⟨u, hu⟩ := hA
  have h_mem_1010 : ∀ c : κ, algebraMap κ K c ∈ O := fun c => h_loc_7295 (A.algebraMap_mem c)
  let g : K → K := fun y => if y ∈ O then y else y⁻¹
  have h_mem_2452 : ∀ y, g y ∈ O := by
    intro y
    by_cases hy : y ∈ O
    · simp [g, hy]
    · simp only [g, hy, ↓reduceIte]
      exact (O.mem_or_inv_mem y).resolve_left hy
  let A' : Subalgebra κ K := Algebra.adjoin κ ((u : Set K) ∪ g '' (t : Set K))
  have h_mem_503 : A ≤ A' := by
    rw [← hu]
    exact Algebra.adjoin_mono Set.subset_union_left
  have h_mem_1008 : ∀ y ∈ A', y ∈ O := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rcases hy with hy | ⟨z, -, rfl⟩
      · have hyA : y ∈ A := by
          rw [← hu]
          exact Algebra.subset_adjoin hy
        exact h_loc_7295 hyA
      · exact h_mem_2452 z
    | algebraMap c => exact h_mem_1010 c
    | add y z _ _ hy hz => exact O.add_mem _ _ hy hz
    | mul y z _ _ hy hz => exact O.mul_mem _ _ hy hz
  have hfg : A'.FG := ⟨u ∪ t.image g, by simp [A', Finset.coe_union, Finset.coe_image]⟩
  have : Algebra.FiniteType κ A' := (Subalgebra.fg_iff_finiteType A').mp hfg
  obtain ⟨s, φ, h_inj_167, h_loc_15437⟩ := exists_integral_inj_algHom_of_fg κ A'
  let T : Fin s → K := fun i => (φ (MvPolynomial.X i) : K)
  let S : Subalgebra κ K := Algebra.adjoin κ (Set.range T)
  have h_mem_785 : S ≤ A' := Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact (φ (MvPolynomial.X i)).2)
  have h_loc_21108 : (MvPolynomial.aeval T : MvPolynomial (Fin s) κ →ₐ[κ] K) = A'.val.comp φ :=
    MvPolynomial.algHom_ext fun i => by simp [T]
  have hind : AlgebraicIndependent κ T := by
    rw [algebraicIndependent_iff_injective_aeval, h_loc_21108]
    exact Subtype.val_injective.comp h_inj_167
  let ψ : MvPolynomial (Fin s) κ →ₐ[κ] S := MvPolynomial.aeval fun i => ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hψ : S.val.comp ψ = A'.val.comp φ := MvPolynomial.algHom_ext fun i => by simp [ψ, T]
  have hψ' : (algebraMap S K).comp (ψ : MvPolynomial (Fin s) κ →+* S) =
      (A'.val : A' →+* K).comp (φ : MvPolynomial (Fin s) κ →+* A') := congrArg AlgHom.toRingHom hψ
  have hint : ∀ y ∈ A', IsIntegral S y := by
    intro y hy
    obtain ⟨p, projection_intertwines_matrix, hp⟩ := h_loc_15437 ⟨y, hy⟩
    refine ⟨p.map (ψ : MvPolynomial (Fin s) κ →+* S), projection_intertwines_matrix.map _, ?_⟩
    rw [Polynomial.eval₂_map, hψ']
    have h := Polynomial.hom_eval₂ p (φ : MvPolynomial (Fin s) κ →+* A') (A'.val : A' →+* K) ⟨y, hy⟩
    rw [show Polynomial.eval₂ (φ : MvPolynomial (Fin s) κ →+* A') ⟨y, hy⟩ p = 0 from hp, map_zero] at h
    exact h.symm
  have hgen : ∀ z ∈ (t : Set K), IsAlgebraic S z := by
    intro z hz
    have h1 : IsAlgebraic S (g z) := (hint _ (Algebra.subset_adjoin (Or.inr ⟨z, hz, rfl⟩))).isAlgebraic
    by_cases h_mem_1253 : z ∈ O
    · simpa [g, h_mem_1253] using h1
    · simp only [g, h_mem_1253, ↓reduceIte] at h1
      exact IsAlgebraic.inv_iff.mp h1
  have halg : ∀ z : K, IsAlgebraic S z := by
    intro z
    have hz : z ∈ IntermediateField.adjoin κ (t : Set K) := by
      rw [ht]
      exact IntermediateField.mem_top
    induction hz using IntermediateField.adjoin_induction with
    | mem x hx => exact hgen x hx
    | algebraMap c => exact isAlgebraic_algebraMap (R := S) (⟨algebraMap κ K c, S.algebraMap_mem c⟩ : S)
    | add x y _ _ hx hy => exact hx.add hy
    | inv x _ hx => exact IsAlgebraic.inv_iff.mpr hx
    | mul x y _ _ hx hy => exact hx.mul hy
  refine ⟨s, T, ?_, fun a ha => hint a (h_mem_503 ha), ?_⟩
  · rw [hind.isTranscendenceBasis_iff_isAlgebraic]
    exact ⟨halg⟩
  · intro h
    exact h_loc_22068 (mem_of_integral_fraction (P := S.toSubring) (fun y hy => h_mem_1008 y (h_mem_785 hy)) h)

end w_arith.V.FieldExtensionData
