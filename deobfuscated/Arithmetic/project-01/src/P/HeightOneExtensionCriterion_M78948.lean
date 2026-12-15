module
public import P.NormalizedPlaceMeasure_M38663

noncomputable section

namespace w_arith.AbelianHeights_1

open IntermediateField Polynomial Module

private lemma inertia_conjugation {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    {w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)}
    {γ δ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ} (hδ : ∀ x : K, δ x = x)
    (hγ : AbelianVariety_1.IsInertiaAt_1 w γ) :
    AbelianVariety_1.IsInertiaAt_1 w ((δ.trans γ).trans δ.symm) := by
  obtain ⟨p, hp, e, he, h_loc_15429⟩ := hγ
  refine ⟨p, hp, e.comp (δ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ), fun z => ?_,
    fun z hz => ?_⟩
  · simpa [hδ] using he z
  · have h := h_loc_15429 (δ z) hz
    simpa using h

private lemma fixed_on_adjoin_of_fixed_generators {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x)
    {S : Set (AlgebraicClosure ℚ)} (hS : ∀ x ∈ S, γ x = x) :
    ∀ x ∈ adjoin K S, γ x = x := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap x => exact hγ x
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | inv x _ hx => rw [map_inv₀, hx]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

private lemma maps_adjoin_of_maps_generators {K : IntermediateField ℚ (AlgebraicClosure ℚ)}
    (γ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hγ : ∀ x : K, γ x = x)
    {S : Set (AlgebraicClosure ℚ)} (hS : ∀ x ∈ S, γ x ∈ adjoin K S) :
    ∀ x ∈ adjoin K S, γ x ∈ adjoin K S := by
  intro x hx
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap x =>
    rw [show (algebraMap K (AlgebraicClosure ℚ)) x = (x : AlgebraicClosure ℚ) from rfl, hγ x]
    exact IntermediateField.algebraMap_mem _ x
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x _ hx => rw [map_inv₀]; exact inv_mem hx
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

private lemma mul_factorial_le_factorial_mul {a m : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) :
    a * m.factorial ≤ (a * m).factorial := by
  induction a, ha using Nat.le_induction with
  | base => simp
  | succ a ha ih =>
    have h1 : m.factorial ≤ (a * m).factorial := Nat.factorial_le (Nat.le_mul_of_pos_left m ha)
    have h2 : (a * m + 1).factorial ≤ ((a + 1) * m).factorial := Nat.factorial_le (by nlinarith)
    have h3 : 2 ≤ a * m + 1 := by nlinarith
    rw [Nat.factorial_succ] at h2
    nlinarith

public theorem height_one_extension_criterion : ideal_height_condition_9 := by
  intro K L _ hKL
  classical
  set multivariate_polynomial_analytic_hypothesis : IntermediateField K (AlgebraicClosure ℚ) := extendScalars hKL
  have : FiniteDimensional ℚ multivariate_polynomial_analytic_hypothesis := inferInstanceAs (FiniteDimensional ℚ L)
  have : FiniteDimensional K multivariate_polynomial_analytic_hypothesis := FiniteDimensional.right ℚ K multivariate_polynomial_analytic_hypothesis
  have : FiniteDimensional ℚ K := FiniteDimensional.left ℚ K multivariate_polynomial_analytic_hypothesis
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K multivariate_polynomial_analytic_hypothesis
  set a : AlgebraicClosure ℚ := (α : AlgebraicClosure ℚ)
  have h_ne_zero_72 : a ∈ L := α.2
  have hai : IsIntegral K a := (IsIntegral.of_finite K α).map (IsScalarTower.toAlgHom K multivariate_polynomial_analytic_hypothesis _)
  set f := minpoly K a
  have hfα : minpoly K α = f := IntermediateField.minpoly_eq α
  have eq_zero_of_rat_mul_integral : f ≠ 0 := minpoly.ne_zero hai
  have hsep : f.Separable := (minpoly.irreducible hai).separable
  have hsplit : (f.map (algebraMap K (AlgebraicClosure ℚ))).Splits := IsAlgClosed.splits _
  set E := adjoin K (f.rootSet (AlgebraicClosure ℚ))
  have h_mem_2379 : a ∈ f.rootSet (AlgebraicClosure ℚ) := mem_rootSet.2 ⟨eq_zero_of_rat_mul_integral, minpoly.aeval K a⟩
  have h_loc_9820 : multivariate_polynomial_analytic_hypothesis = K⟮a⟯ := by
    have h := congrArg (IntermediateField.map multivariate_polynomial_analytic_hypothesis.val) hα
    rwa [adjoin_map, Set.image_singleton, ← AlgHom.fieldRange_eq_map, fieldRange_val, eq_comm] at h
  have hm : finrank K multivariate_polynomial_analytic_hypothesis = f.natDegree := by
    rw [← finrank_top', ← hα, adjoin.finrank (IsIntegral.of_finite K α), hfα]
  have : FiniteDimensional K E :=
    finiteDimensional_adjoin fun x hx => (isAlgebraic_of_mem_rootSet hx).isIntegral
  have : FiniteDimensional ℚ E := FiniteDimensional.trans ℚ K E
  have h_le_6634 : finrank K E ≤ f.natDegree.factorial := by
    have : Fact (f.map (algebraMap K (AlgebraicClosure ℚ))).Splits := ⟨hsplit⟩
    have : f.IsSplittingField K E := adjoin_rootSet_isSplittingField hsplit
    rw [(IsSplittingField.algEquiv E f).toLinearEquiv.finrank_eq, ← Gal.card_of_separable hsep,
      ← card_rootSet_eq_natDegree hsep hsplit, ← Nat.card_eq_fintype_card, ← Nat.card_perm]
    exact Nat.card_le_card_of_injective _ (Gal.galActionHom_injective f (AlgebraicClosure ℚ))
  refine ⟨E.restrictScalars ℚ, ?_, inferInstanceAs (FiniteDimensional ℚ E), ?_, ?_, ?_⟩
  · intro x hx
    have hx' : x ∈ multivariate_polynomial_analytic_hypothesis := hx
    rw [h_loc_9820] at hx'
    exact adjoin_simple_le_iff.2 (subset_adjoin _ _ h_mem_2379) hx'
  · have h1 : finrank ℚ (E.restrictScalars ℚ) = finrank ℚ K * finrank K E :=
      (Module.finrank_mul_finrank ℚ K E).symm
    have h2 : finrank ℚ L = finrank ℚ K * finrank K multivariate_polynomial_analytic_hypothesis := (Module.finrank_mul_finrank ℚ K multivariate_polynomial_analytic_hypothesis).symm
    have hK : 1 ≤ finrank ℚ K := Module.finrank_pos
    have h_le_4141 : 1 ≤ finrank K multivariate_polynomial_analytic_hypothesis := Module.finrank_pos
    rw [h1, h2]
    calc finrank ℚ K * finrank K E ≤ finrank ℚ K * (finrank K multivariate_polynomial_analytic_hypothesis).factorial := by
          rw [hm]; exact Nat.mul_le_mul_left _ h_le_6634
      _ ≤ _ := mul_factorial_le_factorial_mul hK h_le_4141
  · intro σ hσ x hx
    refine maps_adjoin_of_maps_generators σ hσ (fun r hr => subset_adjoin _ _ ?_) x hx
    let h_loc_6927 : AlgebraicClosure ℚ →ₐ[K] AlgebraicClosure ℚ :=
      { (σ : AlgebraicClosure ℚ →+* AlgebraicClosure ℚ) with commutes' := fun x => hσ x }
    refine mem_rootSet.2 ⟨eq_zero_of_rat_mul_integral, ?_⟩
    have h := Polynomial.aeval_algHom_apply h_loc_6927 r f
    rw [(mem_rootSet.1 hr).2, map_zero] at h
    exact h
  · intro w hw γ h_mem_88 h_loc_22488 x hx
    refine fixed_on_adjoin_of_fixed_generators γ h_mem_88 (fun r hr => ?_) x hx
    have hr' : minpoly K r = minpoly K a :=
      (minpoly.eq_of_irreducible_of_monic (minpoly.irreducible hai) (mem_rootSet.1 hr).2
        (minpoly.monic hai)).symm
    have : IsAlgClosure K (AlgebraicClosure ℚ) :=
      ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
    obtain ⟨δ, hδ⟩ := (Normal.minpoly_eq_iff_mem_orbit (F := K) (AlgebraicClosure ℚ)).1 hr'
    set h_loc_2901 := δ.restrictScalars ℚ
    have h_loc_19991 : ∀ x : K, h_loc_2901 x = x := fun x => δ.commutes x
    have h_loc_22428 : ∀ x : K, ((h_loc_2901.trans γ).trans h_loc_2901.symm) x = x := by
      intro x
      simp only [AlgEquiv.trans_apply, h_loc_19991, h_mem_88]
      exact h_loc_2901.symm_apply_eq.2 (h_loc_19991 x).symm
    have hfix := hw _ h_loc_22428 (inertia_conjugation h_loc_19991 h_loc_22488) a h_ne_zero_72
    simp only [AlgEquiv.trans_apply] at hfix
    have h := (h_loc_2901.symm_apply_eq.1 hfix).symm
    rw [← show h_loc_2901 a = r from hδ]
    exact h.symm
end w_arith.AbelianHeights_1
