module
public import P.GrowthDualityHypotheses_M48503
public import P.SpecializationComparison_M44924
public import P.ConjApply_M41768

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.growth_duality_local_valuation_bound
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem finite_derivation_apply {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type} (t : Finset ι)
    (f : ι → Derivation R A A) (x : A) : (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

private theorem exists_kernel_decomposition {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω] {g p : ℕ}
    (lam : Fin p → Fin g → E) (z : Fin g → Ω) (hz : ∀ i, ∑ b, lam i b • z b = 0) :
    ∃ f : Fin g → Fin g → E, (∀ b i, ∑ b', lam i b' * f b b' = 0) ∧
      z = ∑ b, z b • fun b' => algebraMap E Ω (f b b') := by
  classical
  obtain ⟨m, e, σ, he, -, hrep⟩ := IntegralExtensions_2.exists_laurent_spanning_family (Submodule.span E (Set.range lam))
  have homogeneous_pred : ∀ i b, lam i b = ∑ s, lam i (σ s) * e s b := fun i b => by
    have h := congrFun (hrep _ (Submodule.subset_span ⟨i, rfl⟩)) b
    simpa [Finset.sum_apply, smul_eq_mul] using h
  have h_lt_176 : ∀ s, ∑ b, e s b • z b = 0 := by
    have key : ∀ v ∈ Submodule.span E (Set.range lam), ∑ b, v b • z b = 0 := by
      intro v wed_100
      induction wed_100 using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hz i
      | zero => simp
      | add x y _ _ hx hy => simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, hx, hy, add_zero]
      | smul c x _ hx => simp only [Pi.smul_apply, smul_assoc, ← Finset.smul_sum, hx, smul_zero]
    exact fun s => key _ (he s)
  refine ⟨fun b b' => (if b' = b then 1 else 0) - ∑ s, if b' = σ s then e s b else 0, fun b i => ?_, ?_⟩
  · simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun b' s => if b' = σ s then lam i b' * e s b else 0)]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← homogeneous_pred i b, sub_self]
  · funext b'
    have h0 : ∀ s, ∑ b, (if b' = σ s then z b * algebraMap E Ω (e s b) else 0) = 0 := fun s => by
      by_cases h : b' = σ s
      · simp only [h, if_true]
        rw [← h_lt_176 s]
        exact Finset.sum_congr rfl fun b _ => by rw [Algebra.smul_def, mul_comm]
      · simp [h]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_sum, apply_ite (algebraMap E Ω), map_one,
      map_zero, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [Finset.sum_comm (f := fun b s => z b * if b' = σ s then algebraMap E Ω (e s b) else 0)]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [Finset.sum_eq_zero fun s _ => h0 s, sub_zero]

theorem intermediate_field_point_criterion (S : SmoothHomogeneousPresentation) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {g : ℕ} {θ : S.k} {P : S.G.FieldValuedPoint Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (C : IntermediateField S.E Ω) (Γ : S.FieldPointCoordinateData g θ P o ξ C) {N : ℕ} (hN : 0 < N)
    (n : Fin N → ℕ) (o' : Fin N → Fin (S.r + 1)) (y : Fin N → Fin (S.r + 1) → C) (hn : ∀ j, 0 < n j)
    (hy : ∀ j (D : Derivation S.E Ω Ω) (D' : Derivation S.E C C),
      (∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f)) →
        ∀ i, algebraMap C Ω (∑ b, Γ.lam i b • S.ω.value_1 b (o' j) (y j) D') = n j • ∑ b, Γ.lam i b • S.point_derivation_coordinate D P b) :
    let w : Derivation S.E C C → Fin Γ.p → C := fun D i =>
      (n ⟨0, hN⟩ : C)⁻¹ * ∑ b, Γ.lam i b • S.ω.value_1 b (o' ⟨0, hN⟩) (y ⟨0, hN⟩) D
    (∀ j (D : Derivation S.E C C) i, ∑ b, Γ.lam i b • S.ω.value_1 b (o' j) (y j) D = n j • w D i) ∧
      (∀ D, derivation_coordinate_condition_1 w D → D = 0) ∧ ∀ D : Derivation S.E C C, (∀ j l, D (y j l) = 0) → D = 0 := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  intro w
  have ring_hom_ext_of_surjective_mod : ∀ D' : Derivation S.E C C, ∃ D : Derivation S.E Ω Ω,
      ∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f) := fun D' => IntegralExtensions_2.exists_derivation_extension_of_char_zero D'
  have hwv : ∀ (D : Derivation S.E Ω Ω) (D' : Derivation S.E C C),
      (∀ f, D (algebraMap C Ω f) = algebraMap C Ω (D' f)) →
        ∀ i, algebraMap C Ω (w D' i) = ∑ b, Γ.lam i b • S.point_derivation_coordinate D P b := by
    intro D D' hD i
    have form_nonneg_of_mem : ((n ⟨0, hN⟩ : ℕ) : Ω) ≠ 0 := Nat.cast_ne_zero.mpr (hn _).ne'
    simp only [w]
    rw [map_mul, hy _ D D' hD i, map_inv₀, map_natCast, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ form_nonneg_of_mem, one_mul]
  have hilbert_function_bounds : ∀ j (D : Derivation S.E C C) i,
      ∑ b, Γ.lam i b • S.ω.value_1 b (o' j) (y j) D = n j • w D i := by
    intro j D' i
    obtain ⟨D, hD⟩ := ring_hom_ext_of_surjective_mod D'
    apply (algebraMap C Ω).injective
    rw [hy j D D' hD i, map_nsmul, hwv D D' hD i]
  have dual_tangent_relation : ∀ D', derivation_coordinate_condition_1 w D' → D' = 0 := by
    intro D' hst
    obtain ⟨D, hD⟩ := ring_hom_ext_of_surjective_mod D'
    have h_loc_7130 : AlgebraicIndependent ℚ fun i => algebraMap C Ω (Γ.u i) :=
      Γ.basis.1.comp Sum.inl Sum.inl_injective
    have h_mem_1737 : AlgebraicIndependent S.E Γ.u :=
      AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom S.E C Ω) (h_loc_7130.extendScalars S.E)
    choose der_111 h_loc_22855 using fun i =>
      IntegralExtensions_2.exists_derivation_of_algebraic_independent (K := C) h_mem_1737 fun j => if i = j then (1 : C) else 0
    choose determinant_product_equations h_loc_4299 using fun i => ring_hom_ext_of_surjective_mod (der_111 i)
    choose s hs using fun i => hst (der_111 i)
    choose adjoin_complex_parameters h_mem_2178 using fun i => ring_hom_ext_of_surjective_mod (s i)
    let lv : Fin Γ.p → Derivation S.E Ω Ω →ₗ[Ω] Ω := fun i' =>
      (∑ b, Γ.lam i' b • (LinearMap.proj b : (Fin S.ω.g → Ω) →ₗ[Ω] Ω)) ∘ₗ finite_place_condition_3.derivation_coordinates_3 S P
    have hlv : ∀ i' X, lv i' X = ∑ b, Γ.lam i' b • S.point_derivation_coordinate X P b := fun i' X => by
      simp [lv, finite_place_condition_3.derivation_coordinates_3, LinearMap.sum_apply]
    have h_loc_6992 : ∀ (D1 : Derivation S.E Ω Ω) i',
        lv i' D1 = ∑ i, D1 (algebraMap C Ω (Γ.u i)) * algebraMap C Ω (w (der_111 i) i') := by
      intro D1 i'
      have hX : ∀ j, (D1 - ∑ i, D1 (algebraMap C Ω (Γ.u i)) • determinant_product_equations i) (algebraMap C Ω (Γ.u j)) = 0 := by
        intro j
        rw [Derivation.sub_apply, finite_derivation_apply]
        simp only [Derivation.smul_apply, h_loc_4299, h_loc_22855, smul_eq_mul, apply_ite (algebraMap C Ω), map_one, map_zero,
          mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
      have hk := (Γ.kernel _).1 hX i'
      rw [← hlv, map_sub, map_sum, sub_eq_zero] at hk
      rw [hk]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, hlv, hwv _ _ (h_loc_4299 i)]
    have h_loc_15283 : derivation_coordinate_condition_1 (fun X : Derivation S.E Ω Ω => S.point_derivation_coordinate X P) D := by
      intro D1
      let D2 : Derivation S.E Ω Ω :=
        ∑ i, (D (D1 (algebraMap C Ω (Γ.u i))) • determinant_product_equations i + D1 (algebraMap C Ω (Γ.u i)) • adjoin_complex_parameters i)
      have hz : ∀ i', ∑ b, Γ.lam i' b • (fun b => D (S.point_derivation_coordinate D1 P b) - S.point_derivation_coordinate D2 P b) b = 0 := by
        intro i'
        have h_loc_2118 : ∀ i, lv i' (adjoin_complex_parameters i) = D (algebraMap C Ω (w (der_111 i) i')) := fun i => by
          rw [hlv, ← hwv _ _ (h_mem_2178 i), hD]
          exact congrArg _ (congrFun (hs i) i').symm
        have h_loc_23373 : ∀ i, lv i' (determinant_product_equations i) = algebraMap C Ω (w (der_111 i) i') := fun i => by rw [hlv, hwv _ _ (h_loc_4299 i)]
        have h1 : ∑ b, Γ.lam i' b • D (S.point_derivation_coordinate D1 P b) = D (lv i' D1) := by
          rw [hlv, map_sum]
          exact Finset.sum_congr rfl fun b _ => (D.map_smul _ _).symm
        simp only [smul_sub, Finset.sum_sub_distrib, h1, ← hlv]
        rw [h_loc_6992 D1 i', sub_eq_zero, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_add, map_smul, map_smul, h_loc_23373, h_loc_2118, Derivation.leibniz]
        simp only [smul_eq_mul]
        ring
      obtain ⟨f, hf, hzf⟩ := exists_kernel_decomposition Γ.lam _ hz
      choose V hV using fun b => (Γ.constant (f b)).1 (hf b)
      refine ⟨D2 + ∑ b, (D (S.point_derivation_coordinate D1 P b) - S.point_derivation_coordinate D2 P b) • V b, ?_⟩
      have hsum : S.point_derivation_coordinate (∑ b, (D (S.point_derivation_coordinate D1 P b) - S.point_derivation_coordinate D2 P b) • V b) P =
          ∑ b, (D (S.point_derivation_coordinate D1 P b) - S.point_derivation_coordinate D2 P b) • S.point_derivation_coordinate (V b) P := by
        change finite_place_condition_3.derivation_coordinates_3 S P _ = _
        rw [map_sum]
        simp only [map_smul]
        rfl
      show (fun a => D (S.point_derivation_coordinate D1 P a)) = S.point_derivation_coordinate (D2 + _) P
      rw [finite_place_condition_3.point_derivation_coordinate_add, hsum]
      simp only [hV]
      rw [← hzf]
      funext b
      simp
    have h_loc_14607 := (Γ.stationary D).1 h_loc_15283
    refine Derivation.ext fun f => ?_
    apply (algebraMap C Ω).injective
    rw [← hD f, Derivation.zero_apply, map_zero]
    have halg := (Γ.closure (algebraMap C Ω f)).1 ⟨f, rfl⟩
    exact IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin (D.restrictScalars ℚ)
      (fun x hx => by obtain ⟨i, rfl⟩ := hx; exact h_loc_14607 i) halg
  refine ⟨hilbert_function_bounds, dual_tangent_relation, fun D' h_loc_5765 => dual_tangent_relation D' fun D1 => ⟨⁅D', D1⁆, ?_⟩⟩
  funext i
  simp only [w]
  rw [Derivation.leibniz, Derivation.leibniz_inv, Derivation.map_natCast, smul_zero, smul_zero, add_zero, smul_eq_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Derivation.map_smul]
  congr 1
  simp only [HomogeneousCoefficientSystem.value_1, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : D' (aeval (y ⟨0, hN⟩) (S.ω.c b (o' ⟨0, hN⟩) l)) = 0 := by
    have h := IntegralExtensions_2.derivation_aeval_eq_sum (D'.restrictScalars S.k) (y ⟨0, hN⟩) (S.ω.c b (o' ⟨0, hN⟩) l)
    simp only [Derivation.restrictScalars_apply, h_loc_5765, smul_zero, Finset.sum_const_zero] at h
    exact h
  rw [Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul, Derivation.commutator_apply, h_loc_5765, map_zero,
    sub_zero]

end Corollaries_1.LogCotangent_1.growth_duality_local_valuation_bound
