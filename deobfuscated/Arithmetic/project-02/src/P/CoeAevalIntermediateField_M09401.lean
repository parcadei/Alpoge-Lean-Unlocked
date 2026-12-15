module
public import P.PointSubgroupData_M69911
public import P.ExistsEmbeddingTensorRetraction_M28989

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.nonarchimedean_place_bound
open MvPolynomial

variable (S : SmoothHomogeneousPresentation) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  (K : IntermediateField S.E Ω)

private theorem coe_aeval_intermediate_field {ξ : Fin (S.r + 1) → Ω} (h_loc_21726 : ∀ l, ξ l ∈ K) (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    ((aeval (fun l => (⟨ξ l, h_loc_21726 l⟩ : K)) p : K) : Ω) = aeval ξ p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    rfl
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p l hp => simp only [map_mul, aeval_X, IntermediateField.coe_mul, hp]

private theorem derivation_aeval_eq_sum {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (g : K →ₐ[S.E] M) (x : Fin (S.r + 1) → K) (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    g (aeval x p) = aeval (fun l => g (x l)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, IsScalarTower.algebraMap_apply S.k S.E K, g.commutes,
      ← IsScalarTower.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p l hp => simp only [map_mul, aeval_X, hp]

private theorem projective_chart_map {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (g : K →ₐ[S.E] M) {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → K} (hx : S.ω.projective_chart_condition_1 o x) :
    S.ω.projective_chart_condition_1 o fun l => g (x l) :=
  ⟨hx.1, show g (x o) = 1 by rw [hx.2.1, map_one], fun i => by rw [← derivation_aeval_eq_sum S K g x, hx.2.2 i, map_zero]⟩

private def gram_form_eq_quadratic_of_sum {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (o : Fin (S.r + 1)) (x : Fin (S.r + 1) → K) (i : Fin p) :
    KaehlerDifferential S.E K :=
  ∑ a, ∑ l, (algebraMap S.E K (lam i a) * aeval x (S.ω.c a o l)) • KaehlerDifferential.D S.E K (x l)

private theorem ramification_form_expansion {N : Type} [AddCommGroup N] [Module K N] (L : KaehlerDifferential S.E K →ₗ[K] N)
    {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (o : Fin (S.r + 1)) (x : Fin (S.r + 1) → K) (i : Fin p) :
    L (gram_form_eq_quadratic_of_sum S K lam o x i) = ∑ a, ∑ l, (algebraMap S.E K (lam i a) * aeval x (S.ω.c a o l)) •
      L (KaehlerDifferential.D S.E K (x l)) := by
  simp only [gram_form_eq_quadratic_of_sum, map_sum, map_smul]

private theorem base_change_map_compatibility {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
    (g : K →ₐ[S.E] M) {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → K} (hx : S.ω.projective_chart_condition_1 o x) {Q : S.G.FieldValuedPoint M}
    (hQ : Q.BaseChangeCompatibility fun l => g (x l)) (D : Derivation S.E M M) {p : ℕ} (lam : Fin p → Fin S.ω.g → S.E) (i : Fin p) :
    ∑ a, lam i a • S.point_derivation_coordinate D Q a =
      ∑ a, ∑ l, g (algebraMap S.E K (lam i a) * aeval x (S.ω.c a o l)) * D (g (x l)) := by
  simp only [growth_duality_valuation_bound.SubmoduleEstimates.point_derivation_coordinate_eq_value S hQ (projective_chart_map S K g hx) D, HomogeneousCoefficientSystem.value_1,
    Algebra.smul_def, Finset.mul_sum, map_mul, AlgHom.commutes, derivation_aeval_eq_sum S K g, mul_assoc]

theorem smooth_presentation_embedding (S : SmoothHomogeneousPresentation) {Ω Ω' : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] [Field Ω'] [Algebra S.k Ω'] [Algebra S.E Ω'] [IsScalarTower S.k S.E Ω']
    (K : IntermediateField S.E Ω) (f : K →ₐ[S.E] Ω') {P : S.G.FieldValuedPoint Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    (hP : P.BaseChangeCompatibility ξ) (ho : S.ω.projective_chart_condition_1 o ξ) (h_loc_21726 : ∀ l, ξ l ∈ K) {p : ℕ}
    (lam : Fin p → Fin S.ω.g → S.E) (z : K)
    (h_loc_5765 : ∀ D : Derivation S.E Ω Ω, (∀ i, ∑ a, lam i a • S.point_derivation_coordinate D P a = 0) → D z = 0)
    {P' : S.G.FieldValuedPoint Ω'} (hP' : P'.BaseChangeCompatibility fun l => f ⟨ξ l, h_loc_21726 l⟩) (D : Derivation S.E Ω' Ω')
    (hD : ∀ i, ∑ a, lam i a • S.point_derivation_coordinate D P' a = 0) : D (f z) = 0 := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  set x : Fin (S.r + 1) → K := fun l => ⟨ξ l, h_loc_21726 l⟩
  have hxc : S.ω.projective_chart_condition_1 o x :=
    ⟨ho.1, Subtype.ext ho.2.1, fun i => Subtype.ext ((coe_aeval_intermediate_field S K h_loc_21726 (S.ρ i)).trans (ho.2.2 i))⟩
  have hmem : KaehlerDifferential.D S.E K z ∈ Submodule.span K (Set.range (gram_form_eq_quadratic_of_sum S K lam o x)) := by
    by_contra hz
    obtain ⟨ℓ, h_loc_22457, hℓ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hz inferInstance
    have h_loc_21867 : ∀ i, ℓ (gram_form_eq_quadratic_of_sum S K lam o x i) = 0 := fun i => by
      have h := Submodule.mem_map_of_mem (f := ℓ) (Submodule.subset_span ⟨i, rfl⟩ :
        gram_form_eq_quadratic_of_sum S K lam o x i ∈ Submodule.span K (Set.range (gram_form_eq_quadratic_of_sum S K lam o x)))
      rwa [hℓ, Submodule.mem_bot] at h
    obtain ⟨transform_bivariate, hne_103⟩ := IntegralExtensions_2.exists_absolute_value_extension (E := S.E) (C := K) (K := Ω)
      ((Algebra.linearMap K Ω).compDer (ℓ.compDer (KaehlerDifferential.D S.E K)))
    have wed_100 : ∀ y : K, transform_bivariate (y : Ω) = algebraMap K Ω (ℓ (KaehlerDifferential.D S.E K y)) := fun y => hne_103 y
    apply h_loc_22457
    apply (algebraMap K Ω).injective
    rw [map_zero, ← wed_100]
    refine h_loc_5765 transform_bivariate fun i => ?_
    rw [base_change_map_compatibility S K K.val hxc hP transform_bivariate lam i, ← map_zero (algebraMap K Ω), ← h_loc_21867 i, ramification_form_expansion]
    simp only [map_sum, map_mul, smul_eq_mul]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by rw [← wed_100]; rfl
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hmem
  let _ : Algebra K Ω' := f.toRingHom.toAlgebra
  have : IsScalarTower S.E K Ω' := IsScalarTower.of_algebraMap_eq fun e => (f.commutes e).symm
  have hL : ∀ y : K, (D.compAlgebraMap K).liftKaehlerDifferential (KaehlerDifferential.D S.E K y) = D (f y) :=
    fun y => (D.compAlgebraMap K).liftKaehlerDifferential_comp_D y
  rw [← hL, ← hc, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul, ramification_form_expansion]
  have h := base_change_map_compatibility S K f hxc hP' D lam i
  rw [hD i] at h
  simp only [hL]
  exact (congrArg (c i • ·) h.symm).trans (smul_zero _)

end Corollaries_1.LogCotangent_1.nonarchimedean_place_bound
