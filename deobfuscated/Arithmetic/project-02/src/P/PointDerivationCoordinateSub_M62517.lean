module
public import P.GrowthDualityHypotheses_M48503
public import P.OneMatrixAction_M60378
public import P.MapMemSpanRange_M19236
public import P.NumberFieldValuationConditionValid_M24059

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.SmoothHomogeneousPresentation
open MvPolynomial w_arith.V.EffectiveForm_1

variable (S : SmoothHomogeneousPresentation)

private theorem is_alg_closed_of_range_iff_algebraic {Ω C ι : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Field C] [Algebra C Ω]
    (w : ι → Ω) (h : ∀ x, x ∈ (algebraMap C Ω).range ↔ IsAlgebraic (gen w) x) : IsAlgClosed C := by
  let A := algebraicClosure (gen w) Ω
  haveI : IsAlgClosed A := IsAlgClosure.isAlgClosed (gen w)
  have hmem : ∀ c : C, algebraMap C Ω c ∈ A := fun c => mem_algebraicClosure_iff.2 ((h _).1 ⟨c, rfl⟩)
  let e : C →+* A := (algebraMap C Ω).codRestrict A hmem
  have hbij : Function.Bijective e := by
    refine ⟨fun a b hab => (algebraMap C Ω).injective (congrArg Subtype.val hab), fun z => ?_⟩
    obtain ⟨c, hc⟩ := (h z).2 (mem_algebraicClosure_iff.1 z.2)
    exact ⟨c, Subtype.ext hc⟩
  exact IsAlgClosed.of_ringEquiv A C (RingEquiv.ofBijective e hbij).symm

private theorem exists_linear_combination_of_kernel_inclusion_1 {E : Type} [Field E] {p g : ℕ} (lam : Fin p → Fin g → E) (h_loc_24045 : Fin g → E)
    (h : ∀ v : Fin g → E, (∀ i, ∑ b, lam i b * v b = 0) → ∑ b, h_loc_24045 b * v b = 0) :
    ∃ c : Fin p → E, ∀ b, h_loc_24045 b = ∑ i, c i * lam i b := by
  let L : Fin p → (Fin g → E) →ₗ[E] E := fun i => ∑ b, lam i b • LinearMap.proj b
  let K : (Fin g → E) →ₗ[E] E := ∑ b, h_loc_24045 b • LinearMap.proj b
  have hL : ∀ i v, L i v = ∑ b, lam i b * v b := fun i v => by simp [L]
  have hK : ∀ v, K v = ∑ b, h_loc_24045 b * v b := fun v => by simp [K]
  have hLK : ⨅ i, LinearMap.ker (L i) ≤ LinearMap.ker K := fun v wed_100 => by
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, hL] at wed_100
    rw [LinearMap.mem_ker, hK]
    exact h v wed_100
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).1 (mem_span_of_iInf_ker_le_ker hLK)
  refine ⟨c, fun b => ?_⟩
  have := LinearMap.congr_fun hc (Pi.single b 1)
  rw [hK, LinearMap.sum_apply] at this
  simp only [LinearMap.smul_apply, hL, smul_eq_mul] at this
  simpa [Pi.single_apply] using this.symm

variable {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem point_derivation_coordinate_sub (D : Derivation S.E K K) (A B : S.G.FieldValuedPoint K) :
    S.point_derivation_coordinate D (A - B) = S.point_derivation_coordinate D A - S.point_derivation_coordinate D B := by
  funext a
  simp [SmoothHomogeneousPresentation.point_derivation_coordinate, map_sub]

private theorem point_derivation_coordinate_criterion {p : ℕ} {P : S.G.FieldValuedPoint K} {δ : S.G.FieldValuedPoint L} (lam : Fin p → Fin S.ω.g → S.E)
    (hc : ∀ v : Fin S.ω.g → S.E, (∀ i, ∑ b, lam i b * v b = 0) ↔ ∃ D, S.point_derivation_coordinate D P = fun b => algebraMap S.E K (v b))
    (h : ∀ (D : Derivation S.E L L) i, ∑ b, lam i b • S.point_derivation_coordinate D δ b = 0) : S.ThetaRelationEmbedding P δ := by
  intro h_loc_24045 h_lt_96 D
  obtain ⟨c, hcb⟩ := exists_linear_combination_of_kernel_inclusion_1 lam h_loc_24045 fun v wed_100 => h_lt_96 v ((hc v).1 wed_100)
  calc ∑ b, h_loc_24045 b • S.point_derivation_coordinate D δ b = ∑ b, ∑ i, c i • (lam i b • S.point_derivation_coordinate D δ b) := by
        simp [hcb, Finset.sum_smul, mul_smul]
    _ = ∑ i, c i • ∑ b, lam i b • S.point_derivation_coordinate D δ b := by
        rw [Finset.sum_comm]
        simp [Finset.smul_sum]
    _ = 0 := by simp [h D]

private theorem theta_embedding_map_iff {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (f : K₀ →ₐ[S.E] K) (P₀ : S.G.FieldValuedPoint K₀) (δ : S.G.FieldValuedPoint L) :
    S.ThetaRelationEmbedding (S.G.map S.homogeneous (f.restrictScalars S.k) P₀) δ ↔ S.ThetaRelationEmbedding P₀ δ := by
  simp only [SmoothHomogeneousPresentation.ThetaRelationEmbedding, S.homogeneous_eval_iff_derivation]

private theorem point_subgroup_map {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    (f : K₀ →ₐ[S.E] K) (P₀ : S.G.FieldValuedPoint K₀) :
    S.point_subgroup (S.G.map S.homogeneous (f.restrictScalars S.k) P₀) = S.point_subgroup P₀ := by
  rw [SmoothHomogeneousPresentation.point_subgroup, SmoothHomogeneousPresentation.point_subgroup, S.witt_polynomials_map_invariant]

private theorem specialises_restrict_scalars {C : Type} [Field C] [Algebra S.E C] [Algebra C K] [Algebra C L]
    [IsScalarTower S.E C K] [IsScalarTower S.E C L] {P : S.G.FieldValuedPoint K} {p : S.G.FieldValuedPoint L} (h : P.Specialises_1 C p) :
    P.Specialises_1 S.E p := by
  intro q e hq h0
  have := h (map (algebraMap S.E C) q) e (hq.map _) (by rw [aeval_map_algebraMap]; exact h0)
  rwa [aeval_map_algebraMap] at this

private theorem zero_mem_witt_polynomials {P : S.G.FieldValuedPoint K} (h : P.Specialises_1 S.E (0 : S.G.FieldValuedPoint L)) :
    (0 : S.G.FieldValuedPoint S.E) ∈ S.binary_witt_polynomials P := by
  have h0 : (0 : S.G.FieldValuedPoint S.E) ∈ S.binary_witt_polynomials (0 : S.G.FieldValuedPoint L) := by
    have := S.witt_polynomials_map_invariant (Algebra.ofId S.E L) (0 : S.G.FieldValuedPoint S.E)
    rw [map_zero] at this
    rw [this]
    exact fun _ _ _ h => h
  exact HomogeneousCoefficientSystem.FieldValuedPoint.Specialises_1.trans h h0

private theorem point_derivation_relation {K₂ : Type} [Field K₂] [Algebra S.k K₂] [Algebra S.E K₂] [IsScalarTower S.k S.E K₂]
    (f : K →ₐ[S.E] K₂) (P : S.G.FieldValuedPoint K) (c : Fin S.ω.g → S.E) {n : ℕ} (a y : Fin n → K)
    (h : ∀ D : Derivation S.E K K, ∑ b, c b • S.point_derivation_coordinate D P b = ∑ j, a j * D (y j)) (D' : Derivation S.E K₂ K₂) :
    ∑ b, c b • S.point_derivation_coordinate D' (S.G.map S.homogeneous (f.restrictScalars S.k) P) b = ∑ j, f (a j) * D' (f (y j)) := by
  obtain ⟨o, x, ho, hx⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.exists_compatible_coordinates S.homogeneous P
  have hfo : S.ω.projective_chart_condition_1 o fun l => (f.restrictScalars S.k) (x l) :=
    ⟨ho.1, show f (x o) = 1 by rw [ho.2.1, map_one], fun j => by
      rw [intermediate_field_condition_108.aeval_alg_hom_apply, ho.2.2 j, map_zero]⟩
  have wed_100 : ∀ (D : Derivation S.E K K) b, S.point_derivation_coordinate D P b = ∑ l, aeval x (S.ω.c b o l) * D (x l) := by
    intro D b
    rw [SmoothHomogeneousPresentation.point_derivation_coordinate, S.G.sum_assignment_terms S.homogeneous b _ hx ho]
    simp [HomogeneousCoefficientSystem.value_1]
  have hv' : ∀ b, S.point_derivation_coordinate D' (S.G.map S.homogeneous (f.restrictScalars S.k) P) b =
      ∑ l, f (aeval x (S.ω.c b o l)) * D' (f (x l)) := by
    intro b
    rw [SmoothHomogeneousPresentation.point_derivation_coordinate, S.G.sum_assignment_terms S.homogeneous b _ (S.G.base_change_compatibility_map S.homogeneous _ hx) hfo]
    simp only [HomogeneousCoefficientSystem.value_1, Derivation.restrictScalars_apply, AlgHom.restrictScalars_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [show (aeval fun l => f (x l)) (S.ω.c b o l) = f (aeval x (S.ω.c b o l)) from
      intermediate_field_condition_108.aeval_alg_hom_apply (f.restrictScalars S.k) x _]
  let d := KaehlerDifferential.D S.E K
  let w : KaehlerDifferential S.E K :=
    ∑ b, algebraMap S.E K (c b) • ∑ l, aeval x (S.ω.c b o l) • d (x l) - ∑ j, a j • d (y j)
  have hw : w = 0 := by
    refine (Module.forall_dual_apply_eq_zero_iff K w).1 fun φ => ?_
    have hφ : ∀ z, (φ.compDer d) z = φ (d z) := fun z => rfl
    have := h (φ.compDer d)
    simp only [wed_100, hφ, Algebra.smul_def] at this
    simp only [w, map_sub, map_sum, map_smul, smul_eq_mul]
    linear_combination this
  letI : Algebra K K₂ := f.toRingHom.toAlgebra
  haveI : IsScalarTower S.E K K₂ := .of_algebraMap_eq fun z => (f.commutes z).symm
  let D'' : Derivation S.E K K₂ := D'.compAlgebraMap K
  have h_loc_10948 : ∀ z, D'' z = D' (f z) := fun z => rfl
  have h0 := congrArg D''.liftKaehlerDifferential hw
  simp only [w, d, map_sub, map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, map_zero,
    Algebra.smul_def, h_loc_10948, RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, AlgHom.commutes] at h0
  simp only [hv', Algebra.smul_def]
  linear_combination h0

theorem FieldPointCoordinateData.fiber_difference_base_change (hsub : fiber_difference_membership) (dependent_of_height_axioms : theta_embedding_of_point_specialization) {g : ℕ} {θ : S.k} {Ω C : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] [Field C] [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C]
    [Algebra C Ω] [IsScalarTower S.E C Ω] [IsScalarTower S.k C Ω] {P : S.G.FieldValuedPoint Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω}
    (Γ : S.FieldPointCoordinateData g θ P o ξ C) (t : Fin Γ.p → Fin Γ.a → C)
    (ht : ∀ (D : Derivation S.E Ω Ω) i,
      ∑ b, Γ.lam i b • S.point_derivation_coordinate D P b = ∑ j, algebraMap C Ω (t i j) * D (algebraMap C Ω (Γ.u j)))
    {Q : S.G.FieldValuedPoint C} {η : Fin (S.r + 1) → C} (hη : S.ω.projective_chart_condition_1 o η) (hQ : Q.BaseChangeCompatibility η)
    (hspec : is_specialization_over C ξ η) :
    ∃ H : AddSubgroup (S.G.FieldValuedPoint S.E),
      S.binary_witt_polynomials (P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q) = H ∧ H ≤ S.point_subgroup P := by
  classical
  set h_loc_11109 := S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) Q
  set δ := P - h_loc_11109 with hδ
  haveI : IsAlgClosed C := is_alg_closed_of_range_iff_algebraic _ Γ.closure
  obtain ⟨K₀, P₀, hgen, hP₀⟩ := S.exists_field_of_definition P
  have hstab : S.point_subgroup P = S.point_subgroup P₀ := by rw [← hP₀]; exact S.point_subgroup_map _ _
  have h_loc_6334 : ∀ {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
      (δ' : S.G.FieldValuedPoint L), S.ThetaRelationEmbedding P δ' ↔ S.ThetaRelationEmbedding P₀ δ' := fun δ' => by
    rw [← hP₀]; exact S.theta_embedding_map_iff _ _ _
  have hPQ : P.Specialises_1 C h_loc_11109 := by
    refine (HomogeneousCoefficientSystem.FieldValuedPoint.specialises_iff_vanishing Γ.is_unit_of_invertible_change (S.G.base_change_compatibility_map S.homogeneous _ hQ) Γ.reindex_auxiliary_polynomial.2.1
      (show algebraMap C Ω (η o) = 1 by rw [hη.2.1, map_one])).2 fun q hq => ?_
    change aeval (algebraMap C Ω ∘ η) q = 0
    rw [MvPolynomial.aeval_algebraMap_apply, hspec q hq, map_zero]
  have h_loc_18133 : P.Specialises_1 C P := fun _ _ _ h => h
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := intermediate_field_condition_108.exists_common_field_extension S.E C Ω Ω
  letI : Algebra S.k K₂ := ((algebraMap S.E K₂).comp (algebraMap S.k S.E)).toAlgebra
  haveI : IsScalarTower S.k S.E K₂ := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower S.k C K₂ := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply S.k S.E C x, ← IsScalarTower.algebraMap_apply S.E C K₂]
    rfl
  set δ' := S.G.map S.homogeneous (i.restrictScalars S.k) P - S.G.map S.homogeneous (i'.restrictScalars S.k) P
    with prime_measure_eq_3
  have h_loc_3541 : S.ThetaRelationEmbedding P δ' := by
    refine S.point_derivation_coordinate_criterion Γ.lam (fun v => Γ.constant v) fun D j => ?_
    have e1 := S.point_derivation_relation (i.restrictScalars S.E) P (Γ.lam j) (fun m => algebraMap C Ω (t j m))
      (fun m => algebraMap C Ω (Γ.u m)) (fun D => ht D j) D
    have e2 := S.point_derivation_relation (i'.restrictScalars S.E) P (Γ.lam j) (fun m => algebraMap C Ω (t j m))
      (fun m => algebraMap C Ω (Γ.u m)) (fun D => ht D j) D
    simp only [AlgHom.restrictScalars_apply, AlgHom.commutes] at e1 e2
    rw [prime_measure_eq_3, point_derivation_coordinate_sub]
    simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
    erw [e1, e2]
    exact sub_self _
  have parameter_le : (0 : S.G.FieldValuedPoint S.E) ∈ S.binary_witt_polynomials δ' := by
    have := S.G.field_point_specialization_comparison S.homogeneous i i' hi h_loc_18133 h_loc_18133
    rw [sub_self] at this
    exact S.zero_mem_witt_polynomials (S.specialises_restrict_scalars this)
  have h_loc_22337 : δ'.Specialises_1 S.E δ := S.specialises_restrict_scalars (S.G.field_point_specialization_comparison S.homogeneous i i' hi h_loc_18133 hPQ)
  have h_loc_12753 : S.binary_witt_polynomials δ' ⊆ S.point_subgroup P := fun c hc => by
    have := hsub S K₀ K₂ P₀ δ' hgen ((h_loc_6334 δ').1 h_loc_3541) c hc 0 parameter_le
    rwa [sub_zero, ← hstab] at this
  have nonvanishing_on_closed_ball_of_frequently : S.point_specialization_condition (S.point_subgroup P) δ := by
    have := (S.point_condition_iff_specialises δ' δ).2 h_loc_22337
    exact fun q e hq h0 => this q e hq fun p hp => h0 p (h_loc_12753 hp)
  have h_loc_13715 : S.ThetaRelationEmbedding P δ := (h_loc_6334 δ).2 (dependent_of_height_axioms S K₀ Ω P₀ δ hgen (hstab ▸ nonvanishing_on_closed_ball_of_frequently))
  have h_loc_11734 : (0 : S.G.FieldValuedPoint S.E) ∈ S.binary_witt_polynomials δ := by
    have hinj : Function.Injective (Algebra.TensorProduct.productMap (AlgHom.id C Ω) (Algebra.ofId C Ω)) := by
      have : Algebra.TensorProduct.productMap (AlgHom.id C Ω) (Algebra.ofId C Ω) =
          (Algebra.TensorProduct.rid C C Ω).toAlgHom :=
        Algebra.TensorProduct.ext' fun a b => by simp [Algebra.smul_def, mul_comm]
      rw [this]
      exact (Algebra.TensorProduct.rid C C Ω).injective
    have h_loc_969 : Q.Specialises_1 C h_loc_11109 := fiber_difference_membership.homogeneous_addition_base_change S.G S.homogeneous (fun _ _ _ h => h)
    have := S.G.field_point_specialization_comparison S.homogeneous (AlgHom.id C Ω) (Algebra.ofId C Ω) hinj hPQ h_loc_969
    have e1 : S.G.map S.homogeneous ((AlgHom.id C Ω).restrictScalars S.k) P = P :=
      HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext (S.G.base_change_compatibility_map S.homogeneous _ (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep P)) (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep P)
    have e2 : S.G.map S.homogeneous ((Algebra.ofId C Ω).restrictScalars S.k) Q = h_loc_11109 := rfl
    rw [e1, e2, sub_self] at this
    exact S.zero_mem_witt_polynomials (S.specialises_restrict_scalars this)
  have h_subset_75 : S.binary_witt_polynomials δ ⊆ S.point_subgroup P := fun c hc => by
    have := hsub S K₀ Ω P₀ δ hgen ((h_loc_6334 δ).1 h_loc_13715) c hc 0 h_loc_11734
    rwa [sub_zero, ← hstab] at this
  have h_loc_8227 : S.ThetaRelationEmbedding δ δ := by
    intro h_loc_24045 h_lt_96 D
    refine h_loc_13715 h_loc_24045 (fun v wed_100 => h_lt_96 v ?_) D
    obtain ⟨D₀, h_loc_8654⟩ := wed_100
    have hu : ∀ j, D₀ (algebraMap C Ω (Γ.u j)) = 0 := (Γ.kernel D₀).2 fun i => by
      rw [h_loc_8654]
      have := ((Γ.constant v).2 ⟨D₀, h_loc_8654⟩) i
      simp only [Algebra.smul_def, ← map_mul, ← map_sum, this, map_zero]
    have hC : ∀ x : C, D₀ (algebraMap C Ω x) = 0 := fun x =>
      IntegralExtensions_2.derivation_eq_zero_of_is_algebraic_over_adjoin (D₀.restrictScalars ℚ)
        (by rintro _ ⟨j, rfl⟩; exact hu j) ((Γ.closure _).1 ⟨x, rfl⟩)
    have h_ne_zero_368 : S.point_derivation_coordinate D₀ h_loc_11109 = 0 := by
      funext a
      have := S.G.base_change_of_compatible_maps S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) a
        (((0 : Derivation S.E C C)).restrictScalars S.k) (D₀.restrictScalars S.k) (fun x => by simpa using hC x) Q
      simp only [SmoothHomogeneousPresentation.point_derivation_coordinate, Pi.zero_apply]
      rw [this]
      have h_loc_19828 := congrFun (theta_embedding_of_point_specialization.point_derivation_coordinate_zero S Q) a
      simp only [SmoothHomogeneousPresentation.point_derivation_coordinate, Pi.zero_apply] at h_loc_19828
      rw [h_loc_19828, map_zero]
    refine ⟨D₀, ?_⟩
    rw [hδ, point_derivation_coordinate_sub, h_loc_8654, h_ne_zero_368, sub_zero]
  obtain ⟨K₁, δ₀, h_le_961, hδ₀⟩ := S.exists_field_of_definition δ
  have h_mem_1313 : ∀ c ∈ S.binary_witt_polynomials δ, c ∈ S.point_subgroup δ := fun c hc => by
    have hA : S.ThetaRelationEmbedding δ₀ δ := (S.theta_embedding_map_iff K₁.val δ₀ δ).1 (by rw [hδ₀]; exact h_loc_8227)
    have := hsub S K₁ Ω δ₀ δ h_le_961 hA c hc 0 h_loc_11734
    rwa [sub_zero, ← S.point_subgroup_map K₁.val δ₀, hδ₀] at this
  have hmem : ∀ c, c ∈ S.point_subgroup δ → c ∈ S.binary_witt_polynomials δ := fun c hc => by
    have := (S.mem_point_subgroup_iff δ c).1 hc 0 h_loc_11734
    rwa [zero_add] at this
  exact ⟨S.point_subgroup δ, Set.ext fun c => ⟨h_mem_1313 c, hmem c⟩, fun c hc => h_subset_75 (hmem c hc)⟩

end Corollaries_1.LogCotangent_1.SmoothHomogeneousPresentation
