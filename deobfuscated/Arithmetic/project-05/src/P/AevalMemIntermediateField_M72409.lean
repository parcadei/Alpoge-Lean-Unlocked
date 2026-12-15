module
public import P.GrowthDualityHypotheses_M48503
public import P.OneMatrixAction_M60378
public import P.AlgebraicIndependentSumElim_M84620
public import P.EvalTwoOptionEquivLeftEqAeval_M92764
public import P.ExistsSpanningMatrixDecomposition_M03844

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.normalized_valuation_condition_2
open MvPolynomial w_arith.V.EffectiveForm_1 HomogeneousCoefficientSystem

variable (S : SmoothHomogeneousPresentation) {K₀ L : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem witt_specialization_of_surjective {P : S.G.FieldValuedPoint K₀} (hP : S.binary_witt_polynomials P = Set.univ) (M : Type) [Field M]
    [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (X : S.G.FieldValuedPoint M) : P.Specialises_1 S.E X := by
  rw [← SmoothHomogeneousPresentation.point_condition_iff_specialises, hP]
  intro q e hq h_mem_816
  exact (SmoothHomogeneousPresentation.point_condition_iff_specialises S X X).2 (fun q e hq h0 => h0) q e hq fun p _ => h_mem_816 p (Set.mem_univ p)

private theorem exists_alg_hom_ne_zero {E A : Type} [Field E] [IsAlgClosed E] [CommRing A] [IsDomain A]
    [Algebra E A] [Algebra.FiniteType E A] {a : A} (ha : a ≠ 0) : ∃ φ : A →ₐ[E] E, φ a ≠ 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := E)
  have hbot : (⊥ : Ideal A).jacobson = ⊥ := IsJacobsonRing.out' _ Ideal.isPrime_bot.isRadical
  have hmem : a ∉ (⊥ : Ideal A).jacobson := by rw [hbot]; exact ha
  obtain ⟨J, ⟨-, blo_104⟩, haJ⟩ : ∃ J ∈ {J : Ideal A | ⊥ ≤ J ∧ J.IsMaximal}, a ∉ J := by
    by_contra! h
    exact hmem (Ideal.mem_sInf.2 fun J blo_104 => h J blo_104)
  letI := Ideal.Quotient.field J
  haveI : Algebra.FiniteType E (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ E J) (Ideal.Quotient.mkₐ_surjective E J)
  haveI := finite_of_finite_type_of_isJacobsonRing E (A ⧸ J)
  let ψ : (A ⧸ J) →ₐ[E] E := IsAlgClosed.lift
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ E J), ?_⟩
  have hq : Ideal.Quotient.mk J a ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  simpa using (map_ne_zero ψ).2 hq

theorem exists_specialization_over_base (δ : S.G.FieldValuedPoint L) : ∃ e : S.G.FieldValuedPoint S.E, δ.Specialises_1 S.E e := by
  classical
  obtain ⟨o, b, hbc, hb⟩ := FieldValuedPoint.exists_compatible_coordinates S.homogeneous δ
  let A : Subalgebra S.E L := Algebra.adjoin S.E (Set.range b)
  haveI : Algebra.FiniteType S.E A :=
    (Subalgebra.fg_iff_finiteType A).1 ⟨(Set.finite_range b).toFinset, by simp [A]⟩
  obtain ⟨ψ, -⟩ := exists_alg_hom_ne_zero (E := S.E) (A := A) (one_ne_zero (α := A))
  let extend_rational_matrix_algebra : Fin (S.r + 1) → A := fun l => ⟨b l, Algebra.subset_adjoin ⟨l, rfl⟩⟩
  have hρ : ∀ i, aeval (fun l => ψ (extend_rational_matrix_algebra l)) (S.ρ i) = 0 := fun i => by
    have h0 : aeval extend_rational_matrix_algebra (S.ρ i) = 0 := by
      apply Subtype.val_injective
      rw [ZeroMemClass.coe_zero]
      exact (intermediate_field_condition_108.aeval_alg_hom_apply (A.val.restrictScalars S.k) extend_rational_matrix_algebra (S.ρ i)).symm.trans (hbc.2.2 i)
    exact (intermediate_field_condition_108.aeval_alg_hom_apply (ψ.restrictScalars S.k) extend_rational_matrix_algebra (S.ρ i)).trans (by rw [h0, map_zero])
  have hbo : extend_rational_matrix_algebra o = 1 := Subtype.ext hbc.2.1
  obtain ⟨e, he⟩ : ∃ e : S.G.FieldValuedPoint S.E, e.BaseChangeCompatibility fun l => ψ (extend_rational_matrix_algebra l) :=
    FieldValuedPoint.exists_point_of_homogeneous_zero S.homogeneous hρ ⟨o, hbc.1, by simp [hbo]⟩
  exact ⟨e, FieldValuedPoint.point_specialization_of_base_change A.val Subtype.val_injective ψ extend_rational_matrix_algebra hb he⟩

theorem aeval_mem_intermediate_field {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
    (F : IntermediateField S.E K) {n : Type} (v : n → K) (wed_100 : ∀ s, v s ∈ F) (p : MvPolynomial n S.k) :
    aeval v p ∈ F := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, IsScalarTower.algebraMap_apply S.k S.E K]; exact F.algebraMap_mem _
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (wed_100 i)

theorem independent_projective_coordinates {g : ℕ} (Z : S.G.FieldValuedPoint K₀) (h_loc_18639 : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K₀)
    (T₀ : Finset (Fin (S.r + 1))) (hZc : S.ω.projective_chart_condition_1 h_loc_18639 ζ) (int_109 : Z.BaseChangeCompatibility ζ)
    (h_loc_5685 : AlgebraicIndependent S.E fun t : T₀ => ζ t) (h_le_7113 : ∀ l, Alg_102 g (fun t : T₀ => ζ t) (ζ l))
    (h_loc_8499 : S.binary_witt_polynomials Z = Set.univ) (δ : S.G.FieldValuedPoint L) (o : Fin (S.r + 1)) (b : Fin (S.r + 1) → L)
    (T : Finset (Fin (S.r + 1))) (hbc : S.ω.projective_chart_condition_1 o b) (hb : δ.BaseChangeCompatibility b)
    (pri_105 : AlgebraicIndependent S.E fun t : T => b t) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra S.k Ω) (_ : Algebra S.E Ω)
      (_ : IsScalarTower S.k S.E Ω) (i₀ : K₀ →ₐ[S.E] Ω) (i₁ : L →ₐ[S.E] Ω) (definable_exists_of_reindexing : Fin (S.r + 1) → Ω)
      (t : Finset (Fin (S.r + 1))),
      (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z + S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).BaseChangeCompatibility definable_exists_of_reindexing ∧
      definable_exists_of_reindexing h_loc_18639 = 1 ∧ is_specialization_over S.E ζ definable_exists_of_reindexing ∧ is_specialization_over S.E definable_exists_of_reindexing ζ ∧ t ⊆ T₀ ∧ T.card ≤ t.card ∧
      AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => definable_exists_of_reindexing s) fun s : t => i₀ (ζ s)) ∧
      (∀ l, IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => definable_exists_of_reindexing s) fun s : t => i₀ (ζ s)))) (i₀ (ζ l)) ∧
        IsAlgebraic (IntermediateField.adjoin S.E
          (Set.range (Sum.elim (fun s : T₀ => definable_exists_of_reindexing s) fun s : t => i₀ (ζ s)))) (i₁ (b l))) ∧
      AlgebraicIndependent S.E (Sum.elim (fun s : T₀ => i₀ (ζ s)) fun s : T => i₁ (b s)) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  obtain ⟨K₂, _, _, _, _, j₀, j₁, hinj⟩ := intermediate_field_condition_108.exists_common_field_extension S.k S.E K₀ L
  haveI : IsScalarTower S.k S.E (AlgebraicClosure K₂) := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply S.k K₂ (AlgebraicClosure K₂), IsScalarTower.algebraMap_apply S.k S.E K₂,
      ← IsScalarTower.algebraMap_apply S.E K₂ (AlgebraicClosure K₂)]
  let ι₂ : K₂ →ₐ[S.E] AlgebraicClosure K₂ := IsScalarTower.toAlgHom S.E K₂ _
  let i₀ : K₀ →ₐ[S.E] AlgebraicClosure K₂ := ι₂.comp j₀
  let i₁ : L →ₐ[S.E] AlgebraicClosure K₂ := ι₂.comp j₁
  have h_inj_74 : Function.Injective (Algebra.TensorProduct.productMap i₀ i₁) := by
    have e : Algebra.TensorProduct.productMap i₀ i₁ = ι₂.comp (Algebra.TensorProduct.productMap j₀ j₁) :=
      Algebra.TensorProduct.ext' fun a c => by simp [i₀, i₁]
    rw [e]
    exact ι₂.toRingHom.injective.comp hinj
  set Z' := S.G.map S.homogeneous (i₀.restrictScalars S.k) Z with hZ'
  set δ' := S.G.map S.homogeneous (i₁.restrictScalars S.k) δ with prime_measure_eq_3
  obtain ⟨e, he⟩ := exists_specialization_over_base S δ
  have h_loc_12583 : ∀ p : S.G.FieldValuedPoint S.E, (Z' + δ').Specialises_1 S.E p := fun p => by
    have h1 : Z.Specialises_1 S.E (p - e) := by
      have : p - e ∈ S.binary_witt_polynomials Z := by rw [h_loc_8499]; trivial
      exact this
    have h2 : (-δ).Specialises_1 S.E (-e) := by simpa using SmoothHomogeneousPresentation.specializes_zsmul S he (-1)
    have h3 := HomogeneousCoefficientSystem.CompleteProjectiveAdditionLaws.field_point_specialization_comparison S.G S.homogeneous i₀ i₁ h_inj_74 h1 h2
    simpa [map_neg, sub_neg_eq_add] using h3
  have hxu : S.binary_witt_polynomials (Z' + δ') = Set.univ := Set.eq_univ_of_forall h_loc_12583
  have h_loc_21712 : (Z' + δ').Specialises_1 S.E Z := witt_specialization_of_surjective S hxu K₀ Z
  have h_loc_23508 : Z.Specialises_1 S.E (Z' + δ') := witt_specialization_of_surjective S h_loc_8499 _ _
  have hx0 : (Z' + δ').1.rep h_loc_18639 ≠ 0 :=
    h_loc_21712.local_factor_congruence (FieldValuedPoint.base_change_compatible_rep _) int_109 (by rw [hZc.2.1]; exact one_ne_zero)
  set definable_exists_of_reindexing := ((Z' + δ').1.rep h_loc_18639)⁻¹ • (Z' + δ').1.rep with h_arg_8483
  have hxh : (Z' + δ').BaseChangeCompatibility definable_exists_of_reindexing := (FieldValuedPoint.base_change_compatible_rep _).smul (inv_ne_zero hx0)
  have hxo : definable_exists_of_reindexing h_loc_18639 = 1 := by simp [definable_exists_of_reindexing, hx0]
  have h_loc_3589 : is_specialization_over S.E ζ definable_exists_of_reindexing := (FieldValuedPoint.specialises_iff_vanishing int_109 hxh hZc.2.1 hxo).1 h_loc_23508
  have h_loc_21660 : is_specialization_over S.E definable_exists_of_reindexing ζ := (FieldValuedPoint.specialises_iff_vanishing hxh int_109 hxo hZc.2.1).1 h_loc_21712
  have hyi := theta_embedding_of_point_specialization.algebraic_independent_sum_elim i₀ i₁ h_inj_74 h_loc_5685 pri_105
  let ζ' : Fin (S.r + 1) → AlgebraicClosure K₂ := fun l => i₀ (ζ l)
  let b₁ : Fin (S.r + 1) → AlgebraicClosure K₂ := fun l => i₁ (b l)
  have hxi : AlgebraicIndependent S.E fun s : T₀ => definable_exists_of_reindexing s := by
    rw [algebraicIndependent_iff] at h_loc_5685 ⊢
    intro q hq
    apply h_loc_5685 q
    have h := h_loc_21660 (rename Subtype.val q) (by rw [aeval_rename]; exact hq)
    rwa [aeval_rename] at h
  have hxs : ∀ l, Alg_102 g (fun s : T₀ => definable_exists_of_reindexing s) (definable_exists_of_reindexing l) := fun l => by
    obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_9833⟩ := h_le_7113 l
    refine ⟨H, h_ne_zero_173, h_loc_24104, ?_⟩
    have e : ∀ {K : Type} [CommRing K] (f : Fin (S.r + 1) → K),
        (fun o : Option T₀ => o.elim (f l) fun s : T₀ => f s) =
          f ∘ fun o : Option T₀ => o.elim l Subtype.val := fun f => by
      funext o
      cases o <;> rfl
    have h1 := h_loc_3589 (MvPolynomial.map (algebraMap ℤ S.E) (rename (fun o : Option T₀ => o.elim l Subtype.val) H))
      (by rw [aeval_map_algebraMap, aeval_rename, ← e ζ]; exact h_loc_9833)
    rw [aeval_map_algebraMap, aeval_rename, ← e definable_exists_of_reindexing] at h1
    exact h1
  have h_loc_21924 : ∀ l, Alg_102 g (fun s : T₀ => ζ' s) (ζ' l) := fun l => by
    obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_9833⟩ := h_le_7113 l
    refine ⟨H, h_ne_zero_173, h_loc_24104, ?_⟩
    have h := intermediate_field_condition_108.aeval_alg_hom_apply (i₀.restrictScalars ℤ)
      (fun o : Option T₀ => o.elim (ζ l) fun s : T₀ => ζ s) H
    rw [h_loc_9833, map_zero] at h
    have e : (fun o : Option T₀ => o.elim (ζ' l) fun s : T₀ => ζ' s) =
        fun o => (i₀.restrictScalars ℤ) (o.elim (ζ l) fun s : T₀ => ζ s) := by
      funext o
      cases o <;> rfl
    rw [e]
    exact h
  have h_loc_13989 : AlgebraicIndependent S.E fun s : T₀ => ζ' s := hyi.comp Sum.inl Sum.inl_injective
  let B : Set (AlgebraicClosure K₂) := Set.range (fun s : T₀ => definable_exists_of_reindexing s) ∪ ζ' '' ↑T₀
  have h_loc_15134 : ∀ a ∈ B, IsAlgebraic (IntermediateField.adjoin S.E B) a := fun a ha =>
    isAlgebraic_algebraMap (⟨a, IntermediateField.subset_adjoin _ _ ha⟩ : IntermediateField.adjoin S.E B)
  have hxa : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E B) (definable_exists_of_reindexing l) := fun l =>
    is_algebraic_adjoin_mono_1 B _ (by rintro a ⟨s, rfl⟩; exact h_loc_15134 _ (Or.inl ⟨s, rfl⟩))
      (is_algebraic_adjoin_of_alg_of_size hxi (hxs l))
  have h_lt_688 : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E B) (ζ' l) := fun l =>
    is_algebraic_adjoin_mono_1 B _ (by rintro a ⟨s, rfl⟩; exact h_loc_15134 _ (Or.inr ⟨s, s.2, rfl⟩))
      (is_algebraic_adjoin_of_alg_of_size h_loc_13989 (h_loc_21924 l))
  let F : IntermediateField S.E (AlgebraicClosure K₂) :=
    IntermediateField.adjoin S.E (Set.range definable_exists_of_reindexing ∪ Set.range ζ')
  have hbF : ∀ l, b₁ l ∈ F := by
    have h_loc_16846 : Z'.BaseChangeCompatibility ζ' := S.G.base_change_compatibility_map S.homogeneous _ int_109
    have h_loc_21938 : δ'.BaseChangeCompatibility b₁ := S.G.base_change_compatibility_map S.homogeneous _ hb
    obtain ⟨j, l₀, hjl⟩ := S.G.complete _ (Z' + δ') Z' _ _ hxh h_loc_16846
    have hw : (Z' + δ' - Z').BaseChangeCompatibility fun m => aeval (Sum.elim definable_exists_of_reindexing ζ') (S.G.law j m) :=
      S.G.sound _ (Z' + δ') Z' _ _ hxh h_loc_16846 j l₀ hjl
    rw [add_sub_cancel_left] at hw
    have h_loc_15996 : ∀ m, aeval (Sum.elim definable_exists_of_reindexing ζ') (S.G.law j m) ∈ F := fun m =>
      aeval_mem_intermediate_field S F _ (by
        rintro (s | s)
        · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨s, rfl⟩)
        · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨s, rfl⟩)) _
    obtain ⟨u, -, hu⟩ := hw.exists_nonzero_smul_of_common_image h_loc_21938
    have hu' : u = (aeval (Sum.elim definable_exists_of_reindexing ζ') (S.G.law j o))⁻¹ := by
      have := congrFun hu o
      simp only [Pi.smul_apply, smul_eq_mul] at this
      have h1 : b₁ o = 1 := by simp [b₁, hbc.2.1]
      rw [h1] at this
      exact eq_inv_of_mul_eq_one_left this.symm
    intro l
    rw [show b₁ l = u * aeval (Sum.elim definable_exists_of_reindexing ζ') (S.G.law j l) from by
      have := congrFun hu l; simpa using this, hu']
    exact mul_mem (inv_mem (h_loc_15996 o)) (h_loc_15996 l)
  have hba : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E B) (b₁ l) := fun l =>
    is_algebraic_adjoin_mono_1 B (Set.range definable_exists_of_reindexing ∪ Set.range ζ')
      (by rintro a (⟨m, rfl⟩ | ⟨m, rfl⟩); exacts [hxa m, h_lt_688 m])
      (isAlgebraic_algebraMap (⟨b₁ l, hbF l⟩ : F))
  obtain ⟨t, h_arg_14572, h_loc_18471, hva, hcard⟩ := exists_spanning_matrix_decomposition (fun s : T₀ => definable_exists_of_reindexing s) ζ' T₀
    (Sum.elim (fun s : T₀ => ζ' s) fun s : T => b₁ s) hxi hyi
    (by rintro (s | s); exacts [h_loc_15134 _ (Or.inr ⟨s, s.2, rfl⟩), hba s])
  refine ⟨AlgebraicClosure K₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, i₀, i₁, definable_exists_of_reindexing,
    t, hxh, hxo, h_loc_3589, h_loc_21660, h_arg_14572, ?_, h_loc_18471, fun l => ⟨hva _ (h_lt_688 l), hva _ (hba l)⟩, hyi⟩
  simp only [Fintype.card_sum, Fintype.card_coe] at hcard
  omega

end Corollaries_1.LogCotangent_1.normalized_valuation_condition_2
