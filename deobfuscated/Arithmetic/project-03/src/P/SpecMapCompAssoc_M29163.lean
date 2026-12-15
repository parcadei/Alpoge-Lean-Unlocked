import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace reciprocal_chart_properness_and_smoothness

open CategoryTheory AlgebraicGeometry

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

lemma spec_map_comp_assoc {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B)
    (g : B →+* C) : spec g ≫ spec f = spec (g.comp f) := by
  simp only [spec, ← Spec.map_comp]
  rfl

lemma spec_injective {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B} (h : spec f = spec g) :
    f = g := by
  have := Spec.map_injective h
  exact congrArg CommRingCat.Hom.hom this

lemma exists_lift_of_range_subset {C V L : Type} [CommRing C] [CommRing V] [CommRing L] (i : V →+* L)
    (hi : Function.Injective i) (g : C →+* L) (hg : ∀ c, ∃ v, i v = g c) :
    ∃ h : C →+* V, i.comp h = g := by
  choose f hf using hg
  let h : C →+* V :=
    { toFun := f
      map_one' := hi (by simp [hf])
      map_mul' := fun a b => hi (by simp [hf])
      map_zero' := hi (by simp [hf])
      map_add' := fun a b => hi (by simp [hf]) }
  refine ⟨h, ?_⟩
  ext c
  exact hf c

lemma curve_base_change (ψ : K) : Algebra.adjoin R {ψ} ≤ exists_seq_lift_with_algebraic_extension R ψ := by
  intro x hx
  show IsIntegral (Algebra.adjoin R {ψ}) x
  exact isIntegral_algebraMap (x := (⟨x, hx⟩ : Algebra.adjoin R {ψ}))

lemma mem_generated_field (ψ : K) : ψ ∈ exists_seq_lift_with_algebraic_extension R ψ := curve_base_change ψ (Algebra.subset_adjoin rfl)


lemma spec_chart_factorization {X : Scheme.{0}} (t : X ⟶ Spec (.of R)) (ψ : K)
    (c : Spec (.of (exists_seq_lift_with_algebraic_extension R ψ)) ⟶ X) (hc : c ≫ t = spec (algebraMap R (exists_seq_lift_with_algebraic_extension R ψ)))
    (S : ValuativeCommSq t) (χ : exists_seq_lift_with_algebraic_extension R ψ →+* S.K) (hi : S.i₁ = spec χ ≫ c)
    (hψ : ∃ v : S.R, algebraMap S.R S.K v = χ ⟨ψ, mem_generated_field ψ⟩) : S.commSq.HasLift := by
  set σ : R →+* S.R := (Spec.preimage S.i₂).hom with h_arg_14565
  have hσ : S.i₂ = spec σ := by simp [spec, σ]
  have hR : χ.comp (algebraMap R (exists_seq_lift_with_algebraic_extension R ψ)) = (algebraMap S.R S.K).comp σ := by
    apply spec_injective
    rw [← spec_map_comp_assoc, ← spec_map_comp_assoc, ← hc, ← Category.assoc, ← hi, ← hσ]
    exact S.commSq.w
  have hinj : Function.Injective (algebraMap S.R S.K) := IsFractionRing.injective S.R S.K
  have hT : ∀ y (hy : y ∈ Algebra.adjoin R {ψ}),
      ∃ v, algebraMap S.R S.K v = χ ⟨y, curve_base_change ψ hy⟩ := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      exact hψ
    | algebraMap r =>
      exact ⟨σ r, (congrArg (fun g => g r) hR).symm⟩
    | add x y hx hy ihx ihy =>
      obtain ⟨v, wed_100⟩ := ihx
      obtain ⟨w, hw⟩ := ihy
      refine ⟨v + w, ?_⟩
      rw [map_add, wed_100, hw, ← map_add]
      rfl
    | mul x y hx hy ihx ihy =>
      obtain ⟨v, wed_100⟩ := ihx
      obtain ⟨w, hw⟩ := ihy
      refine ⟨v * w, ?_⟩
      rw [map_mul, wed_100, hw, ← map_mul]
      rfl
  let complex_coordinate_transform_1 : Algebra.adjoin R {ψ} →+* exists_seq_lift_with_algebraic_extension R ψ :=
    (Subalgebra.inclusion (curve_base_change ψ)).toRingHom
  obtain ⟨τ, hτ⟩ := exists_lift_of_range_subset (algebraMap S.R S.K) hinj (χ.comp complex_coordinate_transform_1) (fun y => hT y.1 y.2)
  have hA : ∀ x : exists_seq_lift_with_algebraic_extension R ψ, ∃ v, algebraMap S.R S.K v = χ x := by
    intro x
    obtain ⟨q, hq, h_loc_6467⟩ := (x.2 : IsIntegral (Algebra.adjoin R {ψ}) (x : K))
    have h0 : q.eval₂ complex_coordinate_transform_1 x = 0 := by
      apply Subtype.val_injective
      have := Polynomial.hom_eval₂ q complex_coordinate_transform_1 (exists_seq_lift_with_algebraic_extension R ψ).val.toRingHom x
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_val] at this
      rw [this]
      exact h_loc_6467
    have hint : IsIntegral S.R (χ x) := by
      refine ⟨q.map τ, hq.map τ, ?_⟩
      rw [Polynomial.eval₂_map, hτ, ← Polynomial.hom_eval₂, h0, map_zero]
    exact (IsIntegrallyClosed.isIntegral_iff.mp hint)
  obtain ⟨ρ, hρ⟩ := exists_lift_of_range_subset (algebraMap S.R S.K) hinj χ hA
  refine ⟨⟨{ l := spec ρ ≫ c, fac_left := ?_, fac_right := ?_ }⟩⟩
  · change spec (algebraMap S.R S.K) ≫ spec ρ ≫ c = S.i₁
    rw [← Category.assoc, spec_map_comp_assoc, hρ, hi]
  · rw [Category.assoc, hc, spec_map_comp_assoc, hσ]
    congr 1
    apply RingHom.ext
    intro r
    apply hinj
    have := congrArg (fun g => g r) hR
    simp only [RingHom.comp_apply] at this ⊢
    rw [← this, ← hρ]
    rfl

lemma spec_inclusion_naturality {X : Scheme.{0}} {A B D : Subalgebra R K} (hA : A ≤ D) (hB : B ≤ D)
    (coeff_add_2 : Spec (.of A) ⟶ X) (valuation_det_le_of_span : Spec (.of B) ⟶ X)
    (w : spec (Subalgebra.inclusion hA).toRingHom ≫ coeff_add_2 =
      spec (Subalgebra.inclusion hB).toRingHom ≫ valuation_det_le_of_span)
    (ψ ψ' : K) (hψ : ψ ∈ A) (hψ' : ψ' ∈ B) (hpp : ψ * ψ' = 1)
    (hD : ∀ f, f ∈ D ↔ ∃ n : ℕ, ψ ^ n * f ∈ A)
    {L : Type} [Field L] (χ : A →+* L) (hχ : χ ⟨ψ, hψ⟩ ≠ 0) (i : Spec (.of L) ⟶ X)
    (hi : i = spec χ ≫ coeff_add_2) :
    ∃ χ' : B →+* L, i = spec χ' ≫ valuation_det_le_of_span ∧ χ' ⟨ψ', hψ'⟩ * χ ⟨ψ, hψ⟩ = 1 := by
  let : Algebra A D := (Subalgebra.inclusion hA).toRingHom.toAlgebra
  have hunit : IsUnit (algebraMap A D ⟨ψ, hψ⟩) :=
    isUnit_iff_exists_inv.mpr ⟨⟨ψ', hB hψ'⟩, Subtype.ext hpp⟩
  have hloc : IsLocalization (Submonoid.powers (⟨ψ, hψ⟩ : A)) D := by
    rw [isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, n, rfl⟩
      rw [map_pow]
      exact hunit.pow n
    · intro z
      obtain ⟨n, hn⟩ := (hD z).mp z.2
      refine ⟨(⟨ψ ^ n * z, hn⟩, ⟨⟨ψ, hψ⟩ ^ n, n, rfl⟩), ?_⟩
      apply Subtype.ext
      change (z : K) * (ψ ^ n) = ψ ^ n * z
      ring
    · intro x y hxy
      exact ⟨1, by rw [Subalgebra.inclusion_injective hA hxy]⟩
  have hg : ∀ y : Submonoid.powers (⟨ψ, hψ⟩ : A), IsUnit (χ y) := by
    rintro ⟨y, n, rfl⟩
    rw [map_pow]
    exact (isUnit_iff_ne_zero.mpr hχ).pow n
  let η : D →+* L := IsLocalization.lift hg
  have hη : η.comp (algebraMap A D) = χ := IsLocalization.lift_comp hg
  refine ⟨η.comp (Subalgebra.inclusion hB).toRingHom, ?_, ?_⟩
  · rw [hi, ← spec_map_comp_assoc, Category.assoc, ← w, ← Category.assoc, spec_map_comp_assoc]
    congr 2
    exact hη.symm
  · have h1 :
        (Subalgebra.inclusion hB).toRingHom ⟨ψ', hψ'⟩ * algebraMap A D ⟨ψ, hψ⟩ = 1 :=
      Subtype.ext (by rw [mul_comm]; exact hpp)
    rw [← hη, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, h1, map_one]

lemma reciprocal_chart_comparison {X : Scheme.{0}} (t : X ⟶ Spec (.of R)) (ψ ψ' : K) (hpp : ψ * ψ' = 1)
    (c : Spec (.of (exists_seq_lift_with_algebraic_extension R ψ)) ⟶ X) (c' : Spec (.of (exists_seq_lift_with_algebraic_extension R ψ')) ⟶ X)
    [IsOpenImmersion c]
    (hc : c ≫ t = spec (algebraMap R (exists_seq_lift_with_algebraic_extension R ψ)))
    (hc' : c' ≫ t = spec (algebraMap R (exists_seq_lift_with_algebraic_extension R ψ')))
    {D : Subalgebra R K} (hA : exists_seq_lift_with_algebraic_extension R ψ ≤ D) (hB : exists_seq_lift_with_algebraic_extension R ψ' ≤ D)
    (w : spec (Subalgebra.inclusion hA).toRingHom ≫ c =
      spec (Subalgebra.inclusion hB).toRingHom ≫ c')
    (hD : ∀ f, f ∈ D ↔ ∃ n : ℕ, ψ ^ n * f ∈ exists_seq_lift_with_algebraic_extension R ψ)
    (S : ValuativeCommSq t) (hS : S.i₁ default ∈ Set.range c) : S.commSq.HasLift := by
  have hsub : Set.range S.i₁ ⊆ Set.range c := by
    rintro _ ⟨y, rfl⟩
    rwa [Subsingleton.elim y default]
  set f := IsOpenImmersion.lift c S.i₁ hsub with hf
  set χ := (Spec.preimage f).hom with hχ
  have hi : S.i₁ = spec χ ≫ c := by
    rw [← IsOpenImmersion.lift_fac c S.i₁ hsub, ← hf]
    simp [spec, χ]
  by_cases wed_100 : ∃ v : S.R, algebraMap S.R S.K v = χ ⟨ψ, mem_generated_field ψ⟩
  · exact spec_chart_factorization t ψ c hc S χ hi wed_100
  · have eva_108 : χ ⟨ψ, mem_generated_field ψ⟩ ≠ 0 := fun h0 => wed_100 ⟨0, by rw [map_zero, h0]⟩
    obtain ⟨χ', hi', h1⟩ :=
      spec_inclusion_naturality hA hB c c' w ψ ψ' (mem_generated_field ψ) (mem_generated_field ψ') hpp hD χ eva_108 S.i₁ hi
    refine spec_chart_factorization t ψ' c' hc' S χ' hi' ?_
    rcases ValuationRing.isInteger_or_isInteger S.R (χ ⟨ψ, mem_generated_field ψ⟩) with h | h
    · obtain ⟨v, hv'⟩ := h
      exact absurd ⟨v, hv'⟩ wed_100
    · obtain ⟨v, hv'⟩ := h
      refine ⟨v, ?_⟩
      rw [hv']
      exact (eq_inv_of_mul_eq_one_left h1).symm

end reciprocal_chart_properness_and_smoothness

open CategoryTheory AlgebraicGeometry

theorem valued_field_geometry_criterion : field_extension_condition_33 := by
  intro h_arg_13599 h_loc_3615 R K _ _ _ φ G hφ
  have := G.first_chart_condition
  have := G.second_chart_condition
  let 𝒰 : G.X.OpenCover := Scheme.Cover.mkOfCovers Bool
    (fun i => cond i (Spec (.of (exists_seq_lift_with_algebraic_extension R φ))) (Spec (.of (exists_seq_lift_with_algebraic_extension R φ⁻¹))))
    (fun i => match i with
      | true => G.a
      | false => G.b)
    (by
      intro x
      have hx : x ∈ Set.range G.a ∪ Set.range G.b := by rw [G.cover]; trivial
      rcases hx with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact ⟨true, y, hy⟩
      · exact ⟨false, y, hy⟩)
    (by intro i; cases i <;> assumption)
  have hmem : φ ∈ ({φ, φ⁻¹} : Set K) := Set.mem_insert _ _
  have h_loc_11548 : φ⁻¹ ∈ ({φ, φ⁻¹} : Set K) := Set.mem_insert_of_mem _ rfl
  have : IsZariskiLocalAtSource @Smooth.{0} := HasRingHomProperty.instIsZariskiLocalAtSource
  have : IsZariskiLocalAtSource @LocallyOfFiniteType.{0} :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  refine ⟨fun hfin => ?_, fun eval2_smul_of_is_homogeneous => ?_⟩
  · have hft : ∀ ψ : K,
        Module.Finite (Algebra.adjoin R {ψ}) (integralClosure (Algebra.adjoin R {ψ}) K) →
          RingHom.FiniteType (algebraMap R (exists_seq_lift_with_algebraic_extension R ψ)) := by
      intro ψ h
      have h1 : RingHom.FiniteType (algebraMap R (Algebra.adjoin R {ψ})) :=
        RingHom.finiteType_algebraMap.mpr
          (Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton ψ))
      have h2 : RingHom.FiniteType
          (algebraMap (Algebra.adjoin R {ψ}) (integralClosure (Algebra.adjoin R {ψ}) K)) :=
        RingHom.finiteType_algebraMap.mpr inferInstance
      exact h2.comp h1
    have hsep := h_loc_3615 R K φ G
    have h_finite_134 : LocallyOfFiniteType G.t := by
      refine IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType) 𝒰 (fun i => ?_)
      cases i
      · change LocallyOfFiniteType (G.b ≫ G.t)
        rw [G.inr_desc_1, spec]
        exact HasRingHomProperty.Spec_iff.mpr (hft _ (hfin _ h_loc_11548))
      · change LocallyOfFiniteType (G.a ≫ G.t)
        rw [G.reduced_period_matrix_estimate, spec]
        exact HasRingHomProperty.Spec_iff.mpr (hft _ (hfin _ hmem))
    have h_loc_9134 : CompactSpace G.X := by
      refine ⟨?_⟩
      rw [← G.cover]
      exact (isCompact_range G.a.continuous).union (isCompact_range G.b.continuous)
    have hqc : QuasiCompact G.t :=  inferInstance
    have huc : UniversallyClosed G.t := by
      refine UniversallyClosed.of_valuativeCriterion G.t (fun S => ?_)
      have hA := (h_arg_13599 R K φ hφ).1
      have hB := (h_arg_13599 R K φ⁻¹ (inv_ne_zero hφ)).1
      rw [inv_inv, sup_comm] at hB
      have hx : S.i₁ default ∈ Set.range G.a ∪ Set.range G.b := by rw [G.cover]; trivial
      rcases hx with h | h
      · exact reciprocal_chart_properness_and_smoothness.reciprocal_chart_comparison G.t φ φ⁻¹ (mul_inv_cancel₀ hφ) G.a G.b G.reduced_period_matrix_estimate G.inr_desc_1
          le_sup_left le_sup_right G.meet.w hA S h
      · exact reciprocal_chart_properness_and_smoothness.reciprocal_chart_comparison G.t φ⁻¹ φ (inv_mul_cancel₀ hφ) G.b G.a G.inr_desc_1 G.reduced_period_matrix_estimate
          le_sup_right le_sup_left G.meet.w.symm hB S h
    exact { toIsSeparated := hsep, toUniversallyClosed := huc, toLocallyOfFiniteType := h_finite_134 }
  · refine IsZariskiLocalAtSource.of_openCover (P := @Smooth) 𝒰 (fun i => ?_)
    cases i
    · change Smooth (G.b ≫ G.t)
      rw [G.inr_desc_1, spec]
      exact HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr (eval2_smul_of_is_homogeneous _ h_loc_11548))
    · change Smooth (G.a ≫ G.t)
      rw [G.reduced_period_matrix_estimate, spec]
      exact HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr (eval2_smul_of_is_homogeneous _ hmem))

end w_arith.SmoothCurve_1
