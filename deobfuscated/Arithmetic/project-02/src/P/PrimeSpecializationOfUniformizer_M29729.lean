import P.SlopeComparisonHypotheses_M58392

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace ideal_valuation_field_condition

open IsLocalRing

theorem exists_annihilator_outside_prime_of_unramified {k R : Type} [Field k] [CommRing R] [Algebra k R] [Algebra.FiniteType k R]
    [Algebra.FormallyUnramified k R] (Q : Ideal R) [Q.IsPrime] {x : R} (hx : x ∈ Q) :
    ∃ t ∉ Q, t * x = 0 := by
  have := Algebra.FormallyUnramified.finite_of_free k (Localization.AtPrime Q)
  have hF : IsField (Localization.AtPrime Q) :=
    have := IsArtinianRing.of_finite k (Localization.AtPrime Q)
    have := Algebra.FormallyUnramified.isReduced_of_field k (Localization.AtPrime Q)
    IsArtinianRing.isField_of_isReduced_of_isLocalRing _
  have h0 : algebraMap R (Localization.AtPrime Q) x = 0 := by
    have hm : algebraMap R (Localization.AtPrime Q) x ∈
        maximalIdeal (Localization.AtPrime Q) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal]; exact Ideal.mem_map_of_mem _ hx
    rw [isField_iff_maximalIdeal_eq.mp hF] at hm
    simpa using hm
  obtain ⟨⟨m, hm⟩, hm'⟩ := (IsLocalization.map_eq_zero_iff Q.primeCompl _ _).mp h0
  exact ⟨m, hm, hm'⟩

theorem map_coefficients_of_algebra_compatibility {O B : Type} [CommRing O] [IsLocalRing O] [CommRing B] [Algebra O B]
    [Algebra.FiniteType O B] (J : Ideal B) [Algebra.FormallyUnramified O (B ⧸ J)]
    (Q : Ideal B) [Q.IsPrime] {x : B} (hx : x ∈ Q) :
    ∃ t ∉ Q, t * x ∈ J ⊔ (maximalIdeal O).map (algebraMap O B) := by
  by_cases hI : J ⊔ (maximalIdeal O).map (algebraMap O B) ≤ Q
  · let _ : Field (O ⧸ maximalIdeal O) := Ideal.Quotient.field _
    let S := B ⧸ J
    let R := S ⧸ (maximalIdeal O).map (algebraMap O S)
    let φ : B →+* R := (Ideal.Quotient.mk _).comp (Ideal.Quotient.mk J)
    have hφ : Function.Surjective φ :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    have exists_det_difference_representation : ∀ y, φ y = 0 ↔ y ∈ J ⊔ (maximalIdeal O).map (algebraMap O B) := by
      intro y
      show Ideal.Quotient.mk _ (Ideal.Quotient.mk J y) = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have : (maximalIdeal O).map (algebraMap O S) =
          ((maximalIdeal O).map (algebraMap O B)).map (Ideal.Quotient.mk J) := by
        rw [Ideal.map_map]; rfl
      rw [this, Ideal.mem_quotient_iff_mem_sup, sup_comm]
    have hk : RingHom.ker φ ≤ Q := fun y hy => hI ((exists_det_difference_representation y).mp hy)
    have : (Q.map φ).IsPrime := Ideal.map_isPrime_of_surjective hφ hk
    have : Algebra.FiniteType O R := Algebra.FiniteType.of_surjective
      ((Ideal.Quotient.mkₐ O _).comp (Ideal.Quotient.mkₐ O J))
      ((Ideal.Quotient.mkₐ_surjective O _).comp (Ideal.Quotient.mkₐ_surjective O J))
    have : Algebra.FiniteType (O ⧸ maximalIdeal O) R :=
      Algebra.FiniteType.of_restrictScalars_finiteType O _ R
    obtain ⟨t', ht', h0⟩ := exists_annihilator_outside_prime_of_unramified (k := O ⧸ maximalIdeal O) (Q.map φ)
      (Ideal.mem_map_of_mem φ hx)
    obtain ⟨t, rfl⟩ := hφ t'
    refine ⟨t, fun h => ht' (Ideal.mem_map_of_mem φ h), (exists_det_difference_representation _).mp ?_⟩
    rw [map_mul, h0]
  · obtain ⟨t, h_mem_796, h_loc_8926⟩ := Set.not_subset.mp hI
    exact ⟨t, h_loc_8926, Ideal.mul_mem_right x _ h_mem_796⟩

theorem valuation_eq_one_of_mem_inv {K : Type} [Field K] {P : ValuationSubring K} {x : K} (hx : x ≠ 0) (h1 : x ∈ P)
    (h2 : x⁻¹ ∈ P) : P.valuation x = 1 := by
  have a1 := (P.valuation_le_one_iff x).mpr h1
  have a2 := (P.valuation_le_one_iff x⁻¹).mpr h2
  refine le_antisymm a1 (not_lt.mp fun h => ?_)
  have e : P.valuation x * P.valuation x⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  have h3 : P.valuation x * P.valuation x⁻¹ ≤ P.valuation x :=
    mul_le_of_le_one_right zero_le a2
  rw [e] at h3
  exact absurd h (not_lt.mpr h3)

theorem mul_generator_pow {K : Type} [Field K] {P : ValuationSubring K} {x y : K} (hx : x ∈ P)
    (hy : P.valuation y < 1) : P.valuation (x * y) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ((P.valuation_le_one_iff x).mpr hx)) hy

theorem valuation_base_eq_one (M : ProjectiveImageCriterion) {P : ValuationSubring M.K} (hP : Over M.F P) {e : M.O} (he : e ≠ 0) :
    P.valuation (algebraMap M.O M.K e) = 1 := by
  have lie_bracket_eq_zero_of_ne : algebraMap M.O M.F e ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).mpr he
  rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
  refine valuation_eq_one_of_mem_inv ((map_ne_zero_iff _ (algebraMap M.F M.K).injective).mpr lie_bracket_eq_zero_of_ne) (hP _) ?_
  rw [← map_inv₀]; exact hP _

def center_ideal {M : ProjectiveImageCriterion} (P : ValuationSubring M.K) (A : Subalgebra M.O M.K)
    (h_loc_6647 : (A : Set M.K) ⊆ P) : Ideal A where
  carrier := {x | P.valuation x.1 < 1}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    show P.valuation (x.1 + y.1) < 1
    exact lt_of_le_of_lt (P.valuation.map_add _ _) (max_lt hx hy)
  smul_mem' c x hx := by
    show P.valuation (c.1 * x.1) < 1
    exact mul_generator_pow (h_loc_6647 c.2) hx

def valuation_ideal_comap {M : ProjectiveImageCriterion} {Γ : DifferentialMatrixModel M} {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K}
    (hA : CompatibleValuedDerivations Γ Q A) (B : Subalgebra M.O M.K) (hBA : B ≤ A) : Ideal B where
  carrier := {x | Q.valuation (Γ.ρ ⟨x.1, hA.le (hBA x.2)⟩) < 1}
  zero_mem' := by
    show Q.valuation (Γ.ρ 0) < 1
    simp
  add_mem' {x y} hx hy := by
    show Q.valuation (Γ.ρ (⟨x.1, hA.le (hBA x.2)⟩ + ⟨y.1, hA.le (hBA y.2)⟩)) < 1
    rw [map_add]
    exact lt_of_le_of_lt (Q.valuation.map_add _ _) (max_lt hx hy)
  smul_mem' c x hx := by
    show Q.valuation (Γ.ρ (⟨c.1, hA.le (hBA c.2)⟩ * ⟨x.1, hA.le (hBA x.2)⟩)) < 1
    rw [map_mul]
    have : Γ.ρ ⟨c.1, hA.le (hBA c.2)⟩ ∈ (Q : Set Γ.L) := by
      rw [← hA.image]; exact ⟨_, hBA c.2, rfl⟩
    exact mul_generator_pow this hx

theorem valuation_image_le_one {M : ProjectiveImageCriterion} {Γ : DifferentialMatrixModel M} {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K}
    (hA : CompatibleValuedDerivations Γ Q A) (f : Γ.V) (hf : f.1 ∈ A) : Q.valuation (Γ.ρ f) ≤ 1 := by
  have : Γ.ρ f ∈ (Q : Set Γ.L) := by rw [← hA.image]; exact ⟨f, hf, rfl⟩
  exact (Q.valuation_le_one_iff _).mpr this

instance contracted_ideal_prime {M : ProjectiveImageCriterion} {Γ : DifferentialMatrixModel M} {Q : ValuationSubring Γ.L}
    {A : Subalgebra M.O M.K} (hA : CompatibleValuedDerivations Γ Q A) (B : Subalgebra M.O M.K) (hBA : B ≤ A) :
    (valuation_ideal_comap hA B hBA).IsPrime where
  ne_top' h := by
    have : (1 : B) ∈ valuation_ideal_comap hA B hBA := h ▸ Submodule.mem_top
    change Q.valuation (Γ.ρ 1) < 1 at this
    simp at this
  mem_or_mem' {x y} h := by
    change Q.valuation (Γ.ρ (⟨x.1, hA.le (hBA x.2)⟩ * ⟨y.1, hA.le (hBA y.2)⟩)) < 1 at h
    rw [map_mul, map_mul] at h
    by_contra hc
    push Not at hc
    have hx := le_antisymm (valuation_image_le_one hA _ (hBA x.2)) (not_lt.mp hc.1)
    have hy := le_antisymm (valuation_image_le_one hA _ (hBA y.2)) (not_lt.mp hc.2)
    change Q.valuation (Γ.ρ ⟨x.1, _⟩) = 1 at hx
    change Q.valuation (Γ.ρ ⟨y.1, _⟩) = 1 at hy
    rw [hx, hy, one_mul] at h
    exact lt_irrefl _ h

theorem polynomial_filter_embedding_condition {M : ProjectiveImageCriterion} {Γ : DifferentialMatrixModel M} {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K}
    (hA : CompatibleValuedDerivations Γ Q A) (f : Γ.V) (hf : f.1 ∈ A) : Γ.ρ f ∈ Q := by
  have : Γ.ρ f ∈ (Q : Set Γ.L) := by rw [← hA.image]; exact ⟨f, hf, rfl⟩
  exact this

theorem saturated_cancel_polynomial_smul (M : ProjectiveImageCriterion) {P : ValuationSubring M.K} (hP : Over M.F P) {e : M.O} (he : e ≠ 0)
    {x : M.K} (hx : e • x ∈ P) : x ∈ P := by
  have lie_bracket_eq_zero_of_ne : algebraMap M.O M.F e ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).mpr he
  have h1 : (algebraMap M.O M.K e)⁻¹ ∈ P := by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K, ← map_inv₀]; exact hP _
  have h2 : algebraMap M.O M.K e ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (map_ne_zero_iff _ (algebraMap M.F M.K).injective).mpr lie_bracket_eq_zero_of_ne
  have : x = (algebraMap M.O M.K e)⁻¹ * (e • x) := by
    rw [Algebra.smul_def, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  rw [this]; exact P.mul_mem _ _ h1 hx

theorem exists_linear_independent_coeff_expansion (b : SlopeComparisonHypotheses) {M : ProjectiveImageCriterion} {Γ : DifferentialMatrixModel M} {Q : ValuationSubring Γ.L}
    {A : Subalgebra M.O M.K} (hA : CompatibleValuedDerivations Γ Q A) {c : Subalgebra M.O M.K × M.K}
    (hc : c ∈ M.exists_curve_derivation_bound) (h_loc_24499 : c.1 ≤ A)
    (hloc : ∀ f ∈ A, ∃ s ∈ c.1, s ≠ 0 ∧ s⁻¹ ∈ A ∧ s * f ∈ c.1)
    (J : Ideal c.1) (h_loc_3793 : Algebra.FormallyUnramified M.O (c.1 ⧸ J)) {ϖ : M.O}
    (hm : maximalIdeal M.O = Ideal.span {ϖ}) (f : Γ.V) (hfA : f.1 ∈ A)
    (hf : Q.valuation (Γ.ρ f) < 1) :
    ∃ a ∈ A, ∃ u ∈ A, ∃ j ∈ J, f.1 = ϖ • a + u * (j : M.K) := by
  have hft : Algebra.FiniteType M.O c.1 :=
    (b.integrality_condition_9 M.O M.K c.1 c.2 (M.atlas.exists_chart_for_parameter_fiber c hc)).2.2.1
  obtain ⟨s, hs, hs0, h_mem_1493, finite_place_sum_of_projective_image⟩ := hloc f.1 hfA
  have hx : (⟨s * f.1, finite_place_sum_of_projective_image⟩ : c.1) ∈ valuation_ideal_comap hA c.1 h_loc_24499 := by
    show Q.valuation (Γ.ρ ⟨s * f.1, hA.le (h_loc_24499 finite_place_sum_of_projective_image)⟩) < 1
    have : (⟨s * f.1, hA.le (h_loc_24499 finite_place_sum_of_projective_image)⟩ : Γ.V) = ⟨s, hA.le (h_loc_24499 hs)⟩ * f := rfl
    rw [this, map_mul]
    exact mul_generator_pow (polynomial_filter_embedding_condition hA _ (h_loc_24499 hs)) hf
  obtain ⟨t, h_loc_8926, htx⟩ := map_coefficients_of_algebra_compatibility (O := M.O) J (valuation_ideal_comap hA c.1 h_loc_24499) hx
  rw [hm, Ideal.map_span, Set.image_singleton, Submodule.mem_sup] at htx
  obtain ⟨y, hy, z, hz, hyz⟩ := htx
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have mem_base_of_mem_dvr_localizations : Q.valuation (Γ.ρ ⟨t.1, hA.le (h_loc_24499 t.2)⟩) = 1 :=
    le_antisymm (valuation_image_le_one hA _ (h_loc_24499 t.2)) (not_lt.mp h_loc_8926)
  have h_loc_3363 : t.1⁻¹ ∈ A := hA.unit _ (h_loc_24499 t.2) mem_base_of_mem_dvr_localizations
  have exc_101 : t.1 ≠ 0 := by
    intro h
    have : (⟨t.1, hA.le (h_loc_24499 t.2)⟩ : Γ.V) = 0 := Subtype.ext h
    rw [this, map_zero, map_zero] at mem_base_of_mem_dvr_localizations
    exact zero_ne_one mem_base_of_mem_dvr_localizations
  refine ⟨(t.1⁻¹ * s⁻¹) * a.1, A.mul_mem (A.mul_mem h_loc_3363 h_mem_1493) (h_loc_24499 a.2), t.1⁻¹ * s⁻¹,
    A.mul_mem h_loc_3363 h_mem_1493, y, hy, ?_⟩
  have e := congrArg Subtype.val hyz
  simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Subalgebra.coe_algebraMap] at e
  rw [Algebra.smul_def]
  field_simp
  linear_combination -e

theorem prime_specialization_of_uniformizer (b : SlopeComparisonHypotheses) : local_absolute_value_condition_8 := by
  intro M Γ Q A T hA hT h_loc_6248 P hP h_loc_6647
  obtain ⟨c, hc, h_loc_24499, hloc⟩ := hA.exists_chart_for_parameter_fiber
  obtain ⟨J, blo_104, h_loc_3793⟩ := hT c hc
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have hm := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ
  have h_ne_zero_1094 : ϖ ≠ 0 := hϖ.ne_zero
  have hJP : ∀ P' ∈ T, (A : Set M.K) ⊆ P' → ∀ j ∈ J, P'.valuation (j : M.K) < 1 :=
    fun P' hP' h_arg_689 j hj => blo_104 j hj P' hP' (fun x hx => h_arg_689 (h_loc_24499 hx))
  have h_mem_2195 : ∀ P₁ ∈ T, ∀ h_arg_8603 : (A : Set M.K) ⊆ P₁,
      center_ideal P₁ A h_arg_8603 ≤ J.map (Subalgebra.inclusion h_loc_24499) := by
    intro P₁ hP₁ h_arg_8603
    have h_loc_7548 : IsNoetherianRing A := hA.noetherian
    refine Submodule.le_of_le_smul_of_le_jacobson_bot
      (I := Ideal.span {algebraMap M.O A ϖ}) (IsNoetherian.noetherian _) ?_ ?_
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_jacobson_bot]
      intro y
      set z : A := algebraMap M.O A ϖ * y + 1
      have hz : (⟨z.1, hA.le z.2⟩ : Γ.V) = ⟨algebraMap M.O M.K ϖ, Γ.base ϖ⟩ *
          ⟨y.1, hA.le y.2⟩ + 1 := rfl
      have hres : residue M.O ϖ = 0 :=
        (IsLocalRing.residue_eq_zero_iff ϖ).mpr (hm ▸ Ideal.mem_span_singleton_self ϖ)
      have hρ : Γ.ρ ⟨z.1, hA.le z.2⟩ = 1 := by
        rw [hz, map_add, map_mul, Γ.const, hres, map_zero, zero_mul, zero_add, map_one]
      have wed_100 : Q.valuation (Γ.ρ ⟨z.1, hA.le z.2⟩) = 1 := by rw [hρ, map_one]
      have hinv : z.1⁻¹ ∈ A := hA.unit _ z.2 wed_100
      have h_loc_8439 : z.1 ≠ 0 := by
        intro h
        have : (⟨z.1, hA.le z.2⟩ : Γ.V) = 0 := Subtype.ext h
        rw [this, map_zero] at hρ
        exact zero_ne_one hρ
      exact (Units.mkOfMulEqOne z ⟨z.1⁻¹, hinv⟩ (Subtype.ext (mul_inv_cancel₀ h_loc_8439))).isUnit
    · intro x hx
      have hx' : P₁.valuation x.1 < 1 := hx
      have hxQ : Q.valuation (Γ.ρ ⟨x.1, hA.le x.2⟩) < 1 := by
        refine lt_of_le_of_ne (valuation_image_le_one hA _ x.2) fun h1 => ?_
        have hinv : x.1⁻¹ ∈ A := hA.unit _ x.2 h1
        have hx0 : x.1 ≠ 0 := by
          intro h
          have : (⟨x.1, hA.le x.2⟩ : Γ.V) = 0 := Subtype.ext h
          rw [this, map_zero, map_zero] at h1
          exact zero_ne_one h1
        rw [valuation_eq_one_of_mem_inv hx0 (h_arg_8603 x.2) (h_arg_8603 hinv)] at hx'
        exact lt_irrefl _ hx'
      obtain ⟨a, ha, u, hu, j, hj, he⟩ :=
        exists_linear_independent_coeff_expansion b hA hc h_loc_24499 hloc J h_loc_3793 hm ⟨x.1, hA.le x.2⟩ x.2 hxQ
      have hva : P₁.valuation a < 1 := by
        have h1 : ϖ • a = x.1 - u * (j : M.K) := by
          change x.1 = _ at he
          rw [he, add_sub_cancel_right]
        have h2 : P₁.valuation (ϖ • a) < 1 := by
          rw [h1]
          exact lt_of_le_of_lt (P₁.valuation.map_sub _ _)
            (max_lt hx' (mul_generator_pow (h_arg_8603 hu) (hJP P₁ hP₁ h_arg_8603 j hj)))
        rwa [Algebra.smul_def, map_mul, valuation_base_eq_one M (h_loc_6248 P₁ hP₁).1 h_ne_zero_1094, one_mul] at h2
      have hxe : x = (⟨u, hu⟩ : A) * Subalgebra.inclusion h_loc_24499 j +
          algebraMap M.O A ϖ • (⟨a, ha⟩ : A) := by
        apply Subtype.ext
        change x.1 = _ at he
        rw [he]
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul, smul_eq_mul, Subalgebra.coe_algebraMap,
          Subalgebra.coe_inclusion, Algebra.smul_def]
        ring
      rw [hxe]
      exact Submodule.add_mem_sup (Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hj))
        (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _)
          (show P₁.valuation a < 1 from hva))
  have h_loc_19963 : ∀ P₁ ∈ T, (A : Set M.K) ⊆ P₁ → ∀ P₂ ∈ T, (A : Set M.K) ⊆ P₂ →
      ∀ x ∈ A, P₁.valuation x < 1 → P₂.valuation x < 1 := by
    intro P₁ hP₁ h_arg_8603 P₂ hP₂ h_arg_1933 x hx hx1
    have h := h_mem_2195 P₁ hP₁ h_arg_8603 (show (⟨x, hx⟩ : A) ∈ center_ideal P₁ A h_arg_8603 from hx1)
    have hle : J.map (Subalgebra.inclusion h_loc_24499) ≤ center_ideal P₂ A h_arg_1933 :=
      Ideal.map_le_iff_le_comap.mpr fun j hj => hJP P₂ hP₂ h_arg_1933 j hj
    exact hle h
  have hle : ∀ P₁ ∈ T, (A : Set M.K) ⊆ P₁ → ∀ P₂ ∈ T, (A : Set M.K) ⊆ P₂ → P₁ ≤ P₂ := by
    intro P₁ hP₁ h_arg_8603 P₂ hP₂ h_arg_1933 f hf
    obtain ⟨h_loc_19655, -, hAF⟩ := b.algebra_condition_4 M c hc
    have hsub : ((Algebra.adjoin M.F (c.1 : Set M.K)).toSubring : Set M.K) ⊆ P₁ := by
      intro x hx
      obtain ⟨e, he0, hex⟩ := (hAF x).mp hx
      exact saturated_cancel_polynomial_smul M (h_loc_6248 P₁ hP₁).1 he0 (h_arg_8603 (h_loc_24499 hex))
    obtain ⟨s, hs, hs1, finite_place_sum_of_projective_image⟩ := ((b.dedekind_condition_7 M.K (Algebra.adjoin M.F (c.1 : Set M.K)).toSubring
      h_loc_19655.is_dedekind_domain h_loc_19655.fraction).2.2 P₁ hsub).1 f hf
    obtain ⟨e, he0, uniform_points_of_dehomogenization⟩ := (hAF s).mp hs
    obtain ⟨e', h_loc_13553, h_mem_269⟩ := (hAF (s * f)).mp finite_place_sum_of_projective_image
    have hu : e' • e • s ∈ c.1 := c.1.smul_mem uniform_points_of_dehomogenization e'
    have hw : e • e' • (s * f) ∈ c.1 := c.1.smul_mem h_mem_269 e
    have hu1 : P₁.valuation (e' • e • s) = 1 := by
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, valuation_base_eq_one M (h_loc_6248 P₁ hP₁).1 h_loc_13553,
        valuation_base_eq_one M (h_loc_6248 P₁ hP₁).1 he0, hs1, one_mul, one_mul]
    have hu2 : P₂.valuation (e' • e • s) = 1 := by
      refine le_antisymm ((P₂.valuation_le_one_iff _).mpr (h_arg_1933 (h_loc_24499 hu))) (not_lt.mp fun h => ?_)
      have := h_loc_19963 P₂ hP₂ h_arg_1933 P₁ hP₁ h_arg_8603 _ (h_loc_24499 hu) h
      rw [hu1] at this
      exact lt_irrefl _ this
    have hu0 : e' • e • s ≠ 0 := by
      intro h; rw [h, map_zero] at hu2; exact zero_ne_one hu2
    have hinv : (e' • e • s)⁻¹ ∈ P₂ := by
      refine (P₂.valuation_le_one_iff _).mp ?_
      rw [map_inv₀, hu2, inv_one]
    have hfe : f = (e • e' • (s * f)) * (e' • e • s)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hu0]
      simp only [Algebra.smul_def]
      ring
    rw [hfe]
    exact P₂.mul_mem _ _ (h_arg_1933 (h_loc_24499 hw)) hinv
  refine ⟨fun P' hP' h_arg_689 => le_antisymm (hle P' hP' h_arg_689 P hP h_loc_6647) (hle P hP h_loc_6647 P' hP' h_arg_689),
    ?_⟩
  intro f hfA hf
  obtain ⟨a, ha, u, hu, j, hj, he⟩ := exists_linear_independent_coeff_expansion b hA hc h_loc_24499 hloc J h_loc_3793 hm f hfA hf
  refine ⟨ϖ, hm ▸ Ideal.mem_span_singleton_self ϖ, a, ha, ?_⟩
  rw [he, add_sub_cancel_left]
  exact mul_generator_pow (h_loc_6647 hu) (hJP P hP h_loc_6647 j hj)

end ideal_valuation_field_condition

theorem ideal_valuation_field_condition : field_generation_condition_5 := by
  intro b
  exact ideal_valuation_field_condition.prime_specialization_of_uniformizer b

end w_arith.SmoothCurve_1
