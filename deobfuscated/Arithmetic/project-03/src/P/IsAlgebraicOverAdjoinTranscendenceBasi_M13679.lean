module

public import P.PeriodMatrixFactor_M88359

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
namespace differential_product_expansion

open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem transcendence_degree_eq_one (t : K) (ht : Transcendental k t) (hfin : FiniteDimensional k⟮t⟯ K) :
    Algebra.trdeg k K = 1 := by
  have hb : IsTranscendenceBasis k (fun _ : Unit => t) := by
    refine ((algebraicIndependent_singleton_iff ()).2 ht).isTranscendenceBasis_iff_isAlgebraic.2 ?_
    rw [Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    infer_instance
  simpa using hb.cardinalMk_eq_trdeg.symm

private theorem is_algebraic_over_adjoin_transcendence_basis (trace_bound_of_entry_bounds : Algebra.trdeg k K = 1) {π : K} (hπ : Transcendental k π) :
    Algebra.IsAlgebraic k⟮π⟯ K := by
  have hb : IsTranscendenceBasis k ![π] :=
    (algebraicIndependent_iff_transcendental.mpr hπ).isTranscendenceBasis_of_trdeg_le_of_finite
      (by rw [trace_bound_of_entry_bounds]; simp)
  have halg := hb.isAlgebraic_field
  have hr : Set.range ![π] = {π} := by simp
  rw [hr] at halg
  exact halg

private theorem essentially_finite_type_adjoin (t : K) : Algebra.EssFiniteType k k⟮t⟯ := by
  have : Algebra.FiniteType k (Algebra.adjoin k ({t} : Set K)) :=
    ⟨(Subalgebra.fg_top _).2 ⟨{t}, by simp⟩⟩
  have : Algebra.EssFiniteType (Algebra.adjoin k ({t} : Set K)) k⟮t⟯ :=
    .of_isLocalization k⟮t⟯ (nonZeroDivisors _)
  exact .comp k (Algebra.adjoin k ({t} : Set K)) k⟮t⟯

private theorem curve_finite_over_parameter (hK : IsCurveFunctionField k K) {t : K} (ht : Transcendental k t) :
    FiniteDimensional k⟮t⟯ K := by
  obtain ⟨⟨t₀, ht₀, hfin⟩, -⟩ := hK
  have := is_algebraic_over_adjoin_transcendence_basis (transcendence_degree_eq_one t₀ ht₀ hfin) ht
  have := essentially_finite_type_adjoin (k := k) t₀
  have : Algebra.EssFiniteType k K := .comp k k⟮t₀⟯ K
  have : Algebra.EssFiniteType k⟮t⟯ K := .of_comp k k⟮t⟯ K
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

private def polynomial_adjoin_equiv (t : K) (ht : Transcendental k t) : k[X] ≃+* Algebra.adjoin k ({t} : Set K) :=
  RingEquiv.ofBijective
    (aeval (⟨t, Algebra.self_mem_adjoin_singleton k t⟩ : Algebra.adjoin k ({t} : Set K)))
    ⟨fun p q h => by
      apply transcendental_iff_injective.mp ht
      have := congrArg (fun x : Algebra.adjoin k ({t} : Set K) => (x : K)) h
      simpa [aeval_subalgebra_coe] using this,
     fun ⟨x, hx⟩ => by
      rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
      obtain ⟨p, rfl⟩ := hx
      exact ⟨p, Subtype.ext (by simp [aeval_subalgebra_coe])⟩⟩

end differential_product_expansion

open Polynomial IntermediateField differential_product_expansion
open scoped IntermediateField.algebraAdjoinAdjoin

theorem differential_product_formula : differential_product_expansion := by
  intro k K _ _ _ _ t m ω D s hK ht h_loc_9617 hω hs
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : FiniteDimensional k⟮t⟯ K := curve_finite_over_parameter hK ht
  have : CharZero k⟮t⟯ := charZero_of_injective_algebraMap (algebraMap k k⟮t⟯).injective
  have : IsPrincipalIdealRing (Algebra.adjoin k ({t} : Set K)) :=
    IsPrincipalIdealRing.of_surjective (polynomial_adjoin_equiv t ht) (polynomial_adjoin_equiv t ht).surjective
  have h_loc_4171 : ¬ IsField (Algebra.adjoin k ({t} : Set K)) := fun h =>
    Polynomial.not_isField k (MulEquiv.isField h (polynomial_adjoin_equiv t ht).toMulEquiv)
  have : IsDedekindDomain (integralClosure (Algebra.adjoin k ({t} : Set K)) K) :=
    integralClosure.isDedekindDomain (Algebra.adjoin k ({t} : Set K)) k⟮t⟯ K
  have : IsFractionRing (integralClosure (Algebra.adjoin k ({t} : Set K)) K) K :=
    integralClosure.isFractionRing_of_finite_extension k⟮t⟯ K
  have field_algebra_condition_4 : ∀ x : K, x ∈ integralClosure (Algebra.adjoin k ({t} : Set K)) K ↔
      IsIntegral (Algebra.adjoin k ({t} : Set K)) x := fun x => mem_integralClosure_iff _ _
  have exists_mvpolynomial_of_bivariate : ∀ q : k[X], aeval t q ∈ integralClosure (Algebra.adjoin k ({t} : Set K)) K :=
    fun q =>
    (field_algebra_condition_4 _).2 (isIntegral_algebraMap (R := Algebra.adjoin k ({t} : Set K)) (A := K)
      (x := ⟨aeval t q, aeval_mem_adjoin_singleton k t⟩))
  have h_mem_1307 : ∀ l, ω l ∈ integralClosure (Algebra.adjoin k ({t} : Set K)) K := fun l =>
    (field_algebra_condition_4 _).2 ((hω (ω l)).2 ⟨fun l' => if l' = l then 1 else 0, by simp [apply_ite]⟩)
  have h_mem_2484 : ∀ r ∈ integralClosure (Algebra.adjoin k ({t} : Set K)) K,
      ∃ c : Fin (m + 1) → k[X], r = ∑ l, aeval t (c l) * ω l := fun r hr => (hω r).1 ((field_algebra_condition_4 r).1 hr)
  obtain ⟨g, hg⟩ : ∃ g : Option (Fin (m + 1)) → K, g = fun i => i.elim 1 fun l' => D (ω l') :=
    ⟨_, rfl⟩
  set R := integralClosure (Algebra.adjoin k ({t} : Set K)) K with hR
  let N : Submodule R K := Submodule.span R (Set.range g)
  have h_loc_23942 : ∀ r ∈ R, ∀ x ∈ N, r * x ∈ N := fun r hr x hx => by
    simpa [Subalgebra.smul_def] using N.smul_mem ⟨r, hr⟩ hx
  have h_mem_710 : ∀ r ∈ R, r ∈ N := fun r hr => by
    have h1 : g none ∈ N := Submodule.subset_span ⟨none, rfl⟩
    have h2 : g none = 1 := by rw [hg]; rfl
    simpa [h2] using h_loc_23942 r hr _ h1
  have h_loc_11898 : ∀ l, D (ω l) ∈ N := fun l => by
    have h1 : g (some l) ∈ N := Submodule.subset_span ⟨some l, rfl⟩
    have h2 : g (some l) = D (ω l) := by rw [hg]; rfl
    rwa [h2] at h1
  have hDN : ∀ r ∈ R, D r ∈ N := by
    intro r hr
    obtain ⟨c, rfl⟩ := h_mem_2484 r hr
    rw [map_sum]
    refine N.sum_mem fun l _ => ?_
    rw [Derivation.leibniz, Derivation.map_aeval, h_loc_9617]
    simp only [smul_eq_mul, mul_one]
    exact N.add_mem (h_loc_23942 _ (exists_mvpolynomial_of_bivariate _) _ (h_loc_11898 l)) (h_mem_710 _ (mul_mem (h_mem_1307 l) (exists_mvpolynomial_of_bivariate _)))
  have h_loc_15356 : ¬ IsField R := by
    intro h
    have hinj : Function.Injective (algebraMap (Algebra.adjoin k ({t} : Set K)) R) := by
      intro x y hxy
      have := congrArg (algebraMap R K) hxy
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at this
      exact Subtype.val_injective this
    exact h_loc_4171 ((Algebra.IsIntegral.isField_iff_isField hinj).2 h)
  have hlocal : ∀ p : Ideal R, p.IsMaximal → p ≠ ⊥ → ∃ b : R, b ∉ p ∧ (b : K) * s ∈ N := by
    intro p hp hp0
    have := hp.isPrime
    let S := Localization.subalgebra.ofField K p.primeCompl p.primeCompl_le_nonZeroDivisors
    have : IsDiscreteValuationRing S :=
      IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hp0 S
    have h_loc_18732 := (ValuationRing.iff_isInteger_or_isInteger S K).1 inferInstance
    let O : ValuationSubring K :=
      { S.toSubring with
        mem_or_inv_mem' := fun x =>
          (h_loc_18732 x).imp (fun ⟨y, hy⟩ => hy ▸ y.2) (fun ⟨y, hy⟩ => hy ▸ y.2) }
    have h_loc_2313 : ∀ x ∈ O, ∃ a b : R, b ∈ p.primeCompl ∧ x = (a : K) * (b : K)⁻¹ := by
      intro x hx
      obtain ⟨a, b, hb, rfl⟩ := hx
      exact ⟨a, b, hb, rfl⟩
    have h_loc_7541 : ∀ r ∈ R, r ∈ O := fun r hr => Subalgebra.algebraMap_mem S (⟨r, hr⟩ : R)
    have h_loc_6529 : ∀ c : k, algebraMap k K c ∈ O := fun c => by
      simpa using h_loc_7541 _ (exists_mvpolynomial_of_bivariate (C c))
    have bounded_field_representation_one : (1 : R) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
    have hmul : ∀ b₁ b₂ : R, b₁ ∉ p → b₂ ∉ p → b₁ * b₂ ∉ p := fun b₁ b₂ h₁ h₂ h =>
      (hp.isPrime.mem_or_mem h).elim h₁ h₂
    have eva_108 : ∀ b : R, b ∉ p → (b : K) ≠ 0 := fun b hb h0 =>
      hb (by rw [show b = 0 from Subtype.ext h0]; exact p.zero_mem)
    have key : ∀ w ∈ Submodule.span k
        {w | ∃ c ∈ O, ∃ u ∈ O, w = c • KaehlerDifferential.D k K u},
        ∃ b : R, b ∉ p ∧ (b : K) * D.liftKaehlerDifferential w ∈ N := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨c, hc, u, hu, rfl⟩ := hw
        obtain ⟨a₁, b₁, hb₁, rfl⟩ := h_loc_2313 c hc
        obtain ⟨a₂, b₂, hb₂, rfl⟩ := h_loc_2313 u hu
        refine ⟨b₁ * b₂ * b₂, hmul _ _ (hmul _ _ hb₁ hb₂) hb₂, ?_⟩
        have e : ((b₁ * b₂ * b₂ : R) : K) *
            D.liftKaehlerDifferential (((a₁ : K) * (b₁ : K)⁻¹) •
              KaehlerDifferential.D k K ((a₂ : K) * (b₂ : K)⁻¹)) =
            ((a₁ * b₂ : R) : K) * D a₂ - ((a₁ * a₂ : R) : K) * D b₂ := by
          rw [map_smul, Derivation.liftKaehlerDifferential_comp_D, Derivation.leibniz,
            Derivation.leibniz_inv]
          have h1 := eva_108 b₁ hb₁
          have h2 := eva_108 b₂ hb₂
          push_cast
          simp only [smul_eq_mul]
          field_simp
          ring
        rw [e]
        exact N.sub_mem (h_loc_23942 _ (a₁ * b₂).2 _ (hDN _ a₂.2)) (h_loc_23942 _ (a₁ * a₂).2 _ (hDN _ b₂.2))
      | zero => exact ⟨1, bounded_field_representation_one, by simp⟩
      | add x y _ _ hx hy =>
        obtain ⟨b₁, hb₁, h₁⟩ := hx
        obtain ⟨b₂, hb₂, h₂⟩ := hy
        refine ⟨b₁ * b₂, hmul _ _ hb₁ hb₂, ?_⟩
        have e : ((b₁ * b₂ : R) : K) * D.liftKaehlerDifferential (x + y) =
            (b₂ : K) * ((b₁ : K) * D.liftKaehlerDifferential x) +
              (b₁ : K) * ((b₂ : K) * D.liftKaehlerDifferential y) := by
          rw [map_add]; push_cast; ring
        rw [e]
        exact N.add_mem (h_loc_23942 _ b₂.2 _ h₁) (h_loc_23942 _ b₁.2 _ h₂)
      | smul a x _ hx =>
        obtain ⟨b, hb, h⟩ := hx
        refine ⟨b, hb, ?_⟩
        have e : (b : K) * D.liftKaehlerDifferential (a • x) =
            algebraMap k K a * ((b : K) * D.liftKaehlerDifferential x) := by
          rw [LinearMap.map_smul_of_tower, Algebra.smul_def]; ring
        rw [e]
        exact h_loc_23942 _ (by simpa using exists_mvpolynomial_of_bivariate (C a)) _ h
    have h_loc_7349 : s • KaehlerDifferential.D k K t ∈ Submodule.span k
        {w | ∃ c ∈ O, ∃ u ∈ O, w = c • KaehlerDifferential.D k K u} := by
      simp only [plane_parametrization_condition, joint_arithmetic_bounds, Submodule.mem_iInf] at hs
      exact hs O h_loc_6529
    obtain ⟨b, hb, h_le_3292⟩ := key _ h_loc_7349
    refine ⟨b, hb, ?_⟩
    rwa [map_smul, Derivation.liftKaehlerDifferential_comp_D, h_loc_9617, smul_eq_mul, mul_one] at h_le_3292
  let I : Ideal R := N.comap (LinearMap.toSpanSingleton R K s)
  have hI : I = ⊤ := by
    by_contra eva_108
    obtain ⟨p, hp, hle⟩ := Ideal.exists_le_maximal I eva_108
    obtain ⟨b, hb, h_le_3292⟩ := hlocal p hp (Ring.ne_bot_of_isMaximal_of_not_isField hp h_loc_15356)
    exact hb (hle (by simpa [I, Subalgebra.smul_def] using h_le_3292))
  have hsN : s ∈ N := by
    have h1 : (1 : R) ∈ I := hI ▸ Submodule.mem_top
    simpa [I] using h1
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hsN
  choose c hc using fun i => h_mem_2484 (r i) (r i).2
  refine ⟨fun l i => c i l, ?_⟩
  rw [← hr]
  subst hg
  simp only [Subalgebra.smul_def, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hc i, Finset.sum_mul]

end Corollaries_1.Curves_1
