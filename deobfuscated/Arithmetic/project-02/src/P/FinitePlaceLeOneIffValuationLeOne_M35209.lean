import P.GermEmbedding_M47192

noncomputable section

open NumberField IsDedekindDomain

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.CartierDivisor

private lemma finite_place_le_one_iff_valuation_le_one_2 {L : Type} [Field L] [NumberField L] (v : FinitePlace L) (x : L) :
    v x ≤ 1 ↔ v.maximalIdeal.valuation L x ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal _)]

private lemma finite_place_eq_one_iff_valuation_eq_one {L : Type} [Field L] [NumberField L] (v : FinitePlace L) (x : L) :
    v x = 1 ↔ v.maximalIdeal.valuation L x = 1 := by
  rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', NNReal.coe_eq_one,
    WithZeroMulInt.toNNReal_eq_one_iff _ (HeightOneSpectrum.absNorm_ne_zero _)
      (HeightOneSpectrum.one_lt_absNorm_nnreal _).ne']

theorem dedekind_ideal_criterion : bounded_characters_of_unramified_quotient := by
  intro F L R _ _ _ _ _ _ n I χ v O B hO hlo_136 hfin hunr hinj hI
  classical
  set V := v.maximalIdeal.valuation L
  have hφ : ∀ a : O, algebraMap O L a ∈ V.integer := fun a => (finite_place_le_one_iff_valuation_le_one_2 v _).1 (hO a a.2)
  let : Algebra O V.integer := ((algebraMap O L).codRestrict V.integer hφ).toAlgebra
  have : IsScalarTower O V.integer L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  set J := I.comap B.val
  have blo_104 : ∀ i, ∀ b ∈ J, ((χ i).restrictScalars O).comp B.val b = 0 := fun i b hb => hI i _ hb
  let ψ : Fin n → (B ⧸ J) →ₐ[O] L := fun i => Ideal.Quotient.liftₐ J _ (blo_104 i)
  have : Algebra.IsIntegral O (B ⧸ J) := Algebra.IsIntegral.of_finite O _
  have hint : ∀ i (b : B), χ i b ∈ V.integer := fun i b =>
    (Valuation.integer.integers V).mem_of_integral
      (((Algebra.IsIntegral.isIntegral (R := O) (Ideal.Quotient.mk J b)).map (ψ i)).tower_top)
  have hψ : ∀ i q, ψ i q ∈ V.integer := fun i q => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    exact hint i b
  let g : Fin n → (B ⧸ J) →ₐ[O] V.integer := fun i =>
    { toRingHom := (ψ i).toRingHom.codRestrict V.integer (hψ i)
      commutes' := fun a => Subtype.ext ((ψ i).commutes a) }
  intro i
  refine ⟨fun f hf => (finite_place_le_one_iff_valuation_le_one_2 v _).2 (hint i ⟨f, hf⟩), fun j hji => ?_⟩
  by_contra eva_108
  push Not at eva_108
  have key : g i = g j := by
    refine Algebra.FormallyUnramified.ext_of_iInf _
      (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (IsLocalRing.maximalIdeal.isMaximal _).ne_top) fun q => ?_
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [Ideal.Quotient.eq, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    have hle : V (χ i b - χ j b) ≤ 1 := V.integer.sub_mem (hint i b) (hint j b)
    exact lt_of_le_of_ne hle fun h => eva_108 b b.2 ((finite_place_eq_one_iff_valuation_eq_one v _).2 h)
  have hij : χ i = χ j := by
    refine AlgHom.toLinearMap_injective (LinearMap.ext_on hlo_136 fun f hf => ?_)
    exact congrArg Subtype.val (AlgHom.congr_fun key (Ideal.Quotient.mk J ⟨f, hf⟩))
  exact hji (hinj hij).symm

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.CartierDivisor
