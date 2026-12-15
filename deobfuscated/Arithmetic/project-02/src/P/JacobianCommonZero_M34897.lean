import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace field_factorization_condition_holds

open Polynomial IsLocalRing

variable {k A : Type} [Field k] [PerfectField k] [CommRing A] [Algebra k A]
  [IsDedekindDomain A] [Algebra.FiniteType k A]

omit [PerfectField k] [IsDedekindDomain A] in
lemma finite_residue_field_of_maximal (m : Ideal A) [m.IsMaximal] : Module.Finite k m.ResidueField := by
  have : Algebra.FiniteType k m.ResidueField :=
    Algebra.FiniteType.of_surjective (IsScalarTower.toAlgHom k A m.ResidueField)
      (Ideal.algebraMap_residueField_surjective m)
  exact finite_of_finite_type_of_isJacobsonRing k _

lemma maximal_ideal_eq_span_of_not_mem_square {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    maximalIdeal R = Ideal.span {x} := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  rw [hϖ.maximalIdeal_eq] at hx hx2 ⊢
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
  by_cases ha : IsUnit a
  · exact (Ideal.span_singleton_mul_left_unit ha ϖ).symm
  · exfalso
    apply hx2
    rw [pow_two]
    refine Ideal.mul_mem_mul ?_ (Ideal.mem_span_singleton_self ϖ)
    rw [← hϖ.maximalIdeal_eq]
    exact (IsLocalRing.mem_maximalIdeal a).mpr ha

lemma smooth_at_bot_maximal (m : Ideal A) [m.IsMaximal] (hbot : m = ⊥) :
    Algebra.IsSmoothAt k m := by
  have hf : IsField A := Ring.isField_iff_maximal_bot.mpr (hbot ▸ ‹m.IsMaximal›)
  let := hf.toField
  have : Module.Finite k A := finite_of_finite_type_of_isJacobsonRing k A
  have : Algebra.IsSeparable k A := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale k A := Algebra.FormallyEtale.of_isSeparable k A
  infer_instance

lemma smooth_at_nonzero_maximal (m : Ideal A) [hm : m.IsMaximal] (hbot : m ≠ ⊥) : Algebra.IsSmoothAt k m := by
  classical
  set fin_100 := Localization.AtPrime m
  set κ := m.ResidueField
  have : IsDiscreteValuationRing fin_100 :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain A hbot fin_100
  have hmax : m.map (algebraMap A fin_100) = maximalIdeal fin_100 := Localization.AtPrime.map_eq_maximalIdeal
  have hmem : ∀ x ∈ m, algebraMap A fin_100 x ∈ maximalIdeal fin_100 := fun x hx =>
    hmax ▸ Ideal.mem_map_of_mem _ hx
  obtain ⟨π, h_mem_1101, hπ⟩ : ∃ π ∈ m, algebraMap A fin_100 π ∉ maximalIdeal fin_100 ^ 2 := by
    by_contra! H
    have hle : maximalIdeal fin_100 ≤ maximalIdeal fin_100 ^ 2 := by
      conv_lhs => rw [← hmax]
      rw [Ideal.map_le_iff_le_comap]
      exact fun x hx => H x hx
    have exists_bounded_lattice_generators_1 : ¬ IsField fin_100 := fun h =>
      IsDiscreteValuationRing.not_a_field fin_100 (IsLocalRing.isField_iff_maximalIdeal_eq.mp h)
    exact ((IsLocalRing.maximalIdeal_sq_lt_maximalIdeal fin_100).mpr exists_bounded_lattice_generators_1).not_ge hle
  have : Module.Finite k κ := finite_residue_field_of_maximal m
  have : Algebra.IsSeparable k κ := Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨α, hα⟩ := Field.exists_primitive_element k κ
  obtain ⟨a, ha⟩ := Ideal.algebraMap_residueField_surjective m α
  set h := minpoly k α
  have hsep : h.Separable := Algebra.IsSeparable.isSeparable k α
  have scaled_root_bound : aeval α h = 0 := minpoly.aeval k α
  have hres : ∀ (x : A) (f : k[X]), algebraMap A κ (aeval x f) = aeval (algebraMap A κ x) f :=
    fun x f => (Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom k A κ) x f).symm
  have exists_det_difference_representation : ∀ x : A, algebraMap A κ x = 0 ↔ x ∈ m := fun x => by
    rw [← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
  obtain ⟨z, h_loc_6159, hz⟩ : ∃ z : A, algebraMap A κ z = α ∧
      algebraMap A fin_100 (aeval z h) ∉ maximalIdeal fin_100 ^ 2 := by
    by_cases polynomial_differentiation : algebraMap A fin_100 (aeval a h) ∈ maximalIdeal fin_100 ^ 2
    · refine ⟨a + π, ?_, ?_⟩
      · rw [map_add, ha, (exists_det_difference_representation π).mpr h_mem_1101, add_zero]
      · intro hc
        set g : A →ₐ[k] fin_100 ⧸ maximalIdeal fin_100 ^ 2 :=
          (Ideal.Quotient.mkₐ k (maximalIdeal fin_100 ^ 2)).comp (IsScalarTower.toAlgHom k A fin_100)
        have hg : ∀ x, g x = 0 ↔ algebraMap A fin_100 x ∈ maximalIdeal fin_100 ^ 2 := fun x =>
          Ideal.Quotient.eq_zero_iff_mem
        have e2 : g π ^ 2 = 0 := by
          rw [← map_pow, hg, map_pow]
          exact Ideal.pow_mem_pow (hmem π h_mem_1101) 2
        have key := Polynomial.aeval_add_of_sq_eq_zero h (g a) (g π) e2
        rw [Polynomial.aeval_algHom_apply, Polynomial.aeval_algHom_apply, ← map_add,
          Polynomial.aeval_algHom_apply, (hg _).mpr hc, (hg _).mpr polynomial_differentiation, zero_add,
          ← map_mul, eq_comm, hg, map_mul] at key
        have hu : IsUnit (algebraMap A fin_100 (aeval a (derivative h))) := by
          rw [IsLocalization.AtPrime.isUnit_to_map_iff fin_100 m]
          intro h_loc_11548
          apply hsep.aeval_derivative_ne_zero scaled_root_bound
          rw [← ha, ← hres]
          exact (exists_det_difference_representation _).mpr h_loc_11548
        exact hπ ((Ideal.unit_mul_mem_iff_mem _ hu).mp key)
    · exact ⟨a, ha, polynomial_differentiation⟩
  have house_zero_2 : aeval z h ∈ m := (exists_det_difference_representation _).mp (by rw [hres, h_loc_6159, scaled_root_bound])
  have h_loc_8439 : aeval z h ≠ 0 := fun h0 => hz (by rw [h0, map_zero]; exact zero_mem _)
  let : Algebra k[X] A := (aeval z).toRingHom.toAlgebra
  have halg : ∀ f, algebraMap k[X] A f = aeval z f := fun _ => rfl
  have : IsScalarTower k k[X] A := IsScalarTower.of_algebraMap_eq fun c => by
    rw [halg, Polynomial.algebraMap_apply, Polynomial.aeval_C]
    rfl
  have : IsScalarTower k k[X] fin_100 := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k A fin_100, IsScalarTower.algebraMap_apply k k[X] A,
      ← IsScalarTower.algebraMap_apply k[X] A fin_100]
  set p := m.under k[X]
  have hp : p = Ideal.span {h} := by
    ext f
    change algebraMap k[X] A f ∈ m ↔ _
    rw [halg, ← exists_det_difference_representation, hres, h_loc_6159, ← RingHom.mem_ker]
    exact SetLike.ext_iff.mp (minpoly.ker_aeval_eq_span_minpoly k α) f
  have hinj : Function.Injective (algebraMap k[X] A) := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra blo_104
    have h_mem_2078 := (RingHom.ker_isPrime (algebraMap k[X] A)).isMaximal blo_104
    have h_le_7274 : RingHom.ker (algebraMap k[X] A) ≤ p := fun f hf => by
      change algebraMap k[X] A f ∈ m
      rw [RingHom.mem_ker.mp hf]
      exact zero_mem _
    have exists_ad_nilpotent_eigenvector_of_row_pairings : p ≠ ⊤ := Ideal.IsPrime.ne_top inferInstance
    have h_loc_4681 : h ∈ p := hp ▸ Ideal.subset_span rfl
    rw [← h_mem_2078.eq_of_le exists_ad_nilpotent_eigenvector_of_row_pairings h_le_7274, RingHom.mem_ker, halg] at h_loc_4681
    exact h_loc_8439 h_loc_4681
  have : Module.IsTorsionFree k[X] A := Module.isTorsionFree_iff_algebraMap_injective.mpr hinj
  have : Algebra.FiniteType k[X] A := .of_restrictScalars_finiteType k k[X] A
  have : Algebra.FinitePresentation k[X] A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let := Localization.AtPrime.algebraOfLiesOver p m
  have : Algebra.IsUnramifiedAt k[X] m := by
    rw [Algebra.isUnramifiedAt_iff_map_eq k[X] p m]
    refine ⟨?_, ?_⟩
    · exact Algebra.isSeparable_tower_top_of_isSeparable k p.ResidueField κ
    · rw [hp, Ideal.map_span, Set.image_singleton, IsScalarTower.algebraMap_apply k[X] A fin_100, halg]
      exact (maximal_ideal_eq_span_of_not_mem_square (hmem _ house_zero_2) hz).symm
  have : Algebra.IsEtaleAt k[X] m := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat m
  have : Algebra.FormallySmooth k[X] fin_100 := inferInstance
  exact Algebra.FormallySmooth.comp k k[X] fin_100

lemma jacobian_common_zero : Algebra.Smooth k A := by
  have : Algebra.FinitePresentation k A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  refine ⟨?_, inferInstance⟩
  rw [← Algebra.smoothLocus_eq_univ_iff, Set.eq_univ_iff_forall]
  intro q
  obtain ⟨m, hm, hqm⟩ := Ideal.exists_le_maximal q.asIdeal q.2.ne_top
  have : Algebra.IsSmoothAt k m := by
    by_cases hb : m = ⊥
    · exact smooth_at_bot_maximal m hb
    · exact smooth_at_nonzero_maximal m hb
  obtain ⟨f, hf, eval2_smul_of_is_homogeneous⟩ := Algebra.IsSmoothAt.exists_notMem_smooth k m
  exact (Algebra.basicOpen_subset_smoothLocus_iff_smooth.mpr eval2_smul_of_is_homogeneous) (fun h => hf (hqm h))

omit [PerfectField k] [Algebra.FiniteType k A] in
lemma rank_of_smooth_localization {K : Type} [Field K] [Algebra k K] [Algebra A K] [IsScalarTower k A K]
    [IsFractionRing A K] (hK : Module.rank K Ω[K⁄k] = 1) (s : A) (hs : s ≠ 0)
    [Algebra.IsStandardSmooth k (Localization.Away s)] :
    Module.rank (Localization.Away s) Ω[Localization.Away s⁄k] = 1 := by
  set B := Localization.Away s
  have hu : IsUnit (algebraMap A K s) :=
    isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hs)
  let : Algebra B K := (IsLocalization.Away.lift s hu).toAlgebra
  have : IsScalarTower A B K := IsScalarTower.of_algebraMap_eq fun x =>
    (IsLocalization.Away.lift_eq s hu x).symm
  have : IsScalarTower k B K := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply k A K, IsScalarTower.algebraMap_apply k A B,
      ← IsScalarTower.algebraMap_apply A B K]
  have : IsFractionRing B K := IsFractionRing.isFractionRing_of_isLocalization
    (Submonoid.powers s) B K (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
  have : Algebra.FormallyEtale B K := .of_isLocalization (nonZeroDivisors B)
  rw [← (KaehlerDifferential.isBaseChange_of_formallyEtale k B K).rank_eq, hK]

end field_factorization_condition_holds

theorem field_factorization_condition_holds : field_factorization_condition := by
  intro hsep _ _ k K _ _ _ _ bounded_field_representation_one A hA
  have := hA.is_dedekind_domain
  have := hA.finiteType
  have := hA.fraction
  obtain ⟨-, ⟨t, ht⟩, hbij⟩ := hsep k K bounded_field_representation_one
  have hK : Module.rank K Ω[K⁄k] = 1 := by
    rw [← (LinearEquiv.ofBijective (LinearMap.toSpanSingleton K _ (KaehlerDifferential.D k K t))
      (hbij t ht)).rank_eq, Module.rank_self]
  have eval2_smul_of_is_homogeneous : Algebra.Smooth k A := field_factorization_condition_holds.jacobian_common_zero
  refine ⟨eval2_smul_of_is_homogeneous, ?_⟩
  obtain ⟨S, hS, h_loc_15005⟩ := Algebra.Smooth.exists_span_eq_top_isStandardSmooth k A
  refine ⟨S \ {0}, by rwa [Ideal.span_sdiff_singleton_zero], fun x hx => ?_⟩
  dsimp only
  rw [← IsScalarTower.algebraMap_eq, RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  have := h_loc_15005 x hx.1
  have hx0 : x ≠ 0 := hx.2
  have : Nontrivial (Localization.Away x) := (IsLocalization.injective (Localization.Away x)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hx0)).nontrivial
  rw [Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth]
  exact field_factorization_condition_holds.rank_of_smooth_localization hK x hx0

end w_arith.SmoothCurve_1
