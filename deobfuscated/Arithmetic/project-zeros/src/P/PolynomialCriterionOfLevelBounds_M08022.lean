import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.IntegralDifferentialTensorLattice_M98769
import P.IdealSetUnitSubgroup_M98714
import P.GaloisMapsIdealSet_M57215
import P.MemCongruenceSubgroupIff_M45720
import P.FinitePlacesGeTwo_M92301
import P.PermuteIntegerFunctionsMem_M49829
import P.NonemptyKernelQuotientEquiv_M20016
import P.LevelConditionAndCoefficientEq_M39092

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace submodule_group_condition_8

namespace ScaleSeparationBounds

open NumberField NumberField.InfinitePlace FiniteGroupCounting_1 IsDedekindDomain
open scoped Pointwise

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

private lemma maximal_ideal_ne_bot_2 (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) : Q ≠ ⊥ :=
  Ring.ne_bot_of_isMaximal_of_not_isField hQ (RingOfIntegers.not_isField M)

private noncomputable def polynomial_criterion_of_level_bounds (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) : HeightOneSpectrum (𝓞 M) :=
  ⟨Q, hQ.isPrime, maximal_ideal_ne_bot_2 Q hQ⟩

private lemma valuation_eq_one_of_congruence (v : HeightOneSpectrum (𝓞 M)) (x : Mˣ)
    (hx : x ∈ prime_congruence_subgroup M v.asIdeal 0) : v.valuationOfNeZero x = 1 := by
  have := v.isPrime
  rw [mem_congruence_subgroup_iff] at hx
  obtain ⟨a, b, ha, hb, he, -⟩ := hx
  rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq, WithZero.coe_one]
  have h1 : v.valuation M (algebraMap (𝓞 M) M a) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 ha
  have h2 : v.valuation M (algebraMap (𝓞 M) M b) = 1 :=
    (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 hb
  have h3 := congrArg (v.valuation M) he
  rw [map_mul] at h3
  change _ * v.valuation M (algebraMap (𝓞 M) M b) = v.valuation M (algebraMap (𝓞 M) M a) at h3
  rw [h1, h2, mul_one] at h3
  exact h3

private lemma mem_units_of_valuation_eq_one (x : Mˣ)
    (h : ∀ v : HeightOneSpectrum (𝓞 M), v.valuationOfNeZero x = 1) : x ∈ galois_unit_subgroup M := by
  have wed_100 : ∀ v : HeightOneSpectrum (𝓞 M), v.valuation M (x : M) = 1 := fun v => by
    rw [← HeightOneSpectrum.valuationOfNeZero_eq, h v, WithZero.coe_one]
  have hv' : ∀ v : HeightOneSpectrum (𝓞 M), v.valuation M ((x⁻¹ : Mˣ) : M) = 1 := fun v => by
    rw [← HeightOneSpectrum.valuationOfNeZero_eq, map_inv, h v, inv_one, WithZero.coe_one]
  obtain ⟨a, ha⟩ :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one M (x : M) fun v => (wed_100 v).le
  obtain ⟨b, hb⟩ :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one M ((x⁻¹ : Mˣ) : M) fun v => (hv' v).le
  have hab : a * b = 1 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 M) M
    rw [map_mul, ha, hb, map_one, Units.mul_inv]
  refine ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ?_⟩
  ext
  exact ha

private lemma valuation_eq_one_of_mem_units (v : HeightOneSpectrum (𝓞 M)) (x : Mˣ) (hx : x ∈ galois_unit_subgroup M) :
    v.valuationOfNeZero x = 1 := by
  obtain ⟨u, rfl⟩ := hx
  exact HeightOneSpectrum.valuation_of_unit_eq v u

omit [NumberField K] [IsGalois K M] in
private lemma int_valuation_galois_smul_1 (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hw : w.asIdeal = σ • v.asIdeal) (r : 𝓞 M) :
    w.intValuation (σ • r) = v.intValuation r := by
  by_cases hr : r = 0
  · subst hr; simp
  have hr' : σ • r ≠ 0 := (smul_eq_zero_iff_eq σ).not.mpr hr
  have key : ∀ n : ℕ, w.intValuation (σ • r) ≤ WithZero.exp (-(n : ℤ)) ↔
      v.intValuation r ≤ WithZero.exp (-(n : ℤ)) := by
    intro n
    rw [HeightOneSpectrum.intValuation_le_pow_iff_mem, HeightOneSpectrum.intValuation_le_pow_iff_mem,
      hw, ← smul_pow', Ideal.smul_mem_pointwise_smul_iff]
  rw [w.intValuation_eq_exp_neg_multiplicity hr', v.intValuation_eq_exp_neg_multiplicity hr] at key ⊢
  have h1 := (key (multiplicity v.asIdeal (Ideal.span {r}))).2 le_rfl
  have h2 := (key (multiplicity w.asIdeal (Ideal.span {σ • r}))).1 le_rfl
  rw [WithZero.exp_le_exp] at h1 h2
  rw [le_antisymm h1 h2]

omit [NumberField K] [IsGalois K M] in
private lemma exists_integral_fraction_of_valuation_le_one (σ : Gal(M/K)) (v w : HeightOneSpectrum (𝓞 M))
    (hw : w.asIdeal = σ • v.asIdeal) (x : Mˣ) :
    w.valuationOfNeZero (galois_units_hom K M σ x) = v.valuationOfNeZero x := by
  rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq,
    HeightOneSpectrum.valuationOfNeZero_eq]
  obtain ⟨a, b, -, he⟩ := IsFractionRing.div_surjective (𝓞 M) (x : M)
  have hσ : ((galois_units_hom K M σ x : Mˣ) : M) =
      algebraMap (𝓞 M) M (σ • a) / algebraMap (𝓞 M) M (σ • b) := by
    change σ (x : M) = _
    rw [← he, map_div₀]
    rfl
  rw [hσ, ← he, map_div₀, map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, int_valuation_galois_smul_1 σ v w hw a, int_valuation_galois_smul_1 σ v w hw b]

private lemma finite_index_of_single_mem {X : Type*} [Fintype X] [DecidableEq X]
    (R : AddSubgroup (X → ℤ)) (c : X → ℤ) (hc : ∀ x, c x ≠ 0)
    (hR : ∀ x, (Pi.single x (c x) : X → ℤ) ∈ R) : R.FiniteIndex := by
  set N : ℤ := ∏ x, c x with hN
  have lie_103 : N ≠ 0 := Finset.prod_ne_zero_iff.2 fun x _ => hc x
  have hmem : ∀ f : X → ℤ, (fun x => N * f x) ∈ R := by
    intro f
    have he : (fun x => N * f x) = ∑ x, (Pi.single x (N * f x) : X → ℤ) := by
      ext y
      simp [Finset.sum_apply, Pi.single_apply]
    rw [he]
    refine AddSubgroup.sum_mem _ fun x _ => ?_
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem c (Finset.mem_univ x)
    have hs : (Pi.single x (N * f x) : X → ℤ) = (k * f x) • (Pi.single x (c x) : X → ℤ) := by
      rw [hN, hk]
      ext y
      by_cases hy : y = x
      · subst hy; simp; ring
      · simp [Pi.single_apply, hy]
    rw [hs]
    exact AddSubgroup.zsmul_mem _ (hR x) _
  have hsurj : Function.Surjective
      (fun g : X → Fin N.natAbs => (QuotientAddGroup.mk (fun x => ((g x : ℕ) : ℤ)) :
        (X → ℤ) ⧸ R)) := by
    intro q
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨fun x => ⟨(f x % N).toNat, ?_⟩, ?_⟩
    · have h1 := Int.emod_nonneg (f x) lie_103
      have h2 := Int.emod_lt (f x) lie_103
      omega
    · rw [QuotientAddGroup.eq]
      have he : -(fun x => (((f x % N).toNat : ℕ) : ℤ)) + f = fun x => N * (f x / N) := by
        ext x
        have h1 := Int.emod_nonneg (f x) lie_103
        have h2 := Int.emod_def (f x) N
        simp only [Pi.add_apply, Pi.neg_apply, Int.toNat_of_nonneg h1]
        linarith
      rw [he]
      exact hmem _
  have : Finite ((X → ℤ) ⧸ R) := Finite.of_surjective _ hsurj
  exact AddSubgroup.finiteIndex_of_finite_quotient

private lemma endomorphism_invariants_congr {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (σA : AddMonoid.End A) (h_loc_21290 : AddMonoid.End B) (n : ℕ) (e : A ≃+ B)
    (he : ∀ a, e (σA a) = h_loc_21290 (e a)) :
    (endomorphism_level_condition σA n ↔ endomorphism_level_condition h_loc_21290 n) ∧ endomorphism_coefficient σA n = endomorphism_coefficient h_loc_21290 n := by
  obtain ⟨⟨e0⟩, ⟨e1⟩⟩ := iterate_fixed_points_add_equiv σA h_loc_21290 n e he
  refine ⟨⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩, ?_⟩
  · have := h.1; exact Finite.of_equiv _ e0.toEquiv
  · have := h.2; exact Finite.of_equiv _ e1.toEquiv
  · have := h.1; exact Finite.of_equiv _ e0.toEquiv.symm
  · have := h.2; exact Finite.of_equiv _ e1.toEquiv.symm
  · unfold endomorphism_coefficient
    rw [Nat.card_congr e0.toEquiv, Nat.card_congr e1.toEquiv]

private lemma exists_witt_coefficients_of_support_bound (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) :
    ∃ a : 𝓞 M, a ≠ 0 ∧ a ∈ Q ∧ ∀ Q' : Ideal (𝓞 M), Q'.IsPrime → Q' ≠ Q → a ∉ Q' := by
  have h_ne_zero_368 : Q ∈ nonZeroDivisors (Ideal (𝓞 M)) := mem_nonZeroDivisors_of_ne_zero (maximal_ideal_ne_bot_2 Q hQ)
  obtain ⟨k, hk, ten_101⟩ := (isOfFinOrder_of_finite (ClassGroup.mk0 ⟨Q, h_ne_zero_368⟩)).exists_pow_eq_one
  have h_mem_811 : Q ^ k ≠ ⊥ := pow_ne_zero k (maximal_ideal_ne_bot_2 Q hQ)
  have h_mem_2094 : Q ^ k ∈ nonZeroDivisors (Ideal (𝓞 M)) := mem_nonZeroDivisors_of_ne_zero h_mem_811
  have blo_104 : (⟨Q ^ k, h_mem_2094⟩ : nonZeroDivisors (Ideal (𝓞 M))) = ⟨Q, h_ne_zero_368⟩ ^ k :=
    Subtype.ext (by simp)
  have uniform_intermediate_valuation_condition_1 : ClassGroup.mk0 (⟨Q ^ k, h_mem_2094⟩ : nonZeroDivisors (Ideal (𝓞 M))) = 1 := by
    rw [blo_104, map_pow, ten_101]
  obtain ⟨a, ha⟩ := ((ClassGroup.mk0_eq_one_iff h_mem_2094).1 uniform_intermediate_valuation_condition_1).principal
  have ha' : Q ^ k = Ideal.span {a} := ha
  refine ⟨a, ?_, ?_, ?_⟩
  · rintro rfl
    apply h_mem_811
    rw [ha', Ideal.span_singleton_eq_bot]
  · have : a ∈ Q ^ k := by rw [ha']; exact Ideal.mem_span_singleton_self a
    exact Ideal.pow_le_self hk.ne' this
  · intro Q' hQ' eva_108 hmem
    have hle : Q ^ k ≤ Q' := by rw [ha', Ideal.span_le, Set.singleton_subset_iff]; exact hmem
    exact eva_108 (hQ.eq_of_le hQ'.ne_top (hQ'.le_of_pow_le hle)).symm

private abbrev relative_ideal_family (K M : Type) [Field K] [Field M] [NumberField M] [Algebra K M]
    (S : Finset (Ideal (𝓞 K))) : Type :=
  {Q : Ideal (𝓞 M) // Q.IsMaximal ∧ Q.under (𝓞 K) ∈ S}

omit [NumberField K] [NumberField M] [IsGalois K M] in
private lemma is_maximal_galois_smul (σ : Gal(M/K)) (Q : Ideal (𝓞 M)) (hQ : Q.IsMaximal) :
    (σ • Q).IsMaximal := by
  rw [Ideal.pointwise_smul_eq_comap]
  exact Ideal.comap_isMaximal_of_surjective _ (RingEquiv.surjective _)

private lemma under_galois_smul (σ : Gal(M/K)) (Q : Ideal (𝓞 M)) :
    (σ • Q).under (𝓞 K) = Q.under (𝓞 K) := by
  ext r
  rw [Ideal.under_def, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap,
    Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_algebraMap]

omit [NumberField K] [IsGalois K M] in
private lemma finite_primes_above (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    Finite (relative_ideal_family K M S) := by
  have hsub : {Q : Ideal (𝓞 M) | Q.IsMaximal ∧ Q.under (𝓞 K) ∈ S} ⊆
      ⋃ p ∈ (S : Set (Ideal (𝓞 K))), p.primesOver (𝓞 M) := by
    rintro Q ⟨hQ, h_lt_508⟩
    exact Set.mem_biUnion (x := Q.under (𝓞 K)) h_lt_508 ⟨hQ.isPrime, ⟨rfl⟩⟩
  have hfin : (⋃ p ∈ (S : Set (Ideal (𝓞 K))), p.primesOver (𝓞 M)).Finite :=
    S.finite_toSet.biUnion fun p hp => by
      have := hS p hp
      exact IsDedekindDomain.primesOver_finite p (𝓞 M)
  exact (hfin.subset hsub).to_subtype

private lemma ideal_index_dvd_finrank (p : Ideal (𝓞 K)) (hp : p.IsMaximal) :
    ideal_index_1 K M p ∣ Module.finrank K M := by
  have h_loc_4613 : {Q : Ideal (𝓞 M) | Q.IsMaximal ∧ Q.under (𝓞 K) = p} = p.primesOver (𝓞 M) := by
    ext Q
    constructor
    · rintro ⟨hQ, hQp⟩
      exact ⟨hQ.isPrime, ⟨hQp.symm⟩⟩
    · rintro ⟨hQ, hl⟩
      exact ⟨Ideal.IsMaximal.of_liesOver_isMaximal Q p, hl.over.symm⟩
  have hnum : ideal_index_1 K M p = (p.primesOver (𝓞 M)).ncard := by
    rw [ideal_index_1, ← h_loc_4613, ← Nat.card_coe_set_eq]
    rfl
  rw [hnum, ← IsGalois.card_aut_eq_finrank,
    ← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (𝓞 M) Gal(M/K)]
  exact Dvd.intro _ rfl

private noncomputable def galois_ideal_permutation (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K)) :
    Equiv.Perm (relative_ideal_family K M S) where
  toFun Q := ⟨σ⁻¹ • Q.1, is_maximal_galois_smul σ⁻¹ Q.1 Q.2.1, by rw [under_galois_smul]; exact Q.2.2⟩
  invFun Q := ⟨σ • Q.1, is_maximal_galois_smul σ Q.1 Q.2.1, by rw [under_galois_smul]; exact Q.2.2⟩
  left_inv Q := Subtype.ext (smul_inv_smul σ Q.1)
  right_inv Q := Subtype.ext (inv_smul_smul σ Q.1)

private lemma ideal_permutation_pow_apply (S : Finset (Ideal (𝓞 K))) (σ : Gal(M/K)) (i : ℕ) (Q : relative_ideal_family K M S) :
    ((galois_ideal_permutation S σ ^ i) Q).1 = (σ⁻¹ ^ i) • Q.1 := by
  induction i generalizing Q with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, Equiv.Perm.mul_apply, ih, pow_succ, mul_smul]
    rfl

theorem quotient_unit_endomorphism_invariants (σ : Gal(M/K)) (hσ : ∀ g, g ∈ Subgroup.zpowers σ) (S : Finset (Ideal (𝓞 K)))
    (hS : ∀ p ∈ S, p.IsMaximal) :
    endomorphism_level_condition (induced_additive_quotient_end (galois_units_hom K M σ) (ideal_set_unit_subgroup K M S) (galois_unit_subgroup M) (galois_maps_ideal_set S σ)
        (galois_units_stable σ)) (Module.finrank K M) ∧
      endomorphism_coefficient (induced_additive_quotient_end (galois_units_hom K M σ) (ideal_set_unit_subgroup K M S) (galois_unit_subgroup M) (galois_maps_ideal_set S σ)
        (galois_units_stable σ)) (Module.finrank K M) =
        ((∏ p ∈ S, Module.finrank K M / ideal_index_1 K M p : ℕ) : ℚ) := by
  classical
  have hn : 0 < Module.finrank K M := Module.finrank_pos
  have : Finite (relative_ideal_family K M S) := finite_primes_above S hS
  have : Fintype (relative_ideal_family K M S) := Fintype.ofFinite _
  have exists_det_difference_representation : ∀ Q : relative_ideal_family K M S, (galois_unit_subgroup M).subgroupOf (ideal_set_unit_subgroup K M S) ≤
      ((polynomial_criterion_of_level_bounds Q.1 Q.2.1).valuationOfNeZero.comp (ideal_set_unit_subgroup K M S).subtype).ker := by
    intro Q x hx
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply]
    exact valuation_eq_one_of_mem_units _ _ (Subgroup.mem_subgroupOf.1 hx)
  let L : relative_ideal_family K M S → (ideal_set_unit_subgroup K M S ⧸ (galois_unit_subgroup M).subgroupOf (ideal_set_unit_subgroup K M S) →*
      Multiplicative ℤ) := fun Q => QuotientGroup.lift _ _ (exists_det_difference_representation Q)
  let F : Additive (ideal_set_unit_subgroup K M S ⧸ (galois_unit_subgroup M).subgroupOf (ideal_set_unit_subgroup K M S)) →+
      (relative_ideal_family K M S → ℤ) :=
    { toFun := fun q Q => Multiplicative.toAdd (L Q (Additive.toMul q))
      map_zero' := by funext Q; simp
      map_add' := by intro a b; funext Q; simp [toMul_add] }
  have h_loc_10820 : Function.Injective F := by
    rw [injective_iff_map_eq_zero]
    intro q hq
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul q)
    have hq' : q = Additive.ofMul (QuotientGroup.mk y) := by rw [hy]; rfl
    subst hq'
    rw [← ofMul_one]
    congr 1
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    apply mem_units_of_valuation_eq_one
    intro v
    by_cases h_mem_1658 : v.asIdeal.under (𝓞 K) ∈ S
    · have h0 := congrFun hq ⟨v.asIdeal, v.isMaximal, h_mem_1658⟩
      exact toAdd_eq_zero.1 h0
    · have hy2 := y.2
      simp only [ideal_set_unit_subgroup, Subgroup.mem_iInf] at hy2
      exact valuation_eq_one_of_congruence v _ (hy2 v.asIdeal ⟨v.isMaximal, h_mem_1658⟩)
  have hequiv : ∀ q, F (induced_additive_quotient_end (galois_units_hom K M σ) (ideal_set_unit_subgroup K M S) (galois_unit_subgroup M)
      (galois_maps_ideal_set S σ) (galois_units_stable σ) q) = permute_integer_functions (galois_ideal_permutation S σ) (F q) := by
    intro q
    obtain ⟨y, hy⟩ := QuotientGroup.mk_surjective (Additive.toMul q)
    have hq' : q = Additive.ofMul (QuotientGroup.mk y) := by rw [hy]; rfl
    subst hq'
    funext Q
    exact congrArg Multiplicative.toAdd (exists_integral_fraction_of_valuation_le_one σ (polynomial_criterion_of_level_bounds (σ⁻¹ • Q.1) (is_maximal_galois_smul σ⁻¹ Q.1 Q.2.1))
      (polynomial_criterion_of_level_bounds Q.1 Q.2.1) (smul_inv_smul σ Q.1).symm (y : Mˣ))
  have hR : ∀ f ∈ F.range, permute_integer_functions (galois_ideal_permutation S σ) f ∈ F.range := by
    rintro _ ⟨q, rfl⟩
    exact ⟨_, hequiv q⟩
  let e := AddMonoidHom.ofInjective h_loc_10820
  have he : ∀ a, e (induced_additive_quotient_end (galois_units_hom K M σ) (ideal_set_unit_subgroup K M S) (galois_unit_subgroup M)
      (galois_maps_ideal_set S σ) (galois_units_stable σ) a) =
        restrict_add_end (permute_integer_functions (galois_ideal_permutation S σ)) F.range hR (e a) := fun a =>
    Subtype.ext (hequiv a)
  have hfi : F.range.FiniteIndex := by
    choose a ha0 h_loc_11852 h_arg_10904 using fun Q : relative_ideal_family K M S => exists_witt_coefficients_of_support_bound Q.1 Q.2.1
    have eva_108 : ∀ Q, algebraMap (𝓞 M) M (a Q) ≠ 0 := fun Q =>
      (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective (𝓞 M) M)).2 (ha0 Q)
    let u : relative_ideal_family K M S → Mˣ := fun Q => Units.mk0 _ (eva_108 Q)
    have h_loc_14555 : ∀ (Q : relative_ideal_family K M S) (v : HeightOneSpectrum (𝓞 M)), v.asIdeal ≠ Q.1 →
        v.valuationOfNeZero (u Q) = 1 := by
      intro Q v wed_100
      rw [← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq, Units.val_mk0,
        WithZero.coe_one]
      exact (HeightOneSpectrum.valuation_eq_one_iff_notMem _).2 (h_arg_10904 Q v.asIdeal v.isPrime wed_100)
    have h_loc_9067 : ∀ Q : relative_ideal_family K M S, (polynomial_criterion_of_level_bounds Q.1 Q.2.1).valuationOfNeZero (u Q) ≠ 1 := by
      intro Q h
      have h' := congrArg (fun t : Multiplicative ℤ => (t : WithZero (Multiplicative ℤ))) h
      simp only [HeightOneSpectrum.valuationOfNeZero_eq, Units.val_mk0, WithZero.coe_one, u] at h'
      have hlt : (polynomial_criterion_of_level_bounds Q.1 Q.2.1).valuation M (algebraMap (𝓞 M) M (a Q)) < 1 :=
        (HeightOneSpectrum.valuation_lt_one_iff_mem _ _).2 (h_loc_11852 Q)
      rw [h'] at hlt
      exact lt_irrefl _ hlt
    have h_loc_1118 : ∀ Q, u Q ∈ ideal_set_unit_subgroup K M S := by
      intro Q
      simp only [ideal_set_unit_subgroup, Subgroup.mem_iInf]
      rintro Q' ⟨h_monic_22, h_mem_1716⟩
      have hne' : Q' ≠ Q.1 := fun h => h_mem_1716 (h ▸ Q.2.2)
      exact Subgroup.subset_closure ⟨a Q, 1, h_arg_10904 Q Q' h_monic_22.isPrime hne',
        (Ideal.ne_top_iff_one _).1 h_monic_22.ne_top, by simp [u], by simp⟩
    let c : relative_ideal_family K M S → ℤ := fun Q =>
      Multiplicative.toAdd ((polynomial_criterion_of_level_bounds Q.1 Q.2.1).valuationOfNeZero (u Q))
    refine finite_index_of_single_mem F.range c (fun Q h => h_loc_9067 Q (toAdd_eq_zero.1 h)) fun Q => ?_
    refine ⟨Additive.ofMul (QuotientGroup.mk ⟨u Q, h_loc_1118 Q⟩), ?_⟩
    funext Q'
    by_cases h : Q' = Q
    · subst h
      rw [Pi.single_eq_same]
      rfl
    · rw [Pi.single_eq_of_ne h]
      exact toAdd_eq_zero.2 (h_loc_14555 Q (polynomial_criterion_of_level_bounds Q'.1 Q'.2.1) fun e => h (Subtype.ext e))
  let c' : relative_ideal_family K M S → S := fun Q => ⟨Q.1.under (𝓞 K), Q.2.2⟩
  have hc' : ∀ Q, c' (galois_ideal_permutation S σ Q) = c' Q := fun Q => Subtype.ext (under_galois_smul σ⁻¹ Q.1)
  have h_loc_10858 : galois_ideal_permutation S σ ^ Module.finrank K M = 1 := by
    have h_loc_5199 : σ ^ Module.finrank K M = 1 := by
      rw [← IsGalois.card_aut_eq_finrank]
      exact pow_card_eq_one'
    ext Q
    rw [ideal_permutation_pow_apply, inv_pow, h_loc_5199, inv_one, one_smul]
    rfl
  have hsurj : Function.Surjective c' := by
    intro p
    have := hS p.1 p.2
    obtain ⟨P, h_loc_542, hPl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) p.1
    exact ⟨⟨P, h_loc_542, by rw [← hPl.over]; exact p.2⟩, Subtype.ext hPl.over.symm⟩
  have h_loc_5323 : ∀ Q Q', c' Q = c' Q' → ∃ i : ℕ, (galois_ideal_permutation S σ ^ i) Q = Q' := by
    intro Q Q' hQQ'
    have hu : Q.1.under (𝓞 K) = Q'.1.under (𝓞 K) := congrArg Subtype.val hQQ'
    have := Q.2.1.isPrime
    have := Q'.2.1.isPrime
    have : Q.1.LiesOver (Q.1.under (𝓞 K)) := ⟨rfl⟩
    have : Q'.1.LiesOver (Q.1.under (𝓞 K)) := ⟨hu⟩
    obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Q.1.under (𝓞 K)) Q.1 Q'.1 Gal(M/K)
    have h_loc_11307 : τ ∈ Subgroup.zpowers σ⁻¹ := by rw [Subgroup.zpowers_inv]; exact hσ τ
    obtain ⟨i, hi⟩ := (Submonoid.mem_powers_iff _ _).1 (mem_powers_iff_mem_zpowers.2 h_loc_11307)
    exact ⟨i, Subtype.ext (by rw [ideal_permutation_pow_apply, hi, hτ])⟩
  have hlo_133 : ∀ p : S, Nat.card {Q : relative_ideal_family K M S // c' Q = p} = ideal_index_1 K M p.1 := by
    intro p
    rw [ideal_index_1]
    exact Nat.card_congr
      { toFun := fun Q => ⟨Q.1.1, Q.1.2.1, congrArg Subtype.val Q.2⟩
        invFun := fun Q => ⟨⟨Q.1, Q.2.1, by rw [Q.2.2]; exact p.2⟩, Subtype.ext Q.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  obtain ⟨h_arg_10621, h_finite_96, h_loc_560⟩ := cyclic_orbit_count (galois_ideal_permutation S σ) (Module.finrank K M) hn h_loc_10858 c' hc'
    hsurj h_loc_5323
  have h_loc_7450 := level_condition_and_coefficient_eq (permute_integer_functions (galois_ideal_permutation S σ)) (Module.finrank K M) h_arg_10621 F.range
    (restrict_add_end (permute_integer_functions (galois_ideal_permutation S σ)) F.range hR) (fun _ => rfl)
  have hcong := endomorphism_invariants_congr _ _ (Module.finrank K M) e he
  refine ⟨hcong.1.2 (h_loc_7450.1.2 h_finite_96), ?_⟩
  rw [hcong.2, h_loc_7450.2, h_loc_560, Nat.cast_prod, ← Finset.prod_coe_sort S]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hp := hS p.1 p.2
  rw [hlo_133 p, Nat.cast_div (ideal_index_dvd_finrank p.1 hp)]
  exact_mod_cast (Nat.pos_of_ne_zero (by have := (ideal_index_bounds (M := M) p.1 hp).1; omega)).ne'

end ScaleSeparationBounds

end submodule_group_condition_8

end two_operator_vanishing_principle

end Deduction_1
