import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusPrimeSet_M20871
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.EncardGeOfShortVector_M51919
import P.UnitSubgroup_M63431
import P.PrincipalIdealMultiplicity_M53333
import P.CountSpanEqZeroOfNotMem_M07319
import P.ExistsUniformPrincipalPower_M02017
import P.MemSUnitSubgroup_M37870
import P.MemSUnitSubgroup_M09203
import P.ExistsSublatticeGenerators_M04815
import P.DvdTorsionOrderOfPrimitiveRoot_M17010
import P.ExistsManyUnitPowerRepresentatives_M30302

namespace Deduction_1.IdealSeries.differential_continuity_condition_2

open NumberField NumberField.InfinitePlace Complex

noncomputable section

variable {K : Type} [Field K] [NumberField K]

private lemma maximal_ideal_ne_bot_1 (p : Ideal (𝓞 K)) (hp : p.IsMaximal) : p ≠ ⊥ :=
  (Ideal.bot_lt_of_maximal p (RingOfIntegers.not_isField K)).ne'

private lemma prime_power_multiplicity (p q : Ideal (𝓞 K)) (hp : p.IsMaximal) (m : ℕ) :
    two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector K (p ^ m) q = if q = p then m else 0 := by
  unfold two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector
  have hirr : Irreducible p := (Ideal.prime_of_isPrime (maximal_ideal_ne_bot_1 p hp) hp.isPrime).irreducible
  rw [UniqueFactorizationMonoid.normalizedFactors_pow,
    UniqueFactorizationMonoid.normalizedFactors_irreducible hirr, normalize_eq, Multiset.count_nsmul,
    Multiset.count_singleton]
  split_ifs <;> simp

theorem exists_s_unit_representatives {n : ℕ} (hn : 3 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ n)
    (S : Finset (Ideal (𝓞 K))) (hS : ∀ p ∈ S, p.IsMaximal) :
    ∃ F : Finset Kˣ, n ^ (S.card + nrComplexPlaces K) ≤ F.card ∧
      (∀ u ∈ F, u ∈ two_operator_vanishing_principle.submodule_group_condition_8.s_unit_subgroup K S) ∧
      ∀ u ∈ F, ∀ v ∈ F, u * v⁻¹ ∈ unit_subgroup K n → u = v := by
  classical
  obtain ⟨V, hV⟩ := principal_ideal_multiplicity S hS
  obtain ⟨m, hm0, hm⟩ := (exists_uniform_principal_power (K := K))
  set U := two_operator_vanishing_principle.submodule_group_condition_8.s_unit_subgroup K S with hU
  have hmul : ∀ x y : Kˣ, Multiplicative.toAdd (V (x * y)) =
      Multiplicative.toAdd (V x) + Multiplicative.toAdd (V y) := by
    intro x y; rw [map_mul, toAdd_mul]
  have hinv : ∀ x : Kˣ, Multiplicative.toAdd (V x⁻¹) = - Multiplicative.toAdd (V x) := by
    intro x; rw [map_inv, toAdd_inv]
  have h_loc_4489 : ∀ (x : Kˣ) (k : ℤ), Multiplicative.toAdd (V (x ^ k)) =
      k • Multiplicative.toAdd (V x) := by
    intro x k; rw [map_zpow, toAdd_zpow]
  have h_loc_12331 : ∀ (x : Kˣ) (k : ℕ), Multiplicative.toAdd (V (x ^ k)) =
      k • Multiplicative.toAdd (V x) := by
    intro x k; rw [map_pow, toAdd_pow]
  let Λ : Submodule ℤ (S → ℤ) :=
    { carrier := {w | ∃ u ∈ U, Multiplicative.toAdd (V u) = w}
      add_mem' := by
        rintro _ _ ⟨u, hu, rfl⟩ ⟨v, wed_100, rfl⟩
        exact ⟨u * v, U.mul_mem hu wed_100, hmul u v⟩
      zero_mem' := ⟨1, U.one_mem, by rw [map_one, toAdd_one]⟩
      smul_mem' := by
        rintro c _ ⟨u, hu, rfl⟩
        exact ⟨u ^ c, U.zpow_mem hu c, h_loc_4489 u c⟩ }
  have h_iff_19 : ∀ u ∈ U, Multiplicative.toAdd (V u) ∈ Λ := fun u hu => ⟨u, hu, rfl⟩
  let ι₀ : (𝓞 K)ˣ →* Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom
  have h_inj_177 : ∀ u : (𝓞 K)ˣ, ((ι₀ u : Kˣ) : K) = ((u : 𝓞 K) : K) := fun u => rfl
  have h_loc_5566 : ∀ u : (𝓞 K)ˣ, ι₀ u ∈ U := by
    intro u
    refine mem_s_unit_subgroup S (u : 𝓞 K) (ι₀ u) (h_inj_177 u) ?_
    intro q hq hle
    rw [Ideal.span_singleton_eq_top.mpr u.isUnit, top_le_iff] at hle
    exact absurd hle hq.ne_top
  have h_loc_7267 : ∀ u : (𝓞 K)ˣ, Multiplicative.toAdd (V (ι₀ u)) = 0 := by
    intro u; funext p
    rw [hV (u : 𝓞 K) (ι₀ u) (h_inj_177 u) p, Pi.zero_apply]
    unfold two_operator_vanishing_principle.submodule_group_condition_8.encard_ge_of_short_vector
    rw [Ideal.span_singleton_eq_top.mpr u.isUnit, ← Ideal.one_eq_top,
      UniqueFactorizationMonoid.normalizedFactors_one, Multiset.count_zero, Nat.cast_zero]
  have h_loc_6107 : ∀ p : S, ∃ π ∈ U,
      Multiplicative.toAdd (V π) = (m : ℤ) • Pi.single p (1 : ℤ) := by
    intro p
    have h_loc_6878 := hS p.1 p.2
    obtain ⟨x, hx⟩ := hm p.1 (maximal_ideal_ne_bot_1 p.1 h_loc_6878)
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [Ideal.span_singleton_eq_bot.mpr rfl] at hx
      exact (pow_ne_zero m (maximal_ideal_ne_bot_1 p.1 h_loc_6878)) hx.symm
    have hxK : (x : K) ≠ 0 := by exact_mod_cast hx0
    refine ⟨Units.mk0 (x : K) hxK, ?_, ?_⟩
    · refine mem_s_unit_subgroup S x _ rfl ?_
      intro q hq hle
      rw [hx] at hle
      have hpq : p.1 ≤ q := by
        have := hq.isPrime
        exact Ideal.IsPrime.le_of_pow_le hle
      rw [← h_loc_6878.eq_of_le hq.ne_top hpq]
      exact p.2
    · funext q
      rw [hV x _ rfl q, hx, prime_power_multiplicity p.1 q.1 h_loc_6878 m]
      by_cases h : q = p
      · subst h; simp
      · have h' : q.1 ≠ p.1 := fun h' => h (Subtype.ext h')
        simp [h, h']
  choose π h_loc_10981 h_loc_12179 using h_loc_6107
  have hΛ : ∀ v : S → ℤ, (m : ℤ) • v ∈ Λ := by
    intro v
    have wed_100 : (m : ℤ) • v = ∑ p : S, v p • Multiplicative.toAdd (V (π p)) := by
      funext q
      simp [h_loc_12179, Finset.sum_apply, Pi.single_apply, mul_comm]
    rw [wed_100]
    exact Λ.sum_mem fun p _ => Λ.smul_mem _ (h_iff_19 _ (h_loc_10981 p))
  obtain ⟨b, h_loc_23906, hb⟩ := exists_sublattice_generators Λ (m := (m : ℤ)) (by exact_mod_cast hm0) hΛ (n : ℤ)
  have h_exists_49 : ∀ i, ∃ u ∈ U, Multiplicative.toAdd (V u) = b i := fun i => h_loc_23906 i
  choose s hsU qua_113 using h_exists_49
  have form_nonneg_of_mem : 0 < n := by omega
  obtain ⟨F₀, h_arg_5260, hF₀⟩ := exists_many_unit_power_representatives form_nonneg_of_mem (dvd_torsion_order_of_primitive_root form_nonneg_of_mem hζ)
  let f : (𝓞 K)ˣ × (S → Fin n) → Kˣ := fun a => ι₀ a.1 * ∏ i, s i ^ (a.2 i : ℕ)
  have hfU : ∀ a, f a ∈ U := fun a =>
    U.mul_mem (h_loc_5566 a.1) (U.prod_mem fun i _ => U.pow_mem (hsU i) _)
  have h_ne_zero_128 : ∀ a, Multiplicative.toAdd (V (f a)) = ∑ i, ((a.2 i : ℕ) : ℤ) • b i := by
    intro a
    simp only [f, hmul, h_loc_7267, zero_add, map_prod, toAdd_prod, h_loc_12331, qua_113, natCast_zsmul]
  have key : ∀ a ∈ F₀ ×ˢ (Finset.univ : Finset (S → Fin n)),
      ∀ a' ∈ F₀ ×ˢ (Finset.univ : Finset (S → Fin n)), f a * (f a')⁻¹ ∈ unit_subgroup K n → a = a' := by
    rintro ⟨u, c⟩ ha ⟨u', c'⟩ ha' ten_101
    simp only [Finset.mem_product, Finset.mem_univ, and_true] at ha ha'
    obtain ⟨β, hβ⟩ := ten_101
    simp only [powMonoidHom_apply] at hβ
    have h_mem_1364 : β ∈ U :=
      mem_s_unit_subgroup_1 S form_nonneg_of_mem β (hβ ▸ U.mul_mem (hfU _) (U.inv_mem (hfU _)))
    have hsum : ∑ i, (((c i : ℕ) : ℤ) - ((c' i : ℕ) : ℤ)) • b i =
        (n : ℤ) • Multiplicative.toAdd (V β) := by
      have h1 := congrArg (fun x => Multiplicative.toAdd (V x)) hβ
      simp only [hmul, hinv, h_loc_12331, h_ne_zero_128] at h1
      rw [natCast_zsmul, h1]
      simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_add_neg, add_smul, neg_smul,
        Finset.sum_add_distrib, Finset.sum_neg_distrib]
    have hc : c = c' := by
      funext i
      have hd := hb _ _ (h_iff_19 β h_mem_1364) hsum i
      have h1 := (c i).isLt
      have h2 := (c' i).isLt
      have h3 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
      apply Fin.ext
      omega
    subst hc
    have hβ' : β ^ n = ι₀ (u * u'⁻¹) := by
      rw [hβ, map_mul, map_inv]
      simp only [f]
      group
    have h_mem_2388 : V β = 1 := by
      have h1 := congrArg (fun x => Multiplicative.toAdd (V x)) hβ'
      simp only [h_loc_12331, h_loc_7267] at h1
      have h2 : Multiplicative.toAdd (V β) = 0 := by
        rcases smul_eq_zero.mp h1 with h | h
        · omega
        · exact h
      exact toAdd_eq_zero.mp h2
    obtain ⟨γ, hγ⟩ := principal_ideal_index_formula S hS V hV β h_mem_1364 h_mem_2388
    have h_loc_1271 : ι₀ γ = β := Units.ext (by rw [h_inj_177]; exact hγ)
    have h_ne_zero_489 : u * u'⁻¹ = γ ^ n := by
      apply Units.map_injective (f := (algebraMap (𝓞 K) K).toMonoidHom)
        (IsFractionRing.injective (𝓞 K) K)
      change ι₀ (u * u'⁻¹) = ι₀ (γ ^ n)
      rw [map_pow, h_loc_1271, hβ']
    have huu' : u = u' := hF₀ u ha u' ha' ⟨γ, h_ne_zero_489⟩
    rw [huu']
  refine ⟨(F₀ ×ˢ (Finset.univ : Finset (S → Fin n))).image f, ?_, ?_, ?_⟩
  · have hinj : Set.InjOn f ↑(F₀ ×ˢ (Finset.univ : Finset (S → Fin n))) := by
      intro a ha a' ha' h
      exact key a ha a' ha' ⟨1, by simp [h]⟩
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe]
    have hrank : nrComplexPlaces K ≤ Units.rank K + 1 := by
      have h1 := card_eq_nrRealPlaces_add_nrComplexPlaces (K := K)
      unfold Units.rank
      omega
    calc n ^ (S.card + nrComplexPlaces K) ≤ n ^ (S.card + (Units.rank K + 1)) :=
          Nat.pow_le_pow_right form_nonneg_of_mem (by omega)
      _ = n ^ (Units.rank K + 1) * n ^ S.card := by rw [pow_add, mul_comm]
      _ ≤ F₀.card * n ^ S.card := Nat.mul_le_mul_right _ h_arg_5260
  · intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    exact hfU a
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hy
    rw [key a ha a' ha' hxy]

end

end Deduction_1.IdealSeries.differential_continuity_condition_2
