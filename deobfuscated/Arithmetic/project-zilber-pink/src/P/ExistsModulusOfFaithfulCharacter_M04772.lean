import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.GaloisCharacterOnIdealMul_M43736
import P.IsCyclicOfInjectiveCharacter_M75715
import P.ExistsPrimeOrderOddMul_M78815
import P.NumberFieldTowerEstimate_M03399
import P.GaloisTowerPrimitiveRoot_M78813
import P.PowMemZpowersPowIff_M01647
import P.CyclotomicTowerCharacterBound_M15976
import P.ExistsIntegerPrescribedSigns_M09664
import P.RealPlaceSignSeparation_M50553
import P.GaloisCharacterPrimePow_M67078
import P.ComplexExtensionIdealBound_M50327
import P.NormSubOneMem_M31908

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma primitive_pow_eq_iff_zmod {L' : Type} [Field L'] [NumberField L'] {Q : ℕ} {ζ : 𝓞 L'}
    (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (a b : ℕ) : ζ ^ a = ζ ^ b ↔ ((a : ZMod Q) = b) := by
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.mpr ⟨Q, hQ, hζ.pow_eq_one⟩
  rw [ZMod.natCast_eq_natCast_iff, hζ.eq_orderOf]
  exact hfin.pow_eq_pow_iff_modEq

private lemma ideal_mul_ne_bot {R : Type} [CommRing R] [IsDomain R] (I J : Ideal R) (hI : I ≠ ⊥)
    (blo_104 : J ≠ ⊥) : I * J ≠ ⊥ := by
  rw [← Ideal.zero_eq_bot] at hI blo_104 ⊢
  exact mul_ne_zero hI blo_104

private lemma cyclic_involution_unique {G : Type} [Group G] [Finite G] [IsCyclic G] (x y : G)
    (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) (hx1 : x ≠ 1) (hy1 : y ≠ 1) : x = y := by
  classical
  have := Fintype.ofFinite G
  have hle := IsCyclic.card_pow_eq_one_le (α := G) (n := 2) (by norm_num)
  by_contra hxy
  have hsub : ({1, x, y} : Finset G) ⊆ Finset.univ.filter (fun a : G => a ^ 2 = 1) := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [hx, hy]
  have hcard : ({1, x, y} : Finset G).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hxy]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨Ne.symm hx1, Ne.symm hy1⟩
  have h3 := Finset.card_le_card hsub
  have h4 : (Finset.univ.filter (fun a : G => a ^ 2 = 1)).card ≤ 2 := by convert hle
  omega

theorem exists_modulus_of_faithful_character_1 (hH : ideal_character_series_continuation) (h₁ : galois_measure_principle) (h₂ : galois_coefficient_condition)
    {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) :
    ∃ m₀ : Ideal (𝓞 K), m₀ ≠ ⊥ ∧ (∀ p : Ideal (𝓞 K), p.IsMaximal → (m₀ ≤ p ↔ ideal_galois_condition K L p)) ∧
      ∀ m : Ideal (𝓞 K), m ≠ ⊥ → m ≤ m₀ → ∀ v ∈ real_places_1 K L, ∃ b : 𝓞 K, b ≠ 0 ∧ b - 1 ∈ m ∧
        embedding_of_isReal v.2 (b : K) < 0 ∧
        (∀ w ∈ real_places_1 K L, w ≠ v → 0 < embedding_of_isReal w.2 (b : K)) ∧
        galois_character_on_ideal K L ψ (Ideal.span {b}) = -1 := by
  classical
  have hab : ∀ a b : Gal(L/K), a * b = b * a := fun a b => hψ (by rw [map_mul, map_mul, mul_comm])
  have hcyc : IsCyclic Gal(L/K) := is_cyclic_of_injective_character ψ hψ
  obtain ⟨m₀, hm₀, h_arg_3522, -⟩ := h₁ K L hcyc
  refine ⟨m₀, hm₀, h_arg_3522, ?_⟩
  intro m hm h_le_1495 v wed_100
  obtain ⟨g₀, hg₀⟩ := hcyc.exists_generator
  have h_le_2458 : orderOf g₀ = Nat.card Gal(L/K) := orderOf_eq_card_of_forall_mem_zpowers hg₀
  have form_nonneg_of_mem : 0 < orderOf g₀ := orderOf_pos g₀
  obtain ⟨q₀, hq₀, -, h_arg_7688, u, hu, hfu⟩ := exists_maximal_ideal_of_abelian_galois hab g₀ (𝔞 := ⊤) top_ne_bot
  have h_loc_5199 : orderOf (frobenius_scaling_of_pow_mem_subring K L q₀) = orderOf g₀ := by rw [hfu]; exact hu.symm.orderOf_pow
  have h_ne_157 : q₀ ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField hq₀ (NumberField.RingOfIntegers.not_isField K)
  have hN₀ : 2 ≤ Ideal.absNorm q₀ := by
    have h0 : Ideal.absNorm q₀ ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
    have h1 : Ideal.absNorm q₀ ≠ 1 := by rw [Ne, Ideal.absNorm_eq_one_iff]; exact hq₀.ne_top
    omega
  obtain ⟨Q, hQ, -, h_loc_7919, j, hj, h_loc_11950⟩ := exists_prime_order_odd_mul hN₀ form_nonneg_of_mem 2
  have h_ne_zero_368 : 0 < Q := hQ.pos
  have : Fact Q.Prime := ⟨hQ⟩
  have h_loc_21065 : (Q : 𝓞 K) ∉ q₀ := by
    intro hmem
    have hN : ((Ideal.absNorm q₀ : ℕ) : 𝓞 K) ∈ q₀ := Ideal.absNorm_mem q₀
    obtain ⟨a, b, h_lt_1109⟩ :=
      Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hQ).mpr h_loc_7919)
    have h1 : (((a * Q + b * Ideal.absNorm q₀ : ℤ)) : 𝓞 K) ∈ q₀ := by
      push_cast
      exact q₀.add_mem (q₀.mul_mem_left _ hmem) (q₀.mul_mem_left _ hN)
    rw [h_lt_1109, Int.cast_one] at h1
    exact hq₀.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  obtain ⟨L', _, _, _, _, _, _, ζ, hζ, h_loc_9240, hunr⟩ :=
    number_field_tower_estimate (K := K) (L := L) hQ
  have h_loc_7915 : ∀ g : Gal(L'/K), ∃ a : ℕ, g • ζ = ζ ^ a := by
    intro g
    have h1 : (g • ζ) ^ Q = 1 := by rw [← smul_pow', hζ.pow_eq_one, smul_one]
    obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
    exact ⟨i, hi.symm⟩
  have hab' : ∀ a b : Gal(L'/K), a * b = b * a := by
    intro a b
    obtain ⟨i, hi⟩ := h_loc_7915 a
    obtain ⟨j, hj⟩ := h_loc_7915 b
    refine galois_tower_primitive_root hζ h_loc_9240 ?_ ?_
    · change AlgEquiv.restrictNormalHom L (a * b) = AlgEquiv.restrictNormalHom L (b * a)
      rw [map_mul, map_mul, hab]
    · rw [mul_smul, mul_smul, hi, hj, smul_pow', smul_pow', hi, hj, ← pow_mul, ← pow_mul, mul_comm]
  have h_loc_5606 := hunr q₀ hq₀ h_loc_21065 h_arg_7688
  obtain ⟨h_le_5518, h_loc_4150⟩ := galois_primitive_root_action hζ h_loc_9240 hab hab' hq₀ h_loc_21065 h_arg_7688 h_loc_5606
  have h_irred_35 : ∀ k : ℕ, frobenius_scaling_of_pow_mem_subring K L' q₀ ^ k • ζ = ζ ^ (Ideal.absNorm q₀) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_smul, h_loc_4150, smul_pow', ih, ← pow_mul, ← pow_succ]
  have hres : ∀ k : ℕ, (frobenius_scaling_of_pow_mem_subring K L' q₀ ^ k).restrictNormal L = frobenius_scaling_of_pow_mem_subring K L q₀ ^ k := by
    intro k
    change AlgEquiv.restrictNormalHom L (frobenius_scaling_of_pow_mem_subring K L' q₀ ^ k) = _
    rw [map_pow]
    exact congrArg (· ^ k) h_le_5518
  obtain ⟨φ, c, hφ, hconj, h_arg_11130, nor_101⟩ := cyclotomic_tower_character_bound (L' := L') h_ne_zero_368 hζ v wed_100
  obtain ⟨k, hk⟩ : 2 ∣ orderOf g₀ := by
    rw [h_le_2458, ← nor_101]; exact orderOf_dvd_natCard _
  have matrix_comparison_of_local_data : 0 < k := by omega
  have hj1 : j % 2 = 1 := Nat.odd_iff.mp hj
  have hj0 : 0 < j := by omega
  have h_loc_10817 : (frobenius_scaling_of_pow_mem_subring K L q₀ ^ (k * j)) ^ 2 = 1 := by
    rw [← pow_mul, show k * j * 2 = orderOf (frobenius_scaling_of_pow_mem_subring K L q₀) * j by rw [h_loc_5199, hk]; ring, pow_mul,
      pow_orderOf_eq_one, one_pow]
  have h_ne_154 : frobenius_scaling_of_pow_mem_subring K L q₀ ^ (k * j) ≠ 1 := by
    intro h1
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [h_loc_5199, hk] at hd
    obtain ⟨t, ht⟩ := hd
    have : j = 2 * t := by
      have h2 : k * j = k * (2 * t) := by rw [ht]; ring
      exact Nat.eq_of_mul_eq_mul_left matrix_comparison_of_local_data h2
    omega
  have h_loc_1976 : (c.restrictNormal L) ^ 2 = 1 := by rw [← nor_101]; exact pow_orderOf_eq_one _
  have h_ne_85 : c.restrictNormal L ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at nor_101; omega
  have extension_size_le : c.restrictNormal L = frobenius_scaling_of_pow_mem_subring K L q₀ ^ (k * j) :=
    cyclic_involution_unique _ _ h_loc_1976 h_loc_10817 h_ne_85 h_ne_154
  have hx2 : (((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ (k * j)) ^ 2 = 1 := by
    rw [← pow_mul, show k * j * 2 = orderOf ((Ideal.absNorm q₀ : ℕ) : ZMod Q) by rw [h_loc_11950, hk]; ring,
      pow_orderOf_eq_one]
  have hx1 : ((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ (k * j) ≠ 1 := by
    intro h1
    have hd := orderOf_dvd_of_pow_eq_one h1
    rw [h_loc_11950, hk] at hd
    have := Nat.le_of_dvd (by positivity) hd
    nlinarith
  have hx : ((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ (k * j) = -1 := by
    rw [pow_two] at hx2
    rcases mul_self_eq_one_iff.mp hx2 with h | h
    · exact absurd h hx1
    · exact h
  have h_loc_16455 : ((Q - 1 : ℕ) : ZMod Q) = -1 := by
    rw [Nat.cast_sub hQ.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hcF : c = frobenius_scaling_of_pow_mem_subring K L' q₀ ^ (k * j) := by
    refine galois_tower_primitive_root hζ h_loc_9240 ?_ ?_
    · rw [hres, extension_size_le]
    · rw [h_arg_11130, h_irred_35, primitive_pow_eq_iff_zmod hζ h_ne_zero_368, Nat.cast_pow, hx, h_loc_16455]
  set H : Subgroup Gal(L'/K) := Subgroup.zpowers (frobenius_scaling_of_pow_mem_subring K L' q₀) with h_arg_11003
  set E := IntermediateField.fixedField H with h_loc_18443
  have h_mem_1800 : c ∈ H := by rw [hcF]; exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _
  have hw₀ := real_place_of_conj_mem H φ c hconj h_mem_1800
  set w₀ : InfinitePlace E := InfinitePlace.mk (φ.comp (algebraMap E L')) with h_arg_10341
  have h_loc_22499 : w₀.comap (algebraMap K E) = v.1 := by
    rw [h_arg_10341, InfinitePlace.comap_mk, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq, hφ,
      InfinitePlace.mk_embedding]
  have h_loc_379 : (Q : 𝓞 E) ≠ 0 := Nat.cast_ne_zero.mpr hQ.ne_zero
  have h_loc_13915 : Ideal.span {(Q : 𝓞 E)} * m.map (algebraMap (𝓞 K) (𝓞 E)) ≠ ⊥ :=
    ideal_mul_ne_bot _ _ (by rwa [Ne, Ideal.span_singleton_eq_bot]) (Ideal.map_ne_bot_of_ne_bot hm)
  obtain ⟨γ, h_ne_zero_669, h_loc_14981, h_arg_14831, h_lt_93⟩ := exists_integer_prescribed_signs h_loc_13915 w₀ hw₀
  have h_loc_791 : γ - 1 ∈ Ideal.span {(Q : 𝓞 E)} := Ideal.mul_le_left h_loc_14981
  have h_le_3720 : γ - 1 ∈ m.map (algebraMap (𝓞 K) (𝓞 E)) := Ideal.mul_le_right h_loc_14981
  have hb1 : Algebra.intNorm (𝓞 K) (𝓞 E) γ - 1 ∈ m := norm_sub_one_mem m h_le_3720
  have h_le_7069 : ((Algebra.intNorm (𝓞 K) (𝓞 E) γ : 𝓞 K) : K) = Algebra.norm K (γ : E) :=
    Algebra.algebraMap_intNorm (A := 𝓞 K) (K := K) (L := E) (B := 𝓞 E) γ
  have h_loc_6850 : (γ : E) ≠ 0 := by exact_mod_cast h_ne_zero_669
  have h_loc_25190 := real_place_sign_separation (K := K) h_loc_6850 w₀ hw₀ h_arg_14831 h_lt_93
  have hbv : embedding_of_isReal v.2 ((Algebra.intNorm (𝓞 K) (𝓞 E) γ : 𝓞 K) : K) < 0 := by
    rw [h_le_7069]; exact (h_loc_25190 v.1 v.2).1 h_loc_22499
  have hbw : ∀ w ∈ real_places_1 K L, w ≠ v →
      0 < embedding_of_isReal w.2 ((Algebra.intNorm (𝓞 K) (𝓞 E) γ : 𝓞 K) : K) := by
    intro w _ hwv
    rw [h_le_7069]
    exact (h_loc_25190 w.1 w.2).2 (by rw [h_loc_22499]; exact fun h => hwv (Subtype.ext h.symm))
  have analytic_polynomial_condition_of_special_linear : Algebra.intNorm (𝓞 K) (𝓞 E) γ ≠ 0 := by
    intro h
    rw [h] at hbv
    simp at hbv
  have h_ne_214 : Ideal.span {γ} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_loc_10616 : IsCoprime (Ideal.span {γ}) (Ideal.span {(Q : 𝓞 E)}) := by
    rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
    have h1 : (1 : 𝓞 E) = γ - (γ - 1) := by ring
    rw [h1]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mem_span_singleton_self γ))
      (Ideal.mem_sup_right h_loc_791)
  have h_loc_296 : ∀ P : Ideal (𝓞 E), P.IsMaximal → Ideal.span {γ} ≤ P →
      ¬ ideal_galois_condition K L' (P.under (𝓞 K)) := by
    intro P hP h_loc_6140 h_loc_2301
    have h_mem_183 : γ ∈ P := h_loc_6140 (Ideal.mem_span_singleton_self γ)
    have h_loc_6878 : (P.under (𝓞 K)).IsMaximal := Ideal.IsMaximal.under _ _
    have h1 : γ - 1 ∈ P := by
      by_cases hQp : (Q : 𝓞 K) ∈ P.under (𝓞 K)
      · have hQP : (Q : 𝓞 E) ∈ P := by
          have h2 : algebraMap (𝓞 K) (𝓞 E) (Q : 𝓞 K) ∈ P := hQp
          rwa [map_natCast] at h2
        exact (Ideal.span_singleton_le_iff_mem P).mpr hQP h_loc_791
      · have hL : ideal_galois_condition K L (P.under (𝓞 K)) := by
          by_contra four_mul_sq_le_size
          exact hunr _ h_loc_6878 hQp four_mul_sq_le_size h_loc_2301
        have hmp : m ≤ P.under (𝓞 K) := h_le_1495.trans ((h_arg_3522 _ h_loc_6878).mpr hL)
        exact Ideal.map_le_iff_le_comap.mpr hmp h_le_3720
    have h3 := P.sub_mem h_mem_183 h1
    rw [sub_sub_cancel] at h3
    exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr h3)
  obtain ⟨g, h_arg_5246, h_loc_20597⟩ := galois_tower_place_comparison (K := K) (E := E) (L := L) (L' := L') hab' ψ
    hζ.pow_eq_one h_ne_214 h_loc_10616 h_loc_296
  rw [Ideal.relNorm_singleton] at h_arg_5246
  have h_loc_17859 := single_negative_place_congruence h_ne_zero_669 h_loc_791 w₀ hw₀ h_arg_14831 h_lt_93
  have hfix : IntermediateField.fixingSubgroup E = H := IntermediateField.fixingSubgroup_fixedField H
  have h_loc_10879 : g.restrictScalars K ∈ H := by
    rw [← hfix, IntermediateField.mem_fixingSubgroup_iff]
    intro z hz
    exact g.commutes ⟨z, hz⟩
  have h_loc_21355 : (g.restrictScalars K) • ζ = c • ζ := by
    change g • ζ = c • ζ
    rw [h_loc_20597, h_arg_11130, primitive_pow_eq_iff_zmod hζ h_ne_zero_368, h_loc_17859, h_loc_16455]
  obtain ⟨t, ht⟩ := (mem_powers_iff_mem_zpowers).mpr (H.mul_mem (H.inv_mem h_mem_1800) h_loc_10879)
  have ht' : frobenius_scaling_of_pow_mem_subring K L' q₀ ^ t = c⁻¹ * g.restrictScalars K := ht
  have h_loc_24116 : frobenius_scaling_of_pow_mem_subring K L' q₀ ^ t • ζ = ζ := by
    rw [ht', mul_smul, h_loc_21355, inv_smul_smul]
  have h_loc_18819 : ((Ideal.absNorm q₀ : ℕ) : ZMod Q) ^ t = 1 := by
    rw [h_irred_35] at h_loc_24116
    have h2 : ζ ^ (Ideal.absNorm q₀) ^ t = ζ ^ 1 := by rw [pow_one]; exact h_loc_24116
    have h3 := (primitive_pow_eq_iff_zmod hζ h_ne_zero_368 _ _).mp h2
    rwa [Nat.cast_pow, Nat.cast_one] at h3
  have h_loc_20095 : frobenius_scaling_of_pow_mem_subring K L q₀ ^ t = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    rw [h_loc_5199]
    have hd := orderOf_dvd_of_pow_eq_one h_loc_18819
    rw [h_loc_11950] at hd
    exact (Nat.dvd_mul_right _ _).trans hd
  have hlo_102 : AlgEquiv.restrictNormalHom L c = AlgEquiv.restrictNormalHom L (g.restrictScalars K) := by
    have h1 : AlgEquiv.restrictNormalHom L (c⁻¹ * g.restrictScalars K) = 1 := by
      rw [← ht']
      exact (hres t).trans h_loc_20095
    rwa [map_mul, map_inv, inv_mul_eq_one] at h1
  refine ⟨Algebra.intNorm (𝓞 K) (𝓞 E) γ, analytic_polynomial_condition_of_special_linear, hb1, hbv, hbw, ?_⟩
  rw [h_arg_5246]
  change ((ψ (AlgEquiv.restrictNormalHom L (g.restrictScalars K)) : ℂˣ) : ℂ) = -1
  rw [← hlo_102]
  exact faithful_character_involution ψ hψ nor_101

end

end two_operator_vanishing_principle

end Deduction_1
