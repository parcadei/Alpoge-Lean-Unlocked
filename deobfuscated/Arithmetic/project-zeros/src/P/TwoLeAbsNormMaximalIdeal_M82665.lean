import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.CardGaloisIndexType_M27301
import P.ExistsPrimeOrderOddMul_M78815
import P.NumberFieldTowerEstimate_M03399
import P.ExistsGaloisExtensionOfBounds_M21565
import P.GaloisPrimitiveRootComparison_M13813
import P.PowMemZpowersPowIff_M01647
import P.GaloisTowerRestriction_M58448

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

noncomputable section

private lemma mul_comm_of_injective_character {G : Type} [Group G] [Finite G] (ψ : G →* ℂˣ)
    (hψ : Function.Injective ψ) (a b : G) : a * b = b * a := by
  have := is_cyclic_of_injective_character ψ hψ
  let : CommGroup G := IsCyclic.commGroup
  exact mul_comm a b

private lemma galois_pow_smul_root {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] {g : Gal(M/K)} {ζ : 𝓞 M} {e : ℕ} (h : g • ζ = ζ ^ e) (k : ℕ) :
    (g ^ k) • ζ = ζ ^ (e ^ k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_smul, h, smul_pow', ih, ← pow_mul, pow_succ]

private lemma mod_eq_of_primitive_pow_eq {R : Type} [CommRing R] {ζ : R} {Q a b : ℕ}
    (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (h : ζ ^ a = ζ ^ b) : a ≡ b [MOD Q] := by
  have hfin : IsOfFinOrder ζ := isOfFinOrder_iff_pow_eq_one.2 ⟨Q, hQ, hζ.pow_eq_one⟩
  rw [hζ.eq_orderOf]
  exact hfin.pow_eq_pow_iff_modEq.1 h

private lemma pow_eq_of_mod_eq {G : Type} [Monoid G] {y : G} {n k l : ℕ} (hn : 0 < n)
    (h : y ^ n = 1) (exists_compatible_local_transform : k ≡ l [MOD n]) : y ^ k = y ^ l := by
  have hfin : IsOfFinOrder y := isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, h⟩
  exact hfin.pow_eq_pow_iff_modEq.2 (exists_compatible_local_transform.of_dvd (orderOf_dvd_of_pow_eq_one h))

private lemma two_le_abs_norm_maximal_ideal {K : Type} [Field K] [NumberField K] {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) : 2 ≤ Ideal.absNorm p := by
  have hbot : p ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hp (RingOfIntegers.not_isField K)
  have h0 : Ideal.absNorm p ≠ 0 := fun h => hbot (Ideal.absNorm_eq_zero_iff.1 h)
  have h1 : Ideal.absNorm p ≠ 1 := fun h => hp.ne_top (Ideal.absNorm_eq_one_iff.1 h)
  omega

private lemma prime_not_mem_of_abs_norm_lt {K : Type} [Field K] [NumberField K] {p : Ideal (𝓞 K)}
    (hp : p.IsMaximal) {Q : ℕ} (hQ : Q.Prime) (hlt : Ideal.absNorm p < Q) : (Q : 𝓞 K) ∉ p := by
  intro h
  have h2 := two_le_abs_norm_maximal_ideal hp
  have hnd : ¬ Q ∣ Ideal.absNorm p := fun hd => by
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hc : Nat.Coprime Q (Ideal.absNorm p) := (Nat.Prime.coprime_iff_not_dvd hQ).2 hnd
  obtain ⟨x, y, hxy⟩ := (Nat.isCoprime_iff_coprime.2 hc).map (Int.castRingHom (𝓞 K))
  simp only [eq_intCast, Int.cast_natCast] at hxy
  apply hp.ne_top
  rw [Ideal.eq_top_iff_one, ← hxy]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h) (Ideal.mul_mem_left _ _ (Ideal.absNorm_mem p))

private lemma galois_smul_primitive_root_eq_pow {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M] {Q : ℕ} {ζ : 𝓞 M} (hζ : IsPrimitiveRoot ζ Q) (hQ : 0 < Q) (g : Gal(M/K)) :
    ∃ e : ℕ, g • ζ = ζ ^ e := by
  have : NeZero Q := ⟨hQ.ne'⟩
  have h1 : (g • ζ) ^ Q = 1 := by rw [← smul_pow', hζ.pow_eq_one, smul_one]
  obtain ⟨i, -, hi⟩ := hζ.eq_pow_of_pow_eq_one h1
  exact ⟨i, hi.symm⟩

private lemma abelian_galois_tower {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Field M] [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
    [IsGalois K L] [IsGalois K M] (hab : ∀ a b : Gal(L/K), a * b = b * a) {Q₁ Q₂ : ℕ}
    {ζ₁ ζ₂ : 𝓞 M} (hζ₁ : IsPrimitiveRoot ζ₁ Q₁) (hζ₂ : IsPrimitiveRoot ζ₂ Q₂) (hQ₁ : 0 < Q₁)
    (hQ₂ : 0 < Q₂)
    (h_loc_9240 : ∀ g : Gal(M/K), (∀ x : L, g (algebraMap L M x) = algebraMap L M x) → g • ζ₁ = ζ₁ →
      g • ζ₂ = ζ₂ → g = 1) (a b : Gal(M/K)) : a * b = b * a := by
  have hz : ∀ {Q : ℕ} {ζ : 𝓞 M}, IsPrimitiveRoot ζ Q → 0 < Q →
      ((b * a)⁻¹ * (a * b)) • ζ = ζ := by
    intro Q ζ hζ hQ
    obtain ⟨e, he⟩ := galois_smul_primitive_root_eq_pow (K := K) hζ hQ a
    obtain ⟨f, hf⟩ := galois_smul_primitive_root_eq_pow (K := K) hζ hQ b
    have hc : (a * b) • ζ = (b * a) • ζ := by
      rw [mul_smul, mul_smul, hf, he, smul_pow', smul_pow', he, hf, ← pow_mul, ← pow_mul, mul_comm e f]
    rw [mul_smul, hc, inv_smul_smul]
  have hr : AlgEquiv.restrictNormalHom L ((b * a)⁻¹ * (a * b)) = 1 := by
    rw [map_mul, map_inv, map_mul, map_mul, hab (AlgEquiv.restrictNormalHom L a), inv_mul_cancel]
  have hL : ∀ x : L, ((b * a)⁻¹ * (a * b)) (algebraMap L M x) = algebraMap L M x := by
    intro x
    rw [← AlgEquiv.restrictNormal_commutes]
    change algebraMap L M ((AlgEquiv.restrictNormalHom L ((b * a)⁻¹ * (a * b))) x) = _
    rw [hr, AlgEquiv.one_apply]
  exact (inv_mul_eq_one.1 (h_loc_9240 _ hL (hz hζ₁ hQ₁) (hz hζ₂ hQ₂))).symm

open valuation_matches_extension in
private lemma galois_index_pow_card {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (m : Ideal (𝓞 K)) {n : ℕ} (hcard : Nat.card (galois_index_type K L m) = n)
    (hn : 0 < n) (x : galois_index_type K L m) : x ^ n = 1 := by
  have : Finite (galois_index_type K L m) := Nat.finite_of_card_ne_zero (by omega)
  have := galois_index_is_cancel_mul K L m
  have hfin : ∀ y : galois_index_type K L m, IsOfFinOrder y := by
    intro y
    obtain ⟨i, j, hij, h⟩ := Finite.exists_ne_map_eq_of_infinite (α := ℕ) (fun k => y ^ k)
    rw [isOfFinOrder_iff_pow_eq_one]
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · refine ⟨j - i, by omega, ?_⟩
      have h' : y ^ i * y ^ (j - i) = y ^ i * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one]
        exact h.symm
      exact mul_left_cancel h'
    · refine ⟨i - j, by omega, ?_⟩
      have h' : y ^ j * y ^ (i - j) = y ^ j * 1 := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le, mul_one]
        exact h
      exact mul_left_cancel h'
  have hbij : Function.Bijective (fun u : (galois_index_type K L m)ˣ => (u : galois_index_type K L m)) :=
    ⟨fun u v h => Units.ext h, fun y => ⟨(hfin y).isUnit.unit, (hfin y).isUnit.unit_spec⟩⟩
  have hc := Nat.card_eq_of_bijective _ hbij
  have hu := pow_card_eq_one' (x := (hfin x).isUnit.unit)
  rw [hc, hcard] at hu
  have hu' := congrArg Units.val hu
  rwa [Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at hu'

open valuation_matches_extension in
private lemma ideal_congruent_iff_quotient_eq {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] {m : Ideal (𝓞 K)} (x y : ideal_submonoid K m) :
    ideal_congruent K L m x.1 y.1 ↔ (x : galois_index_type K L m) = y :=
  (Con.eq (ideal_congruence K L m)).symm

private lemma quotient_coe_pow {M : Type} [Monoid M] (c : Con M) (x : M) (k : ℕ) :
    ((x ^ k : M) : c.Quotient) = (x : c.Quotient) ^ k :=
  map_pow c.mk' x k

theorem ideal_character_of_dirichlet_conditions (hH : ideal_character_series_continuation) (h₁ : galois_measure_principle) (h₂ : galois_coefficient_condition)
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (ψ : Gal(L/K) →* ℂˣ) (hψ : Function.Injective ψ) (m : Ideal (𝓞 K)) (hm : m ≠ ⊥)
    (h_loc_23217 : ∀ p : Ideal (𝓞 K), p.IsMaximal → ideal_galois_condition K L p → m ≤ p)
    (hidx : ideal_index_2 K L m = Module.finrank K L) {p q₀ : Ideal (𝓞 K)} (hp : p.IsMaximal)
    (hq₀ : q₀.IsMaximal) (projection_intertwines_matrix : IsCoprime p m) (h_arg_249 : IsCoprime q₀ m)
    (hgen : orderOf (frobenius_scaling_of_pow_mem_subring K L q₀) = Module.finrank K L) (a : ℕ)
    (ha : frobenius_scaling_of_pow_mem_subring K L p = frobenius_scaling_of_pow_mem_subring K L q₀ ^ a) : ideal_congruent K L m p (q₀ ^ a) := by
  classical
  have h_loc_13733 : ∀ a b : Gal(L/K), a * b = b * a := mul_comm_of_injective_character ψ hψ
  have hn : 0 < Module.finrank K L := Module.finrank_pos
  have hN₀ := two_le_abs_norm_maximal_ideal hq₀
  have h_lt_359 := two_le_abs_norm_maximal_ideal hp
  obtain ⟨Q₁, hQ₁, h_arg_9442, h_arg_4334, j₁, -, hj₁⟩ := exists_prime_order_odd_mul hN₀ hn
    (max (max (NumberField.discr L).natAbs (Ideal.absNorm q₀)) (max (Ideal.absNorm p) 2))
  obtain ⟨Q₂, hQ₂, h_arg_4273, h_arg_5146, j₂, -, hj₂⟩ := exists_prime_order_odd_mul h_lt_359 hn
    (max (max (max (NumberField.discr L).natAbs (Ideal.absNorm q₀)) (max (Ideal.absNorm p) 2)) Q₁)
  simp only [max_lt_iff] at h_arg_9442 h_arg_4273
  obtain ⟨⟨hd₁, h_arg_2634⟩, hp₁, h_arg_11116⟩ := h_arg_9442
  obtain ⟨⟨⟨hd₂, h_arg_12778⟩, hp₂, h_arg_2499⟩, h12⟩ := h_arg_4273
  have hdisc : ∀ {Q : ℕ}, (NumberField.discr L).natAbs < Q → ¬ (Q : ℤ) ∣ NumberField.discr L := by
    intro Q hQ hdvd
    have h1 : Q ∣ (NumberField.discr L).natAbs := by simpa using Int.natAbs_dvd_natAbs.2 hdvd
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.2 (NumberField.discr_ne_zero L)) h1
    omega
  have h_loc_9175 := prime_not_mem_of_abs_norm_lt hp hQ₁ hp₁
  have h_loc_17875 := prime_not_mem_of_abs_norm_lt hp hQ₂ hp₂
  have h_loc_13653 := prime_not_mem_of_abs_norm_lt hq₀ hQ₁ h_arg_2634
  have h_loc_11885 := prime_not_mem_of_abs_norm_lt hq₀ hQ₂ h_arg_12778
  obtain ⟨M, _, _, _, _, _, _, ζ₁, ζ₂, hζ₁, hζ₂, h_loc_9240, h_arg_7032⟩ :=
    exists_galois_extension_of_bounds (K := K) (L := L) hQ₁ hQ₂
  have h_loc_11320 := abelian_galois_tower h_loc_13733 hζ₁ hζ₂ hQ₁.pos hQ₂.pos h_loc_9240
  obtain ⟨g, h_mem_2490, hg₁, hg₂⟩ := galois_primitive_root_comparison hζ₁ hζ₂ h_loc_9240 hQ₁ hQ₂ (by omega)
    (hdisc hd₁) (hdisc hd₂) (frobenius_scaling_of_pow_mem_subring K L q₀ ^ a) (Ideal.absNorm q₀ ^ a) (Ideal.absNorm p)
    (fun h => h_arg_4334 (hQ₁.dvd_of_dvd_pow h)) h_arg_5146
  have h_loc_969 : ((Q₁ * Q₂ : ℕ) : 𝓞 K) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact Nat.mul_ne_zero hQ₁.ne_zero hQ₂.ne_zero
  have depth_mul_dist_le : m * Ideal.span {((Q₁ * Q₂ : ℕ) : 𝓞 K)} ≠ ⊥ := by
    intro h
    rcases Ideal.mul_eq_bot.1 h with h | h
    · exact hm h
    · exact h_loc_969 (Ideal.span_singleton_eq_bot.1 h)
  obtain ⟨q, hq, h_arg_3747, h_arg_4704, u, hu, hfq⟩ := exists_maximal_ideal_of_abelian_galois h_loc_11320 g depth_mul_dist_le
  rw [Ideal.isCoprime_iff_sup_eq] at h_arg_3747
  have hqm : IsCoprime q m := by
    rw [Ideal.isCoprime_iff_sup_eq, eq_top_iff, ← h_arg_3747]
    exact sup_le_sup_left Ideal.mul_le_left _
  have h_loc_1783 : ∀ {Q : ℕ}, Q ∣ Q₁ * Q₂ → (Q : 𝓞 K) ∉ q := by
    intro Q hQ h
    apply hq.ne_top
    rw [eq_top_iff, ← h_arg_3747]
    refine sup_le le_rfl (le_trans Ideal.mul_le_right ?_)
    rw [Ideal.span_singleton_le_iff_mem]
    obtain ⟨c, hc⟩ := hQ
    rw [hc, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ h
  have h_loc_14505 : (Q₁ : 𝓞 K) ∉ q := h_loc_1783 (dvd_mul_right _ _)
  have h_loc_21360 : (Q₂ : 𝓞 K) ∉ q := h_loc_1783 (dvd_mul_left _ _)
  have h_loc_433 : ¬ ideal_galois_condition K L q := by
    intro h
    apply hq.ne_top
    have h' := h_loc_23217 q hq h
    rw [Ideal.isCoprime_iff_sup_eq, sup_eq_left.2 h'] at hqm
    exact hqm
  obtain ⟨P, h_loc_1119, h_arg_6814⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 M) q
  have h_loc_3991 : P.under (𝓞 K) = q := h_arg_6814.over.symm
  have h_le_5627 : IsArithFrobAt (𝓞 K) (frobenius_scaling_of_pow_mem_subring K M q) P := exists_prime_above h_loc_11320 hq h_arg_4704 P h_loc_3991
  have h_ne_zero_31 : ∀ {Q : ℕ} {ζ : 𝓞 M}, IsPrimitiveRoot ζ Q → (Q : 𝓞 K) ∉ q →
      frobenius_scaling_of_pow_mem_subring K M q • ζ = ζ ^ Ideal.absNorm q := by
    intro Q ζ hζ hQ
    have hd : (Q : 𝓞 M) ∉ P := by
      intro h
      apply hQ
      rw [Ideal.mem_of_liesOver (P := P) (p := q)]
      simpa using h
    have := frobenius_root_of_unity (frobenius_scaling_of_pow_mem_subring K M q) P h_le_5627 hζ.pow_eq_one hd
    rwa [h_loc_3991] at this
  have hres : ∀ (h : Gal(M/K)) (k : ℕ), (h ^ k).restrictNormal L = (h.restrictNormal L) ^ k :=
    fun h k => map_pow (AlgEquiv.restrictNormalHom L) h k
  have h_loc_25106 : frobenius_scaling_of_pow_mem_subring K L q = frobenius_scaling_of_pow_mem_subring K L q₀ ^ (a * u) := by
    have h1 := galois_tower_prime_comparison (F := L) P (frobenius_scaling_of_pow_mem_subring K M q) h_le_5627
    have h_loc_14332 : (P.under (𝓞 L)).under (𝓞 K) = q := by rw [Ideal.under_under, h_loc_3991]
    have h2 := galois_eq_of_trivial_inertia h_loc_13733 (P.under (𝓞 L))
      (inertia_eq_bot_1 h_loc_433 _ h_loc_14332) _ h1
    rw [h_loc_14332] at h2
    rw [h2, hfq, hres, h_mem_2490, ← pow_mul]
  have h_loc_4927 : Ideal.absNorm q ≡ Ideal.absNorm q₀ ^ (a * u) [MOD Q₁] := by
    have e : ζ₁ ^ Ideal.absNorm q = ζ₁ ^ ((Ideal.absNorm q₀ ^ a) ^ u) := by
      rw [← h_ne_zero_31 hζ₁ h_loc_14505, hfq, galois_pow_smul_root hg₁ u]
    rw [pow_mul]
    exact mod_eq_of_primitive_pow_eq hζ₁ hQ₁.pos e
  have h_loc_18104 : Ideal.absNorm q ≡ Ideal.absNorm p ^ u [MOD Q₂] := by
    have e : ζ₂ ^ Ideal.absNorm q = ζ₂ ^ (Ideal.absNorm p ^ u) := by
      rw [← h_ne_zero_31 hζ₂ h_loc_21360, hfq, galois_pow_smul_root hg₂ u]
    exact mod_eq_of_primitive_pow_eq hζ₂ hQ₂.pos e
  have h_loc_22722 : ideal_congruent K L m q (q₀ ^ (a * u)) := by
    obtain ⟨L₁, _, _, _, _, _, _, ξ₁, h_loc_16821, hf₁, hu₁⟩ :=
      number_field_tower_estimate (K := K) (L := L) hQ₁
    refine galois_tower_restriction hH h₁ h₂ ψ hψ hQ₁ (by omega) h_loc_16821 hf₁ hu₁ m hm h_loc_23217 hq hq₀ hqm
      h_arg_249 h_loc_14505 h_loc_13653 (a * u) h_loc_25106 ?_ ?_
    · rw [← Nat.cast_pow]
      exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h_loc_4927
    · rw [hgen, hj₁]
      exact Dvd.intro _ rfl
  have hr : 0 < orderOf g := orderOf_pos g
  obtain ⟨u', hu'⟩ : ∃ u' : ℕ, u * u' ≡ 1 [MOD orderOf g] := by
    by_cases hr1 : 1 < orderOf g
    · obtain ⟨u', -, h⟩ := Nat.exists_mul_mod_eq_one_of_coprime hu hr1
      exact ⟨u', by rw [Nat.ModEq, h, Nat.mod_eq_of_lt hr1]⟩
    · have h1 : orderOf g = 1 := by omega
      exact ⟨0, by rw [h1]; exact Nat.modEq_one⟩
  have h_loc_16077 : orderOf (frobenius_scaling_of_pow_mem_subring K L q₀ ^ a) ∣ orderOf g := by
    apply orderOf_dvd_of_pow_eq_one
    rw [← h_mem_2490, ← hres, pow_orderOf_eq_one]
    exact map_one (AlgEquiv.restrictNormalHom L)
  have key : (frobenius_scaling_of_pow_mem_subring K L q₀ ^ a) ^ (u * u') = frobenius_scaling_of_pow_mem_subring K L q₀ ^ a := by
    have e := pow_mod_orderOf (frobenius_scaling_of_pow_mem_subring K L q₀ ^ a) (u * u')
    rw [show u * u' % orderOf (frobenius_scaling_of_pow_mem_subring K L q₀ ^ a) = 1 % orderOf (frobenius_scaling_of_pow_mem_subring K L q₀ ^ a) from
      hu'.of_dvd h_loc_16077, pow_mod_orderOf, pow_one] at e
    exact e.symm
  have h_lt_1193 : frobenius_scaling_of_pow_mem_subring K L p = frobenius_scaling_of_pow_mem_subring K L q ^ u' := by
    rw [ha, h_loc_25106, ← pow_mul, mul_assoc, pow_mul, key]
  have hx : ((Ideal.absNorm p : ℕ) : ZMod Q₂) ^ orderOf g = 1 := by
    have e : ζ₂ ^ (Ideal.absNorm p ^ orderOf g) = ζ₂ ^ 1 := by
      rw [← galois_pow_smul_root hg₂, pow_orderOf_eq_one, one_smul, pow_one]
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (mod_eq_of_primitive_pow_eq hζ₂ hQ₂.pos e)
    rwa [Nat.cast_pow, Nat.cast_one] at this
  have h_le_1941 := orderOf_dvd_of_pow_eq_one hx
  have h_loc_21562 : ((Ideal.absNorm q : ℕ) : ZMod Q₂) = ((Ideal.absNorm p : ℕ) : ZMod Q₂) ^ u := by
    rw [← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h_loc_18104
  have h_loc_14283 : ideal_congruent K L m p (q ^ u') := by
    obtain ⟨L₂, _, _, _, _, _, _, ξ₂, h_loc_21874, hf₂, hu₂⟩ :=
      number_field_tower_estimate (K := K) (L := L) hQ₂
    refine galois_tower_restriction hH h₁ h₂ ψ hψ hQ₂ (by omega) h_loc_21874 hf₂ hu₂ m hm h_loc_23217 hp hq projection_intertwines_matrix hqm
      h_loc_17875 h_loc_21360 u' h_lt_1193 ?_ ?_
    · rw [h_loc_21562, ← pow_mul]
      have e := pow_mod_orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂) (u * u')
      rw [show u * u' % orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂) =
        1 % orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂) from hu'.of_dvd h_le_1941, pow_mod_orderOf,
        pow_one] at e
      exact e
    · rw [h_loc_21562, h_loc_25106]
      refine (orderOf_pow_dvd _).trans ?_
      rw [hgen]
      refine (Dvd.intro _ hj₂.symm).trans ?_
      have co_mul_vec_eq_map_of_real_mul_vec : Nat.Coprime (orderOf ((Ideal.absNorm p : ℕ) : ZMod Q₂)) u :=
        Nat.Coprime.coprime_dvd_left h_le_1941 hu.symm
      apply co_mul_vec_eq_map_of_real_mul_vec.dvd_of_dvd_mul_left
      apply orderOf_dvd_of_pow_eq_one
      rw [pow_mul, pow_orderOf_eq_one]
  have hcard : Nat.card (valuation_matches_extension.galois_index_type K L m) = Module.finrank K L :=
    (valuation_matches_extension.card_galois_index_type K L m).trans hidx
  have h_loc_261 : ∀ {I : Ideal (𝓞 K)}, I.IsMaximal → IsCoprime I m →
      I ∈ valuation_matches_extension.ideal_submonoid K m :=
    fun hI hIm => ⟨Ring.ne_bot_of_isMaximal_of_not_isField hI (RingOfIntegers.not_isField K), hIm⟩
  let X₀ : valuation_matches_extension.ideal_submonoid K m := ⟨q₀, h_loc_261 hq₀ h_arg_249⟩
  let residue_coordinate_map : valuation_matches_extension.ideal_submonoid K m := ⟨q, h_loc_261 hq hqm⟩
  let base_point_free_map_condition : valuation_matches_extension.ideal_submonoid K m := ⟨p, h_loc_261 hp projection_intertwines_matrix⟩
  have e₁ : (residue_coordinate_map : valuation_matches_extension.galois_index_type K L m) = (X₀ : valuation_matches_extension.galois_index_type K L m) ^ (a * u) := by
    rw [← quotient_coe_pow]
    exact (ideal_congruent_iff_quotient_eq residue_coordinate_map (X₀ ^ (a * u))).1 h_loc_22722
  have e₂ : (base_point_free_map_condition : valuation_matches_extension.galois_index_type K L m) = (residue_coordinate_map : valuation_matches_extension.galois_index_type K L m) ^ u' := by
    rw [← quotient_coe_pow]
    exact (ideal_congruent_iff_quotient_eq base_point_free_map_condition (residue_coordinate_map ^ u')).1 h_loc_14283
  have h_loc_17341 : a * (u * u') ≡ a [MOD Module.finrank K L] := by
    rw [← hgen, ← pow_eq_pow_iff_modEq, pow_mul, key]
  have e₃ : (X₀ : valuation_matches_extension.galois_index_type K L m) ^ (a * (u * u')) = (X₀ : valuation_matches_extension.galois_index_type K L m) ^ a :=
    pow_eq_of_mod_eq hn (galois_index_pow_card m hcard hn _) h_loc_17341
  have e₄ : (base_point_free_map_condition : valuation_matches_extension.galois_index_type K L m) =
      ((X₀ ^ a : valuation_matches_extension.ideal_submonoid K m) : valuation_matches_extension.galois_index_type K L m) := by
    rw [quotient_coe_pow, e₂, e₁, ← pow_mul, mul_assoc, e₃]
  exact (ideal_congruent_iff_quotient_eq base_point_free_map_condition (X₀ ^ a)).2 e₄

end

end two_operator_vanishing_principle

end Deduction_1
