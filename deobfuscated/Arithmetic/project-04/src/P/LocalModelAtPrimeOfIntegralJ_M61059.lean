module
public import P.WeierstrassPrimeData_M74179
public import P.ExistsModelOfDiscriminantRoot_M78785
public import P.InertiaSubValuationLtOne_M17146
public import P.InertiaCardLeMulStabilizer_M58472
public import P.PrincipalNatIdealNorm_M73806
public import P.WeierstrassAbsoluteValueEstimate_M70140

@[expose] public section

namespace Corollaries_1

open IsDedekindDomain NumberField WeierstrassCurve Module

private lemma valuation_le_one_iff_order_nonneg_1 {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) (x : K) : w.valuation K x ≤ 1 ↔ 0 ≤ finite_place_order w x := by
  by_cases hx : x = 0
  · simp [hx, finite_place_order]
  have h0 : w.valuation K x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [finite_place_order, neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero]

private lemma nat_cast_not_mem_of_coprime {R : Type} [CommRing R] (I : Ideal R) (hI : I ≠ ⊤) {p n : ℕ}
    (hcop : Nat.Coprime n p) (hp : (p : R) ∈ I) : (n : R) ∉ I := by
  intro hn
  obtain ⟨a, b, hab⟩ := (Nat.isCoprime_iff_coprime.2 hcop : IsCoprime (n : ℤ) p)
  apply hI
  rw [Ideal.eq_top_iff_one]
  have h := congrArg (Int.cast : ℤ → R) hab
  push_cast at h
  rw [← h]
  exact I.add_mem (I.mul_mem_left _ hn) (I.mul_mem_left _ hp)

private lemma valuation_prime_and_j_constant_eq_one {K : Type} [Field K] [NumberField K]
    (w : HeightOneSpectrum (𝓞 K)) {n : ℕ} (hn : (n : 𝓞 K) ∉ w.asIdeal) :
    w.valuation K (n : K) = 1 := by
  have h := (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := K) (v := w)).2 hn
  rwa [map_natCast] at h

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

open Classical in
theorem local_model_at_prime_of_integral_j [IsGalois F L] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (p : ℕ)
    [Fact p.Prime] (hp : 5 ≤ p) (v : HeightOneSpectrum (𝓞 F)) (h_loc_17970 : (p : 𝓞 F) ∈ v.asIdeal)
    (hj : v.valuation F (jInv_1 W) ≤ 1) (u : L) (hu : u ^ 12 = algebraMap F L W.Δ)
    (eL : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (he : Function.Injective eL)
    (hs : ∀ σ : L ≃ₐ[F] L, ∃ c : ZMod p, c ≠ 0 ∧
      ∀ a, Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (eL a) = eL (c • a))
    (ρ : Option (ZMod p) → F)
    (hρ : ∀ c, algebraMap F L (ρ c) = torsion_point_invariant (W.baseChange L) p (eL (projective_representative_1 p c)))
    (hsum : ∑ c, finite_place_order v (ρ c) = -12 * finite_place_order v (p : F)) :
    ∃ (P : HeightOneSpectrum (𝓞 L)) (W' : WeierstrassCurve L)
      (e' : (Fin 2 → ZMod p) →+ W'.toAffine.Point), WeierstrassPrimeData p v P u W' e' ρ := by
  have hpp : p.Prime := Fact.out
  obtain ⟨P, h_mem_1051⟩ := exists_prime_above_2 (L := L) v
  have h_loc_11950 := finite_place_order_eq_inertia_card_mul v P h_mem_1051
  have hmem : ∀ n : ℕ, (n : 𝓞 L) ∈ P.asIdeal → (n : 𝓞 F) ∈ v.asIdeal := by
    intro n hn
    rw [← h_mem_1051, Ideal.mem_comap, map_natCast]
    exact hn
  have hpP : (p : 𝓞 L) ∈ P.asIdeal := by
    have h : (p : 𝓞 F) ∈ P.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) := h_mem_1051 ▸ h_loc_17970
    rwa [Ideal.mem_comap, map_natCast] at h
  have hcard : (0 : ℤ) < Nat.card (prime_stabilizer_1 F P) := by
    have h1 := (finite_place_order_prime_bounds P hpp hpP).1
    rw [← map_natCast (algebraMap F L), h_loc_11950] at h1
    rcases Nat.eq_zero_or_pos (Nat.card (prime_stabilizer_1 F P)) with h | h
    · rw [h] at h1
      simp at h1
    · exact_mod_cast h
  have com_102 : ∀ r : F, P.valuation L (algebraMap F L r) ≤ 1 ↔ v.valuation F r ≤ 1 := by
    intro r
    rw [valuation_le_one_iff_order_nonneg_1, valuation_le_one_iff_order_nonneg_1, h_loc_11950,
      mul_nonneg_iff_of_pos_left hcard]
  have hunit : ∀ n : ℕ, n.Prime → n < p → P.valuation L (n : L) = 1 := by
    intro n hn hnp
    refine valuation_prime_and_j_constant_eq_one P fun h => ?_
    exact nat_cast_not_mem_of_coprime v.asIdeal v.isPrime.ne_top
      ((Nat.coprime_primes hn hpp).2 (by omega)) h_loc_17970 (hmem n h)
  have h2 : P.valuation L (2 : L) = 1 := by
    simpa using hunit 2 Nat.prime_two (by omega)
  have h3 : P.valuation L (3 : L) = 1 := by
    simpa using hunit 3 Nat.prime_three (by omega)
  have abv_100 : finite_place_order P (6 : L) = 0 := by
    have h : P.valuation L (6 : L) = 1 := by
      rw [show (6 : L) = 2 * 3 by norm_num, map_mul, h2, h3, one_mul]
    simp [finite_place_order, h]
  have h_loc_132 : jInv_1 (W.baseChange L) = algebraMap F L (jInv_1 W) := by
    simp [jInv_1, baseChange, map_c₄, map_Δ]
  have h_loc_17728 : (W.baseChange L).Δ = algebraMap F L W.Δ := by
    simp [baseChange, map_Δ]
  have h_ne_zero_538 : (W.baseChange L).Δ ≠ 0 := by
    rw [h_loc_17728]
    exact (map_ne_zero _).2 hΔ
  have h_loc_1105 : P.valuation L (jInv_1 (W.baseChange L)) ≤ 1 := by
    rw [h_loc_132, com_102]
    exact hj
  obtain ⟨W', φ, hlo_168, hx, hiso⟩ := exists_model_of_discriminant_root (P.valuation L) (W.baseChange L)
    h_ne_zero_538 u (hu.trans h_loc_17728.symm) h_loc_1105 h2 h3
  let e' : (Fin 2 → ZMod p) →+ W'.toAffine.Point := φ.symm.toAddMonoidHom.comp eL
  have lie_bracket_eq_zero_of_ne : Function.Injective e' := φ.symm.injective.comp he
  have hg : ∀ c, projective_representative_1 p c ≠ 0 := by
    intro c h
    cases c with
    | none =>
      have h1 := congrFun h 1
      simp [projective_representative_1] at h1
    | some t =>
      have h0 := congrFun h 0
      simp [projective_representative_1] at h0
  have horder : ∀ {A : Type} [AddCommGroup A] (f : (Fin 2 → ZMod p) →+ A),
      Function.Injective f → ∀ a, a ≠ 0 → addOrderOf (f a) = p := by
    intro A _ f hf a ha
    apply addOrderOf_eq_prime
    · rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_self, zero_smul,
        map_zero]
    · exact fun h => ha (hf (h.trans (map_zero f).symm))
  have h_loc_12721 : ∀ c, algebraMap F L (ρ c) = torsion_point_invariant W' p (e' (projective_representative_1 p c)) := by
    intro c
    rw [hρ c, ← hiso p (e' (projective_representative_1 p c)) hpp (by omega) (horder e' lie_bracket_eq_zero_of_ne _ (hg c))]
    simp [e']
  refine ⟨P, W', e', ?_⟩
  refine
    { five_le_of_matrix_bound := hp
      good := hlo_168
      injective := lie_bracket_eq_zero_of_ne
      finite_place_order_algebra_map := h_loc_11950
      ratio := h_loc_12721
      sum_identity := hsum
      finite_place_order_le := ?_
      finite_place_order_pos_of_valuation_lt_one_1 := ?_
      scalar := ?_
      card_le := inertia_card_le_mul_stabilizer P u (by norm_num) ⟨W.Δ, hu⟩ }
  · intro c
    have hloc := ((arithmetic_curve_condition_1 L (W.baseChange L) p (eL (projective_representative_1 p c)) h_ne_zero_538 hpp (by omega)
      (horder eL he _ (hg c))).2 P).1 ((valuation_le_one_iff_order_nonneg_1 P _).1 h_loc_1105)
    rw [abv_100, mul_zero, ← hρ c, h_loc_11950] at hloc
    by_contra eva_108
    have hpos := mul_pos hcard (not_le.1 eva_108)
    omega
  · have h1 := (finite_place_order_prime_bounds v hpp h_loc_17970).1
    omega
  · intro σ _ h_loc_20974
    obtain ⟨c, hc0, hc⟩ := hs σ
    refine ⟨c, hc0, fun a => ?_⟩
    by_cases ha : a = 0
    · subst ha
      simp [e']
    have hca : c • a ≠ 0 := smul_ne_zero hc0 ha
    have hT : eL a ≠ 0 := fun h => ha (he (h.trans (map_zero eL).symm))
    have hT' : eL (c • a) ≠ 0 := fun h => hca (he (h.trans (map_zero eL).symm))
    have h_loc_17434 : σ ((eL a).xRep 0) = (eL (c • a)).xRep 0 := by
      rw [← hc a]
      generalize eL a = T
      cases T with
      | zero => exact map_one σ
      | some x y h => rfl
    change σ ((φ.symm (eL a)).xRep 0) = (φ.symm (eL (c • a))).xRep 0
    rw [hx _ hT, hx _ hT', map_div₀, map_add, map_mul, map_mul, map_pow, h_loc_20974, h_loc_17434]
    simp only [baseChange, map_b₂, AlgEquiv.commutes]
    rw [map_ofNat σ 36, map_ofNat σ 3]

end Corollaries_1
