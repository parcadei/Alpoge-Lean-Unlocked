module
public import P.WeierstrassPrimeData_M74179
public import P.CardDvdOrderOfFixed_M64679
public import P.ValuationTorsionInvariant_M68309
public import P.FgAdjoinAndIsTranscendenceBasis_M74337

@[expose] public section

namespace Corollaries_1

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
variable {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} {P : HeightOneSpectrum (𝓞 L)}
  {u : L} {W : WeierstrassCurve L}
  {e : open Classical in (Fin 2 → ZMod p) →+ W.toAffine.Point} {ρ : Option (ZMod p) → F}

private lemma one_lt_valuation_of_order_neg_1 {y : L} (hy : finite_place_order P y < 0) :
    1 < P.valuation L y := by
  by_contra h
  rw [not_lt] at h
  by_cases h0 : P.valuation L y = 0
  · simp [finite_place_order, h0] at hy
  · have h1 : WithZero.log (P.valuation L y) ≤ 0 := by
      rw [← WithZero.log_one]
      exact (WithZero.log_le_log h0 one_ne_zero).2 h
    unfold finite_place_order at hy
    omega

open Classical in
private lemma integral_point_nsmul_1 (hW : ShortWeierstrassForm (P.valuation L) W) {S : W.toAffine.Point}
    (hS : is_integral_point (P.valuation L) S) (n : ℕ) :
    is_integral_point (P.valuation L) (n • S) := by
  have h0 : is_integral_point (P.valuation L) (0 : W.toAffine.Point) := Or.inl rfl
  have hneg : is_integral_point (P.valuation L) (-S) := by
    simpa using is_integral_point.fg_adjoin_and_is_transcendence_basis hW h0 hS
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [succ_nsmul]
    simpa using is_integral_point.fg_adjoin_and_is_transcendence_basis hW ih hneg

private lemma smul_projective_representative_ne_zero (c : Option (ZMod p)) {m : ZMod p} (hm : m ≠ 0) :
    m • projective_representative_1 p c ≠ 0 := by
  refine smul_ne_zero hm fun h => ?_
  cases c with
  | none => simpa [projective_representative_1] using congrFun h 1
  | some t => simpa [projective_representative_1] using congrFun h 0

private lemma cast_ne_zero_of_mem_ico {k : ℕ} (hk : k ∈ Finset.Ico 1 p) : (k : ZMod p) ≠ 0 := by
  rw [Finset.mem_Ico] at hk
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => (Nat.le_of_dvd (by omega) h).not_gt hk.2

theorem prime_le_of_fixed_coordinates (hD : WeierstrassPrimeData p v P u W e ρ)
    (h : ∀ σ ∈ prime_stabilizer_1 F P, σ u = u → ∀ a, σ ((e a).xRep 0) = (e a).xRep 0) :
    (p : ℤ) ≤ 24 * finite_place_order v (p : F) + 1 := by
  classical
  have : Module.Finite F L := Module.Finite.of_restrictScalars_finite ℚ F L
  set H := prime_stabilizer_1 F P ⊓ MulAction.stabilizer (L ≃ₐ[F] L) u
  have h_lt_1015 : 0 < Nat.card H := Nat.card_pos
  have h_lt_314 : 0 < Nat.card (prime_stabilizer_1 F P) := Nat.card_pos
  have h_lt_1183 := hD.finite_place_order_pos_of_valuation_lt_one_1
  obtain ⟨c0, hc0⟩ : ∃ c, finite_place_order v (ρ c) < 0 := by
    by_contra hn
    push Not at hn
    have hs := Finset.sum_nonneg (s := Finset.univ) fun c _ => hn c
    rw [hD.sum_identity] at hs
    omega
  have hei_109 : -12 * finite_place_order v (p : F) ≤ finite_place_order v (ρ c0) := by
    rw [← hD.sum_identity, ← Finset.add_sum_erase _ _ (Finset.mem_univ c0)]
    have hs : ∑ c ∈ Finset.univ.erase c0, finite_place_order v (ρ c) ≤ 0 :=
      Finset.sum_nonpos fun c _ => hD.finite_place_order_le c
    omega
  set g := projective_representative_1 p c0
  have h_loc_12721 : finite_place_order P (torsion_point_invariant W p (e g)) = Nat.card (prime_stabilizer_1 F P) * finite_place_order v (ρ c0) := by
    rw [← hD.ratio, hD.finite_place_order_algebra_map]
  have h_loc_18445 : finite_place_order P (torsion_point_invariant W p (e g)) < 0 := by
    rw [h_loc_12721]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast h_lt_314) hc0
  obtain ⟨k, hk, hkx⟩ : ∃ k ∈ Finset.Ico 1 p, 1 < P.valuation L ((k • e g).xRep 0) := by
    by_contra hn
    push Not at hn
    exact (valuation_torsion_invariant_le_one hD.good hn).not_gt (one_lt_valuation_of_order_neg_1 h_loc_18445)
  have matrix_comparison_of_local_data := cast_ne_zero_of_mem_ico hk
  have szp_100 : ∀ m ∈ Finset.Ico 1 p, 1 < P.valuation L ((m • e g).xRep 0) := by
    intro m hm
    have hm0 := cast_ne_zero_of_mem_ico hm
    have hmul : m • e g = ((m : ZMod p) / k).val • (k • e g) := by
      rw [← map_nsmul, ← map_nsmul, ← map_nsmul, smul_smul, ← Nat.cast_smul_eq_nsmul (ZMod p),
        ← Nat.cast_smul_eq_nsmul (ZMod p) (_ * _), Nat.cast_mul, ZMod.natCast_zmod_val,
        div_mul_cancel₀ _ matrix_comparison_of_local_data]
    rcases integral_point_nsmul_1 hD.good (Or.inr hkx) ((m : ZMod p) / k).val with h0 | h1
    · rw [← hmul, ← map_nsmul, ← map_zero e] at h0
      exact absurd (hD.injective h0) (by
        rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
        exact smul_projective_representative_ne_zero c0 hm0)
    · rwa [hmul]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ m ∈ Finset.Ico 1 p,
      WithZero.exp (Nat.card H : ℤ) ≤ P.valuation L ((m • e g).xRep 0) := by
    intro m hm
    have hdvd : (Nat.card H : ℤ) ∣ finite_place_order P ((m • e g).xRep 0) := by
      refine card_dvd_order_of_fixed P H inf_le_left fun σ hσ => ?_
      have h_loc_20974 : σ u = u := MulAction.mem_stabilizer_iff.1 hσ.2
      rw [← map_nsmul]
      exact h σ hσ.1 h_loc_20974 _
    have hneg := szp_100 m hm
    have h0 : P.valuation L ((m • e g).xRep 0) ≠ 0 := ne_of_gt (zero_lt_one.trans hneg)
    have hlt : 0 < WithZero.log (P.valuation L ((m • e g).xRep 0)) := by
      rw [← WithZero.log_one]
      exact (WithZero.log_lt_log one_ne_zero h0).2 hneg
    rw [← WithZero.le_log_iff_exp_le h0]
    obtain ⟨q, hq⟩ := hdvd
    unfold finite_place_order at hq
    have tan_101 : q < 0 := by nlinarith
    nlinarith
  have height_bound_prod := Finset.prod_le_prod fun m hm => pow_le_pow_left' (parabolic_lie_automorphism_exp_of_nilpotent_ad m hm) 6
  rw [← valuation_torsion_invariant hD.good szp_100, Finset.prod_const, Nat.card_Ico, ← pow_mul,
    ← WithZero.exp_nsmul] at height_bound_prod
  have exh_100 := WithZero.le_log_of_exp_le height_bound_prod
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  rw [nsmul_eq_mul, Nat.cast_mul, Nat.cast_sub hp1] at exh_100
  push_cast at exh_100
  have h_loc_11950 : finite_place_order P (torsion_point_invariant W p (e g)) ≤ -(6 * ((p : ℤ) - 1) * Nat.card H) := by
    unfold finite_place_order
    linarith
  rw [h_loc_12721] at h_loc_11950
  have hcard : (Nat.card (prime_stabilizer_1 F P) : ℤ) ≤ 12 * Nat.card H := by exact_mod_cast hD.card_le
  have hI0 : (0 : ℤ) ≤ Nat.card (prime_stabilizer_1 F P) := by positivity
  have h_ne_zero_173 : (0 : ℤ) < Nat.card H := by exact_mod_cast h_lt_1015
  by_contra hlt
  rw [not_le] at hlt
  nlinarith [mul_nonneg hI0 (show 0 ≤ finite_place_order v (ρ c0) + 12 * finite_place_order v (p : F) by linarith),
    mul_nonneg (show (0 : ℤ) ≤ 12 * Nat.card H - Nat.card (prime_stabilizer_1 F P) by linarith) h_lt_1183.le,
    mul_pos h_ne_zero_173 (show (0 : ℤ) < p - 1 - 24 * finite_place_order v (p : F) by linarith)]

end Corollaries_1
