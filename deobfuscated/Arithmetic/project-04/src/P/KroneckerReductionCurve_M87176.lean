module
public import P.IntegralConstantMem_M86454
public import P.TorsionEmbeddingProperty_M76378
public import P.MulVecNeZeroOfLeftInverse_M02163
public import P.KroneckerLocalFactorEstimate_M76744

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



open Classical in
private lemma map_point_ne_zero {K L L' : Type} [Field K] [Field L] [Field L'] [Algebra K L] [Algebra K L']
    (W : WeierstrassCurve K) (f : L →ₐ[K] L') (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
  cases P
  exacts [(map_one f).symm, rfl]

private lemma exists_order_extension_factor {L M : Type} [Field L] [NumberField L] [Field M]
    [NumberField M] [Algebra L M] {w : HeightOneSpectrum (𝓞 L)} {w' : HeightOneSpectrum (𝓞 M)}
    (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ∃ n : ℕ, n ≠ 0 ∧ ∀ y : L, w'.valuation M (algebraMap L M y) = w.valuation L y ^ n := by
  have : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  exact ⟨_, Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot,
    fun y => (HeightOneSpectrum.valuation_liesOver M w w' y).symm⟩

private lemma valuation_sub_lt_one_trans_1 {M : Type} [Field M] (v : Valuation M (WithZero (Multiplicative ℤ))) {a b c : M}
    (hab : v (a - b) < 1) (hbc : v (b - c) < 1) : v (a - c) < 1 := by
  rw [show a - c = (a - b) + (b - c) by ring]
  exact v.map_add_lt hab hbc

private lemma valuation_pow_sub_pow_lt_one_2 {M : Type} [Field M] (v : Valuation M (WithZero (Multiplicative ℤ))) {a b : M}
    (ha : v a ≤ 1) (hab : v (a - b) < 1) (n : ℕ) : v (a ^ n - b ^ n) < 1 := by
  have hb : v b ≤ 1 := by
    rw [show b = a - (a - b) by ring]
    exact (v.map_sub a (a - b)).trans (max_le ha hab.le)
  rw [← (Commute.all a b).geom_sum₂_mul, map_mul, mul_comm]
  refine mul_lt_one_of_lt_of_le hab ?_
  refine v.map_sum_le fun i _ => ?_
  rw [map_mul, map_pow, map_pow]
  exact mul_le_one' (pow_le_one' ha _) (pow_le_one' hb _)

private lemma mul_vec_ne_zero_of_det_ne_zero {p : ℕ} [Fact p.Prime] {B : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hB : B.det ≠ 0) {v : Fin 2 → ZMod p} (wed_100 : v ≠ 0) : B.mulVec v ≠ 0 := by
  intro h
  have := congrArg (Matrix.mulVec B.adjugate) h
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this
  exact wed_100 ((smul_eq_zero.1 this).resolve_left hB)

private lemma prescribed_local_factors_neg {X : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ} (h : PrescribedLocalFactors X τ τ) :
    PrescribedLocalFactors (-X) τ τ := by
  refine ⟨by simpa [Matrix.det_neg] using h.1, ?_⟩
  simp only [Matrix.neg_apply, Int.cast_neg]
  linear_combination -h.2

private lemma prescribed_local_factors_adjugate {X : Matrix (Fin 2) (Fin 2) ℤ} {τ : ℍ} (h : PrescribedLocalFactors X τ τ) :
    PrescribedLocalFactors X.adjugate τ τ := by
  refine ⟨by simpa [Matrix.det_adjugate] using h.1, ?_⟩
  simp only [Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one,
    Int.cast_neg]
  linear_combination -h.2

private lemma valuation_eq_one_of_order_zero_1 {F : Type} [Field F] [NumberField F] {v : HeightOneSpectrum (𝓞 F)}
    {x : F} (hx : x ≠ 0) (h : finite_place_order v x = 0) : v.valuation F x = 1 := by
  have eva_108 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold finite_place_order at h
  rw [← WithZero.exp_log eva_108, neg_eq_zero.1 h, WithZero.exp_zero]

private lemma valuation_eq_one_of_close {M : Type} [Field M] (v : Valuation M (WithZero (Multiplicative ℤ)))
    {a b : M} (ha : v a = 1) (hab : v (a - b) < 1) : v b = 1 := by
  rw [show b = a - (a - b) by ring, Valuation.map_sub_eq_of_lt_left v (by rw [ha]; exact hab), ha]

open Classical in
private theorem torsion_embedding_over_extension (hT : KroneckerReductionHypotheses) {K L : Type} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] (p : ℕ) [Fact p.Prime] (hp : 7 ≤ p) (W : WeierstrassCurve K)
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (he : Function.Injective e)
    (l : ℕ) (hl : l.Prime) (h_mem_945 : 5 ≤ l) (mul_map_div_of_fixed : l ≠ p) {M : Type} [Field M] [NumberField M]
    [Algebra L M] (ιM : M →+* ℂ) (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (σ : L ≃ₐ[K] L) (hσ : finite_place_automorphism_condition l w σ) (h_arg_9401 : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h_le_602 : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (h_arg_9401.mulVec v))
    (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (h_loc_20386 : PrescribedLocalFactors A τ₀ τ₀)
    (X : (Fin 2 → ZMod p) → M)
    (h_ne_zero_1054 : ∀ v, v ≠ 0 → ιM (X v) = valuation_exponent_1 0 p * modular_torsion_coordinate 0 p v τ₀)
    (hXY : ∀ v, v ≠ 0 → w'.valuation M (algebraMap L M (weierstrass_point_coordinate 0 p W (e v)) - X v) < 1)
    (hint : ∀ v, v ≠ 0 → w'.valuation M (X v) ≤ 1)
    (hsep : ∀ a b, a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b → w'.valuation M (X a - X b) = 1) :
    ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, A'.det = l ∧ PrescribedLocalFactors A' τ₀ τ₀ ∧
      A'.map ((↑) : ℤ → ZMod p) = h_arg_9401 := by
  classical
  set Y : (Fin 2 → ZMod p) → L := fun v => weierstrass_point_coordinate 0 p W (e v) with hY
  set v' := w'.valuation M
  obtain ⟨n, hn, com_102⟩ := exists_order_extension_factor hw'
  have h_loc_6943 : ((l : 𝓞 M)) ∈ w'.asIdeal := by
    have hlq : ((l : 𝓞 K)) ∈ q.asIdeal := by
      have h := Ideal.absNorm_mem q.asIdeal
      rw [hq] at h
      exact_mod_cast h
    rw [← hw, Ideal.mem_comap, map_natCast] at hlq
    rw [← hw', Ideal.mem_comap, map_natCast] at hlq
    exact hlq
  have h_loc_19729 : ∀ v, σ (Y v) = Y (h_arg_9401.mulVec v) := by
    intro v
    simp only [hY, ← h_le_602 v, weierstrass_point_coordinate, map_point_ne_zero, map_mul, map_div₀, map_add, map_natCast,
      map_ofNat, AlgEquiv.commutes, AlgEquiv.coe_toAlgHom]
  have eva_108 : ∀ v, v ≠ 0 → h_arg_9401.mulVec v ≠ 0 := by
    intro v wed_100 h
    have h1 := h_le_602 v
    rw [h, map_zero] at h1
    have h2 : e v = 0 := WeierstrassCurve.Affine.Point.map_injective (W' := W) (f := (σ : L →ₐ[K] L))
      (by rw [h1, map_zero])
    exact wed_100 (he (by rw [h2, map_zero]))
  have h_loc_15541 : ∀ v, v ≠ 0 → v' (X (h_arg_9401.mulVec v) - X v ^ l) < 1 := by
    intro v wed_100
    have h_loc_24746 : v' (algebraMap L M (Y v)) ≤ 1 := by
      rw [show algebraMap L M (Y v) = (algebraMap L M (Y v) - X v) + X v by ring]
      exact (v'.map_add _ _).trans (max_le (hXY v wed_100).le (hint v wed_100))
    have hL : w.valuation L (Y (h_arg_9401.mulVec v) - Y v ^ l) < 1 := by
      rw [← h_loc_19729 v]
      refine hσ _ ?_
      have h0 := h_loc_24746
      rw [com_102, pow_le_one_iff hn] at h0
      exact h0
    have hM : v' (algebraMap L M (Y (h_arg_9401.mulVec v)) - algebraMap L M (Y v) ^ l) < 1 := by
      rw [← map_pow, ← map_sub, com_102, pow_lt_one_iff hn]
      exact hL
    have h1 : v' (X (h_arg_9401.mulVec v) - algebraMap L M (Y (h_arg_9401.mulVec v))) < 1 := by
      rw [Valuation.map_sub_swap]
      exact hXY _ (eva_108 v wed_100)
    exact valuation_sub_lt_one_trans_1 v' (valuation_sub_lt_one_trans_1 v' h1 hM)
      (valuation_pow_sub_pow_lt_one_2 v' h_loc_24746 (hXY v wed_100) l)
  have h_lt_1103 : ∀ a b, a ≠ 0 → b ≠ 0 → v' (X a - X b) < 1 → a = b ∨ a = -b := by
    intro a b ha hb hab
    by_contra hcon
    push Not at hcon
    exact absurd (hsep a b ha hb hcon.1 hcon.2) hab.ne
  set B : Matrix (Fin 2) (Fin 2) (ZMod p) := A.map ((↑) : ℤ → ZMod p) with hB
  have h_lt_652 : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact mul_map_div_of_fixed ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm
  have h_le_8079 : B.det = l := by
    rw [hB, show A.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix A from rfl,
      ← RingHom.map_det, hA]
    simp
  have h_exists_12 : ∀ v, v ≠ 0 → B.mulVec v ≠ 0 := fun v wed_100 =>
    mul_vec_ne_zero_of_det_ne_zero (h_le_8079 ▸ h_lt_652) wed_100
  have hμ : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    (Finset.card_le_two).trans (by norm_num)
  have h_loc_17088 : ∀ Z : Matrix (Fin 2) (Fin 2) ℤ,
      (-Z).map ((↑) : ℤ → ZMod p) = -Z.map ((↑) : ℤ → ZMod p) := fun Z =>
    (Int.castRingHom (ZMod p)).mapMatrix.map_neg Z
  rcases kronecker_reduction_at_prime hT ιM p l hl h_mem_945 mul_map_div_of_fixed w' h_loc_6943 τ₀ A hA h_loc_20386 0 X h_ne_zero_1054 with h1 | h2
  ·
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
        h_arg_9401.mulVec a = U.mulVec (B.mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨1, by simp, by simp [ha]⟩
      have hc : v' (X (h_arg_9401.mulVec a) - X (B.mulVec a)) < 1 := by
        have h3 := h1 a ha
        rw [Valuation.map_sub_swap] at h3
        exact valuation_sub_lt_one_trans_1 v' (h_loc_15541 a ha) h3
      rcases h_lt_1103 _ _ (eva_108 a ha) (h_exists_12 a ha) hc with h | h
      · exact ⟨1, by simp, by simp [h]⟩
      · exact ⟨-1, by simp, by simp [h, Matrix.neg_mulVec]⟩
    obtain ⟨U, hU, hMU⟩ := hT.linear p _ h_arg_9401 B hp hμ exists_ad_nilpotent_eigenvector_of_row_pairings
    rcases Finset.mem_insert.1 hU with rfl | hU
    · exact ⟨A, hA, h_loc_20386, by rw [hMU, one_mul]⟩
    · rw [Finset.mem_singleton.1 hU] at hMU
      refine ⟨-A, by simp [Matrix.det_neg, hA], prescribed_local_factors_neg h_loc_20386, ?_⟩
      rw [h_loc_17088, hMU, neg_one_mul]
  ·
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ a, ∃ U ∈ ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))),
        (h_arg_9401 * B).mulVec a = U.mulVec (((l : ZMod p) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))).mulVec a) := by
      intro a
      by_cases ha : a = 0
      · exact ⟨1, by simp, by simp [ha]⟩
      have hla : (l : ZMod p) • a ≠ 0 := smul_ne_zero h_lt_652 ha
      have hc : v' (X (h_arg_9401.mulVec (B.mulVec a)) - X ((l : ZMod p) • a)) < 1 :=
        valuation_sub_lt_one_trans_1 v' (h_loc_15541 _ (h_exists_12 a ha)) (h2 a ha)
      rw [← Matrix.mulVec_mulVec]
      rcases h_lt_1103 _ _ (eva_108 _ (h_exists_12 a ha)) hla hc with h | h
      · exact ⟨1, by simp, by rw [h, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]⟩
      · exact ⟨-1, by simp, by
          rw [h, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]⟩
    obtain ⟨U, hU, hMU⟩ := hT.linear p _ (h_arg_9401 * B) _ hp hμ exists_ad_nilpotent_eigenvector_of_row_pairings
    have h_loc_16477 : h_arg_9401 = U * B.adjugate := by
      have h3 : (l : ZMod p) • h_arg_9401 = (l : ZMod p) • (U * B.adjugate) := by
        have h4 := congrArg (· * B.adjugate) hMU
        simp only [Matrix.mul_assoc, Matrix.mul_adjugate, h_le_8079, Matrix.mul_smul, Matrix.mul_one,
          Matrix.smul_mul] at h4
        exact h4
      exact smul_right_injective _ h_lt_652 h3
    have hadj : A.adjugate.map ((↑) : ℤ → ZMod p) = B.adjugate := by
      rw [hB, show ∀ Z : Matrix (Fin 2) (Fin 2) ℤ,
        Z.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix Z from fun _ => rfl,
        RingHom.map_adjugate]
      rfl
    have h_loc_3613 : A.adjugate.det = l := by
      rw [Matrix.det_adjugate, hA]
      simp
    rcases Finset.mem_insert.1 hU with rfl | hU
    · exact ⟨A.adjugate, h_loc_3613, prescribed_local_factors_adjugate h_loc_20386, by rw [hadj, h_loc_16477, one_mul]⟩
    · rw [Finset.mem_singleton.1 hU] at h_loc_16477
      refine ⟨-A.adjugate, by simp [Matrix.det_neg, h_loc_3613], prescribed_local_factors_neg (prescribed_local_factors_adjugate h_loc_20386), ?_⟩
      rw [h_loc_17088, hadj, h_loc_16477, neg_one_mul]

open Classical in
theorem kronecker_reduction_curve (hT : KroneckerReductionHypotheses) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    [IsGalois K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime] (hp : 1000 ≤ p) (W : WeierstrassCurve K) (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point)
    (he : Function.Injective e ∧ ∀ T, p • T = 0 → T ∈ e.range) (τ : ℍ)
    (hτ : ∃ Λ : PeriodPair, is_period_pair (W.map (ι.comp (algebraMap K L))) Λ ∧
      (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L W.b₂) / 12) (hΔ : W.Δ ≠ 0)
    (l : ℕ) (hl : l.Prime) (h_mem_945 : 5 ≤ l) (mul_map_div_of_fixed : l ≠ p) {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (h_loc_24636 : ιM.comp (algebraMap L M) = ι) (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (hj : jInv_1 W ≠ 0 ∧ jInv_1 W ≠ 1728 ∧ finite_place_order q (jInv_1 W) = 0 ∧ finite_place_order q (jInv_1 W - 1728) = 0)
    (σ : L ≃ₐ[K] L) (hσ : finite_place_automorphism_condition l w σ) (h_arg_9401 : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h_le_602 : ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[K] L) (e v) = e (h_arg_9401.mulVec v))
    (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (h_loc_20386 : PrescribedLocalFactors A τ₀ τ₀) (j₀ : M)
    (degree_budget : ιM j₀ = modular_discriminant τ₀) (h_loc_8553 : w'.valuation M (algebraMap L M (algebraMap K L (jInv_1 W)) - j₀) < 1)
    (h_loc_4019 : ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = valuation_exponent_1 k p * modular_torsion_coordinate k p v τ₀ ∧
      w'.valuation M (algebraMap L M (weierstrass_point_coordinate k p W (e v)) - x) < 1) :
    ∃ A' : Matrix (Fin 2) (Fin 2) ℤ, A'.det = l ∧ PrescribedLocalFactors A' τ₀ τ₀ ∧
      A'.map ((↑) : ℤ → ZMod p) = h_arg_9401 := by
  have h_le_1056 : 7 ≤ p := by omega
  set X : (Fin 2 → ZMod p) → M := fun v =>
    if h : v = 0 then 0 else Classical.choose (h_loc_4019 0 v h) with hX
  have h_ne_zero_1054 : ∀ v, v ≠ 0 → ιM (X v) = valuation_exponent_1 0 p * modular_torsion_coordinate 0 p v τ₀ := fun v wed_100 => by
    simp only [hX, wed_100, dite_false]
    exact (Classical.choose_spec (h_loc_4019 0 v wed_100)).1
  have hXY : ∀ v, v ≠ 0 →
      w'.valuation M (algebraMap L M (weierstrass_point_coordinate 0 p W (e v)) - X v) < 1 := fun v wed_100 => by
    simp only [hX, wed_100, dite_false]
    exact (Classical.choose_spec (h_loc_4019 0 v wed_100)).2
  obtain ⟨n₁, hn₁, hval₁⟩ := exists_order_extension_factor hw
  obtain ⟨n₂, hn₂, hval₂⟩ := exists_order_extension_factor hw'
  have hunit : ∀ x : K, x ≠ 0 → finite_place_order q x = 0 →
      w'.valuation M (algebraMap L M (algebraMap K L x)) = 1 := fun x hx h => by
    rw [hval₂, hval₁, valuation_eq_one_of_order_zero_1 hx h, one_pow, one_pow]
  have h_loc_6581 : w'.valuation M j₀ = 1 :=
    valuation_eq_one_of_close _ (hunit _ hj.1 hj.2.2.1) h_loc_8553
  have h_loc_18323 : w'.valuation M (j₀ - 1728) = 1 := by
    refine valuation_eq_one_of_close _ (hunit _ (sub_ne_zero.2 hj.2.1) hj.2.2.2) ?_
    simpa [map_sub, map_ofNat, sub_sub_sub_cancel_right] using h_loc_8553
  have h_loc_6943 : ((l : 𝓞 M)) ∈ w'.asIdeal := by
    have hlq : ((l : 𝓞 K)) ∈ q.asIdeal := by
      have h := Ideal.absNorm_mem q.asIdeal
      rw [hq] at h
      exact_mod_cast h
    rw [← hw, Ideal.mem_comap, map_natCast] at hlq
    rw [← hw', Ideal.mem_comap, map_natCast] at hlq
    exact hlq
  have hcop : Nat.gcd l (6 * p) = 1 := by
    refine Nat.Coprime.mul_right ?_ ((Nat.coprime_primes hl Fact.out).2 mul_map_div_of_fixed)
    refine (Nat.Prime.coprime_iff_not_dvd hl).2 fun h => ?_
    have abv_100 := Nat.le_of_dvd (by norm_num) h
    interval_cases l
    all_goals first | omega | norm_num at hl
  have h_loc_6545 : ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal := by
    intro abv_100
    have h := Nat.gcd_eq_gcd_ab l (6 * p)
    rw [hcop] at h
    have h' := congrArg (Int.cast : ℤ → 𝓞 M) h
    push_cast at h' abv_100
    have h1 : (1 : 𝓞 M) ∈ w'.asIdeal := by
      rw [h']
      exact add_mem (Ideal.mul_mem_right _ _ h_loc_6943) (Ideal.mul_mem_right _ _ abv_100)
    exact w'.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  exact torsion_embedding_over_extension hT p h_le_1056 W e he.1 l hl h_mem_945 mul_map_div_of_fixed ιM q hq w hw w' hw' σ hσ h_arg_9401 h_le_602
    τ₀ A hA h_loc_20386 X h_ne_zero_1054 hXY
    (fun v wed_100 => kronecker_local_factor_estimate hT ιM p w' hl τ₀ A hA h_loc_20386 0 v wed_100 (X v) (h_ne_zero_1054 v wed_100))
    (fun a b ha hb hab hab' =>
      kronecker_discriminant_reduction hT ιM p h_le_1056 w' h_loc_6545 τ₀ j₀ degree_budget h_loc_6581 h_loc_18323 X h_ne_zero_1054 a b ha hb hab hab')

end Corollaries_1
