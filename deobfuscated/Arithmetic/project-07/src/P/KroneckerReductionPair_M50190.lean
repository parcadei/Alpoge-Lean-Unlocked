module
public import P.PrimeReductionComparison_M58374
public import P.EvalSmulOfHomogeneousTernary_M12515
public import P.MonicIntegralEvalBound_M89501

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups



private lemma finite_place_order_algebra_map_1 {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 E))
    (h : w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 E)) = v.asIdeal) (x : F) :
    finite_place_order w (algebraMap F E x) = w.asIdeal.ramificationIdx (𝓞 F) * finite_place_order v x := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨h.symm⟩
  rw [finite_place_order, finite_place_order, ← HeightOneSpectrum.valuation_liesOver E v w, WithZero.log_pow,
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot, nsmul_eq_mul, mul_neg]

private lemma valuation_eq_one_of_order_zero {F : Type} [Field F] [NumberField F]
    {v : HeightOneSpectrum (𝓞 F)} {x : F} (hx : x ≠ 0) (h : finite_place_order v x = 0) : v.valuation F x = 1 := by
  unfold finite_place_order at h
  have h0 : v.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [← WithZero.exp_log h0, show WithZero.log (v.valuation F x) = 0 by omega, WithZero.exp_zero]

private lemma map_translate_polynomial {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (a : Fin 2 → R)
    (P : MvPolynomial (Fin 2) R) :
    MvPolynomial.map f (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (a k)) P) =
      MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (f (a k))) (MvPolynomial.map f P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.map_X, map_add,
      MvPolynomial.map_C]

private lemma valuation_monomial_le_one_2 {M : Type} [Field M] [NumberField M]
    (w' : HeightOneSpectrum (𝓞 M)) (P : MvPolynomial (Fin 2) M)
    (hP : ∀ s, w'.valuation M (P.coeff s) ≤ 1) (a : Fin 2 → M) (ha : ∀ k, w'.valuation M (a k) ≤ 1)
    (s : Fin 2 →₀ ℕ) :
    w'.valuation M
      ((MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (a k)) P).coeff s) ≤ 1 := by
  obtain ⟨P', rfl⟩ : P ∈ Set.range (MvPolynomial.map (w'.valuation M).integer.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨_, hP n⟩, rfl⟩
  have h := map_translate_polynomial (w'.valuation M).integer.subtype (fun k => ⟨a k, ha k⟩) P'
  rw [show (fun k => MvPolynomial.X k + MvPolynomial.C (a k)) = fun k =>
    MvPolynomial.X k + MvPolynomial.C ((w'.valuation M).integer.subtype ⟨a k, ha k⟩) from rfl, ← h,
    MvPolynomial.coeff_map]
  exact (((MvPolynomial.aeval fun k => MvPolynomial.X k +
    MvPolynomial.C (⟨a k, ha k⟩ : (w'.valuation M).integer)) P').coeff s).2

open Classical in
theorem kronecker_reduction_pair (hT : KroneckerReductionHypotheses) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] (ι : L →+* ℂ) (p : ℕ) [Fact p.Prime]
    (hp : 1000 ≤ p) (W : Fin 2 → WeierstrassCurve K) (hΔ : ∀ i, (W i).Δ ≠ 0)
    (e : ∀ i, (Fin 2 → ZMod p) →+ ((W i).baseChange L).toAffine.Point)
    (he : ∀ i, Function.Injective (e i) ∧ ∀ T, p • T = 0 → T ∈ (e i).range) (τ : Fin 2 → ℍ)
    (hτ : ∀ i, ∃ Λ : PeriodPair, is_period_pair ((W i).map (ι.comp (algebraMap K L))) Λ ∧
      (τ i : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v : Fin 2 → ZMod p, v ≠ 0 →
        ι ((e i v).xRep 0) = Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) -
          ι (algebraMap K L (W i).b₂) / 12)
    {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : CompatibleReductionLift t N A r b β n m R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (h_le_1312 : ρ ≠ 0) (l : ℕ) (hl : l.Prime) (h_mem_945 : 5 ≤ l) (mul_map_div_of_fixed : l ≠ p)
    {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (h_loc_24636 : ιM.comp (algebraMap L M) = ι) (hζ : ∃ z : M, ιM z = prime_complex_parameter p)
    (commute_adjoin_of_commute_pow : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → PrescribedLocalFactors A τ₀ τ₀ →
      (∃ x : M, ιM x = modular_discriminant τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = valuation_exponent_1 k p * modular_torsion_coordinate k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) (ϖ : K) (hϖ : finite_place_order q ϖ = 1)
    (hgen : ∀ i, jInv_1 (W i) ≠ 0 ∧ jInv_1 (W i) ≠ 1728 ∧ finite_place_order q (jInv_1 (W i)) = 0 ∧
      finite_place_order q (jInv_1 (W i) - 1728) = 0)
    (τ₀ : Fin 2 → ℍ) (A₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ) (hA₀ : ∀ i, (A₀ i).det = l)
    (h_loc_8945 : ∀ i, PrescribedLocalFactors (A₀ i) (τ₀ i) (τ₀ i)) (j₀ : Fin 2 → M) (degree_budget : ∀ i, ιM (j₀ i) = modular_discriminant (τ₀ i))
    (h_loc_8553 : ∀ i, w'.valuation M ((algebraMap L M (algebraMap K L (jInv_1 (W i))) - j₀ i) ^ 2) ≤
      w'.valuation M (algebraMap L M (algebraMap K L ϖ)))
    (h_loc_4019 : ∀ i (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = valuation_exponent_1 k p * modular_torsion_coordinate k p v (τ₀ i) ∧
      w'.valuation M (algebraMap L M (weierstrass_point_coordinate k p (W i) (e i v)) - x) < 1)
    (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (h_le_5730 : PrescribedLocalFactors X₀ (τ₀ 0) (τ₀ 1)) (K₀ : ℕ)
    (h_mem_1582 : ∀ k : ℕ, 1 ≤ k → k ≤ K₀ → is_matrix_lift ψ ((k : ℤ) • X₀)) :
    (N * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) / 6) ≤ finite_place_order w ρ := by
  have hwq : w.asIdeal.LiesOver q.asIdeal := ⟨hw.symm⟩
  have h_loc_17202 : w'.asIdeal.LiesOver w.asIdeal := ⟨hw'.symm⟩
  have h_loc_15207 : ∀ x : K, w'.valuation M (algebraMap L M (algebraMap K L x)) =
      (q.valuation K x ^ q.asIdeal.ramificationIdx' w.asIdeal) ^ w.asIdeal.ramificationIdx' w'.asIdeal := by
    intro x
    rw [← HeightOneSpectrum.valuation_liesOver M w w', ← HeightOneSpectrum.valuation_liesOver L q w]
  have hunit : ∀ x : K, x ≠ 0 → finite_place_order q x = 0 →
      w'.valuation M (algebraMap L M (algebraMap K L x)) = 1 := by
    intro x hx h
    rw [h_loc_15207, valuation_eq_one_of_order_zero hx h, one_pow, one_pow]
  have hxu : ∀ i, w'.valuation M (algebraMap L M (algebraMap K L (jInv_1 (W i)))) = 1 :=
    fun i => hunit _ (hgen i).1 (hgen i).2.2.1
  have h_loc_17269 : ∀ i, w'.valuation M (algebraMap L M (algebraMap K L (jInv_1 (W i))) - 1728) = 1 := by
    intro i
    have h := hunit _ (sub_ne_zero.2 (hgen i).2.1) (hgen i).2.2.2
    rwa [map_sub, map_sub, map_ofNat, map_ofNat] at h
  have h_ne_zero_1094 : ϖ ≠ 0 := by
    rintro rfl
    simp [finite_place_order] at hϖ
  have h_loc_11459 : q.valuation K ϖ = WithZero.exp (-1) := by
    have h0 : q.valuation K ϖ ≠ 0 := (Valuation.ne_zero_iff _).2 h_ne_zero_1094
    rw [← WithZero.exp_log h0]
    unfold finite_place_order at hϖ
    congr 1
    omega
  have h_loc_18114 : w'.valuation M (algebraMap L M (algebraMap K L ϖ)) < 1 := by
    rw [h_loc_15207, h_loc_11459]
    have h1 : (WithZero.exp (-1 : ℤ)) < 1 := by
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      norm_num
    exact pow_lt_one₀ zero_le (pow_lt_one₀ zero_le h1
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal q.ne_bot))
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)
  have hdiff : ∀ i, w'.valuation M (algebraMap L M (algebraMap K L (jInv_1 (W i))) - j₀ i) < 1 := by
    intro i
    have h2 : w'.valuation M (algebraMap L M (algebraMap K L (jInv_1 (W i))) - j₀ i) ^ 2 < 1 := by
      rw [← map_pow]
      exact (h_loc_8553 i).trans_lt h_loc_18114
    by_contra has_independent_restrictions
    push Not at has_independent_restrictions
    exact absurd h2 (not_lt.2 (one_le_pow₀ has_independent_restrictions))
  have h_loc_6581 : ∀ i, w'.valuation M (j₀ i) = 1 ∧ w'.valuation M (j₀ i - 1728) = 1 := by
    intro i
    have e₁ : j₀ i = algebraMap L M (algebraMap K L (jInv_1 (W i))) -
        (algebraMap L M (algebraMap K L (jInv_1 (W i))) - j₀ i) := by ring
    have e₂ : j₀ i - 1728 = (algebraMap L M (algebraMap K L (jInv_1 (W i))) - 1728) -
        (algebraMap L M (algebraMap K L (jInv_1 (W i))) - j₀ i) := by ring
    constructor
    · rw [e₁, Valuation.map_sub_eq_of_lt_left _ (by rw [hxu i]; exact hdiff i), hxu i]
    · rw [e₂, Valuation.map_sub_eq_of_lt_left _ (by rw [h_loc_17269 i]; exact hdiff i), h_loc_17269 i]
  obtain ⟨Q, eval_annihilator_eq_zero_iff, h_monic_31, h_le_1333, htP, scaled_root_bound, hbound⟩ := kronecker_reduction_bound hT ι p hp W hΔ e he τ hτ
    hR ψ hψ ρ hρ l hl h_mem_945 mul_map_div_of_fixed ιM h_loc_24636 hζ commute_adjoin_of_commute_pow q hq w hw w' hw' τ₀ A₀ hA₀ h_loc_8945 j₀ degree_budget h_loc_6581 h_loc_4019 X₀ h_le_5730 K₀
    h_mem_1582
  have h_loc_6163 : ∀ i, modular_discriminant (τ₀ i) ≠ 0 ∧ modular_discriminant (τ₀ i) ≠ 1728 := by
    intro i
    rw [← degree_budget i]
    have a₀ : j₀ i ≠ 0 := fun h => by
      have h' := (h_loc_6581 i).1
      rw [h, map_zero] at h'
      exact zero_ne_one h'
    have a₁ : j₀ i - 1728 ≠ 0 := fun h => by
      have h' := (h_loc_6581 i).2
      rw [h, map_zero] at h'
      exact zero_ne_one h'
    refine ⟨(map_ne_zero ιM).2 a₀, fun h => a₁ (ιM.injective ?_)⟩
    rw [map_sub, h, map_ofNat, sub_self, map_zero]
  have hei_109 : ∀ i (s : Fin 2 →₀ ℕ), (MvPolynomial.aeval (fun k =>
      MvPolynomial.X k + MvPolynomial.C (j₀ k)) (Q.coeff i)).coeff s ≠ 0 →
        (Q.natDegree - i) * (N * K₀) ≤ s 0 + s 1 := by
    intro i s hs
    by_contra hlt
    push Not at hlt
    apply hs
    apply ιM.injective
    rw [map_zero, ← MvPolynomial.coeff_map, map_translate_polynomial]
    simp only [degree_budget]
    exact exists_uniform_radius_near_periods hT _ τ₀ h_loc_6163 _ (hbound i) s hlt
  have h_ne_zero_975 : algebraMap L M ρ ≠ 0 := (map_ne_zero _).2 h_le_1312
  have h_ne_zero_1176 : eval_annihilator_eq_zero_iff ≠ 0 := by
    rintro rfl
    simp at htP
  have h_ne_zero_992 : algebraMap L M (algebraMap K L ϖ) ≠ 0 := (map_ne_zero _).2 ((map_ne_zero _).2 h_ne_zero_1094)
  have key := monic_integral_eval_bound hT.polynomial_valuation_1 w' (N * K₀) j₀
    (fun i => algebraMap L M (algebraMap K L (jInv_1 (W i)))) Q (algebraMap L M ρ * eval_annihilator_eq_zero_iff) h_monic_31
    (fun k => ⟨(h_loc_6581 k).1.le, (hxu k).le⟩)
    (fun i s => valuation_monomial_le_one_2 w' (Q.coeff i) (h_le_1333 i) j₀ (fun k => (h_loc_6581 k).1.le) s)
    hei_109 scaled_root_bound _ h_ne_zero_992 h_loc_8553 (mul_ne_zero h_ne_zero_975 h_ne_zero_1176)
  have hy : finite_place_order w' (algebraMap L M ρ * eval_annihilator_eq_zero_iff) = finite_place_order w' (algebraMap L M ρ) := by
    simp only [finite_place_order, Valuation.map_mul, htP, mul_one]
  rw [hy, finite_place_order_algebra_map_1 w w' hw' (algebraMap K L ϖ), finite_place_order_algebra_map_1 w w' hw' ρ,
    finite_place_order_algebra_map_1 q w hw ϖ, hϖ] at key
  have he₂ : (0 : ℝ) < w'.asIdeal.ramificationIdx (𝓞 L) := by
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx w.asIdeal w'.asIdeal w.ne_bot]
    exact_mod_cast Nat.pos_of_ne_zero
      (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w'.asIdeal w.ne_bot)
  push_cast at key
  have h₂ : (N : ℝ) * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) ≤ 2 * finite_place_order w ρ := by
    refine le_of_mul_le_mul_left ?_ he₂
    linarith
  have h₀ : 0 ≤ (N : ℝ) * K₀ * (w.asIdeal.ramificationIdx (𝓞 K) : ℝ) := by positivity
  linarith

end Corollaries_1
