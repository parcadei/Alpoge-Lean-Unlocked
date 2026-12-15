module
public import P.TorsionEmbeddingProperty_M76378
public import P.MulVecNeZeroOfLeftInverse_M02163
public import P.KroneckerLocalFactorEstimate_M76744
public import P.ModularDiscriminantEqJInv_M29589
public import P.ExistsVectorMovedUpToSign_M29285
public import P.ExistsLocalLipschitzBound_M10306
public import P.FourierExpansionOne_M41068
public import P.ValuationNormOfNeZero_M43203
public import P.HasSumBivariateProduct_M46442

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups NNReal Manifold

private lemma prime_reduction_comparison {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [Field M] [NumberField M] [Algebra L M] {p l : ℕ} (hp : p.Prime) (hl : l.Prime)
    (h_mem_945 : 5 ≤ l) (mul_map_div_of_fixed : l ≠ p) (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal) :
    ((6 * p : ℕ) : 𝓞 M) ∉ w'.asIdeal := by
  intro h
  have hL : ((6 * p : ℕ) : 𝓞 L) ∈ w.asIdeal := by
    rw [← hw', Ideal.mem_comap, map_natCast]
    exact h
  have hK : ((6 * p : ℕ) : 𝓞 K) ∈ q.asIdeal := by
    rw [← hw, Ideal.mem_comap, map_natCast]
    exact hL
  have hlq : ((l : ℕ) : 𝓞 K) ∈ q.asIdeal := by
    rw [← hq]
    exact Ideal.absNorm_mem q.asIdeal
  have hcop : Nat.Coprime l (6 * p) := by
    rw [Nat.Prime.coprime_iff_not_dvd hl]
    intro hd
    rcases (Nat.Prime.dvd_mul hl).1 hd with abv_100 | hpd
    · have := Nat.le_of_dvd (by norm_num) abv_100
      interval_cases l
      · norm_num at abv_100
      · norm_num at hl
    · exact mul_map_div_of_fixed ((Nat.prime_dvd_prime_iff_eq hl hp).1 hpd)
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hcop
  have h1 : (1 : 𝓞 K) = (a : 𝓞 K) * ((l : ℕ) : 𝓞 K) + (b : 𝓞 K) * ((6 * p : ℕ) : 𝓞 K) := by
    have := congrArg (Int.cast : ℤ → 𝓞 K) hab
    push_cast at this ⊢
    exact this.symm
  exact q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (h1 ▸ q.asIdeal.add_mem
    (q.asIdeal.mul_mem_left _ hlq) (q.asIdeal.mul_mem_left _ hK)))

private noncomputable def field_range_valuation {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) : Valuation ιM.fieldRange ℝ≥0 :=
  ((w'.valuation M).map (WithZeroMulInt.toNNReal (e := 2) two_ne_zero)
    (WithZeroMulInt.toNNReal_strictMono one_lt_two).monotone).comap
    (ιM.rangeRestrictFieldEquiv.symm : ιM.fieldRange →+* M)

private lemma valuation_field_range_apply {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (w' : HeightOneSpectrum (𝓞 M)) (k : ιM.fieldRange) :
    field_range_valuation ιM w' k = WithZeroMulInt.toNNReal (e := 2) two_ne_zero
      (w'.valuation M (ιM.rangeRestrictFieldEquiv.symm k)) := rfl

private lemma range_equiv_symm_apply {M : Type} [Field M] (ιM : M →+* ℂ) (x : M) :
    ιM.rangeRestrictFieldEquiv.symm ⟨ιM x, ιM.mem_fieldRange_self x⟩ = x :=
  (RingEquiv.symm_apply_eq _).2 rfl

private lemma prime_parameter_is_primitive_root (p : ℕ) [Fact p.Prime] : IsPrimitiveRoot (prime_complex_parameter p) p := by
  have ten_101 : ∀ l : ℕ, prime_complex_parameter p ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [prime_complex_parameter, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [ten_101, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [ten_101, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma map_nested_eval {R S : Type} [CommRing R] [CommRing S] (f : R ≃+* S)
    (Q : Polynomial (MvPolynomial (Fin 2) R)) (x : Fin 2 → R) (y : R) :
    f ((Q.map (MvPolynomial.eval x)).eval y) =
      ((Q.map (MvPolynomial.map (f : R →+* S))).map (MvPolynomial.eval (f ∘ x))).eval (f y) := by
  have h : (MvPolynomial.eval (f ∘ x)).comp (MvPolynomial.map (f : R →+* S)) =
      (f : R →+* S).comp (MvPolynomial.eval x) := by
    ext <;> simp
  rw [Polynomial.map_map, h, ← Polynomial.map_map]
  exact (Polynomial.eval₂_at_apply (f : R →+* S) y).symm.trans (Polynomial.eval_map _ _).symm

open Classical in
theorem kronecker_reduction_bound (hT : KroneckerReductionHypotheses) {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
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
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : CompatibleReductionLift t N A r b β n m R) (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ρ : L)
    (hρ : ι ρ = R ψ (τ 0) (τ 1)) (l : ℕ) (hl : l.Prime) (h_mem_945 : 5 ≤ l) (mul_map_div_of_fixed : l ≠ p) {M : Type} [Field M] [NumberField M] [Algebra L M] (ιM : M →+* ℂ)
    (h_loc_24636 : ιM.comp (algebraMap L M) = ι) (hζ : ∃ z : M, ιM z = prime_complex_parameter p)
    (commute_adjoin_of_commute_pow : ∀ (τ₀ : ℍ) (A : Matrix (Fin 2) (Fin 2) ℤ), A.det = l → PrescribedLocalFactors A τ₀ τ₀ →
      (∃ x : M, ιM x = modular_discriminant τ₀) ∧ ∀ (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 →
        ∃ x : M, ιM x = valuation_exponent_1 k p * modular_torsion_coordinate k p v τ₀)
    (q : HeightOneSpectrum (𝓞 K)) (hq : Ideal.absNorm q.asIdeal = l)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal)
    (w' : HeightOneSpectrum (𝓞 M)) (hw' : w'.asIdeal.comap (algebraMap (𝓞 L) (𝓞 M)) = w.asIdeal)
    (τ₀ : Fin 2 → ℍ) (A₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℤ) (hA₀ : ∀ i, (A₀ i).det = l)
    (h_loc_8945 : ∀ i, PrescribedLocalFactors (A₀ i) (τ₀ i) (τ₀ i)) (j₀ : Fin 2 → M) (degree_budget : ∀ i, ιM (j₀ i) = modular_discriminant (τ₀ i))
    (h_loc_6581 : ∀ i, w'.valuation M (j₀ i) = 1 ∧ w'.valuation M (j₀ i - 1728) = 1)
    (h_loc_4019 : ∀ i (k : Fin 3) (v : Fin 2 → ZMod p), v ≠ 0 → ∃ x : M,
      ιM x = valuation_exponent_1 k p * modular_torsion_coordinate k p v (τ₀ i) ∧
      w'.valuation M (algebraMap L M (weierstrass_point_coordinate k p (W i) (e i v)) - x) < 1)
    (X₀ : Matrix (Fin 2) (Fin 2) ℤ) (h_le_5730 : PrescribedLocalFactors X₀ (τ₀ 0) (τ₀ 1)) (K₀ : ℕ)
    (h_mem_1582 : ∀ k : ℕ, 1 ≤ k → k ≤ K₀ → is_matrix_lift ψ ((k : ℤ) • X₀)) :
    ∃ (Q : Polynomial (MvPolynomial (Fin 2) M)) (eval_annihilator_eq_zero_iff : M), Q.Monic ∧
      (∀ i (s : Fin 2 →₀ ℕ), w'.valuation M ((Q.coeff i).coeff s) ≤ 1) ∧ w'.valuation M eval_annihilator_eq_zero_iff = 1 ∧
      (Q.map (MvPolynomial.eval (fun i => algebraMap L M (algebraMap K L (jInv_1 (W i)))))).eval
        (algebraMap L M ρ * eval_annihilator_eq_zero_iff) = 0 ∧
      ∀ i, ∃ C δ : ℝ, 0 < δ ∧ ∀ (z₁ z₂ : ℍ) (ε : ℝ), ε < δ → dist z₁ (τ₀ 0) ≤ ε →
        dist z₂ (τ₀ 1) ≤ ε → ‖MvPolynomial.eval ![modular_discriminant z₁, modular_discriminant z₂] ((Q.coeff i).map ιM)‖ ≤
          C * ε ^ ((Q.natDegree - i) * (N * K₀)) := by
  classical
  obtain ⟨h_mem_2060, h_loc_22117⟩ := hζ
  have h_le_1056 : 7 ≤ p := by omega
  have h_loc_6545 := prime_reduction_comparison (Fact.out : p.Prime) hl h_mem_945 mul_map_div_of_fixed q hq w hw w' hw'
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ := fun v z => (valuation_exponent_1 0 p : ℂ) * modular_torsion_coordinate 0 p v z with h_loc_23822
  let red : SL(2, ℤ) → SL(2, ZMod p) := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p))
  have h_loc_10644 : ∀ γ : SL(2, ℤ), (red γ : Matrix (Fin 2) (Fin 2) (ZMod p)) = γ.1.map ((↑) : ℤ → ZMod p) :=
    fun γ => rfl
  have h_loc_11455 : ∀ (γ : SL(2, ℤ)) (v : Fin 2 → ZMod p) (z : ℍ),
      Ξ v (γ • z) = Ξ ((red γ)⁻¹.1.mulVec v) z := by
    intro γ v z
    have h := hT.prime_residue_condition_116 0 p γ ((red γ)⁻¹.1.mulVec v) z
    rw [← h_loc_10644, Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec] at h
    simp only [h_loc_23822, h]
  have h_cont_63 : ∀ (g : SL(2, ZMod p)) (v : Fin 2 → ZMod p), v ≠ 0 → g.1.mulVec v ≠ 0 := by
    intro g v wed_100 h
    apply wed_100
    rw [← Matrix.one_mulVec v, ← Matrix.SpecialLinearGroup.coe_one, ← inv_mul_cancel g,
      Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  have h_loc_17268 : ∀ v : Fin 2 → ZMod p, v ≠ 0 → MDiff (Ξ v) := fun v wed_100 =>
    (hT.prime_residue_condition_75 0 p v wed_100).choose_spec.2.1
  set S : Finset SL(2, ZMod p) := Finset.univ.filter fun g => g ≠ 1 ∧ g ≠ -1 with hS
  have hlo_168 : ∀ g ∈ S, ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ (g⁻¹).1.mulVec a ≠ a ∧ (g⁻¹).1.mulVec a ≠ -a := by
    intro g hg
    rw [hS, Finset.mem_filter] at hg
    refine exists_vector_moved_up_to_sign g⁻¹ (inv_ne_one.2 hg.2.1) fun h => hg.2.2 ?_
    rw [← inv_inv g, h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  choose! a ha using hlo_168
  set b : SL(2, ZMod p) → Fin 2 → ZMod p := fun g => (g⁻¹).1.mulVec (a g) with hb
  have analytic_polynomial_condition_of_special_linear : ∀ g ∈ S, b g ≠ 0 := fun g hg => h_cont_63 _ _ (ha g hg).1
  have h_exists_67 : ∀ i, ∃ h_arg_3910 : (Fin 2 → ZMod p) → M, ∀ v, v ≠ 0 →
      ιM (h_arg_3910 v) = valuation_exponent_1 0 p * modular_torsion_coordinate 0 p v (τ₀ i) := by
    intro i
    choose! f hf using (commute_adjoin_of_commute_pow (τ₀ i) (A₀ i) (hA₀ i) (h_loc_8945 i)).2 0
    exact ⟨f, hf⟩
  choose h_arg_3910 h_loc_5954 using h_exists_67
  set μ₀ := N * K₀ with hμ₀
  set T : Fin 2 → ℍ → ℂ := fun i z => ∏ g ∈ S, (Ξ (a g) z - ιM (h_arg_3910 i (b g))) ^ μ₀ with hT'
  have h_ne_zero_1151 : X₀ ≠ 0 := by
    rintro rfl
    simp [PrescribedLocalFactors] at h_le_5730
  have h_inj_27 : Function.Injective fun k : ℕ => (k : ℤ) • X₀ := by
    intro k k' h
    have h' : ((k : ℤ) - k') • X₀ = 0 := by
      simp only at h
      rw [sub_smul, h, sub_self]
    rcases smul_eq_zero.1 h' with h'' | h''
    · exact_mod_cast sub_eq_zero.1 h''
    · exact absurd h'' h_ne_zero_1151
  set s : Finset (Matrix (Fin 2) (Fin 2) ℤ) := (Finset.Icc 1 K₀).image fun k : ℕ => (k : ℤ) • X₀ with h_arg_4937
  have hscard : s.card = K₀ := by
    rw [h_arg_4937, Finset.card_image_of_injective _ h_inj_27, Nat.card_Icc]
    omega
  have hs : ∀ X ∈ s, is_matrix_lift ψ X ∧ PrescribedLocalFactors X (τ₀ 0) (τ₀ 1) ∧ -X ∉ s := by
    intro X hX
    rw [h_arg_4937, Finset.mem_image] at hX
    obtain ⟨k, hk, rfl⟩ := hX
    rw [Finset.mem_Icc] at hk
    refine ⟨h_mem_1582 k hk.1 hk.2, ⟨?_, ?_⟩, ?_⟩
    · rw [Matrix.det_smul, Fintype.card_fin]
      have : (0 : ℤ) < k := by exact_mod_cast hk.1
      exact mul_pos (pow_pos this 2) h_le_5730.1
    · simp only [Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
      linear_combination (k : ℂ) * h_le_5730.2
    · rw [h_arg_4937, Finset.mem_image]
      rintro ⟨k', hk', h⟩
      rw [Finset.mem_Icc] at hk'
      have h' : ((k' : ℤ) + k) • X₀ = 0 := by rw [add_smul, h, neg_add_cancel]
      rcases smul_eq_zero.1 h' with h'' | h''
      · omega
      · exact h_ne_zero_1151 h''
  set CompactChartedSpace := ιM.fieldRange
  set v' := field_range_valuation ιM w' with hv'
  have hKx : ∀ x : M, ιM x ∈ CompactChartedSpace := fun x => ιM.mem_fieldRange_self x
  have h_loc_803 : ∀ x : M, v' ⟨ιM x, hKx x⟩ =
      WithZeroMulInt.toNNReal (e := 2) two_ne_zero (w'.valuation M x) := by
    intro x
    rw [hv', valuation_field_range_apply, range_equiv_symm_apply]
  have h_loc_5940 : ∀ x : M, v' ⟨ιM x, hKx x⟩ ≤ 1 ↔ w'.valuation M x ≤ 1 := fun x => by
    rw [h_loc_803]
    exact WithZeroMulInt.toNNReal_le_one_iff one_lt_two
  have ring_hom_ext_of_surjective_mod : extends_prime_valuation ιM w' CompactChartedSpace hKx v' := by
    intro x hx
    rw [h_loc_803]
    apply NNReal.coe_injective
    rw [valuation_norm_of_ne_zero w' x hx, NNReal.coe_zpow, NNReal.coe_ofNat]
  set A : Subring ℂ := v'.integer.map CompactChartedSpace.subtype
  have h_mem_2342 : ∀ z ∈ A, ∃ h : z ∈ CompactChartedSpace, v' ⟨z, h⟩ ≤ 1 := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Subring.mem_map.1 hz
    exact ⟨k.2, hk⟩
  have h_mem_1379 : ∀ x : M, w'.valuation M x ≤ 1 → ιM x ∈ A := fun x hx =>
    Subring.mem_map.2 ⟨⟨ιM x, hKx x⟩, (h_loc_5940 x).2 hx, rfl⟩
  have ten_101 : h_mem_2060 ^ p = 1 :=
    ιM.injective (by rw [map_pow, h_loc_22117, (prime_parameter_is_primitive_root p).pow_eq_one, map_one])
  have h_mem_1368 : (prime_complex_subring p : Set ℂ) ⊆ A := by
    have h_loc_16783 : w'.valuation M h_mem_2060 ≤ 1 :=
      (pow_le_one_iff (Fact.out : p.Prime).ne_zero).1 (by rw [← map_pow, ten_101, map_one])
    have hmem : prime_complex_parameter p ∈ A := h_loc_22117 ▸ h_mem_1379 h_mem_2060 h_loc_16783
    exact Subring.closure_le.2 (Set.singleton_subset_iff.2 hmem)
  have hprim : IsPrimitiveRoot h_mem_2060 p :=
    IsPrimitiveRoot.of_map_of_injective (f := ιM) (by rw [h_loc_22117]; exact prime_parameter_is_primitive_root p)
      ιM.injective
  have h_loc_9611 : ∀ i (γ : SL(2, ℤ)), γ.1.map ((↑) : ℤ → ZMod p) = 1 → ∀ z, T i (γ • z) = T i z := by
    intro i γ hγ z
    have h1 : red γ = 1 := Subtype.ext (by rw [h_loc_10644, hγ]; rfl)
    simp only [hT', h_loc_11455, h1, inv_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ i (γ : SL(2, ℤ)), ∃ (B : ℕ) (φ : ℕ → ℂ), fourier_expansion_condition p B (fun z => T i (γ • z)) φ ∧
      ∀ k, ∃ h : φ k ∈ CompactChartedSpace, v' ⟨φ k, h⟩ ≤ 1 := by
    intro i γ
    obtain ⟨B, φ, hφ, hE⟩ := exists_integral_coefficient_approximation hT.prime_residue_condition_75 A h_mem_1368 S
      (fun g => (red γ)⁻¹.1.mulVec (a g)) (fun g hg => h_cont_63 _ _ (ha g hg).1)
      (fun g => ιM (h_arg_3910 i (b g))) (fun g hg => h_mem_1379 _ (kronecker_local_factor_estimate hT ιM p w' hl
        (τ₀ i) (A₀ i) (hA₀ i) (h_loc_8945 i) 0 (b g) (analytic_polynomial_condition_of_special_linear g hg) _ (h_loc_5954 i _ (analytic_polynomial_condition_of_special_linear g hg)))) μ₀
    refine ⟨B, φ, ?_, fun k => h_mem_2342 _ (hφ k)⟩
    convert hE using 2 with z
    simp only [hT']
    simp only [h_loc_11455]
    rfl
  have h_loc_18716 : ∀ i (γ : SL(2, ℤ)),
      (∀ δ : SL(2, ℤ), δ.1.map ((↑) : ℤ → ZMod p) = 1 → δ • τ₀ i ≠ γ • τ₀ i) →
      ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z : ℍ) (ε : ℝ), ε < r₀ → dist z (γ • τ₀ i) ≤ ε →
        ‖T i z‖ ≤ C * ε ^ (N * s.card) := by
    intro i γ hγ
    have h_le_396 : red γ ∈ S := by
      rw [hS, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun h => hγ γ ?_ rfl, fun h => hγ (-γ) ?_ (ModularGroup.SL_neg_smul _ _)⟩
      · rw [← h_loc_10644, h]
        rfl
      · have hneg : red (-γ) = -red γ := by
          ext i j
          simp [red]
        rw [← h_loc_10644, hneg, h, neg_neg]
        rfl
    obtain ⟨ha0, -, -⟩ := ha _ h_le_396
    set g := red γ
    set f : ℍ → ℂ := fun z => Ξ (a g) z - ιM (h_arg_3910 i (b g))
    have eq_zero_of_rat_mul_integral : f (γ • τ₀ i) = 0 := by
      show Ξ (a g) (γ • τ₀ i) - ιM (h_arg_3910 i (b g)) = 0
      rw [h_loc_11455, sub_eq_zero, h_loc_5954 i _ (analytic_polynomial_condition_of_special_linear g h_le_396)]
    obtain ⟨C₁, δ₁, hδ₁, hC₁⟩ :=
      exists_local_lipschitz_bound ((h_loc_17268 _ ha0).sub mdifferentiable_const) (γ • τ₀ i)
    set h_loc_17873 : ℍ → ℂ := fun z => ∏ g' ∈ S.erase g, (Ξ (a g') z - ιM (h_arg_3910 i (b g'))) ^ μ₀
    have h_le_7125 : Continuous h_loc_17873 := continuous_finsetProd _ fun g' hg' =>
      ((h_loc_17268 _ (ha g' (Finset.mem_of_mem_erase hg')).1).continuous.sub continuous_const).pow _
    obtain ⟨δ₂, hδ₂, hR₂⟩ := Metric.continuous_iff.1 h_le_7125 (γ • τ₀ i) 1 one_pos
    refine ⟨(max C₁ 0) ^ μ₀ * (‖h_loc_17873 (γ • τ₀ i)‖ + 1), min δ₁ δ₂, lt_min hδ₁ hδ₂, fun z ε hε hz => ?_⟩
    have has_matrix_derivative_at_ratio : 0 ≤ dist z (γ • τ₀ i) := dist_nonneg
    have hz₁ : dist z (γ • τ₀ i) < δ₁ := lt_of_le_of_lt hz (hε.trans_le (min_le_left _ _))
    have hz₂ : dist z (γ • τ₀ i) < δ₂ := lt_of_le_of_lt hz (hε.trans_le (min_le_right _ _))
    have hfz : ‖f z‖ ≤ max C₁ 0 * ε :=
      calc ‖f z‖ = ‖f z - f (γ • τ₀ i)‖ := by rw [eq_zero_of_rat_mul_integral, sub_zero]
        _ ≤ C₁ * dist z (γ • τ₀ i) := hC₁ z hz₁
        _ ≤ max C₁ 0 * dist z (γ • τ₀ i) := mul_le_mul_of_nonneg_right (le_max_left _ _) has_matrix_derivative_at_ratio
        _ ≤ max C₁ 0 * ε := mul_le_mul_of_nonneg_left hz (le_max_right _ _)
    have h_le_1608 : ‖h_loc_17873 z‖ ≤ ‖h_loc_17873 (γ • τ₀ i)‖ + 1 := by
      have h := hR₂ z hz₂
      rw [dist_eq_norm] at h
      linarith [norm_sub_norm_le (h_loc_17873 z) (h_loc_17873 (γ • τ₀ i))]
    have hsplit : T i z = f z ^ μ₀ * h_loc_17873 z :=
      (Finset.mul_prod_erase S (fun g' => (Ξ (a g') z - ιM (h_arg_3910 i (b g'))) ^ μ₀) h_le_396).symm
    rw [hscard, ← hμ₀, hsplit, norm_mul, norm_pow]
    calc ‖f z‖ ^ μ₀ * ‖h_loc_17873 z‖ ≤ (max C₁ 0 * ε) ^ μ₀ * (‖h_loc_17873 (γ • τ₀ i)‖ + 1) :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hfz _) h_le_1608 (norm_nonneg _)
            (pow_nonneg (mul_nonneg (le_max_right _ _) (has_matrix_derivative_at_ratio.trans hz)) _)
      _ = (max C₁ 0) ^ μ₀ * (‖h_loc_17873 (γ • τ₀ i)‖ + 1) * ε ^ μ₀ := by rw [mul_pow]; ring
  obtain ⟨Q, h_monic_31, h_le_1333, h_arg_13535, h_loc_13065⟩ := integral_fourier_basis_matrix_estimate hT.multivariate_condition hprim hR ψ hψ CompactChartedSpace hKx v'
    ring_hom_ext_of_surjective_mod s hs (h_loc_9611 0) (h_loc_9611 1) (parabolic_lie_automorphism_exp_of_nilpotent_ad 0) (parabolic_lie_automorphism_exp_of_nilpotent_ad 1) (h_loc_18716 0) (h_loc_18716 1)
  have h_loc_17870 : ∀ i, modular_discriminant (τ i) = ιM (algebraMap L M (algebraMap K L (jInv_1 (W i)))) := by
    intro i
    obtain ⟨Λ, hΛ, h_arg_6782, -⟩ := hτ i
    rw [modular_discriminant_eq_j_inv hT.modular_value_1 _
      (by rw [WeierstrassCurve.map_Δ]; exact (map_ne_zero _).2 (hΔ i)) Λ hΛ (τ i) h_arg_6782,
      ← RingHom.comp_apply ιM, h_loc_24636, jInv_1, jInv_1, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ,
      map_div₀, map_pow]
    simp [map_div₀, map_pow]
  set t : Fin 2 → M := fun i =>
    ∏ g ∈ S, (algebraMap L M (weierstrass_point_coordinate 0 p (W i) (e i (a g))) - h_arg_3910 i (b g)) ^ μ₀ with ht
  have h_loc_1576 : ∀ i, ιM (t i) = T i (τ i) := by
    intro i
    simp only [ht, hT', map_prod, map_pow, map_sub]
    refine Finset.prod_congr rfl fun g hg => ?_
    rw [← RingHom.comp_apply ιM, h_loc_24636,
      torsion_embedding_property ι p (W i) (e i) (he i) (τ i) (hτ i) (hΔ i) 0 (a g) (ha g hg).1]
  have htu : ∀ i, w'.valuation M (t i) = 1 := by
    intro i
    simp only [ht, map_prod, map_pow]
    refine Finset.prod_eq_one fun g hg => ?_
    obtain ⟨ha0, eva_108, hne'⟩ := ha g hg
    obtain ⟨x, hx, hxv⟩ := h_loc_4019 i 0 (a g) ha0
    have hxe : x = h_arg_3910 i (a g) := ιM.injective (by rw [hx, h_loc_5954 i _ ha0])
    have hsep := kronecker_discriminant_reduction hT ιM p h_le_1056 w' h_loc_6545 (τ₀ i) (j₀ i) (degree_budget i) (h_loc_6581 i).1
      (h_loc_6581 i).2 (h_arg_3910 i) (h_loc_5954 i) (a g) (b g) ha0 (analytic_polynomial_condition_of_special_linear g hg) (Ne.symm eva_108)
      (fun h => hne' (neg_eq_iff_eq_neg.2 h).symm)
    rw [hxe] at hxv
    have hd : algebraMap L M (weierstrass_point_coordinate 0 p (W i) (e i (a g))) - h_arg_3910 i (b g) =
        (h_arg_3910 i (a g) - h_arg_3910 i (b g)) - (h_arg_3910 i (a g) - algebraMap L M (weierstrass_point_coordinate 0 p (W i) (e i (a g)))) := by
      ring
    rw [hd, Valuation.map_sub_eq_of_lt_left _ (by rw [hsep, Valuation.map_sub_swap]; exact hxv), hsep,
      one_pow]
  set projection_relations_vanish := ιM.rangeRestrictFieldEquiv
  have h_loc_23025 : ∀ k : CompactChartedSpace, ιM (projection_relations_vanish.symm k) = k := fun k => ιM.rangeRestrictFieldEquiv_apply_symm_apply k
  have exists_weighted_homogeneous_monic_relation : (Q.map (MvPolynomial.map (projection_relations_vanish.symm : CompactChartedSpace →+* M))).natDegree = Q.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (MvPolynomial.map_injective _ projection_relations_vanish.symm.injective) Q
  refine ⟨Q.map (MvPolynomial.map (projection_relations_vanish.symm : CompactChartedSpace →+* M)), t 0 * t 1, h_monic_31.map _, fun i s' => ?_,
    by rw [map_mul, htu 0, htu 1, one_mul], ?_, fun i => ?_⟩
  · rw [Polynomial.coeff_map, MvPolynomial.coeff_map]
    have h := h_le_1333 i s'
    rwa [hv', valuation_field_range_apply, WithZeroMulInt.toNNReal_le_one_iff one_lt_two] at h
  · have h₁ : ∀ i, modular_discriminant (τ i) ∈ CompactChartedSpace := fun i => by
      rw [h_loc_17870 i]
      exact hKx _
    have hy : R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1) ∈ CompactChartedSpace := by
      rw [← h_loc_1576 0, ← h_loc_1576 1, ← hρ, ← h_loc_24636, RingHom.comp_apply, ← map_mul, ← map_mul]
      exact hKx _
    have hx : (fun i => algebraMap L M (algebraMap K L (jInv_1 (W i)))) =
        projection_relations_vanish.symm ∘ ![⟨_, h₁ 0⟩, ⟨_, h₁ 1⟩] := by
      funext i
      apply ιM.injective
      fin_cases i <;> simp [h_loc_23025, h_loc_17870]
    have hyv : algebraMap L M ρ * (t 0 * t 1) = projection_relations_vanish.symm ⟨_, hy⟩ := by
      apply ιM.injective
      rw [h_loc_23025]
      change _ = R ψ (τ 0) (τ 1) * T 0 (τ 0) * T 1 (τ 1)
      rw [map_mul, map_mul, h_loc_1576 0, h_loc_1576 1, ← RingHom.comp_apply ιM, h_loc_24636, hρ, mul_assoc]
    rw [hx, hyv, ← map_nested_eval, h_loc_13065 (τ 0) (τ 1) (h₁ 0) (h₁ 1) hy, map_zero]
  · obtain ⟨C, r₀, hr₀, noe_100⟩ := h_arg_13535 i
    refine ⟨C, r₀, hr₀, fun z₁ z₂ ε hε h₁ h₂ => ?_⟩
    have is_unit_of_matrix_base_change : ((Q.map (MvPolynomial.map (projection_relations_vanish.symm : CompactChartedSpace →+* M))).coeff i).map ιM =
        MvPolynomial.map CompactChartedSpace.subtype (Q.coeff i) := by
      rw [Polynomial.coeff_map, MvPolynomial.map_map]
      rw [show ιM.comp (projection_relations_vanish.symm : CompactChartedSpace →+* M) = CompactChartedSpace.subtype from RingHom.ext fun k => h_loc_23025 k]
    rw [is_unit_of_matrix_base_change, exists_weighted_homogeneous_monic_relation, hμ₀, ← hscard]
    exact noe_100 z₁ z₂ ε hε h₁ h₂

end Corollaries_1
