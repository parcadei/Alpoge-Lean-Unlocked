module
public import P.IsScalarMatrix_M39924
public import P.SymplecticValuationWeierstrassBound_M62728
public import P.ReductionLiftMatrixIdentity_M30387
public import P.ExistsShiftedFourierExpansion_M62546
public import P.MonicWeightedRelationBound_M51855
public import P.NormCoeffProdSubLe_M90021
public import P.FinitePlaceValuationNatCastLeOne_M90446
public import P.ExistsValuationOverPrime_M30408
public import P.FourthRootFloorLowerBound_M56573

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module Polynomial UpperHalfPlane Filter
open scoped MatrixGroups NNReal Classical

private lemma integral_of_mem_prime_subring {p : ℕ} [Fact p.Prime] {z : ℂ}
    (hz : z ∈ prime_complex_subring p) : IsIntegral ℤ z := by
  have hζ : IsIntegral ℤ (ZMod.stdAddChar (1 : ZMod p) : ℂ) := by
    refine IsIntegral.of_pow (Fact.out : p.Prime).pos ?_
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
    exact isIntegral_one
  have hle : prime_complex_subring p ≤ (integralClosure ℤ ℂ).toSubring :=
    Subring.closure_le.2 (Set.singleton_subset_iff.2 hζ)
  exact hle hz

private lemma prime_subring_subset_field_range {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    (κ' : K →+* ℂ) {ζ : K} (hζ : IsPrimitiveRoot ζ p) :
    ∀ x ∈ prime_complex_subring p, x ∈ κ'.fieldRange := by
  have h1 : IsPrimitiveRoot (κ' ζ) p := hζ.map_of_injective κ'.injective
  have ten_101 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  obtain ⟨i, -, hi⟩ := h1.eq_pow_of_pow_eq_one ten_101
  have hle : prime_complex_subring p ≤ κ'.fieldRange.toSubring := by
    refine Subring.closure_le.2 ?_
    intro z hz
    rw [Set.mem_singleton_iff] at hz
    show z ∈ κ'.fieldRange
    exact RingHom.mem_fieldRange.2 ⟨ζ ^ i, by rw [map_pow, hi, hz]⟩
  exact fun x hx => hle hx

private lemma specialized_coeff_divisibility_bound {R' K E : Type*} [CommRing R'] [Field K] [Field E] (σ : K →+* E)
    (f : R' →+* K) (Q : Polynomial (MvPolynomial (Fin 2) R')) (x₀ x₁ y : K) (e : ℕ)
    (height_ratio_le : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (specialize_bivariate_coeffs_1 f Q x₀).coeff i)
    (hy : (specialized_coefficient_polynomial (specialize_bivariate_coeffs_1 f Q x₀) x₁ e).IsRoot y) :
    (∀ i, (X - C (σ x₁)) ^ ((Q.natDegree - i) * e) ∣ (specialize_bivariate_coeffs_1 (σ.comp f) Q (σ x₀)).coeff i) ∧
      (specialized_coefficient_polynomial (specialize_bivariate_coeffs_1 (σ.comp f) Q (σ x₀)) (σ x₁) e).IsRoot (σ y) := by
  have is_unit_of_matrix_base_change : (specialize_bivariate_coeffs_1 f Q x₀).map (mapRingHom σ) = specialize_bivariate_coeffs_1 (σ.comp f) Q (σ x₀) := by
    unfold specialize_bivariate_coeffs_1
    rw [Polynomial.map_map]
    congr 1
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp
    · fin_cases i <;> simp
  refine ⟨fun i => ?_, ?_⟩
  · rw [← is_unit_of_matrix_base_change, Polynomial.coeff_map]
    simpa using map_dvd (mapRingHom σ) (height_ratio_le i)
  · rw [← is_unit_of_matrix_base_change, ← map_specialized_polynomial_1]
    exact hy.map

private lemma height_bound_of_local_bounds {p N e E : ℕ} (hp : 10 ^ 40 ≤ p) (he : e ≤ 10 ^ 8 * N) {g : ℝ} (hg : 0 < g) :
    ((2 * N : ℕ) : ℝ) * ((p : ℝ) ^ (1 / 4 : ℝ) / 8 * (g * E)) ≤
      (E : ℝ) * ⌈g⌉₊ * ((N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e) := by
  have h4 := fourth_root_floor_lower_bound hp
  have hN : (0 : ℝ) ≤ N := by positivity
  have lie_bracket_eq_zero_of_ne : (e : ℝ) ≤ 10 ^ 8 * N := by exact_mod_cast he
  have hX : (N : ℝ) * ((p : ℝ) ^ (1 / 4 : ℝ) / 4) ≤
      (N * ⌊(p : ℝ) ^ (1 / 4 : ℝ)⌋₊ : ℝ) / 3 - e := by
    nlinarith [mul_le_mul_of_nonneg_left h4 hN]
  have hg' : g ≤ ⌈g⌉₊ := Nat.le_ceil g
  calc ((2 * N : ℕ) : ℝ) * ((p : ℝ) ^ (1 / 4 : ℝ) / 8 * (g * E))
        = E * g * (N * ((p : ℝ) ^ (1 / 4 : ℝ) / 4)) := by push_cast; ring
    _ ≤ E * ⌈g⌉₊ * (N * ((p : ℝ) ^ (1 / 4 : ℝ) / 4)) := by gcongr
    _ ≤ _ := by gcongr

theorem modular_extension_estimate {L M M' : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] [FiniteDimensional L M] [IsGalois L M] [Field M'] [NumberField M']
    [Algebra M M'] [Algebra L M'] [IsScalarTower L M M'] (ι : L →+* ℂ) {p : ℕ} [Fact p.Prime]
    (hp : 10 ^ 40 ≤ p) (τ : Fin 2 → ℍ) (j : Fin 2 → L) (ξ : Fin 2 → Fin 3 → (Fin 2 → ZMod p) → L)
    (hτ : ∀ i, ι (j i) = modular_discriminant (τ i) ∧ j i ≠ 0 ∧ j i ≠ 1728 ∧ ∀ k v, ι (ξ i k v) = modular_torsion_coordinate k p v (τ i))
    {κ : M →+* ℂ} {ζ : M} (hζ : IsPrimitiveRoot ζ p)
    (h_le_2181 : κ.comp (algebraMap L M) = ι) {W : WeierstrassCurve L} (hΔ : W.Δ ≠ 0)
    (P : WeierstrassLevelStructure L M W p κ ζ) (h_le_3896 : jInv_1 W = j 0) (γ₀ : SL(2, ℤ)) (h_loc_6163 : P.τ = γ₀ • τ 0)
    (κ' : M' →+* ℂ) (hκ' : κ'.comp (algebraMap M M') = κ)
    (h_loc_367 : ∀ c : ℕ, c = 0 ∨ c = 1728 → complex_subfield_parameter_condition κ'.fieldRange p c)
    {t : ZMod p} {N A r : ℕ}
    {b : Fin r → ℍ → ℂ} {β : Fin r → ℕ → prime_complex_subring p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → prime_complex_subring p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : CompatibleReductionLift t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (e : ℕ) (hle : ∀ ψ' : Matrix (Fin 2) (Fin 2) (ZMod p), ψ'.det = t →
      AnalyticAt ℂ (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1) ∧
        (e : ℕ∞) ≤ analyticOrderAt (fun z => R ψ' (τ 0) (ofComplex z)) (τ 1))
    (H : ℂ → ℂ) (hH : AnalyticAt ℂ H (τ 1))
    (h_loc_1282 : ∀ᶠ z in nhds ((τ 1 : ℍ) : ℂ),
      R ψ (τ 0) (ofComplex z) = (modular_discriminant (ofComplex z) - modular_discriminant (τ 1)) ^ e * H z)
    (h_mem_1801 : e ≤ A / p) (ρ : M') (hρ : κ' ρ = H (τ 1)) (h_lt_505 : ρ ≠ 0)
    (Z : Finset (HeightOneSpectrum (𝓞 L))) (g : HeightOneSpectrum (𝓞 L) → ℝ)
    (int_109 : ∀ w ∈ Z, finite_place_order w (6 * p : L) = 0 ∧ 0 ≤ finite_place_order w (j 0) ∧ 0 < g w ∧ g w ≤ finite_place_order w (j 0 - j 1) ∧
             (∀ c : L, c = 0 ∨ c = 1728 → 0 < finite_place_order w (j 0 - c) → g w ≤ finite_place_order w (j 0 - c)) ∧
             ∃ S : Matrix (Fin 2) (Fin 2) (ZMod p), S.det = 1 ∧ (S.adjugate * ψ).trace = 0 ∧
               ∀ k v, v ≠ 0 → w.valuation L (ξ 1 k (S.mulVec v) - ξ 0 k v) < 1) :
    (∀ w' : HeightOneSpectrum (𝓞 M'), local_weierstrass_bound_1 p A (2 * N) ρ
      (algebraMap L M' (j 0)) (algebraMap L M' (j 1)) w'
      ((p : ℝ) ^ (1 / 4 : ℝ) / 8 * ∑ w ∈ Z,
        if prime_lies_over w' w then g w * prime_ideal_index_1 (F := L) w' else 0)) ∧
    ∀ σ : M' →+* ℂ, log ‖σ ρ‖ ≤ 10 ^ 30 * ((2 * N : ℕ) : ℝ) *
      (log⁺ ‖σ (algebraMap L M' (j 0))‖ + log⁺ ‖σ (algebraMap L M' (j 1))‖ + log p ^ 3) := by
  have hι : ∀ x : L, κ' (algebraMap L M' x) = ι x := fun x => by
    rw [IsScalarTower.algebraMap_apply L M M']
    exact (RingHom.congr_fun hκ' _).trans (RingHom.congr_fun h_le_2181 x)
  have hE : ∀ x ∈ prime_complex_subring p, x ∈ κ'.fieldRange :=
    prime_subring_subset_field_range κ' (hζ.map_of_injective (algebraMap M M').injective)
  have hcoe : ∀ y : M', ((κ'.rangeRestrictFieldEquiv y : κ'.fieldRange) : ℂ) = κ' y := fun y =>
    RingHom.rangeRestrictFieldEquiv_apply_coe κ' y
  obtain ⟨Q, hQ, exists_weighted_homogeneous_monic_relation, hφ⟩ := CompatibleReductionLift.cyclotomic_matrix_family_expansion hR
  obtain ⟨φ₀, -, hφ₀, h_arg_5320⟩ := hφ (RingEquiv.refl _)
  have hfac : ∀ z₁ z₂ : ℍ, Q.map (MvPolynomial.eval₂Hom (prime_complex_subring p).subtype
      ![modular_discriminant z₁, modular_discriminant z₂]) = ∏ ψ ∈ Finset.univ.filter
        (fun ψ : Matrix (Fin 2) (Fin 2) (ZMod p) => ψ.det = t), (X - C (R ψ z₁ z₂)) := by
    intro z₁ z₂
    have h := h_arg_5320 z₁ z₂
    rw [RingEquiv.toRingHom_refl, RingHom.comp_id] at h
    simpa only [hφ₀ rfl] using h
  have hj0 : modular_discriminant (τ 1) ≠ 0 := by
    rw [← (hτ 1).1]
    exact (map_ne_zero ι).2 (hτ 1).2.1
  have h_loc_13943 : modular_discriminant (τ 1) ≠ 1728 := by
    rw [← (hτ 1).1]
    intro h
    apply (hτ 1).2.2.1
    apply ι.injective
    rw [h, map_ofNat]
  have hx : ∀ i, ((κ'.rangeRestrictFieldEquiv (algebraMap L M' (j i)) : κ'.fieldRange) : ℂ) =
      modular_discriminant (τ i) := fun i => by rw [hcoe, hι, (hτ i).1]
  have h_loc_20581 : H (τ 1) ∈ κ'.fieldRange := by
    rw [← hρ]
    exact RingHom.mem_fieldRange.2 ⟨ρ, rfl⟩
  have h_lt_1033 : (⟨H (τ 1), h_loc_20581⟩ : κ'.fieldRange) = κ'.rangeRestrictFieldEquiv ρ :=
    Subtype.ext ((hcoe ρ).trans hρ).symm
  obtain ⟨height_ratio_le, scaled_root_bound⟩ := reduction_lift_matrix_identity hR Q hQ hfac ψ hψ (τ 0) (τ 1) hj0 h_loc_13943 e hle
    H hH.continuousAt h_loc_1282 κ'.fieldRange hE _ _ (hx 0) (hx 1) h_loc_20581
  rw [h_lt_1033] at scaled_root_bound
  have hsymm : ∀ y : M', κ'.rangeRestrictFieldEquiv.symm.toRingHom
      (κ'.rangeRestrictFieldEquiv y) = y := fun y => κ'.rangeRestrictFieldEquiv.symm_apply_apply y
  refine ⟨fun w' => ?_, fun σ => ?_⟩
  · obtain ⟨h_loc_16767, h_loc_21052⟩ := specialized_coeff_divisibility_bound κ'.rangeRestrictFieldEquiv.symm.toRingHom
      (prime_subring_inclusion p κ'.fieldRange hE) Q _ _ _ e height_ratio_le scaled_root_bound
    rw [hsymm, hsymm] at h_loc_16767
    rw [hsymm, hsymm, hsymm] at h_loc_21052
    have hθ : ∀ x, IsIntegral ℤ ((κ'.rangeRestrictFieldEquiv.symm.toRingHom.comp
        (prime_subring_inclusion p κ'.fieldRange hE)) x) := fun x => by
      rw [← isIntegral_algHom_iff κ'.toIntAlgHom κ'.injective]
      have h : κ'.toIntAlgHom ((κ'.rangeRestrictFieldEquiv.symm.toRingHom.comp
          (prime_subring_inclusion p κ'.fieldRange hE)) x) = (x : ℂ) := by
        show κ' (κ'.rangeRestrictFieldEquiv.symm (prime_subring_inclusion p κ'.fieldRange hE x)) = (x : ℂ)
        rw [RingHom.rangeRestrictFieldEquiv_apply_symm_apply]
        rfl
      rw [h]
      exact integral_of_mem_prime_subring x.2
    have hbase := monic_weighted_relation_bound w' _ hθ Q hQ A p exists_weighted_homogeneous_monic_relation _ _ e h_loc_16767 ρ
      h_loc_21052
    unfold local_weierstrass_bound_1
    by_cases hex : ∃ w ∈ Z, prime_lies_over w' w
    · obtain ⟨w, h_loc_10036, hw'⟩ := hex
      have hsum : (∑ v ∈ Z, if prime_lies_over w' v then g v * (prime_ideal_index_1 (F := L) w' : ℝ)
          else 0) = g w * prime_ideal_index_1 (F := L) w' := by
        rw [Finset.sum_eq_single w]
        · simp [hw']
        · intro v _ hvw
          have wed_100 : ¬ prime_lies_over w' v := fun wed_100 => hvw (HeightOneSpectrum.ext (wed_100.symm.trans hw'))
          simp [wed_100]
        · intro h
          exact absurd h_loc_10036 h
      let w'' : HeightOneSpectrum (𝓞 M) := HeightOneSpectrum.under (𝓞 M) w'
      have h₁ : prime_lies_over w' w'' := rfl
      have h₂ : prime_lies_over w'' w := by
        show Ideal.comap _ (Ideal.comap _ _) = w.asIdeal
        rw [← hw', Ideal.comap_comap, ← IsScalarTower.algebraMap_eq]
      have hloc := large_prime_galois_bound ι hp τ j ξ hτ hζ h_le_2181 hΔ P h_le_3896 γ₀ h_loc_6163 κ' hκ' h_loc_367 hR ψ hψ e
        hle H hH h_loc_1282 ρ hρ h_lt_505 w w'' w' h₁ h₂ (g w) (int_109 w h_loc_10036)
      have he : e ≤ 10 ^ 8 * N := h_mem_1801.trans (Nat.div_le_of_le_mul (by
        calc A ≤ 10 ^ 8 * p * N := hR.pole
          _ = p * (10 ^ 8 * N) := by ring))
      have h_loc_4271 := height_bound_of_local_bounds (E := prime_ideal_index_1 (F := M) w' * prime_ideal_index_1 (F := L) w'')
        hp he (int_109 w h_loc_10036).2.2.1
      have hpb : local_invariant_bound_1 p A w' (algebraMap L M' (j 0)) (algebraMap L M' (j 1)) ≤ 0 := by
        unfold local_invariant_bound_1
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
          (add_nonpos (min_le_left _ _) (min_le_left _ _))
      rw [hsum, prime_lies_over_tower w w'' w' h₁ h₂]
      linarith
    · have hsum : (∑ v ∈ Z, if prime_lies_over w' v then g v * (prime_ideal_index_1 (F := L) w' : ℝ)
          else 0) = 0 :=
        Finset.sum_eq_zero fun v wed_100 => by
          simp [show ¬ prime_lies_over w' v from fun h => hex ⟨v, wed_100, h⟩]
      rw [hsum, mul_zero, mul_zero, add_zero]
      exact hbase
  · have h := modular_matrix_polynomial_relation_1 hp hR Q hQ
      (fun σ' => by
        obtain ⟨φ', h1, -, h3⟩ := hφ σ'
        exact ⟨φ', h1, h3⟩) κ'.fieldRange hE _ _ _ e height_ratio_le scaled_root_bound
      (σ.comp κ'.rangeRestrictFieldEquiv.symm.toRingHom)
    simpa only [RingHom.comp_apply, hsymm] using h

end Corollaries_1.SubspaceDegree
