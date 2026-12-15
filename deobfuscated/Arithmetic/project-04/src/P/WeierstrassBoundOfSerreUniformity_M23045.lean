module
public import P.KroneckerReductionCurvePair_M60600
public import P.PrimeFourthRootHeightBound_M45193
public import P.HeightSubModularConstant_M75586
public import P.GaloisInvariantEstimate_M59035
public import P.PrimeNormComparison_M03569
public import P.TorsionBoundOfSerreUniformity_M35651
public import P.Core_M32565
public import P.ModularDiscriminantEqJInv_M29589
public import P.PeriodPairEndomorphismOfLatticePreserv_M71129
public import P.ExistsNonintegralLatticeEndomorphism_M89790
public import P.ExistsTorsionRepresentation_M57173
public import P.HeightAlgebraMap_M65979

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private lemma exists_prime_above_2 {K L : Type} [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] (q : HeightOneSpectrum (𝓞 K)) :
    ∃ w : HeightOneSpectrum (𝓞 L), w.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)) = q.asIdeal := by
  have hinj : Function.Injective (algebraMap (𝓞 K) (𝓞 L)) :=
    FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)
  have := q.isMaximal
  obtain ⟨Q, hQ, hQq⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) q.asIdeal
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hinj]; exact bot_le)
  refine ⟨⟨Q, hQ.isPrime, fun h => q.ne_bot ?_⟩, hQq⟩
  rw [← hQq, h, Ideal.under, Ideal.comap_bot_of_injective _ hinj]

private lemma period_ratio_lattice_endomorphism (hT : KroneckerReductionHypotheses) {F : Type} [Field F]
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ) (Λ : PeriodPair)
    (hΛ : is_period_pair (W.map σ) Λ) (τ : ℍ) (h_arg_6782 : (τ : ℂ) = Λ.ω₁ / Λ.ω₂)
    (h_loc_5777 : ∀ α : ℂ, (∀ ω ∈ (period_pair_of_tau τ).lattice, α * ω ∈ (period_pair_of_tau τ).lattice) → ∃ n : ℤ, α = n) :
    jInv_1 W ≠ 0 ∧ jInv_1 W ≠ 1728 := by
  have h_loc_21985 : (W.map σ).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero σ).2 hΔ
  have blo_104 := modular_discriminant_eq_j_inv hT.modular_value_1 _ h_loc_21985 Λ hΛ τ h_arg_6782
  have is_unit_of_matrix_base_change : jInv_1 (W.map σ) = σ (jInv_1 W) := by
    simp only [jInv_1, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ, map_div₀, map_pow]
  by_contra hcon
  have hei_103 : modular_discriminant τ = 0 ∨ modular_discriminant τ = 1728 := by
    rw [blo_104, is_unit_of_matrix_base_change]
    rcases not_and_or.1 hcon with h | h
    · exact Or.inl (by rw [not_not.1 h, map_zero])
    · exact Or.inr (by rw [not_not.1 h]; exact map_ofNat σ 1728)
  obtain ⟨α, hα, h_le_4205⟩ := exists_nonintegral_lattice_endomorphism hT.fiber_card_prod_le_card_fin hT.modular_value_1 τ hei_103
  obtain ⟨n, hn⟩ := h_loc_5777 α hα
  exact h_le_4205 n hn

theorem weierstrass_bound_of_serre_uniformity (hT : KroneckerReductionHypotheses) (h_loc_11712 : NumberFieldBoundParameters) (h_loc_22416 : elliptic_reduction_condition_3)
    (h_loc_7162 : modular_integrality_condition) (hD : dedekind_number_field_condition_1) (h_loc_17789 : torsion_basis_product_formula)
    (hL : dedekind_prime_ideal_condition_2) : local_weierstrass_condition_4 := by
  intro F _ _ W σ p hΔ h_loc_15807 hp h_loc_15676
  have : Fact p.Prime := ⟨hp⟩
  have hh : 0 ≤ ht (jInv_1 W) := ht_nonneg_of_number_field _
  have hd : 1 ≤ finrank ℚ F := Module.finrank_pos
  have hD1 : 1 ≤ (discr F).natAbs := Int.natAbs_pos.2 (discr_ne_zero F)
  have h_loc_7229 : |(discr F : ℝ)| = (((discr F).natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [h_loc_7229]
  rcases lt_or_ge p 1000 with hp1 | hp1
  · exact prime_quarter_power_le_height_bound _ _ _ _ hd hD1 hh hp.two_le hp1
  obtain ⟨L, _, _, _, _, _, ι, -, W', e, τ, h_ne_zero_699, polynomial_condition_6, -, h_loc_1362, h_loc_19963, he, hτ, -, hlift⟩ :=
    h_loc_11712 F W W σ p hΔ hΔ hp1
  obtain ⟨h_arg_7225, h_ne_zero_926⟩ := h_loc_19963 rfl
  subst h_loc_1362
  have hW' : ∀ i, W' i = W := by
    intro i
    fin_cases i
    exacts [h_ne_zero_699, polynomial_condition_6]
  have h_ne_zero_249 : ∀ i, (W' i).Δ ≠ 0 := fun i => by rw [hW' i]; exact hΔ
  obtain ⟨Λ, hΛ, h_arg_6782, -⟩ := hτ 0
  rw [h_ne_zero_699] at hΛ
  have h_loc_5777 : ∀ α : ℂ, (∀ ω ∈ (period_pair_of_tau (τ 0)).lattice, α * ω ∈ (period_pair_of_tau (τ 0)).lattice) →
      ∃ n : ℤ, α = n :=
    fun α hα => period_pair_endomorphism_of_lattice_preserving h_loc_15807 Λ hΛ (τ 0) h_arg_6782 α hα
  have hj := period_ratio_lattice_endomorphism hT hΔ _ Λ hΛ (τ 0) h_arg_6782 h_loc_5777
  have hx : ∀ k, (![jInv_1 W, jInv_1 W - 1728, jInv_1 W, jInv_1 W - 1728] : Fin 4 → F) k ≠ 0 := by
    intro k
    fin_cases k <;> simp [hj.1, sub_ne_zero.2 hj.2]
  have hsum : ∑ k, ht ((![jInv_1 W, jInv_1 W - 1728, jInv_1 W, jInv_1 W - 1728] : Fin 4 → F) k) ≤
      4 * ht (jInv_1 W) + 4 * Real.log 3456 := by
    have h1 := height_sub_modular_constant_1 (jInv_1 W)
    have h2 : 0 ≤ Real.log 3456 := Real.log_nonneg (by norm_num)
    simp only [Fin.sum_univ_four]
    simp
    linarith
  rcases prime_fourth_root_height_bound h_loc_7162 _ hx (ht (jInv_1 W)) hh hsum p hp with
    hfin | ⟨-, l, q, hl, h_mem_945, mul_map_div_of_fixed, hle_127, h_loc_12444, hq, tan_101⟩
  · rwa [h_loc_7229] at hfin
  rw [h_loc_7229] at hle_127
  have h_ne_zero_254 : finite_place_order q (jInv_1 W) = 0 := by simpa using tan_101 0
  have h_loc_3867 : finite_place_order q (jInv_1 W - 1728) = 0 := by simpa using tan_101 1
  have h_le_3896 : ∀ i, (jInv_1 (W' i) = 0 ∧ l % 3 = 1) ∨ (jInv_1 (W' i) = 1728 ∧ l % 4 = 1) ∨
      (jInv_1 (W' i) ≠ 0 ∧ jInv_1 (W' i) ≠ 1728 ∧ finite_place_order q (jInv_1 (W' i)) = 0 ∧
        finite_place_order q (jInv_1 (W' i) - 1728) = 0) := fun i => by
    rw [hW' i]
    exact Or.inr (Or.inr ⟨hj.1, hj.2, h_ne_zero_254, h_loc_3867⟩)
  choose coordinate_polynomials_1 h_le_6177 using fun i => exists_torsion_representation (W' i) p (e i) (he i)
  obtain ⟨w₀, hw₀⟩ := exists_prime_above_2 (L := L) q
  obtain ⟨σ₀, h_ne_zero_819⟩ := prime_norm_place_extension q l hl hq w₀ hw₀
  have hr₀ := kronecker_reduction_for_large_primes hT ι p hp1 (W' 0) (h_ne_zero_249 0) (e 0) (he 0) (τ 0) (hτ 0) l hl
    h_mem_945 mul_map_div_of_fixed h_loc_12444 q hq (by rw [hW' 0]; exact ⟨hj.1, hj.2, h_ne_zero_254, h_loc_3867⟩) w₀ hw₀ σ₀ h_ne_zero_819 _ (h_le_6177 0 σ₀)
  have hG := galois_torsion_basis_action h_loc_17789 (W' 0) (h_ne_zero_249 0) p (by omega) (e 0) (he 0)
    (coordinate_polynomials_1 0) (h_le_6177 0) (by rw [hW' 0]; exact h_loc_15676)
  obtain ⟨a, J, H, h_loc_16021, h_arg_14698, ha, dif_105, -, h_arg_2429, hH⟩ :=
    subgroup_nonscalar_element_condition hD (by omega) (coordinate_polynomials_1 0).range hG (coordinate_polynomials_1 0 σ₀) ⟨σ₀, rfl⟩ hr₀
  obtain ⟨N, A, r, b, β, n, m, R, hR⟩ := hL p _ hp1 dif_105
  obtain ⟨ρ, h_ne_zero_333, hbase, hconj⟩ := hlift _ N A r b β n m R hR (a • 1 + J) rfl
  have ha0 : a ≠ 0 := by
    have h2 : (2 : ZMod p) ≠ 0 := by
      intro h
      have h2p : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h)
      have := Nat.le_of_dvd two_pos h2p
      omega
    rcases ha with rfl | rfl
    · exact one_ne_zero
    · exact h2
  have h_lt_505 : ρ ≠ 0 := by
    intro h0
    apply CompatibleReductionLift.compatible_reduction_lift_expansion hR (by omega) ha0 h_arg_14698 h_loc_16021 rfl h_loc_5777
    have h := h_ne_zero_333
    rw [← h_arg_7225, h0, map_zero] at h
    exact h.symm
  have hidx : (H.comap (coordinate_polynomials_1 0)).index ≤ 60 := by
    rw [Subgroup.index_comap]
    exact h_arg_2429
  let P : (L ≃ₐ[F] L) → Prop := fun σ' => ∃ c : ZMod p,
    ((coordinate_polynomials_1 0 σ' : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * J =
      c • (J * ((coordinate_polynomials_1 0 σ' : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)))
  have hP : ∀ τ' ∈ H.comap (coordinate_polynomials_1 0), P (τ' * σ₀ * τ'⁻¹) := by
    intro τ' hτ'
    obtain ⟨c, hc⟩ := hH _ hτ'
    refine ⟨c, ?_⟩
    rw [map_mul, map_mul, map_inv]
    exact hc
  have h_loc_17619 := prime_norm_comparison q l hl hq w₀ hw₀ σ₀ h_ne_zero_819 (H.comap (coordinate_polynomials_1 0)) 60 hidx P hP
  have h_loc_4271 : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) |
      w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = q.asIdeal ∧ ∃ σ', finite_place_automorphism_condition l w σ' ∧ P σ'},
      local_weierstrass_bound_1 p A N ρ (algebraMap F L (jInv_1 W)) (algebraMap F L (jInv_1 W)) w
        ((⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ / 6 : ℝ) * w.asIdeal.ramificationIdx (𝓞 F)) := by
    rintro w ⟨hw, σ', hσ', c, hc⟩
    have key := kronecker_reduction_curve_pair_1 hT ι p hp1 W' h_ne_zero_249 e he τ hτ hR (a • 1 + J) rfl dif_105 ρ h_ne_zero_333
      h_lt_505 l hl h_mem_945 mul_map_div_of_fixed h_loc_12444 q hq h_le_3896 w hw σ' hσ'
      (fun i => ((coordinate_polynomials_1 i σ' : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)))
      (fun i v => h_le_6177 i σ' v)
      (Or.inr ⟨h_ne_zero_699.trans polynomial_condition_6.symm, h_arg_7225, h_ne_zero_926, a, c, J, rfl, h_arg_14698, h_loc_16021, hc⟩)
    rw [h_ne_zero_699, polynomial_condition_6] at key
    convert key using 1
    ring
  have hsize : ∀ σ' : L →+* ℂ, log ‖σ' ρ‖ ≤ 10 ^ 30 * N * (log⁺ ‖σ' (algebraMap F L (jInv_1 W))‖ +
      log⁺ ‖σ' (algebraMap F L (jInv_1 W))‖ + log p ^ 3) := by
    intro σ'
    obtain ⟨ψ', τ₁, τ₂, hψ', hj₁, hj₂, h_lt_404⟩ := hconj σ'
    have key := hR.size ψ' τ₁ τ₂ hψ'
    rwa [hj₁, hj₂, ← h_lt_404] at key
  have h_loc_3471 := galois_invariant_estimate h_loc_22416 ρ _ _ p N A hp hR.pos.1 hR.pole h_lt_505 hbase hsize q _
    (fun w hw => hw.1) _ (by positivity) h_loc_4271 60 h_loc_17619
  rw [height_algebra_map, hq] at h_loc_3471
  refine floor_quarter_power_log_bound _ _ _ p l hd hD1 hh hp.two_le h_mem_945 hle_127 ?_
  have period_coordinates_2 : 0 ≤ log (p : ℝ) ^ 3 := pow_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) 3
  have h_diff_78 : 0 ≤ (finrank ℚ F : ℝ) * ht (jInv_1 W) := mul_nonneg (Nat.cast_nonneg _) hh
  have h_le_6417 : 0 ≤ (finrank ℚ F : ℝ) * log (p : ℝ) ^ 3 := mul_nonneg (Nat.cast_nonneg _) period_coordinates_2
  generalize (⌊(p : ℝ) ^ (1 / 4 : ℝ) / (3 * l)⌋₊ : ℝ) = X at h_loc_3471 ⊢
  push_cast at h_loc_3471
  nlinarith

end Corollaries_1
