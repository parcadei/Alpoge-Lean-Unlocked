module
public import P.HomogeneousReductionMaps_M34499

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.valuation_level_condition

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem witt_pow_mul_coeff_zero {t : WittVector p S}
    (ht : t.coeff 0 = 1) (n : ℕ) (w : WittVector p S) : (t ^ n * w).coeff 0 = w.coeff 0 := by
  rw [WittVector.mul_coeff_zero, ← WittVector.constantCoeff_apply, map_pow,
    WittVector.constantCoeff_apply, ht, one_pow, one_mul]

private theorem witt_mul_coeff_one_2 [CharP S p] (hW : witt_coeff_one_frobenius_derivation)
    {t : WittVector p S} (ht : t.coeff 0 = 1) (w : WittVector p S) :
    (t * w).coeff 1 = w.coeff 1 + t.coeff 1 * w.coeff 0 ^ p := by
  have h := (hW p S).map_mul t w
  simp only [WittVector.constantCoeff_apply, ht, one_pow, one_mul] at h
  rw [h]
  ring

theorem polynomial_specialization_criterion_8 : polynomial_extension_hypothesis_2 := by
  intro hW blo_104 hL hS 𝒞
  obtain ⟨c, hc⟩ := hL 𝒞
  refine ⟨c, fun p _ k _ _ _ J 𝒮 𝒜 w ⟨ρ⟩ hg h_loc_17619 D _ x hx hxJ => ?_⟩
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ j, ∃ (x' : 𝒮.Red →ₐ[k] k) (f : 𝒮.Frame),
      (∀ l, x' (ρ.projection_map (X l)) = (x j l).coeff 0) ∧ 𝒜.Regular_1 (x' : 𝒮.Red →+* k) ∧
        x' (𝒮.red (𝒮.jacobian f)) ≠ 0 := by
    intro j
    obtain ⟨hI, α, hα⟩ := hx j
    obtain ⟨x', -, -, hX, hG, -⟩ := blo_104 p k 𝒞 J 𝒮 𝒜 ρ k (x j) hI (hxJ j)
    obtain ⟨hreg, f, hf⟩ := ρ.regular x' α (by rw [hG]; exact hα.ne_zero)
    exact ⟨x', f, hX, hreg, hf⟩
  choose x' f hX hreg h_loc_2086 using exists_ad_nilpotent_eigenvector_of_row_pairings
  obtain ⟨P, hP, h_arg_3374⟩ := hS p k 𝒮 𝒜 D (fun _ => k) x'
    (fun j i => (x j (.inl (ρ.exists_marked_curve_family (f j) i))).coeff 1) f hreg h_loc_2086
  have hcoeff : ∀ f (I : 𝒮.Coord →₀ ℕ), (P f).coeff I = 0 ∨
      ∃ d : ℕ, d + p * I.degree = w ∧ (P f).coeff I ∈ 𝒮.grade d := by
    intro f I
    refine (hP.coeff_mem f I).imp_right fun ⟨d, hd, hmem⟩ => ⟨d, ?_, hmem⟩
    rw [h_loc_17619] at hd
    exact_mod_cast hd
  choose Q h_loc_16203 h_le_3407 h_arg_9475 h_arg_1116 using fun f => hc p k J 𝒮 𝒜 ρ f w (P f) (hcoeff f)
  have combine_arithmetic_bounds : ∀ f, Function.extend ρ.index Q 0 (ρ.index f) = Q f :=
    ρ.index.injective.extend_apply Q 0
  have hout : ∀ φ, φ ∉ Set.range ρ.index → Function.extend ρ.index Q 0 φ = 0 :=
    fun φ h => Function.extend_apply' _ _ _ h
  refine ⟨Function.extend ρ.index Q 0, fun φ => ?_, fun j => ⟨ρ.index (f j), ?_⟩, ?_⟩
  · by_cases h : φ ∈ Set.range ρ.index
    · obtain ⟨f, rfl⟩ := h
      rw [combine_arithmetic_bounds]
      exact ⟨h_loc_16203 f, h_le_3407 f, (h_arg_9475 f).trans (hP.totalDegree_le f)⟩
    · rw [hout φ h]
      exact ⟨isWeightedHomogeneous_zero _ _ _, by rw [totalDegree_zero]; exact Nat.zero_le _,
        by rw [weightedTotalDegree_zero]; exact bot_le⟩
  · rw [combine_arithmetic_bounds, h_arg_1116 (f j) k (x j) (x' j) (hX j)]
    exact h_arg_3374 j
  intro A _ _ y hy h_le_870
  obtain ⟨hI, α, hα⟩ := hy
  obtain ⟨xA, δ, hδ, hX', hG, h_le_337⟩ := blo_104 p k 𝒞 J 𝒮 𝒜 ρ A y hI h_le_870
  have hcov := ρ.covers A xA α (by simp only [AlgHom.coe_toRingHom, hG]; exact hα)
  have com_102 : ∀ f, 𝒮.value_1 xA δ f (P f) = ev k _ y (Q f) := by
    intro f
    rw [h_arg_1116 f A y xA hX', SmoothHomogeneousPresentation.value_1]
    congr 1
    funext i
    rw [ρ.frame_eq, h_le_337, aeval_X]
  have house_zero_2 : ∀ φ, φ ∉ Set.range ρ.index → (aeval y (𝒞.W φ)).coeff 0 ^ (p * 𝒮.dim) = 0 := by
    intro φ h
    rw [← hG, ρ.polynomial_witness, ρ.quotient_identity φ h, map_zero]
    exact zero_pow (Nat.mul_pos (Fact.out : p.Prime).pos hg).ne'
  refine ⟨fun φ φ' => ?_, fun φ t ht => ?_⟩
  · by_cases h : φ ∈ Set.range ρ.index
    · by_cases h' : φ' ∈ Set.range ρ.index
      · obtain ⟨f, rfl⟩ := h
        obtain ⟨f', rfl⟩ := h'
        have := hP.cross A xA δ hcov hδ f f'
        rw [com_102, com_102, ρ.localized_derivation_coordinates, ρ.localized_derivation_coordinates] at this
        simp only [AlgHom.coe_toRingHom, hG] at this
        rw [combine_arithmetic_bounds, combine_arithmetic_bounds]
        exact this
      · rw [hout φ' h', map_zero, mul_zero, house_zero_2 φ' h', zero_mul]
    · rw [hout φ h, map_zero, mul_zero, house_zero_2 φ h, zero_mul]
  · by_cases h : φ ∈ Set.range ρ.index
    · obtain ⟨f, rfl⟩ := h
      have h_loc_13070 : ∀ l, xA (ρ.projection_map (X l)) = (t ^ 𝒞.weighted_norm_mul_le l * y l).coeff 0 := fun l => by
        rw [witt_pow_mul_coeff_zero ht, hX']
      rw [combine_arithmetic_bounds, h_arg_1116 f A _ xA h_loc_13070, h_arg_1116 f A y xA hX']
      rcases subsingleton_or_nontrivial A with hA | hA
      · exact Subsingleton.elim _ _
      have : CharP A p := charP_of_injective_algebraMap (algebraMap k A).injective p
      refine Eq.trans ?_ (hP.translate f A xA (fun i => (y (.inl (ρ.exists_marked_curve_family f i))).coeff 1)
        (t.coeff 1))
      congr 1
      funext i
      simp only [Cone.weighted_norm_mul_le, Sum.elim_inl, pow_one, witt_mul_coeff_one_2 hW ht,
        AlgHom.coe_toRingHom, ρ.frame_eq, hG, aeval_X]
    · rw [hout φ h, map_zero, map_zero]

end w_arith.AbelianHeights_1.valuation_level_condition
