import P.ModelLiftingPrinciples_M30599

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance.ValuationIdeal_2
open Genus_1
open HahnSeries (single)

theorem value_single_neg {R : Type} [CommRing R] (p : ℕ → R) (k : ℕ) (c : R) :
    value_1 p (single (-(k : ℤ)) c) = c * p k := by
  unfold value_1
  rw [finsum_eq_single _ k]
  · rw [HahnSeries.coeff_single_same]
  · intro l hl
    rw [HahnSeries.coeff_single_of_ne (by omega), zero_mul]

theorem gap_basis_of_local_map (finite_condition_of_radial_contraction : ArithmeticProductHypotheses) (finite_valuation_data : ResidueMetricCompatibility) {O O' : Type} [CommRing O]
    [IsLocalRing O] [CommRing O'] [IsDomain O'] [IsDiscreteValuationRing O'] {g n : ℕ} {D : CyclicInvariantDivisor O g n}
    (hD : D.theta_value_entry_nonvanishing) (ρ : O →+* O') (hle : (maximalIdeal O).map ρ ≤ maximalIdeal O' ^ ((4 * g + 2) ^ 2 + 1))
    {Ψ : O⸨X⸩ ≃ₐ[O] O⸨X⸩} {y : ℕ → O⸨X⸩} {L : O⸨X⸩} (hΨ : has_unit_multiplier 1 Ψ)
    (hy : filtered_submodule_condition g (D.ring.map (Ψ : O⸨X⸩ →ₐ[O] O⸨X⸩)) y)
    (h_loc_22616 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), BoundedFiltration (maximalIdeal O : Set O) (y j - single (-(j : ℤ)) 1))
    (hL : L ∈ D.ring) (h_loc_23892 : Ψ L = y (2 * g)) (h_loc_4295 : ∀ i, value_1 (D.val i) L ∈ maximalIdeal O) :
    ∃ (π : O') (ν : (FractionRing O')ˣ) (E : CyclicInvariantDivisor (FractionRing O') g n)
      (Θ : (FractionRing O')⸨X⸩ ≃ₐ[FractionRing O'] (FractionRing O')⸨X⸩),
      π ∈ maximalIdeal O' ∧ algebraMap O' (FractionRing O') π * ν = 1 ∧ E.theta_value_entry_nonvanishing ∧
      (D.map ((algebraMap O' (FractionRing O')).comp ρ)).OrderedFamilyIso E ν Θ ∧ (∃ z, filtered_submodule_condition g E.ring z ∧
        ∀ j ∈ Set.Icc (2 * g) (4 * g + 1),
          laurent_coeff_condition ((algebraMap O' (FractionRing O')).range : Set (FractionRing O')) j ((4 * g + 2) ^ 2) (z j)) ∧
      ∀ i, E.val i (2 * g) ∈ (algebraMap O' (FractionRing O')).range := by
  classical
  have hS := finite_condition_of_radial_contraction.cells.specializes_to_endomorphism_polynomial
  have h_loc_13483 := finite_condition_of_radial_contraction.cells.finite_integer_condition_3
  set K' := FractionRing O'
  set σ : O →+* K' := (algebraMap O' K').comp ρ
  set M := (4 * g + 2) ^ 2
  obtain ⟨π, h_irred_37⟩ := IsDiscreteValuationRing.exists_irreducible O'
  have h_mem_1101 : maximalIdeal O' = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).1 h_irred_37
  have uniformizer_ne_zero_1 : algebraMap O' K' π ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    exact h_irred_37.ne_zero
  set ν : K'ˣ := (Units.mk0 _ uniformizer_ne_zero_1)⁻¹ with hν
  have h_loc_7486 : algebraMap O' K' π * ν = 1 := by simp [hν, uniformizer_ne_zero_1]
  have hL' := hS.submodule_eq_2
  obtain ⟨h_loc_7724, h_loc_20096, h_arg_10471⟩ := (((hL' O).2 1).2 Ψ hΨ).2.2.1 K' σ
  rw [map_one] at h_loc_20096
  obtain ⟨Θ, hΘ, h_loc_18456⟩ := ((hL' K').2 ν).1
  have hT : has_unit_multiplier ν (h_loc_7724.trans Θ) := by
    simpa using (((hL' K').2 1).2 h_loc_7724 h_loc_20096).2.1 ν Θ hΘ
  have hX := (hS.core_identity_2 O g D.toFixedPairDecomposition hD.1).2.2.2.2.2.1 K' σ
  obtain ⟨E, hE, -, hXE⟩ := (h_loc_13483 K' g (D.toFixedPairDecomposition.map σ) ν hX.1).2.1 _ hT
  have hcoeff : ∀ (j : ℕ) (n : ℤ), (((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ)).coeff n =
      (ν : K') ^ (n + j) * σ ((y j).coeff n) := by
    intro j n
    have hm : ((y j).map σ).coeff n = σ ((y j).coeff n) := rfl
    rw [HahnSeries.coeff_smul, h_loc_18456, smul_eq_mul, hm, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
      zpow_add₀ ν.ne_zero, zpow_natCast]
    ring
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ i, DifferentialGenericPoint (D.toFixedPairDecomposition.map σ) (σ ∘ D.val i) ∧
      ∀ x, value_1 (σ ∘ D.val i) (x.map σ) = σ (value_1 (D.val i) x) :=
    fun i => (finite_valuation_data O g D.toFixedPairDecomposition hD.1).2 (D.val i) (hD.2 i) |>.2.2.2.2.1 K' σ
  have hiso := fun i => ((finite_valuation_data K' g (D.toFixedPairDecomposition.map σ) hX.1).2 _ (exists_ad_nilpotent_eigenvector_of_row_pairings i).1).2.2.2.2.2 E ν (h_loc_7724.trans Θ) hE hXE
  choose q hq using fun i => (hiso i).1.exists
  have h_loc_433 : ∀ i, value_1 (q i) ((h_loc_7724.trans Θ) (L.map σ)) = σ (value_1 (D.val i) L) := by
    intro i
    rw [← (exists_ad_nilpotent_eigenvector_of_row_pairings i).2]
    exact ((hiso i).2 (q i) (hq i).1 (hq i).2 _ (hX.2.2.2.1 L hL)).symm
  have h_loc_7805 : (h_loc_7724.trans Θ) (L.map σ) = single (-((2 * g : ℕ) : ℤ)) (((ν : K') ^ (-((2 * g : ℕ) : ℤ)))) := by
    rw [AlgEquiv.trans_apply, h_arg_10471, h_loc_23892, hy.1]
    ext m
    have hm : ((single (-((2 * g : ℕ) : ℤ)) (1 : O)).map σ).coeff m = σ ((single (-((2 * g : ℕ) : ℤ)) (1 : O)).coeff m) :=
      rfl
    rw [h_loc_18456, hm, Units.val_zpow_eq_zpow_val]
    by_cases exists_homogeneous_specialization : m = -((2 * g : ℕ) : ℤ)
    · subst exists_homogeneous_specialization
      simp
    · rw [HahnSeries.coeff_single_of_ne exists_homogeneous_specialization, HahnSeries.coeff_single_of_ne exists_homogeneous_specialization, map_zero, mul_zero]
  refine ⟨π, ν, ⟨E, q⟩, h_loc_7724.trans Θ, (IsLocalRing.mem_maximalIdeal _).2 h_irred_37.not_isUnit, h_loc_7486,
    ⟨hE, fun i => (hq i).1⟩, ⟨hXE, fun i j => (hq i).2 j⟩,
    ⟨fun j => ((ν ^ j : K'ˣ) : K') • Θ ((y j).map σ), ⟨?_, fun j hj => ⟨?_, ?_⟩⟩, ?_⟩, fun i => ?_⟩
  · ext n
    rw [hcoeff, hy.1]
    by_cases hn : n = -((2 * g : ℕ) : ℤ)
    · subst hn
      simp
    · rw [HahnSeries.coeff_single_of_ne hn, map_zero, mul_zero, HahnSeries.coeff_single_of_ne hn]
  · obtain ⟨x, hx, hxy⟩ := Subalgebra.mem_map.1 (hy.2 j hj).1
    rw [← hXE.2]
    refine smul_mem_subalgebra _ _ (Subalgebra.mem_map.2 ⟨x.map σ, hX.2.2.2.1 x hx, ?_⟩)
    rw [← hxy]
    simp [h_arg_10471]
  · have hm := (hy.2 j hj).2
    refine ⟨?_, fun n hn => ?_⟩
    · rw [hcoeff, hm.1]
      simp
    · rw [hcoeff, hm.2 n hn]
      simp
  · intro j hj w hw
    rw [hcoeff, show (w : ℤ) - j + j = w by ring]
    rcases Nat.eq_zero_or_pos w with rfl | hw0
    · have h1 : (y j).coeff (((0 : ℕ) : ℤ) - j) = 1 := by simpa using (hy.2 j hj).2.1
      rw [h1]
      simp
    · have hmem : (y j).coeff ((w : ℤ) - j) ∈ maximalIdeal O := by
        have := h_loc_22616 j hj ((w : ℤ) - j)
        rwa [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero] at this
      have h2 : ρ ((y j).coeff ((w : ℤ) - j)) ∈ Ideal.span {π ^ (M + 1)} := by
        rw [← Ideal.span_singleton_pow, ← h_mem_1101]
        exact hle (Ideal.mem_map_of_mem ρ hmem)
      obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h2
      refine ⟨t * π ^ (M + 1 - w), ?_⟩
      rw [show σ ((y j).coeff ((w : ℤ) - j)) = algebraMap O' K' (ρ ((y j).coeff ((w : ℤ) - j))) from rfl, ← ht]
      have ten_101 : π ^ (M + 1) = π ^ (M + 1 - w) * π ^ w := by
        rw [← pow_add]
        congr 1
        omega
      rw [ten_101, zpow_natCast]
      simp only [map_mul, map_pow]
      calc algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w)
          = algebraMap O' K' t * algebraMap O' K' π ^ (M + 1 - w) * (algebraMap O' K' π * ν) ^ w := by
            rw [h_loc_7486, one_pow, mul_one]
        _ = _ := by ring
  ·
    have wed_100 := h_loc_433 i
    rw [h_loc_7805, value_single_neg] at wed_100
    have h2 : ρ (value_1 (D.val i) L) ∈ Ideal.span {π ^ (M + 1)} := by
      rw [← Ideal.span_singleton_pow, ← h_mem_1101]
      exact hle (Ideal.mem_map_of_mem ρ (h_loc_4295 i))
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 h2
    have h_le_8841 : 2 * g ≤ M + 1 := by
      have : 2 * g ≤ 4 * g + 2 := by omega
      calc 2 * g ≤ 4 * g + 2 := this
        _ ≤ (4 * g + 2) ^ 2 := Nat.le_self_pow (by norm_num) _
        _ ≤ M + 1 := Nat.le_succ _
    refine ⟨t * π ^ (M + 1 - 2 * g), ?_⟩
    change _ = q i (2 * g)
    have hσ : σ (value_1 (D.val i) L) = algebraMap O' K' t * algebraMap O' K' π ^ (M + 1) := by
      rw [show σ (value_1 (D.val i) L) = algebraMap O' K' (ρ (value_1 (D.val i) L)) from rfl, ← ht, map_mul, map_pow]
    rw [hσ] at wed_100
    have h_loc_13783 : (ν : K') ^ (-((2 * g : ℕ) : ℤ)) = algebraMap O' K' π ^ (2 * g) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow]
      congr 1
      rw [inv_eq_of_mul_eq_one_left h_loc_7486]
    rw [h_loc_13783] at wed_100
    have ten_101 : algebraMap O' K' π ^ (M + 1) = algebraMap O' K' π ^ (M + 1 - 2 * g) * algebraMap O' K' π ^ (2 * g) := by
      rw [← pow_add]
      congr 1
      omega
    rw [ten_101] at wed_100
    have eva_108 : algebraMap O' K' π ^ (2 * g) ≠ 0 := pow_ne_zero _ uniformizer_ne_zero_1
    simp only [map_mul, map_pow]
    apply mul_right_cancel₀ eva_108
    rw [mul_comm (q i (2 * g)), wed_100]
    ring

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance.ValuationIdeal_2
