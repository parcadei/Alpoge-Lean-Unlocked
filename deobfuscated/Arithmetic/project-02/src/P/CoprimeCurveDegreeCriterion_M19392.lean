import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

namespace ideal_property_of_dedekind

open NumberField IsDedekindDomain Height

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
theorem integer_mem_valuation_subring_1 (O : ValuationSubring F) (x : 𝓞 F) : algebraMap (𝓞 F) F x ∈ O := by
  have h : IsIntegral O (algebraMap (𝓞 F) F x) := (RingOfIntegers.isIntegral_coe x).tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp h
  exact hy ▸ y.2

omit [NumberField F] in
theorem valuation_bound_of_residue_frobenius (O : ValuationSubring F) {x : F} (hx : x ≠ 0) (h : x⁻¹ ∈ O) :
    ¬ O.valuation x < 1 := by
  intro hlt
  have h_loc_13692 : x ∈ O := (O.valuation_le_one_iff x).mp hlt.le
  have hu : IsUnit (⟨x, h_loc_13692⟩ : O) :=
    IsUnit.of_mul_eq_one ⟨x⁻¹, h⟩ (Subtype.ext (by simp [hx]))
  have h1 := (O.valuation_eq_one_iff _).mp hu
  exact absurd hlt (by simp [h1])

theorem coprime_curve_degree_criterion (O : ValuationSubring F) (hO : O ≠ ⊤) :
    ∃ w : FinitePlace F, (∀ x y : F, w x ≤ w y ↔ O.valuation x ≤ O.valuation y) ∧
      ∃ π : F, w π = ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : ℝ)⁻¹ := by
  classical
  let f : 𝓞 F →+* O := (algebraMap (𝓞 F) F).codRestrict O (integer_mem_valuation_subring_1 O)
  let P : Ideal (𝓞 F) := (IsLocalRing.maximalIdeal O).comap f
  have h_loc_5735 : ∀ a : 𝓞 F, a ∈ P ↔ O.valuation (algebraMap (𝓞 F) F a) < 1 :=
    fun a => O.valuation_lt_one_iff (f a)
  have hunit : ∀ a : 𝓞 F, a ∉ P → O.valuation (algebraMap (𝓞 F) F a) = 1 := by
    intro a ha
    refine le_antisymm ((O.valuation_le_one_iff _).mpr (integer_mem_valuation_subring_1 O a)) ?_
    by_contra h
    exact ha ((h_loc_5735 a).mpr (lt_of_not_ge h))
  have h_ne_107 : P ≠ ⊥ := by
    intro hP
    apply hO
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
    have hb1 : O.valuation (algebraMap (𝓞 F) F b) = 1 := by
      refine hunit b fun h_le_4639 => nonZeroDivisors.ne_zero hb ?_
      rw [hP] at h_le_4639
      exact (Submodule.mem_bot _).mp h_le_4639
    rw [← O.valuation_le_one_iff, map_div₀, hb1, div_one, O.valuation_le_one_iff]
    exact integer_mem_valuation_subring_1 O a
  have hPp : P.IsPrime := Ideal.IsPrime.comap f
  let v : HeightOneSpectrum (𝓞 F) := ⟨P, hPp, h_ne_107⟩
  have hle : HeightOneSpectrum.valuationSubringAtPrime F v ≤ O := by
    rintro x ⟨a, s, hs, rfl⟩
    have hs1 := hunit s hs
    rw [← O.valuation_le_one_iff, map_mul, map_inv₀, hs1, inv_one, mul_one,
      O.valuation_le_one_iff]
    exact integer_mem_valuation_subring_1 O a
  have h_loc_5482 : (v.valuation F).valuationSubring = O := by
    rw [← HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
    exact ValuationSubring.eq_of_le_of_ne_top _ hle hO
  have hequiv : (v.valuation F).IsEquiv O.valuation := by
    rw [Valuation.isEquiv_iff_valuationSubring, h_loc_5482, ValuationSubring.valuationSubring_valuation]
  refine ⟨FinitePlace.mk v, fun x y => ?_, ?_⟩
  · rw [← hequiv x y, FinitePlace.mk_apply, FinitePlace.mk_apply,
      FinitePlace.norm_embedding', FinitePlace.norm_embedding', NNReal.coe_le_coe]
    exact (WithZeroMulInt.toNNReal_strictMono
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le
  · obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
    refine ⟨π, ?_⟩
    rw [FinitePlace.maximalIdeal_mk, FinitePlace.mk_apply, FinitePlace.norm_embedding', hπ,
      show WithZero.exp (-1 : ℤ) =
          ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) : WithZero (Multiplicative ℤ))
        from rfl, WithZeroMulInt.toNNReal_neg_apply _ WithZero.coe_ne_zero]
    rw [WithZero.unzero_coe, toAdd_ofAdd]
    simp

theorem log_height_nat_cast (n : ℕ) (hn : 1 ≤ n) :
    logHeight₁ (n : F) = Module.finrank ℚ F * Real.log n := by
  rw [NumberField.logHeight₁_eq]
  have h1 : ∀ w : FinitePlace F, Real.posLog (w (n : F)) = 0 := by
    intro w
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _),
      ← FinitePlace.norm_embedding_eq, ← map_natCast (algebraMap (𝓞 F) F) n]
    exact FinitePlace.norm_le_one F _ _
  have h2 : Real.posLog (n : ℝ) = Real.log n := by
    rw [Real.posLog_eq_log]
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
    exact_mod_cast hn
  simp only [h1, finsum_zero, add_zero, InfinitePlace.map_natCast, h2]
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem exists_not_mem_of_transcendental (S : Finset (FinitePlace F)) : ∃ w : FinitePlace F, w ∉ S := by
  classical
  set k : ℕ := ∏ w ∈ S, Ideal.absNorm w.maximalIdeal.asIdeal with hk
  have matrix_comparison_of_local_data : 0 < k := Finset.prod_pos fun w _ =>
    Nat.zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal)
  have hunit : ¬ IsUnit ((1 + k : ℕ) : 𝓞 F) := by
    intro h
    have h2 := h.map (Algebra.norm ℤ (S := 𝓞 F))
    rw [← map_natCast (algebraMap ℤ (𝓞 F)), Algebra.norm_algebraMap, RingOfIntegers.rank,
      isUnit_pow_iff Module.finrank_pos.ne', Int.isUnit_iff] at h2
    omega
  obtain ⟨P, h_loc_1119, h_loc_19757⟩ := Ideal.exists_le_maximal (Ideal.span {((1 + k : ℕ) : 𝓞 F)})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  have hmem : ((1 + k : ℕ) : 𝓞 F) ∈ P := h_loc_19757 (Ideal.mem_span_singleton_self _)
  have h_ne_107 : P ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hmem
    exact (Nat.cast_ne_zero.mpr (by omega : 1 + k ≠ 0)) hmem
  let v : HeightOneSpectrum (𝓞 F) := ⟨P, h_loc_1119.isPrime, h_ne_107⟩
  refine ⟨FinitePlace.mk v, fun hS => ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun w : FinitePlace F =>
    Ideal.absNorm w.maximalIdeal.asIdeal) hS
  have hN : ((Ideal.absNorm v.asIdeal : ℕ) : 𝓞 F) ∈ P := Ideal.absNorm_mem _
  have ultrafilter_prime_weight : ((k : ℕ) : 𝓞 F) ∈ P := by
    rw [hk, hc, FinitePlace.maximalIdeal_mk, Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ hN
  rw [Nat.cast_add, Nat.cast_one] at hmem
  exact h_loc_1119.ne_top ((Ideal.eq_top_iff_one _).mpr ((Ideal.add_mem_iff_left _ ultrafilter_prime_weight).mp hmem))

end ideal_property_of_dedekind

theorem ideal_property_of_dedekind : admissible_vector_of_finite_place_coordinates := by
  intro F _ _ S
  classical
  refine ⟨S.image fun w => ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : F)⁻¹, ?_, ?_⟩
  · refine (Finset.sum_image_le_of_nonneg fun _ _ => Height.zero_le_logHeight₁ _).trans
      (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Height.logHeight₁_inv, ideal_property_of_dedekind.log_height_nat_cast _
      (NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le]
  intro L K _ _ _ _ X Δ y hy
  obtain ⟨exists_ad_nilpotent_eigenvector_of_row_pairings, a, ha, hw⟩ := hy
  refine ⟨exists_ad_nilpotent_eigenvector_of_row_pairings, a, ha, fun O hT j b hb hO => ?_⟩
  by_cases h1 : ∃ l, 1 ≤ O.valuation (a j l / y b ^ Δ.deg j)
  · exact Or.inl h1
  right
  push Not at h1
  by_cases htop : O = ⊤
  · have hz : ∀ l, a j l = 0 := by
      intro l
      by_contra eva_108
      have hc : a j l / y b ^ Δ.deg j ≠ 0 := div_ne_zero eva_108 (pow_ne_zero _ hb)
      have hmem : (a j l / y b ^ Δ.deg j)⁻¹ ∈ O := by rw [htop]; trivial
      exact ideal_property_of_dedekind.valuation_bound_of_residue_frobenius O hc hmem (h1 l)
    obtain ⟨wei_121, hw0⟩ := ideal_property_of_dedekind.exists_not_mem_of_transcendental S
    have hwt : Δ.weight j ≠ 0 := by
      intro h0
      have house_zero_2 : (⨆ l, wei_121 (a j l)) = 0 := by simp [hz]
      have h2 : (1 : ℝ) < (Ideal.absNorm wei_121.maximalIdeal.asIdeal : ℝ) := by
        exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm wei_121.maximalIdeal
      have h3 : (1 : ℝ) < (Ideal.absNorm wei_121.maximalIdeal.asIdeal : ℝ) ^ Δ.level :=
        one_lt_pow₀ h2 Δ.trace_constant_pos.ne'
      rcases hw wei_121 hw0 j with h | h
      · rw [house_zero_2, zero_div] at h
        linarith
      · rw [house_zero_2, zero_div, h0, pow_zero, one_mul] at h
        linarith
    refine ⟨0, by simp, fun l => ?_⟩
    rw [hz l, zero_div, map_zero, zero_pow hwt]
    exact zero_le
  obtain ⟨w, hiff, π, hπ⟩ := ideal_property_of_dedekind.coprime_curve_degree_criterion O htop
  have hlt : ∀ x : F, w x < 1 ↔ O.valuation x < 1 := by
    intro x
    have h := hiff 1 x
    rw [map_one, map_one] at h
    rw [← not_le, ← not_le, h]
  have h_le_3549 : ∀ x : F, w x ≤ 1 ↔ O.valuation x ≤ 1 := by
    intro x
    have h := hiff x 1
    rwa [map_one, map_one] at h
  have hN1 : (1 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
    exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
  have h_loc_23872 : w ∉ S := by
    intro hS
    have hmem : ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : F)⁻¹ ∈ O :=
      hT _ (Finset.mem_image_of_mem _ hS)
    have h_loc_19165 : w ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : F) < 1 := by
      rw [← NumberField.FinitePlace.norm_embedding_eq,
        ← map_natCast (algebraMap (NumberField.RingOfIntegers F) F)]
      exact (NumberField.FinitePlace.norm_lt_one_iff_mem F _ _).mpr (Ideal.absNorm_mem _)
    have eva_108 : ((Ideal.absNorm w.maximalIdeal.asIdeal : ℕ) : F) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by
        have := NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
        omega)
    exact ideal_property_of_dedekind.valuation_bound_of_residue_frobenius O eva_108 hmem ((hlt _).mp h_loc_19165)
  have h_lt_698 : 0 < w (y b) := NumberField.FinitePlace.pos_iff.mpr hb
  have hyb : ∀ i, w (y i) ≤ w (y b) := by
    intro i
    have h := (h_le_3549 _).mpr ((O.valuation_le_one_iff _).mpr (hO i))
    rwa [map_div₀, div_le_one h_lt_698] at h
  have hsup : (⨆ i, w (y i)) = w (y b) :=
    le_antisymm (ciSup_le hyb) (le_ciSup (f := fun i => w (y i)) (Finite.bddAbove_range _) b)
  have hpos : 0 < w (y b) ^ Δ.deg j := pow_pos h_lt_698 _
  have nonvanishing_on_closed_ball_of_frequently : ∀ l, w (a j l / y b ^ Δ.deg j) ≤
      (⨆ l, w (a j l)) / (⨆ i, w (y i)) ^ Δ.deg j := by
    intro l
    rw [hsup, map_div₀, map_pow]
    exact div_le_div_of_nonneg_right
      (le_ciSup (f := fun l => w (a j l)) (Finite.bddAbove_range _) l) hpos.le
  rcases hw w h_loc_23872 j with h | h
  · exfalso
    rcases isEmpty_or_nonempty (Fin Δ.size) with hE | hE
    · rw [Real.iSup_of_isEmpty, zero_div] at h
      linarith
    · obtain ⟨l, hl⟩ := exists_eq_ciSup_of_finite (f := fun l => w (a j l))
      have h2 : 1 ≤ w (a j l / y b ^ Δ.deg j) := by
        rw [map_div₀, map_pow, hl, ← hsup]
        exact h
      exact absurd ((hlt _).mpr (h1 l)) (not_lt.mpr h2)
  · refine ⟨π, (hlt π).mp ?_, fun l => ?_⟩
    · rw [hπ]
      exact inv_lt_one_of_one_lt₀ hN1
    · rw [← map_pow, ← map_pow, ← hiff, map_pow, map_pow, hπ, inv_pow, ← one_div,
        le_div_iff₀ (pow_pos (zero_lt_one.trans hN1) _)]
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) h
      exact pow_le_pow_left₀ (apply_nonneg _ _) (nonvanishing_on_closed_ball_of_frequently l) _

end w_arith.ValuedFieldExtensions_1
