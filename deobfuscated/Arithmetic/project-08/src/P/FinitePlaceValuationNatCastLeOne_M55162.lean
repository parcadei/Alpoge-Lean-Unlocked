module

public import P.ModularResidueValue_M31420
public import P.FinitePlaceOrderZero_M42706
public import P.FinitePlacePosLogEqOrderFormula_M77049
public import P.FinitePlaceValuationIffOrder_M18738
public import P.FinitePlaceOrderEstimate_M00611

@[expose] public section

noncomputable section

namespace Corollaries_1

namespace NumberFieldPrimeDivisor

open NumberField IsDedekindDomain Real Module AbcStatement_1

variable {F : Type} [Field F] [NumberField F]

theorem finite_place_valuation_nat_cast_le_one (w : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    w.valuation F (n : F) ≤ 1 := by
  have : ((n : 𝓞 F) : F) = (n : F) := by simp
  rw [← this, HeightOneSpectrum.valuation_of_algebraMap]
  exact w.intValuation_le_one _

theorem exists_places_above_prime_log_bound {p : ℕ} (hp : 1 ≤ p) : ∃ S : Finset (HeightOneSpectrum (𝓞 F)),
    (∀ w, w ∈ S ↔ w.valuation F (p : F) < 1) ∧
      ∑ w ∈ S, log (Ideal.absNorm w.asIdeal) ≤ finrank ℚ F * log p := by
  have hp0 : (p : 𝓞 F) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
  have hI : Ideal.span {(p : 𝓞 F)} ≠ 0 := by simpa using hp0
  have hfin := Ideal.finite_factors hI
  have hcast : ((p : 𝓞 F) : F) = (p : F) := by simp
  refine ⟨hfin.toFinset, fun w => ?_, ?_⟩
  · rw [Set.Finite.mem_toFinset, ← hcast, HeightOneSpectrum.valuation_lt_one_iff_dvd]
    rfl
  · have hdvd : ∏ w ∈ hfin.toFinset, w.asIdeal ∣ Ideal.span {(p : 𝓞 F)} :=
      Finset.prod_dvd_of_coprime
        (fun a _ b _ hab => Ideal.isCoprime_iff_sup_eq.2 (a.isMaximal.coprime_of_ne b.isMaximal
          fun e => hab (HeightOneSpectrum.ext e)))
        fun w hw => hfin.mem_toFinset.1 hw
    have hN := map_dvd Ideal.absNorm hdvd
    rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hN
    have hle := Nat.le_of_dvd (by positivity) hN
    have hpos : ∀ w ∈ hfin.toFinset, ((Ideal.absNorm w.asIdeal : ℕ) : ℝ) ≠ 0 := fun w _ => by
      have := HeightOneSpectrum.one_lt_absNorm w
      positivity
    rw [← Real.log_prod hpos, ← Real.log_pow]
    refine Real.log_le_log (Finset.prod_pos fun w hw => lt_of_le_of_ne (by positivity) (hpos w hw).symm) ?_
    exact_mod_cast hle

theorem residue_norm_le_order_bound {x : F} (hx : x ≠ 0) {p : ℕ} (hp : 1 ≤ p) (w : HeightOneSpectrum (𝓞 F))
    (hw : 1 < w.valuation F x) (hdvd : (p : ℤ) ∣ finite_place_order w x) :
    w_arith.IntegralWeierstrassModels_2.log_residue_norm w ≤
      1 / p * (max 0 (-(w_arith.IntegralWeierstrassModels_2.finite_place_order w x : ℝ)) * w_arith.IntegralWeierstrassModels_2.log_residue_norm w) := by
  have h_loc_11950 : finite_place_order w x < 0 := by
    have h1 := ((w_arith.IntegralWeierstrassModels_2.finite_place_valuation_iff_order F w x hx).1).not
    push Not at h1
    exact h1.1 hw
  have hN : 0 ≤ w_arith.IntegralWeierstrassModels_2.log_residue_norm w :=
    Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w).le)
  obtain ⟨k, hk⟩ := hdvd
  have hk' : k ≤ -1 := by
    by_contra hc
    push Not at hc
    have : (0 : ℤ) ≤ (p : ℤ) * k := mul_nonneg (by positivity) (by omega)
    omega
  have h_loc_24133 : (w_arith.IntegralWeierstrassModels_2.finite_place_order w x : ℝ) = (p : ℝ) * k := by
    change ((finite_place_order w x : ℤ) : ℝ) = _
    rw [hk]
    push_cast
    ring
  have h_loc_18163 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h_loc_23798 : (k : ℝ) ≤ -1 := by exact_mod_cast hk'
  rw [h_loc_24133]
  have hmax : max 0 (-((p : ℝ) * k)) = (p : ℝ) * (-k) := by
    rw [max_eq_right (by nlinarith)]
    ring
  rw [hmax, ← mul_assoc, ← mul_assoc, one_div, inv_mul_cancel₀ (by positivity), one_mul]
  nlinarith

theorem arithmetic_height_of_divisible_orders (x : F) {p : ℕ} (hp : 1 ≤ p)
    (h : ∀ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F x → w.valuation F (p : F) = 1 →
      (p : ℤ) ∣ finite_place_order w x) :
    arithmetic_height x ≤ 1 / p * ht x + log p := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have h_le_7154 : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast hp)
  have h_loc_19600 : 0 ≤ ht x := div_nonneg (Height.zero_le_logHeight₁ x) hd.le
  by_cases hx : x = 0
  · subst hx
    have : arithmetic_height (0 : F) = 0 := by simp [arithmetic_height]
    rw [this]
    positivity
  obtain ⟨S, hS, hprime⟩ := exists_places_above_prime_log_bound (F := F) hp
  set g : HeightOneSpectrum (𝓞 F) → ℝ := fun w =>
    max 0 (-(w_arith.IntegralWeierstrassModels_2.finite_place_order w x : ℝ)) * w_arith.IntegralWeierstrassModels_2.log_residue_norm w with hg
  have hQ : {w : HeightOneSpectrum (𝓞 F) | 1 < w.valuation F x}.Finite := by
    refine (w_arith.IntegralWeierstrassModels_2.finite_place_order_estimate F x hx).subset fun w hw => ?_
    intro h0
    have := ((w_arith.IntegralWeierstrassModels_2.finite_place_valuation_iff_order F w x hx).2.1).2 h0
    simp only [Set.mem_ofPred_eq] at hw
    rw [this] at hw
    exact lt_irrefl _ hw
  have hsupp : Function.support g ⊆ hQ.toFinset := by
    intro w hw
    rw [Set.Finite.coe_toFinset, Set.mem_ofPred_eq]
    rw [Function.mem_support] at hw
    by_contra hc
    push Not at hc
    have h0 : 0 ≤ w_arith.IntegralWeierstrassModels_2.finite_place_order w x := ((w_arith.IntegralWeierstrassModels_2.finite_place_valuation_iff_order F w x hx).1).1 hc
    apply hw
    simp only [hg]
    rw [max_eq_left (by have : (0 : ℝ) ≤ w_arith.IntegralWeierstrassModels_2.finite_place_order w x := by exact_mod_cast h0
                        linarith), zero_mul]
  have h_le_7824 : ∑ w ∈ hQ.toFinset, g w ≤ Height.logHeight₁ x := by
    rw [← finsum_eq_sum_of_support_subset g hsupp]
    exact w_arith.IntegralWeierstrassModels_2.finite_place_condition_implication w_arith.IntegralWeierstrassModels_2.finite_place_pos_log_eq_order_formula F x
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ w ∈ hQ.toFinset, log (Ideal.absNorm w.asIdeal) ≤
      (if w ∈ S then log (Ideal.absNorm w.asIdeal) else 0) + 1 / p * g w := by
    intro w hw
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hw
    have h_loc_18451 : 0 ≤ g w := mul_nonneg (le_max_left _ _)
      (Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w).le))
    by_cases h_loc_23872 : w ∈ S
    · simp only [h_loc_23872, ↓reduceIte]
      have : 0 ≤ 1 / (p : ℝ) * g w := mul_nonneg (by positivity) h_loc_18451
      linarith
    · simp only [h_loc_23872, ↓reduceIte, zero_add]
      have hp1 : w.valuation F (p : F) = 1 :=
        le_antisymm (finite_place_valuation_nat_cast_le_one w p) (not_lt.1 fun hlt => h_loc_23872 ((hS w).2 hlt))
      exact residue_norm_le_order_bound hx hp w hw (h w hw hp1)
  have hnum : (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F x),
      log (Ideal.absNorm v.asIdeal)) = ∑ w ∈ hQ.toFinset, log (Ideal.absNorm w.asIdeal) :=
    finsum_mem_eq_finite_toFinset_sum _ hQ
  have h_le_5991 : ∑ w ∈ hQ.toFinset, (if w ∈ S then log (Ideal.absNorm w.asIdeal) else 0) ≤
      ∑ w ∈ S, log (Ideal.absNorm w.asIdeal) := by
    rw [Finset.sum_ite_mem]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun w _ _ =>
      Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w).le)
  have h_le_3987 : ∑ w ∈ hQ.toFinset, log (Ideal.absNorm w.asIdeal) ≤
      ∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + 1 / p * Height.logHeight₁ x := by
    calc _ ≤ ∑ w ∈ hQ.toFinset, ((if w ∈ S then log (Ideal.absNorm w.asIdeal) else 0) + 1 / p * g w) :=
          Finset.sum_le_sum exists_ad_nilpotent_eigenvector_of_row_pairings
      _ = _ + 1 / p * ∑ w ∈ hQ.toFinset, g w := by rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := add_le_add h_le_5991 (mul_le_mul_of_nonneg_left h_le_7824 (by positivity))
  unfold arithmetic_height
  rw [hnum, div_le_iff₀ hd]
  unfold ht
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd.ne']
  nlinarith

end NumberFieldPrimeDivisor

end Corollaries_1
