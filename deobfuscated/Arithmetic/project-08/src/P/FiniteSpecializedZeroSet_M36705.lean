module
public import P.LocalOrderIndex_M95243
public import Mathlib.NumberTheory.RamificationInertia.Valuation
public import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

@[expose] public section

noncomputable section

namespace w_arith.Variants_1.is_surjective_mod_prime

open AbcStatement_1 Corollaries_1 IsDedekindDomain NumberField Real Module
open scoped Classical

private lemma finite_support_place_order {F : Type} [Field F] [NumberField F] (z : F) :
    {v : HeightOneSpectrum (𝓞 F) | finite_place_order v z ≠ 0}.Finite := by
  by_cases hz : z = 0
  · simp [hz, finite_place_order]
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) z).union
    (HeightOneSpectrum.Support.finite (𝓞 F) z⁻¹)).subset fun v wed_100 => ?_
  have h1 : v.valuation F z ≠ 1 := fun h1 => wed_100 (by simp [finite_place_order, h1])
  have h0 : v.valuation F z ≠ 0 := by simpa using hz
  simp only [HeightOneSpectrum.Support, Set.mem_union, Set.mem_ofPred_eq, map_inv₀]
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · exact Or.inr (one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr h0, hlt⟩)
  · exact Or.inl hgt

private lemma order_ne_zero_of_local_index_ne_zero {F : Type} [Field F] [NumberField F] {m k : ℕ} {x : F}
    {v : HeightOneSpectrum (𝓞 F)} (h : local_order_index m k x v ≠ 0) :
    finite_place_order v x ≠ 0 ∨ finite_place_order v (x - 1728) ≠ 0 := by
  by_contra hc
  push Not at hc
  apply h
  unfold local_order_index integer_curve_bound
  simp [hc.1, hc.2]

private lemma finite_support_local_order_log_norm {F : Type} [Field F] [NumberField F] (m k : ℕ) (x : F) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
      (local_order_index m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)).Finite :=
  ((finite_support_place_order x).union (finite_support_place_order (x - 1728))).subset fun _ wed_100 =>
    order_ne_zero_of_local_index_ne_zero (Nat.cast_ne_zero.mp (left_ne_zero_of_mul wed_100))

private lemma valuation_eq_one_of_local_index_ne_zero {F : Type} [Field F] [NumberField F] {m k : ℕ}
    {x : F} {v : HeightOneSpectrum (𝓞 F)} (h : local_order_index m k x v ≠ 0) : v.valuation F (m : F) = 1 := by
  by_contra hc
  exact h (by simp [local_order_index, hc])

section Extension

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma valuation_map_of_unramified (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (hvw : w.asIdeal.under (𝓞 F) = v.asIdeal) (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) (y : F) :
    w.valuation L (algebraMap F L y) = v.valuation F y := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hvw.symm⟩
  rw [← HeightOneSpectrum.valuation_liesOver L v w y,
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot, he, pow_one]

private lemma local_order_index_unramified (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (hvw : w.asIdeal.under (𝓞 F) = v.asIdeal) (he : w.asIdeal.ramificationIdx (𝓞 F) = 1) (m k : ℕ) (x : F) :
    local_order_index m k (algebraMap F L x) w = local_order_index m k x v := by
  have wed_100 := valuation_map_of_unramified v w hvw he
  have h1728 : algebraMap F L x - 1728 = algebraMap F L (x - 1728) := by rw [map_sub, map_ofNat]
  have hm : ((m : ℕ) : L) = algebraMap F L (m : F) := by simp
  unfold local_order_index finite_place_order
  rw [h1728, hm, wed_100, wed_100, wed_100]

omit [NumberField F] [NumberField L] in
private lemma bij_on_primes_over (v : HeightOneSpectrum (𝓞 F)) :
    Set.BijOn (fun w : HeightOneSpectrum (𝓞 L) => w.asIdeal)
      {w | w.asIdeal.under (𝓞 F) = v.asIdeal} (v.asIdeal.primesOver (𝓞 L)) := by
  refine ⟨fun w hw => ⟨w.isPrime, ⟨(Set.mem_ofPred_eq ▸ hw).symm⟩⟩,
    fun w₁ _ w₂ _ h => HeightOneSpectrum.ext h, fun P hP => ?_⟩
  obtain ⟨hPp, hPl⟩ := hP
  exact ⟨⟨P, hPp, Ideal.ne_bot_of_liesOver_of_ne_bot v.ne_bot P⟩, hPl.over.symm, rfl⟩

private lemma finite_primes_over_rational_prime (v : HeightOneSpectrum (𝓞 F)) : (v.asIdeal.primesOver (𝓞 L)).Finite := by
  rw [← IsDedekindDomain.coe_primesOverFinset v.ne_bot]
  exact Finset.finite_toSet _

private lemma finite_specialized_zero_set_1 (v : HeightOneSpectrum (𝓞 F)) :
    {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal}.Finite := by
  have h := bij_on_primes_over (L := L) v
  exact Set.Finite.of_finite_image (h.image_eq ▸ finite_primes_over_rational_prime v) h.injOn

private lemma sum_inertia_degrees_unramified (v : HeightOneSpectrum (𝓞 F))
    (he : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.under (𝓞 F) = v.asIdeal →
      w.asIdeal.ramificationIdx (𝓞 F) = 1) :
    ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (w.asIdeal.inertiaDeg (𝓞 F) : ℝ) = finrank F L := by
  have : Fintype (v.asIdeal.primesOver (𝓞 L)) := (finite_primes_over_rational_prime v).fintype
  have hsum := Ideal.sum_ramification_inertia_eq_finrank v.asIdeal (𝓞 L)
  rw [← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 L) L] at hsum
  have h_loc_5629 : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (w.asIdeal.inertiaDeg (𝓞 F) : ℝ) =
        ((w.asIdeal.ramificationIdx (𝓞 F) * w.asIdeal.inertiaDeg (𝓞 F) : ℕ) : ℝ) := by
    intro w hw
    rw [he w hw, one_mul]
  rw [finsum_mem_eq_of_bijOn
      (g := fun P : Ideal (𝓞 L) => ((P.ramificationIdx (𝓞 F) * P.inertiaDeg (𝓞 F) : ℕ) : ℝ))
      _ (bij_on_primes_over v) h_loc_5629, ← finsum_subtype_eq_finsum_cond, finsum_eq_sum_of_fintype, ← Nat.cast_sum,
    hsum]

private lemma local_index_sum_over_primes (m k : ℕ) (x : F)
    (hunr : ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.under (𝓞 F) = v.asIdeal →
      v.valuation F (m : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1)
    (v : HeightOneSpectrum (𝓞 F)) (hg : local_order_index m k x v ≠ 0) :
    ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (local_order_index m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal) =
        finrank F L * ((local_order_index m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)) := by
  have hm := valuation_eq_one_of_local_index_ne_zero hg
  have he : ∀ w : HeightOneSpectrum (𝓞 L), w.asIdeal.under (𝓞 F) = v.asIdeal →
      w.asIdeal.ramificationIdx (𝓞 F) = 1 := fun w hw => hunr v w hw hm
  have h_loc_5629 : ∀ w ∈ {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal},
      (local_order_index m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal) =
        ((local_order_index m k x v : ℝ) * log (Ideal.absNorm v.asIdeal)) * (w.asIdeal.inertiaDeg (𝓞 F) : ℝ) := by
    intro w hw
    have hvw : w.asIdeal.under (𝓞 F) = v.asIdeal := hw
    have : w.asIdeal.LiesOver v.asIdeal := ⟨hvw.symm⟩
    rw [local_order_index_unramified v w hvw (he w hvw), ← Ideal.absNorm_pow_inertiaDeg v.asIdeal w.asIdeal,
      Nat.cast_pow, Real.log_pow]
    ring
  rw [finsum_mem_congr rfl h_loc_5629, ← mul_finsum_mem, sum_inertia_degrees_unramified v he]
  ring

end Extension

theorem unramified_height_one_property : weierstrass_global_condition_7 := by
  intro F L _ _ _ _ _ x m k hunr
  set configuration_distance : HeightOneSpectrum (𝓞 F) → ℝ :=
    fun v => (local_order_index m k x v : ℝ) * log (Ideal.absNorm v.asIdeal) with h_arg_2706
  set galois_weight_sum : HeightOneSpectrum (𝓞 L) → ℝ :=
    fun w => (local_order_index m k (algebraMap F L x) w : ℝ) * log (Ideal.absNorm w.asIdeal) with h_arg_4701
  have hsF : (Function.support configuration_distance).Finite := finite_support_local_order_log_norm m k x
  have hsL : (Function.support galois_weight_sum).Finite := finite_support_local_order_log_norm m k (algebraMap F L x)
  have h_le_8481 : ∀ w, 0 ≤ galois_weight_sum w := fun w =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hdisj : (Function.support configuration_distance).PairwiseDisjoint
      fun v => {w : HeightOneSpectrum (𝓞 L) | w.asIdeal.under (𝓞 F) = v.asIdeal} := by
    intro v₁ _ v₂ _ eva_108
    refine Set.disjoint_left.mpr fun w h₁ h₂ => eva_108 (HeightOneSpectrum.ext ?_)
    have e₁ : w.asIdeal.under (𝓞 F) = v₁.asIdeal := h₁
    have e₂ : w.asIdeal.under (𝓞 F) = v₂.asIdeal := h₂
    exact e₁.symm.trans e₂
  have key : (finrank F L : ℝ) * ∑ᶠ v, configuration_distance v ≤ ∑ᶠ w, galois_weight_sum w := by
    calc (finrank F L : ℝ) * ∑ᶠ v, configuration_distance v = ∑ᶠ v ∈ Function.support configuration_distance, (finrank F L : ℝ) * configuration_distance v := by
          rw [← finsum_mem_support, mul_finsum_mem]
      _ = ∑ᶠ v ∈ Function.support configuration_distance, ∑ᶠ w ∈ {w : HeightOneSpectrum (𝓞 L) |
            w.asIdeal.under (𝓞 F) = v.asIdeal}, galois_weight_sum w := by
          refine finsum_mem_congr rfl fun v wed_100 => (local_index_sum_over_primes m k x hunr v ?_).symm
          exact fun h => wed_100 (by simp [h_arg_2706, h])
      _ = ∑ᶠ w ∈ ⋃ v ∈ Function.support configuration_distance, {w : HeightOneSpectrum (𝓞 L) |
            w.asIdeal.under (𝓞 F) = v.asIdeal}, galois_weight_sum w :=
          (finsum_mem_biUnion hdisj hsF fun v _ => finite_specialized_zero_set_1 v).symm
      _ ≤ ∑ᶠ w, galois_weight_sum w := by
          rw [finsum_mem_def]
          exact finsum_le_finsum (hsL.subset fun w hw => (Set.indicator_apply_ne_zero.mp hw).2) hsL
            (Set.indicator_le_self' fun w _ => h_le_8481 w)
  have hd : (finrank ℚ L : ℝ) = finrank ℚ F * finrank F L := by
    exact_mod_cast (Module.finrank_mul_finrank ℚ F L).symm
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have local_measure_eq : (0 : ℝ) < finrank F L := by exact_mod_cast Module.finrank_pos
  rw [hd, div_le_div_iff₀ hF (mul_pos hF local_measure_eq)]
  calc (∑ᶠ v, configuration_distance v) * (finrank ℚ F * finrank F L) = (finrank F L * ∑ᶠ v, configuration_distance v) * finrank ℚ F := by ring
    _ ≤ (∑ᶠ w, galois_weight_sum w) * finrank ℚ F := mul_le_mul_of_nonneg_right key hF.le

end w_arith.Variants_1.is_surjective_mod_prime
