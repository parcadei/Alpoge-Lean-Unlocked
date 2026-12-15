module
public import P.LocalOrderIndex_M95243
public import P.HeightAlgebraMap_M65979

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open AbcStatement_1 Corollaries_1 IsDedekindDomain NumberField Real Module
open scoped Classical

namespace modular_valuation_of_torsion_form_and_bounds

private lemma finite_place_valuation_nat_cast_le_one {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (n : ℕ) : v.valuation F (n : F) ≤ 1 := by
  simpa using v.valuation_le_one (K := F) (n : 𝓞 F)

private lemma valuation_prime_of_six_mul {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (p : ℕ) (h : v.valuation F ((6 * p : ℕ) : F) = 1) : v.valuation F (p : F) = 1 := by
  have abv_100 := finite_place_valuation_nat_cast_le_one v 6
  have hp := finite_place_valuation_nat_cast_le_one v p
  rw [Nat.cast_mul, map_mul] at h
  refine le_antisymm hp ?_
  calc (1 : _) = v.valuation F ((6 : ℕ) : F) * v.valuation F (p : F) := h.symm
    _ ≤ 1 * v.valuation F (p : F) := mul_le_mul' abv_100 le_rfl
    _ = v.valuation F (p : F) := one_mul _

private lemma valuation_six_of_six_mul_prime {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (p : ℕ) (h : v.valuation F ((6 * p : ℕ) : F) = 1) : v.valuation F (6 : F) = 1 := by
  have abv_100 := finite_place_valuation_nat_cast_le_one v 6
  have hp := finite_place_valuation_nat_cast_le_one v p
  rw [Nat.cast_mul, map_mul] at h
  refine le_antisymm (by simpa using abv_100) ?_
  calc (1 : _) = v.valuation F ((6 : ℕ) : F) * v.valuation F (p : F) := h.symm
    _ ≤ v.valuation F ((6 : ℕ) : F) * 1 := mul_le_mul' le_rfl hp
    _ = v.valuation F (6 : F) := by simp

private lemma valuation_nat_of_place_extension {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L))
    (wed_100 : w.asIdeal.under (𝓞 F) = v.asIdeal) (n : ℕ) (hw : w.valuation L (n : L) = 1) :
    v.valuation F (n : F) = 1 := by
  by_contra h
  have hlt : v.valuation F ((n : 𝓞 F) : F) < 1 :=
    lt_of_le_of_ne (v.valuation_le_one _) (by simpa using h)
  rw [v.valuation_lt_one_iff_mem, ← wed_100, Ideal.under_def, Ideal.mem_comap, map_natCast] at hlt
  have hw' := (w.valuation_lt_one_iff_mem (K := L) _).2 hlt
  simp [hw] at hw'

private def field_cardinality_bound (m : ℕ) : ℕ := 2 ^ m

private lemma twenty_le_field_bound_1 (m : ℕ) (h : 5 ≤ m) : 20 ≤ field_cardinality_bound m :=
  le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

private lemma twenty_le_of_weierstrass_degree_bound {p : ℕ} (hp : weierstrass_degree_bound_1 ≤ p) : 20 ≤ p :=
  (twenty_le_field_bound_1 (2 ^ 160) (by norm_num)).trans hp

private lemma order_zero_of_valuation_one {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (x : F)
    (h : v.valuation F x = 1) : finite_place_order v x = 0 := by
  simp [finite_place_order, h]

end modular_valuation_of_torsion_form_and_bounds

open modular_valuation_of_torsion_form_and_bounds in
theorem weierstrass_model_condition_holds : modular_valuation_of_torsion_form_and_bounds := by
  intro h_arg_14644 h_loc_5865 h_arg_6934 hAlg h_loc_3740 h_loc_12389 h_loc_11000 hNO F _ _ W p hΔ hp h_le_2507 exists_weighted_homogeneous_monic_relation hN
  have := Fact.mk hp
  have h_le_6587 : 20 ≤ p := twenty_le_of_weierstrass_degree_bound h_le_2507
  obtain ⟨h_loc_23654, height_ratio_le⟩ := hNO F W p hΔ hp h_le_6587 hN
  rcases h_loc_11000 F W p hΔ hp h_le_2507 exists_weighted_homogeneous_monic_relation hN with h_loc_18716 | com_102
  · exact Or.inl h_loc_18716
  right
  have hp3 : p % 3 ≠ 0 := by
    intro h0
    have := (Nat.Prime.eq_one_or_self_of_dvd hp 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left (by norm_num)
    omega
  set k := if p % 3 = 2 then 2 else 10 with hk
  have h_loc_10401 : p % 3 ≠ 2 → k = 10 := fun h => by simp [hk, h]
  have h_loc_4649 : k = 2 ∨ k = 10 ∧ ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F ((6 * p : ℕ) : F) = 1 →
      0 ≤ finite_place_order v (jInv_1 W) → (3 : ℤ) ∣ finite_place_order v W.Δ := by
    by_cases h2 : p % 3 = 2
    · exact Or.inl (by simp [hk, h2])
    · refine Or.inr ⟨h_loc_10401 h2, fun v wed_100 hj => height_ratio_le (by omega) v (by simpa using wed_100) hj⟩
  refine h_loc_12389 F W p k hΔ (by omega) h_loc_4649 h_loc_23654 ?_
  obtain ⟨L, _, _, _, y, hcyc, hy, hei_109, height_linear_forms_le⟩ := com_102
  set j := algebraMap F L (jInv_1 W) with h_loc_22285
  set φ := y ^ 24 / algebraMap F L W.Δ ^ (2 * k) with h_loc_3056
  have h_loc_17728 : algebraMap F L W.Δ ≠ 0 := (map_ne_zero _).2 hΔ
  have hφ : φ ≠ 0 := div_ne_zero (pow_ne_zero _ hy) (pow_ne_zero _ h_loc_17728)
  have hunr : ∀ (v : HeightOneSpectrum (𝓞 F)) (w : HeightOneSpectrum (𝓞 L)), w.asIdeal.under (𝓞 F) = v.asIdeal →
      v.valuation F ((6 * p : ℕ) : F) = 1 → w.asIdeal.ramificationIdx (𝓞 F) = 1 :=
    fun v w wed_100 abv_100 => h_arg_6934 F L p hcyc v w wed_100 (valuation_prime_of_six_mul v p abv_100)
  have h_loc_132 : j = algebraMap F L W.c₄ ^ 3 / algebraMap F L W.Δ := by
    simp [h_loc_22285, jInv_1, map_div₀, map_pow]
  have hrel : 1728 * algebraMap F L W.Δ = algebraMap F L W.c₄ ^ 3 - algebraMap F L W.c₆ ^ 2 := by
    have := congrArg (algebraMap F L) W.c_relation
    simpa [map_sub, map_mul, map_pow, map_ofNat] using this
  have h_loc_11950 : ∀ w, 3 * min 0 (finite_place_order w j) - 144 * finite_place_order w (p : L) +
      (local_order_index (6 * p) k j w : ℤ) ≤ finite_place_order w φ := by
    intro w
    by_cases hg : local_order_index (6 * p) k j w = 0
    · simpa [hg] using hei_109 w
    unfold local_order_index at hg ⊢
    split_ifs at hg ⊢ with hc
    · obtain ⟨h_loc_6545, hj0⟩ := hc
      have hlo_148 : finite_place_order w (p : L) = 0 := order_zero_of_valuation_one w _ (valuation_prime_of_six_mul w p h_loc_6545)
      have stable_subspace_of_commuting_span : min 0 (finite_place_order w j) = 0 := min_eq_left hj0
      have h_le_170 : 0 ≤ finite_place_order w φ := by simpa [stable_subspace_of_commuting_span, hlo_148] using hei_109 w
      have h_le_3285 : k = 2 ∨ k = 10 ∧ (3 : ℤ) ∣ finite_place_order w (algebraMap F L W.Δ) := by
        by_cases h2 : p % 3 = 2
        · exact Or.inl (by simp [hk, h2])
        refine Or.inr ⟨h_loc_10401 h2, ?_⟩
        obtain ⟨v, wed_100⟩ := (hAlg F L).1 w
        have h_loc_13954 : v.valuation F ((6 * p : ℕ) : F) = 1 := valuation_nat_of_place_extension v w wed_100 _ h_loc_6545
        have he := hunr v w wed_100 h_loc_13954
        have h_ne_41 : 0 ≤ finite_place_order v (jInv_1 W) := by
          have := (hAlg F L).2 v w (jInv_1 W) wed_100
          rw [he, Nat.cast_one, one_mul] at this
          rw [← this]; exact hj0
        have h_loc_17584 := (hAlg F L).2 v w W.Δ wed_100
        rw [he, Nat.cast_one, one_mul] at h_loc_17584
        rw [h_loc_17584]
        exact height_ratio_le (by omega) v (by simpa using h_loc_13954) h_ne_41
      have := h_loc_5865 L w (algebraMap F L W.c₄) (algebraMap F L W.c₆) (algebraMap F L W.Δ) y k hrel h_loc_17728 hy
        (valuation_six_of_six_mul_prime w p h_loc_6545) (h_loc_132 ▸ hj0) h_le_3285 h_le_170
      rw [stable_subspace_of_commuting_span, hlo_148, h_loc_132]
      simpa using this
    · simp at hg
  have h_loc_12195 := h_arg_14644 L φ j p (local_order_index (6 * p) k j) hφ (by omega) h_loc_11950 height_linear_forms_le
  have hdesc := h_loc_3740 F L (jInv_1 W) (6 * p) k hunr
  rw [h_loc_22285, height_algebra_map] at h_loc_12195
  exact le_trans hdesc h_loc_12195

end w_arith.Variants_1.is_surjective_mod_prime
