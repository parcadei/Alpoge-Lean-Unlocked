module

public import P.DedekindFieldBound_M82324

@[expose] public section

namespace Corollaries_1

open IsDedekindDomain NumberField Module WeierstrassCurve Finset

section ideal_growth_bound

variable {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))

private lemma one_point_order_mul {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    finite_place_order w (x * y) = finite_place_order w x + finite_place_order w y := by
  simp only [finite_place_order, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma finite_place_order_pow_3 (x : K) (n : ℕ) : finite_place_order w (x ^ n) = n * finite_place_order w x := by
  simp [finite_place_order, WithZero.log_pow]

private lemma finite_place_order_prod {ι : Type} (s : Finset ι) (f : ι → K) (hf : ∀ i ∈ s, f i ≠ 0) :
    finite_place_order w (∏ i ∈ s, f i) = ∑ i ∈ s, finite_place_order w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [finite_place_order]
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, one_point_order_mul w (hf a (mem_insert_self a s))
      (prod_ne_zero_iff.2 fun i hi => hf i (mem_insert_of_mem hi)),
      ih fun i hi => hf i (mem_insert_of_mem hi)]

end ideal_growth_bound

private lemma j_invariant_base_change {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (W : WeierstrassCurve F) : jInv_1 (W.baseChange L) = algebraMap F L (jInv_1 W) := by
  simp [jInv_1, baseChange, map_c₄, map_Δ]

theorem elliptic_local_bound : weierstrass_local_condition_11 := by
  classical
  intro h_arg_6218 h_loc_14932 h_arg_4782 h_loc_10724 h_arg_1597 F _ _ W p L hΔ hp hp3 hfin h_loc_19729 hpL hL v wed_100
  have := Fact.mk hp
  have : NumberField L := NumberField.of_module_finite F L
  obtain ⟨w, e, he, h_loc_11950, hdvd⟩ := h_loc_14932 F L v
  obtain ⟨E, ⟨h_inj_151, -⟩, height_bound_prod⟩ := h_arg_1597 F W p hΔ hp3
  have hdesc (u : Fin 2 → ZMod p) :
      ∃ T : (W.baseChange L).toAffine.Point, Affine.Point.map (W' := W) L.val T = E u := by
    refine h_arg_4782 F W L (E u) fun σ hσ => hL σ hσ _ ?_
    rw [← map_nsmul]
    convert map_zero E
    ext i
    simp
  choose T hT using hdesc
  have h_loc_17728 : (W.baseChange L).Δ ≠ 0 := by
    simpa [baseChange, map_Δ] using hΔ
  have horder (u : Fin 2 → ZMod p) (hu : u ≠ 0) : addOrderOf (T u) = p := by
    rw [← addOrderOf_injective _ (Affine.Point.map_injective (W' := W) L.val), hT,
      addOrderOf_injective E h_inj_151]
    exact addOrderOf_eq_prime (by ext i; simp) hu
  have hloc (u : Fin 2 → ZMod p) (hu : u ≠ 0) :=
    h_loc_10724 L (W.baseChange L) p (T u) h_loc_17728 hp hp3 (by convert horder u hu)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (Fin 2 → ZMod p) → L, ∀ u, ρ u = torsion_point_invariant (W.baseChange L) p (T u) :=
    ⟨_, fun _ => rfl⟩
  have h_loc_22795 : (p : L) ^ (12 * (p - 1)) * ∏ u ∈ univ.erase 0, ρ u = 1 := by
    apply L.val.toRingHom.injective
    have hE (u : Fin 2 → ZMod p) : torsion_point_invariant _ p (E u) = L.val (ρ u) := by
      rw [hρ, ← hT]
      exact h_arg_6218 _ _ _ W L.val p (T u)
    simpa [hE, map_prod] using height_bound_prod
  have h_lt_505 (u : Fin 2 → ZMod p) (hu : u ∈ univ.erase 0) : ρ u ≠ 0 :=
    hρ u ▸ (hloc u (ne_of_mem_erase hu)).1
  have hsum : 12 * ((p : ℤ) - 1) * (e * finite_place_order v (p : F)) +
      ∑ u ∈ univ.erase 0, finite_place_order w (ρ u) = 0 := by
    have := congrArg (finite_place_order w) h_loc_22795
    have hlo_148 : finite_place_order w (p : L) = e * finite_place_order v (p : F) := by
      rw [← h_loc_11950, map_natCast]
    rw [one_point_order_mul w (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero)) (prod_ne_zero_iff.2 h_lt_505),
      finite_place_order_pow_3, finite_place_order_prod w _ _ h_lt_505, hlo_148] at this
    simpa [Nat.cast_sub hp.one_le, finite_place_order] using this
  have hj : finite_place_order w (jInv_1 (W.baseChange L)) = e * finite_place_order v (jInv_1 W) := by
    rw [j_invariant_base_change, h_loc_11950]
  have h_loc_22801 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpe : ¬ (p : ℤ) ∣ e := fun h => hpL ((Int.natCast_dvd_natCast.mp h).trans (hdvd h_loc_19729))
  have hpp : ¬ (p : ℤ) ∣ p - 1 := fun h =>
    h_loc_22801.not_dvd_one (by simpa using dvd_sub (dvd_refl (p : ℤ)) h)
  have h_loc_11716 : finite_place_order w (jInv_1 (W.baseChange L)) < 0 := by
    rw [hj]
    exact mul_neg_of_pos_of_neg (by exact_mod_cast he) wed_100
  by_cases h_loc_18716 : ∃ u ∈ univ.erase 0, ¬ finite_place_order w (ρ u) ≤ (p - 1) * (e * finite_place_order v (jInv_1 W))
  · obtain ⟨u, hu, hlt⟩ := h_loc_18716
    have h := ((hloc u (ne_of_mem_erase hu)).2 w).2 h_loc_11716
    rw [← hρ, hj] at h
    have height_ratio_le : (p : ℤ) ∣ (p - 1) * (e * finite_place_order v (jInv_1 W)) :=
      ⟨-finite_place_order w (ρ u), by linarith [h.resolve_left hlt]⟩
    left
    rcases h_loc_22801.dvd_or_dvd height_ratio_le with h1 | h2
    · exact absurd h1 hpp
    · exact (h_loc_22801.dvd_or_dvd h2).resolve_left hpe
  · push Not at h_loc_18716
    right
    have hcard : ((univ.erase (0 : Fin 2 → ZMod p)).card : ℤ) = (p : ℤ) ^ 2 - 1 := by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]
      push_cast
      ring
    have hle := sum_le_card_nsmul _ _ _ h_loc_18716
    rw [nsmul_eq_mul, hcard] at hle
    have hc : 0 < ((p : ℤ) - 1) * e := by
      have : (3 : ℤ) ≤ p := by exact_mod_cast hp3
      exact mul_pos (by linarith) (by exact_mod_cast he)
    refine le_of_mul_le_mul_left ?_ hc
    linear_combination hle - hsum

end Corollaries_1
