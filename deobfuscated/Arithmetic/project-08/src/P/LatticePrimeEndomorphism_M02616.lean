module
public import P.QuotientCurveInvariantsAtSpecialJ_M37975

@[expose] public section

namespace Corollaries_1

open PeriodPair

private lemma lattice_int_mul_mem (L : PeriodPair) (k : ℤ) {x : ℂ} (hx : x ∈ L.lattice) :
    (k : ℂ) * x ∈ L.lattice := by
  rw [← zsmul_eq_mul]
  exact L.lattice.smul_mem k hx

private lemma exists_conjugate_norm_factorization (ζ : ℂ) (a b : ℤ) (p : ℕ)
    (h_mem_2233 : (ζ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p) ∨
      (ζ ^ 2 + ζ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p)) :
    ∃ ζ' : ℂ, (∃ m n : ℤ, ζ' = m + n * ζ) ∧ ((a : ℂ) + b * ζ) * (a + b * ζ') = p ∧
      starRingEnd ℂ ζ = ζ' := by
  rcases h_mem_2233 with ⟨hζ, hn⟩ | ⟨hζ, hn⟩
  · refine ⟨-ζ, ⟨0, -1, by push_cast; ring⟩, ?_, ?_⟩
    · have hn' : ((a : ℂ)) ^ 2 + (b : ℂ) ^ 2 = p := by exact_mod_cast hn
      linear_combination hn' - (b : ℂ) ^ 2 * hζ
    · have hw : (starRingEnd ℂ ζ) ^ 2 + 1 = 0 := by
        have := congrArg (starRingEnd ℂ) hζ
        simpa using this
      have height_bound_prod : (starRingEnd ℂ ζ - ζ) * (starRingEnd ℂ ζ + ζ) = 0 := by
        linear_combination hw - hζ
      rcases mul_eq_zero.mp height_bound_prod with h | h
      · exfalso
        have has_fderiv_at_im_of_has_deriv_at : ζ.im = 0 := Complex.conj_eq_iff_im.mp (sub_eq_zero.mp h)
        have twisted_real_part_cosine_bound := congrArg Complex.re hζ
        simp [sq, has_fderiv_at_im_of_has_deriv_at] at twisted_real_part_cosine_bound
        nlinarith [mul_self_nonneg ζ.re]
      · linear_combination h
  · refine ⟨-1 - ζ, ⟨-1, -1, by push_cast; ring⟩, ?_, ?_⟩
    · have hn' : ((a : ℂ)) ^ 2 - a * b + (b : ℂ) ^ 2 = p := by exact_mod_cast hn
      linear_combination hn' - (b : ℂ) ^ 2 * hζ
    · have hw : (starRingEnd ℂ ζ) ^ 2 + starRingEnd ℂ ζ + 1 = 0 := by
        have := congrArg (starRingEnd ℂ) hζ
        simpa using this
      have height_bound_prod : (starRingEnd ℂ ζ - ζ) * (starRingEnd ℂ ζ + ζ + 1) = 0 := by
        linear_combination hw - hζ
      rcases mul_eq_zero.mp height_bound_prod with h | h
      · exfalso
        have has_fderiv_at_im_of_has_deriv_at : ζ.im = 0 := Complex.conj_eq_iff_im.mp (sub_eq_zero.mp h)
        have twisted_real_part_cosine_bound := congrArg Complex.re hζ
        simp [sq, has_fderiv_at_im_of_has_deriv_at] at twisted_real_part_cosine_bound
        nlinarith [sq_nonneg (ζ.re + 1 / 2)]
      · linear_combination h

private lemma not_lattice_stable_of_contraction (L : PeriodPair) (c : ℂ) (hc0 : c ≠ 0) (hc : ‖c‖ < 1) :
    ¬ ∀ w ∈ L.lattice, c * w ∈ L.lattice := by
  intro h
  have hω : L.ω₁ ≠ 0 := by simpa using L.indep.ne_zero 0
  have hmem : ∀ n : ℕ, c ^ n * L.ω₁ ∈ L.lattice := by
    intro n
    induction n with
    | zero => simpa using L.ω₁_mem_lattice
    | succ n ih => rw [pow_succ', mul_assoc]; exact h _ ih
  let s : ℕ → L.lattice := fun n => ⟨c ^ n * L.ω₁, hmem n⟩
  have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
  have hs : Function.Injective s := by
    intro m n hmn
    have h1 : c ^ m * L.ω₁ = c ^ n * L.ω₁ := congrArg Subtype.val hmn
    have h2 : c ^ m = c ^ n := mul_right_cancel₀ hω h1
    have h3 : ‖c‖ ^ m = ‖c‖ ^ n := by rw [← norm_pow, ← norm_pow, h2]
    exact (pow_right_strictAnti₀ hpos hc).injective h3
  have hsum := (L.hasSum_sumInvPow 0 (r := 3) (by norm_num)).summable
  have ht := (hsum.tendsto_cofinite_zero.comp hs.tendsto_cofinite)
  rw [Nat.cofinite_eq_atTop] at ht
  have hε : (0 : ℝ) < (‖L.ω₁‖ ^ 3)⁻¹ := by positivity
  obtain ⟨n, hn⟩ := ((Metric.tendsto_atTop.mp ht) _ hε)
  have hn' := hn n le_rfl
  simp only [Function.comp_apply, s, sub_zero, dist_zero_right, norm_inv, norm_pow,
    norm_mul] at hn'
  have hle : (‖c‖ ^ n) ^ 3 ≤ 1 := pow_le_one₀ (by positivity)
    (pow_le_one₀ hpos.le hc.le)
  have h_loc_10146 : 0 < ‖L.ω₁‖ ^ 3 := by positivity
  have : (‖L.ω₁‖ ^ 3)⁻¹ ≤ ((‖c‖ ^ n * ‖L.ω₁‖) ^ 3)⁻¹ := by
    rw [mul_pow]
    apply inv_anti₀ (by positivity)
    calc (‖c‖ ^ n) ^ 3 * ‖L.ω₁‖ ^ 3 ≤ 1 * ‖L.ω₁‖ ^ 3 := by gcongr
      _ = ‖L.ω₁‖ ^ 3 := one_mul _
  linarith

theorem lattice_prime_endomorphism (L : PeriodPair) (ζ : ℂ) (hζ : ∀ z ∈ L.lattice, ζ * z ∈ L.lattice)
    (a b : ℤ) (p : ℕ) (hp : p.Prime)
    (h_mem_2233 : (ζ ^ 2 + 1 = 0 ∧ a ^ 2 + b ^ 2 = p) ∨
      (ζ ^ 2 + ζ + 1 = 0 ∧ a ^ 2 - a * b + b ^ 2 = p))
    (t : ℂ) (ht : t ∉ L.lattice) (exists_ad_nilpotent_eigenvector_of_row_pairings : (p : ℂ) * t ∈ L.lattice)
    (h_loc_10452 : ((a : ℂ) + b * ζ) * t ∈ L.lattice) :
    ∀ z, ((a : ℂ) + b * ζ) * z ∈ L.lattice ↔ ∃ j : ℤ, z - j * t ∈ L.lattice := by
  obtain ⟨ζ', ⟨m, n, hζ'⟩, height_bound_prod, hconj⟩ := exists_conjugate_norm_factorization ζ a b p h_mem_2233
  set κ : ℂ := (a : ℂ) + b * ζ with hκ
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hirr : Irreducible (p : ℤ) := (Nat.prime_iff_prime_int.mp hp).irreducible
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h_loc_19020 : ∀ (u v : ℤ) (x : ℂ), (∀ w ∈ L.lattice, x * w ∈ L.lattice) →
      ∀ w ∈ L.lattice, ((u : ℂ) + v * x) * w ∈ L.lattice := by
    intro u v x hx w hw
    rw [add_mul, mul_assoc]
    exact add_mem (lattice_int_mul_mem L u hw) (lattice_int_mul_mem L v (hx w hw))
  have h_le_6337 : ∀ w ∈ L.lattice, κ * w ∈ L.lattice := h_loc_19020 a b ζ hζ
  have h_mem_304 : ∀ w ∈ L.lattice, ζ' * w ∈ L.lattice := by
    intro w hw
    rw [hζ']
    exact h_loc_19020 m n ζ hζ w hw
  have h_mem_1738 : ∀ w ∈ L.lattice, ((a : ℂ) + b * ζ') * w ∈ L.lattice := h_loc_19020 a b ζ' h_mem_304
  intro z
  constructor
  · intro hz
    have int_109 : (p : ℂ) * z ∈ L.lattice := by
      have := h_mem_1738 _ hz
      rwa [← mul_assoc, mul_comm _ κ, height_bound_prod] at this
    obtain ⟨t1, t2, hT⟩ := mem_lattice.mp exists_ad_nilpotent_eigenvector_of_row_pairings
    obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, hZc⟩ := mem_lattice.mp int_109
    have hd : (p : ℤ) ∣ t1 * determinant_product_equations_of_fintype - t2 * map_zeta_ratio_inv_action := by
      by_contra hnd
      obtain ⟨e, f, hef⟩ := (hirr.coprime_iff_not_dvd.mpr hnd).symm
      have h_loc_8506 : κ ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at height_bound_prod
        exact hp0 height_bound_prod.symm
      have hnorm : ‖κ‖ ^ 2 = p := by
        rw [← Complex.normSq_eq_norm_sq]
        have h1 := Complex.mul_conj κ
        rw [hκ, map_add, map_mul, map_intCast, map_intCast, hconj, ← hκ,
          height_bound_prod] at h1
        exact_mod_cast h1.symm
      apply not_lattice_stable_of_contraction L (κ / p) (div_ne_zero h_loc_8506 hp0)
      · have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
        have hn2 : ‖κ / p‖ ^ 2 = 1 / p := by
          rw [norm_div, div_pow, hnorm, Complex.norm_natCast]
          field_simp
        by_contra has_independent_restrictions
        push Not at has_independent_restrictions
        have : (1 : ℝ) ≤ ‖κ / p‖ ^ 2 := by nlinarith
        rw [hn2, le_div_iff₀ (by linarith)] at this
        linarith
      intro w hw
      obtain ⟨tez_100, twm_100, hW⟩ := mem_lattice.mp hw
      have h_loc_16703 : (e : ℂ) * ((t1 : ℂ) * determinant_product_equations_of_fintype - t2 * map_zeta_ratio_inv_action) + f * p = 1 := by exact_mod_cast hef
      have key : κ / p * w = (e : ℂ) * (((tez_100 * determinant_product_equations_of_fintype - twm_100 * map_zeta_ratio_inv_action : ℤ) : ℂ) * (κ * t) +
          ((t1 * twm_100 - t2 * tez_100 : ℤ) : ℂ) * (κ * z)) + (f : ℂ) * (κ * w) := by
        rw [div_mul_eq_mul_div, div_eq_iff hp0]
        push_cast
        linear_combination (-(κ * w)) * h_loc_16703 + e * κ * ((tez_100 * determinant_product_equations_of_fintype - twm_100 * map_zeta_ratio_inv_action) * hT +
          (t1 * twm_100 - t2 * tez_100) * hZc - (t1 * determinant_product_equations_of_fintype - t2 * map_zeta_ratio_inv_action) * hW)
      rw [key]
      refine add_mem (lattice_int_mul_mem L e (add_mem (lattice_int_mul_mem L _ h_loc_10452) (lattice_int_mul_mem L _ hz)))
        (lattice_int_mul_mem L f (h_le_6337 w hw))
    have hnot : ¬ ((p : ℤ) ∣ t1 ∧ (p : ℤ) ∣ t2) := by
      rintro ⟨⟨u1, hu1⟩, ⟨mem_subfield_of_algebraic_sequence, hu2⟩⟩
      apply ht
      rw [mem_lattice]
      refine ⟨u1, mem_subfield_of_algebraic_sequence, mul_left_cancel₀ hp0 ?_⟩
      rw [← hT, hu1, hu2]
      push_cast
      ring
    obtain ⟨j, hj1, hj2⟩ : ∃ j : ℤ, (p : ℤ) ∣ map_zeta_ratio_inv_action - j * t1 ∧ (p : ℤ) ∣ determinant_product_equations_of_fintype - j * t2 := by
      by_cases h1 : (p : ℤ) ∣ t1
      · have h2 : ¬ (p : ℤ) ∣ t2 := fun h2 => hnot ⟨h1, h2⟩
        obtain ⟨e, f, hef⟩ := hirr.coprime_iff_not_dvd.mpr h2
        have coordinate_height_bound_one : (p : ℤ) ∣ map_zeta_ratio_inv_action := by
          have : (p : ℤ) ∣ t2 * map_zeta_ratio_inv_action := by
            have h3 : (p : ℤ) ∣ t1 * determinant_product_equations_of_fintype := dvd_mul_of_dvd_left h1 determinant_product_equations_of_fintype
            have := dvd_sub h3 hd
            rwa [sub_sub_cancel] at this
          exact (hprime.dvd_or_dvd this).resolve_left h2
        refine ⟨f * determinant_product_equations_of_fintype, ?_, ?_⟩
        · exact dvd_sub coordinate_height_bound_one (dvd_mul_of_dvd_right h1 _)
        · exact ⟨determinant_product_equations_of_fintype * e, by linear_combination (-determinant_product_equations_of_fintype) * hef⟩
      · obtain ⟨e, f, hef⟩ := hirr.coprime_iff_not_dvd.mpr h1
        refine ⟨f * map_zeta_ratio_inv_action, ⟨map_zeta_ratio_inv_action * e, by linear_combination (-map_zeta_ratio_inv_action) * hef⟩, ?_⟩
        have : (p : ℤ) ∣ t1 * (determinant_product_equations_of_fintype - f * map_zeta_ratio_inv_action * t2) := by
          have h3 : t1 * (determinant_product_equations_of_fintype - f * map_zeta_ratio_inv_action * t2) = (t1 * determinant_product_equations_of_fintype - t2 * map_zeta_ratio_inv_action) + (e * map_zeta_ratio_inv_action * t2) * p := by
            linear_combination (-(map_zeta_ratio_inv_action * t2)) * hef
          rw [h3]
          exact dvd_add hd (dvd_mul_left _ _)
        exact (hprime.dvd_or_dvd this).resolve_left h1
    obtain ⟨u1, hu1⟩ := hj1
    obtain ⟨mem_subfield_of_algebraic_sequence, hu2⟩ := hj2
    refine ⟨j, mem_lattice.mpr ⟨u1, mem_subfield_of_algebraic_sequence, mul_left_cancel₀ hp0 ?_⟩⟩
    have e1 : (map_zeta_ratio_inv_action : ℂ) - j * t1 = p * u1 := by exact_mod_cast hu1
    have e2 : (determinant_product_equations_of_fintype : ℂ) - j * t2 = p * mem_subfield_of_algebraic_sequence := by exact_mod_cast hu2
    linear_combination (-L.ω₁) * e1 - L.ω₂ * e2 + hZc - (j : ℂ) * hT
  · rintro ⟨j, hj⟩
    have : κ * z = κ * (z - j * t) + j * (κ * t) := by ring
    rw [this]
    exact add_mem (h_le_6337 _ hj) (lattice_int_mul_mem L j h_loc_10452)

end Corollaries_1
