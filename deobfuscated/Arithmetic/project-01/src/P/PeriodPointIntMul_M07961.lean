import Mathlib
import P.LogProductRatioLeMatrixBound_M18978
import P.ArithmeticScaleBounds_M27417

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.G.WeierstrassReduction

noncomputable section

open residue_matrix_condition_6.WeierstrassPolynomials_1.U in
theorem int_mul_mem_lattice_1 (L : PeriodPair) (k : ℤ) {z : ℂ} (hz : z ∈ L.lattice) :
    (k : ℂ) * z ∈ L.lattice := by
  have := L.lattice.smul_mem k hz
  rwa [zsmul_eq_mul] at this

theorem generator_at_normalized_coordinate (L : PeriodPair) (m n : ℤ) (h : (m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂ = 0) :
    m = 0 ∧ n = 0 := by
  have hi := LinearIndependent.pair_iff.mp L.indep (m : ℝ) (n : ℝ) (by
    simp only [Complex.real_smul, Complex.ofReal_intCast]; exact h)
  exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩

theorem dvd_coordinates_of_div_mem_lattice (L : PeriodPair) (p : ℕ) (hp : 0 < p) (x y : ℤ)
    (h : ((x : ℂ) * L.ω₁ + (y : ℂ) * L.ω₂) / p ∈ L.lattice) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  obtain ⟨c, e, he⟩ := PeriodPair.mem_lattice.mp h
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h2 : ((x - p * c : ℤ) : ℂ) * L.ω₁ + ((y - p * e : ℤ) : ℂ) * L.ω₂ = 0 := by
    rw [eq_div_iff hp0] at he
    push_cast
    linear_combination -he
  obtain ⟨h3, h4⟩ := generator_at_normalized_coordinate L _ _ h2
  exact ⟨⟨c, by linarith⟩, ⟨e, by linarith⟩⟩

theorem not_prime_divisible_lattice_inclusion (L M : PeriodPair) (v : ℂ) (hM : EllipticFunctionArithmetic.G.period_pair_compatibility_1 L M v) (p : ℕ) (hp : p.Prime)
    (hsub : ∀ z ∈ L.lattice, z / p ∈ M.lattice) : False := by
  have hp0 := hp.pos
  obtain ⟨a, ha⟩ := (hM _).1 (hsub _ L.ω₁_mem_lattice)
  obtain ⟨b, hb⟩ := (hM _).1 (hsub _ L.ω₂_mem_lattice)
  have hp1 : ¬ (p : ℤ) ∣ 1 := by
    intro h; have := Int.eq_one_of_dvd_one (by positivity) h; norm_cast at this; exact hp.one_lt.ne' this
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    have : (((1 : ℤ) : ℂ) * L.ω₁ + ((0 : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
      simpa using ha
    exact hp1 (dvd_coordinates_of_div_mem_lattice L p hp0 1 0 this).1
  have hg : 0 < Int.gcd a b := Int.gcd_pos_iff.mpr (by tauto)
  set g : ℤ := (Int.gcd a b : ℤ) with h_arg_11927
  have hga : a = g * (a / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)).symm
  have hgb : b = g * (b / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)).symm
  have hcop : Int.gcd (a / g) (b / g) = 1 := Int.gcd_div_gcd_div_gcd hg
  set a0 := a / g
  set exi_122 := b / g
  have hz := L.lattice.sub_mem (int_mul_mem_lattice_1 L exi_122 ha) (int_mul_mem_lattice_1 L a0 hb)
  have hz' : ((exi_122 : ℂ) * L.ω₁ + ((-a0 : ℤ) : ℂ) * L.ω₂) / p ∈ L.lattice := by
    have e : (exi_122 : ℂ) * (L.ω₁ / p - (a : ℂ) * v) - (a0 : ℂ) * (L.ω₂ / p - (b : ℂ) * v) =
        ((exi_122 : ℂ) * L.ω₁ + ((-a0 : ℤ) : ℂ) * L.ω₂) / p := by
      rw [hga, hgb]; push_cast; ring
    rw [← e]; exact hz
  obtain ⟨h1, h2⟩ := dvd_coordinates_of_div_mem_lattice L p hp0 _ _ hz'
  have h3 := Int.dvd_gcd (dvd_neg.mp h2) h1
  rw [hcop] at h3
  exact hp1 (by exact_mod_cast h3)

theorem period_point_compatibility (L : PeriodPair) (m l : ℂ) (h : m = l) (z : ℂ) :
    cast (congrArg (fun m : ℂ => (residue_matrix_condition_6.MarkedLabel m).toAffine.Point) h) (EllipticFunctionArithmetic.G.period_point L m z) =
      EllipticFunctionArithmetic.G.period_point L l z := by
  subst h; rfl

theorem period_point_int_mul (l : ℂ) (L : PeriodPair) (h_loc_2947 : residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) = residue_matrix_condition_6.f l) (k : ℤ)
    (z : ℂ) : EllipticFunctionArithmetic.G.period_point L l ((k : ℂ) * z) = k • EllipticFunctionArithmetic.G.period_point L l z := by
  obtain ⟨log_height_add_le_of_finrank_le, -, -⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2.weierstrass_map_additive l L h_loc_2947
  have := map_zsmul (residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2.marked_curve_uniformization l L log_height_add_le_of_finrank_le) k z
  rw [zsmul_eq_mul] at this
  exact this

theorem nat_abs_eq_one_of_lattice_inclusion (L M : PeriodPair) (v : ℂ) (hM : EllipticFunctionArithmetic.G.period_pair_compatibility_1 L M v) (c : ℤ) (hc : c ≠ 0)
    (hsub : ∀ z ∈ L.lattice, z / c ∈ M.lattice) : c.natAbs = 1 := by
  by_contra eva_108
  set p := c.natAbs.minFac
  have hp : p.Prime := Nat.minFac_prime eva_108
  obtain ⟨q, hq⟩ := Nat.minFac_dvd c.natAbs
  refine not_prime_divisible_lattice_inclusion L M v hM p hp fun z hz => ?_
  obtain ⟨k, hk⟩ : ∃ k : ℤ, (c : ℂ) = (k : ℂ) * p := by
    rcases Int.natAbs_eq c with h | h
    · exact ⟨q, by rw [h, hq]; push_cast; ring⟩
    · exact ⟨-q, by rw [h, hq]; push_cast; ring⟩
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have matrix_comparison_of_local_data : (k : ℂ) ≠ 0 := by rintro h; rw [h, zero_mul] at hk; exact hc' hk
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  have e2 : z / p = (k : ℂ) * (z / c) := by
    rw [hk]; field_simp
  rw [e2]
  exact int_mul_mem_lattice_1 M _ (hsub z hz)

theorem stab_of_indep_imp (h_arg_386 : EllipticFunctionArithmetic.G.weierstrass_arithmetic_condition_31) : EllipticFunctionArithmetic.G.period_point_galois_stability := by
  intro F l hl L h_loc_2947 h_loc_11619 w N hN h_le_1960 L' hL' h_loc_3099 σ hF
  have hs : σ l = l := hF l hl
  have h_loc_23330 : residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq (σ l)) = residue_matrix_condition_6.f (σ l) := by rw [hs]; exact h_loc_2947
  obtain ⟨-, exists_det_difference_representation, -⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2.weierstrass_map_additive l L h_loc_2947
  obtain ⟨-, h_arg_7445, h_arg_11752⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2.weierstrass_map_additive (σ l) L h_loc_23330
  set P := EllipticFunctionArithmetic.G.period_point L l w with h_loc_20177
  obtain ⟨w'', hw''⟩ : ∃ w'', EllipticFunctionArithmetic.G.period_point L (σ l) w'' = EllipticFunctionArithmetic.G.map_of_real_mul σ l P := h_arg_11752 _
  have h_loc_86 : (N : ℤ) • P = 0 := by
    rw [h_loc_20177, ← period_point_int_mul l L h_loc_2947]
    exact (exists_det_difference_representation _).2 (by exact_mod_cast h_le_1960)
  have h_loc_11369 : (N : ℂ) * w'' ∈ L.lattice := by
    have e := period_point_int_mul (σ l) L h_loc_23330 N w''
    rw [hw'', ← map_zsmul, h_loc_86, map_zero] at e
    exact_mod_cast (h_arg_7445 _).1 e
  obtain ⟨L'', h_loc_9724⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomial_3.exists_period_pair_adjoin_1 L w'' N hN h_loc_11369
  obtain ⟨hg2, hg3⟩ := h_arg_386 σ l L L h_loc_2947 h_loc_23330 w N hN h_le_1960 L' hL' w'' hw'' L'' h_loc_9724
  have hj : EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L'' = EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L' := by
    have : EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L'' = σ (EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L') := by
      unfold EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity; rw [hg2, hg3]; simp [map_div₀, map_sub, map_mul, map_pow, map_ofNat]
    rw [this, hF _ h_loc_3099]
  obtain ⟨s, hs0, hsL⟩ := EllipticFunctionArithmetic.J.elliptic_analytic_property.2.2 L' L'' hj.symm
  have hmem : ∀ z, z ∈ L''.lattice ↔ ∃ z' ∈ L'.lattice, s * z' = z := by
    intro z
    have := congrArg (fun S : Set ℂ => z ∈ S) hsL
    simpa using this
  have h_mem_1872 : ∀ z ∈ L.lattice, z ∈ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have h_mem_1403 : ∀ z ∈ L.lattice, z ∈ L''.lattice := fun z hz => (h_loc_9724 z).2 ⟨0, by simpa using hz⟩
  have h_mem_1136 : ∀ z ∈ L''.lattice, (N : ℂ) * z ∈ L.lattice := by
    intro z hz
    obtain ⟨k, hk⟩ := (h_loc_9724 z).1 hz
    have e : (N : ℂ) * z = ((N : ℤ) : ℂ) * (z - k * w'') + (k : ℂ) * ((N : ℂ) * w'') := by
      push_cast; ring
    rw [e]
    exact L.lattice.add_mem (int_mul_mem_lattice_1 L _ hk) (int_mul_mem_lattice_1 L _ h_loc_11369)
  obtain ⟨n, hn⟩ := h_loc_11619 ((N : ℂ) * s) (fun z hz => by
    rw [mul_assoc]
    exact h_mem_1136 _ ((hmem _).2 ⟨z, h_mem_1872 z hz, rfl⟩))
  have lie_103 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have form_nonneg_of_mem : n ≠ 0 := by
    rintro rfl; rw [Int.cast_zero] at hn; exact hs0 ((mul_eq_zero.mp hn).resolve_left lie_103)
  have hg : 0 < Int.gcd n N := Int.gcd_pos_iff.mpr (Or.inl form_nonneg_of_mem)
  set g : ℤ := (Int.gcd n N : ℤ)
  have hga : n = g * (n / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left n N)).symm
  have hgb : (N : ℤ) = g * ((N : ℤ) / g) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right n N)).symm
  have hcop : Int.gcd (n / g) ((N : ℤ) / g) = 1 := Int.gcd_div_gcd_div_gcd hg
  set a := n / g
  set b := (N : ℤ) / g
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have h_ne_zero_105 : g ≠ 0 := Int.natCast_ne_zero.mpr hg.ne'
  have hg0 : (g : ℂ) ≠ 0 := by exact_mod_cast h_ne_zero_105
  have ha0 : a ≠ 0 := by rintro h; rw [h, mul_zero] at hga; exact form_nonneg_of_mem hga
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by rintro h; rw [h, mul_zero] at hgb; exact hN.ne' (by exact_mod_cast hgb)
  have h_loc_12293 : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  have h_loc_513 : (b : ℂ) ≠ 0 := by exact_mod_cast analytic_polynomial_condition_of_special_linear
  have hsab : s = (a : ℂ) / b := by
    have e1 : (N : ℂ) * s = (g : ℂ) * a := by rw [hn]; exact_mod_cast hga
    have e2 : (N : ℂ) = (g : ℂ) * b := by exact_mod_cast hgb
    rw [e2, mul_assoc] at e1
    have spe_100 := mul_left_cancel₀ hg0 e1
    rw [eq_div_iff h_loc_513]
    linear_combination spe_100
  have huv' : (u : ℂ) * a + (v : ℂ) * b = 1 := by exact_mod_cast huv
  have hA : (a.natAbs) = 1 := by
    refine nat_abs_eq_one_of_lattice_inclusion L L' w hL' a ha0 fun z hz => ?_
    obtain ⟨z', hz', h_loc_20426⟩ := (hmem z).1 (h_mem_1403 z hz)
    have hz2 : z = (a : ℂ) * z' / b := by rw [← h_loc_20426, hsab]; ring
    have h1 : (a : ℂ) * z' / b / a = z' / b := by field_simp
    have e : z / a = (u : ℂ) * z + (v : ℂ) * z' := by
      calc z / a = z' / b := by rw [hz2, h1]
        _ = z' / b * ((u : ℂ) * a + (v : ℂ) * b) := by rw [huv', mul_one]
        _ = (u : ℂ) * ((a : ℂ) * z' / b) + (v : ℂ) * z' := by
          rw [mul_add]; congr 1
          · ring
          · field_simp
        _ = (u : ℂ) * z + (v : ℂ) * z' := by rw [← hz2]
    rw [e]
    exact L'.lattice.add_mem (int_mul_mem_lattice_1 L' u (h_mem_1872 z hz)) (int_mul_mem_lattice_1 L' v hz')
  have hB : (b.natAbs) = 1 := by
    refine nat_abs_eq_one_of_lattice_inclusion L L'' w'' h_loc_9724 b analytic_polynomial_condition_of_special_linear fun z hz => ?_
    have log_height_le_of_size_bound : s * z ∈ L''.lattice := (hmem _).2 ⟨z, h_mem_1872 z hz, rfl⟩
    have e : z / b = (v : ℂ) * z + (u : ℂ) * (s * z) := by
      calc z / b = z / b * ((u : ℂ) * a + (v : ℂ) * b) := by rw [huv', mul_one]
        _ = (v : ℂ) * z + (u : ℂ) * (s * z) := by
          rw [hsab, mul_add, add_comm]; congr 1
          · field_simp
          · ring
    rw [e]
    exact L''.lattice.add_mem (int_mul_mem_lattice_1 L'' v (h_mem_1403 z hz)) (int_mul_mem_lattice_1 L'' u log_height_le_of_size_bound)
  have h_mem_163 : w'' ∈ L''.lattice := (h_loc_9724 w'').2 ⟨1, by simp⟩
  obtain ⟨z', hz', h_loc_20426⟩ := (hmem _).1 h_mem_163
  have h_mem_1840 : w'' ∈ L'.lattice := by
    have hs1 : s = 1 ∨ s = -1 := by
      rw [hsab]
      rcases Int.natAbs_eq_iff.mp hA with h1 | h1 <;> rcases Int.natAbs_eq_iff.mp hB with h2 | h2 <;>
        simp [h1, h2]
    rcases hs1 with h | h
    · rw [← h_loc_20426, h, one_mul]; exact hz'
    · rw [← h_loc_20426, h, neg_one_mul]; exact L'.lattice.neg_mem hz'
  obtain ⟨k, hk⟩ := (hL' w'').1 h_mem_1840
  have hfix : EllipticFunctionArithmetic.G.marked_affine_point_map σ l hs P = EllipticFunctionArithmetic.G.period_point L l w'' := by
    show cast _ (EllipticFunctionArithmetic.G.map_of_real_mul σ l P) = _
    rw [← hw'']
    exact period_point_compatibility L (σ l) l hs w''
  rw [hfix]
  refine AddSubgroup.mem_zmultiples_iff.mpr ⟨k, ?_⟩
  obtain ⟨log_height_add_le_of_finrank_le, -, -⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomials_2.weierstrass_map_additive l L h_loc_2947
  have e : w'' = (k : ℂ) * w + (w'' - k * w) := by ring
  rw [e]
  show _ = residue_matrix_condition_6.WeierstrassPolynomials_1.U.point_of_period_pair L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) (residue_matrix_condition_6.MarkedLabel l) ((k : ℂ) * w + (w'' - k * w))
  rw [log_height_add_le_of_finrank_le, (exists_det_difference_representation _).2 hk, add_zero]
  exact (period_point_int_mul l L h_loc_2947 k w).symm

end

end EllipticFunctionArithmetic.G.WeierstrassReduction

namespace EllipticFunctionArithmetic.G

theorem integer_bound_of_extension_witnesses (h : extend_with_witnesses) : period_point_galois_stability := WeierstrassReduction.stab_of_indep_imp h.1

end EllipticFunctionArithmetic.G
