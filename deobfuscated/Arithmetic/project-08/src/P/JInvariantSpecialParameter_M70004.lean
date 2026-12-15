module
public import P.LaurentMultipleXTaylorRealization_M73945
public import P.AnalyticFactorMobius_M64149
public import P.TorsionPeriodNotMemLattice_M72742
public import P.TorsionPeriodNotMemLattice_M28316
public import P.SpecialJPeriodIndependence_M84469

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 PowerSeries WeierstrassCurve Filter Topology Complex

private lemma exists_torsion_vector_coordinates (hA : serre_uniformity_question_1) (W : WeierstrassCurve ℂ)
    (L : PeriodPair) (hW : is_period_pair W L) (p : ℕ) [Fact p.Prime] (P : W.toAffine.Point)
    (hP : addOrderOf P = p) : ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ ∀ k : ℕ, (k : ZMod p) ≠ 0 →
      (k • P).xRep 0 = L.weierstrassP (torsion_period_value L p (k • a)) - W.b₂ / 12 := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  obtain ⟨φ, hsurj, exists_det_difference_representation, hx⟩ := hA W L hW
  obtain ⟨z, rfl⟩ := hsurj P
  have hpz : (p : ℂ) * z ∈ L.lattice := by
    refine (exists_det_difference_representation _).1 ?_
    rw [← nsmul_eq_mul, map_nsmul, ← hP]
    exact addOrderOf_nsmul_eq_zero _
  obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.1 hpz
  have hz : z = ((m : ℂ) * L.ω₁ + n * L.ω₂) / p := by
    rw [hmn]; field_simp
  set a : Fin 2 → ZMod p := ![(m : ZMod p), (n : ZMod p)] with h_arg_1638
  have hdiff : ∀ k : ℕ, (k : ℂ) * z - torsion_period_value L p (k • a) ∈ L.lattice := by
    intro k
    refine PeriodPair.mem_lattice.2 ⟨(k * m) / p, (k * n) / p, ?_⟩
    have h0 : (((k • a) 0).val : ℤ) = (k * m) % p := by
      have : (k • a) 0 = (((k * m : ℤ)) : ZMod p) := by
        simp [h_arg_1638, nsmul_eq_mul]
      rw [this, ZMod.val_intCast]
    have h1 : (((k • a) 1).val : ℤ) = (k * n) % p := by
      have : (k • a) 1 = (((k * n : ℤ)) : ZMod p) := by
        simp [h_arg_1638, nsmul_eq_mul]
      rw [this, ZMod.val_intCast]
    have e0 : ((k : ℤ) * m) % (p : ℤ) + p * ((k * m) / p) = k * m := by rw [Int.emod_def]; ring
    have e1 : ((k : ℤ) * n) % (p : ℤ) + p * ((k * n) / p) = k * n := by rw [Int.emod_def]; ring
    have h_loc_23187 : (((k • a) 0).val : ℂ) = (((k * m) % p : ℤ) : ℂ) := by exact_mod_cast h0
    have h_loc_21736 : (((k • a) 1).val : ℂ) = (((k * n) % p : ℤ) : ℂ) := by exact_mod_cast h1
    have h_loc_5979 : (((k * m) % p : ℤ) : ℂ) = k * m - p * (((k * m) / p : ℤ) : ℂ) := by
      have := congrArg (fun x : ℤ ↦ (x : ℂ)) e0
      push_cast at this ⊢
      linear_combination this
    have h_loc_19995 : (((k * n) % p : ℤ) : ℂ) = k * n - p * (((k * n) / p : ℤ) : ℂ) := by
      have := congrArg (fun x : ℤ ↦ (x : ℂ)) e1
      push_cast at this ⊢
      linear_combination this
    rw [torsion_period_value, h_loc_23187, h_loc_21736, h_loc_5979, h_loc_19995, hz]
    field_simp
    ring
  have hpa : a ≠ 0 := by
    intro h0
    have hm : (p : ℤ) ∣ m := by
      have : (m : ZMod p) = 0 := by simpa [h_arg_1638] using congrFun h0 0
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd m p).1 this
    have hn : (p : ℤ) ∣ n := by
      have : (n : ZMod p) = 0 := by simpa [h_arg_1638] using congrFun h0 1
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd n p).1 this
    have h_mem_2075 : z ∈ L.lattice := by
      rw [hz]; exact (scaled_period_mem_iff_dvd L hp.pos m n).2 ⟨hm, hn⟩
    have h_loc_23187 : φ z = 0 := (exists_det_difference_representation z).2 h_mem_2075
    rw [h_loc_23187, addOrderOf_zero] at hP
    exact hp.one_lt.ne hP
  refine ⟨a, hpa, fun k hk ↦ ?_⟩
  have hka : k • a ≠ 0 := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
    exact smul_ne_zero hk hpa
  have hdn := torsion_period_not_mem_lattice L hka
  have h_loc_22265 : (k : ℂ) * z ∉ L.lattice := by
    intro h
    apply hdn
    have := L.lattice.sub_mem h (hdiff k)
    simpa using this
  rw [← map_nsmul, nsmul_eq_mul, hx _ h_loc_22265]
  congr 1
  have hper := L.weierstrassP_add_coe (torsion_period_value L p (k • a)) ⟨_, hdiff k⟩
  simp only at hper
  rw [← hper]
  congr 1
  ring

private lemma torsion_vector_index_neg {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) :
    torsion_vector_index (-a) = torsion_vector_index a := by
  unfold torsion_vector_index
  simp only [Pi.neg_apply, neg_eq_zero, neg_div_neg_eq]

private lemma eisenstein_discriminant_ne_zero (z : ℂ) :
    ModularForm.E₄ (UpperHalfPlane.ofComplex z) ^ 3 -
      ModularForm.E₆ (UpperHalfPlane.ofComplex z) ^ 2 ≠ 0 := by
  intro h
  have := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq (UpperHalfPlane.ofComplex z)
  rw [h, zero_div] at this
  exact ModularForm.discriminant_ne_zero _ this

private lemma modular_invariant_eq_j {W : WeierstrassCurve ℂ} {τ μ : ℂ}
    (h : vojta_estimate_condition W.c₄ W.c₆ (UpperHalfPlane.ofComplex τ) μ) : complex_analytic_factor τ = jInv_1 W := by
  obtain ⟨hμ, h4, abv_100⟩ := h
  have hD := eisenstein_discriminant_ne_zero τ
  have hc := W.c_relation
  rw [h4, abv_100] at hc
  have hΔ : W.Δ = μ ^ 12 * (ModularForm.E₄ (UpperHalfPlane.ofComplex τ) ^ 3 -
      ModularForm.E₆ (UpperHalfPlane.ofComplex τ) ^ 2) / 1728 := by
    linear_combination hc / 1728
  unfold complex_analytic_factor jInv_1
  rw [hΔ, h4]
  field_simp

private lemma complementary_indices_product (p i : ℕ) : elliptic_coefficient p i * integer_coefficient p i = p := by
  unfold elliptic_coefficient integer_coefficient
  split_ifs <;> ring

private lemma prime_diagonal_entries_pos {p : ℕ} (hp : p.Prime) (i : ℕ) :
    0 < elliptic_coefficient p i ∧ 0 < integer_coefficient p i := by
  have := hp.pos
  unfold elliptic_coefficient integer_coefficient
  split_ifs <;> constructor <;> omega

private lemma prime_mobius_im_pos {p : ℕ} (hp : p.Prime) (i : ℕ) {z : ℂ} (hz : 0 < z.im) :
    0 < (mobius_transform (elliptic_coefficient p i) (modular_integer_coefficient p i) 0 (integer_coefficient p i) z).im := by
  obtain ⟨hA, hD⟩ := prime_diagonal_entries_pos hp i
  have hA' : (0 : ℝ) < elliptic_coefficient p i := by exact_mod_cast hA
  have hD' : (0 : ℝ) < integer_coefficient p i := by exact_mod_cast hD
  have e : mobius_transform (elliptic_coefficient p i) (modular_integer_coefficient p i) 0 (integer_coefficient p i) z =
      ((elliptic_coefficient p i : ℝ) / integer_coefficient p i : ℝ) * z +
        ((modular_integer_coefficient p i : ℝ) / integer_coefficient p i : ℝ) := by
    unfold mobius_transform
    push_cast
    field_simp
    ring
  rw [e]
  simp only [Complex.add_im, Complex.ofReal_im, add_zero]
  rw [Complex.im_ofReal_mul]
  positivity

private lemma linear_denominator_ne_zero {c d : ℤ} (h : c ≠ 0 ∨ d ≠ 0) {w : ℂ} (hw : 0 < w.im) :
    (c : ℂ) * w + d ≠ 0 := by
  intro h0
  have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at has_fderiv_at_im_of_has_deriv_at
  rcases mul_eq_zero.1 has_fderiv_at_im_of_has_deriv_at with hc | hw'
  · have hc' : c = 0 := by exact_mod_cast hc
    subst hc'
    simp only [Int.cast_zero, zero_mul, zero_add, Int.cast_eq_zero] at h0
    rcases h with h | h
    · exact h rfl
    · exact h h0
  · linarith

private lemma mobius_comp_upper_triangular (a b c d a' b' d' : ℤ) {z : ℂ} (hd : (d' : ℂ) ≠ 0)
    (hz : (c : ℂ) * ((a' * z + b') / d') + d ≠ 0) :
    mobius_transform a b c d (mobius_transform a' b' 0 d' z) =
      mobius_transform (a * a') (a * b' + b * d') (c * a') (c * b' + d * d') z := by
  have hz' : (c : ℂ) * a' * z + (c * b' + d * d') ≠ 0 := by
    intro h0; apply hz; field_simp; linear_combination h0
  unfold mobius_transform
  push_cast
  simp only [zero_mul, zero_add]
  field_simp
  ring

private lemma j_invariant_special_parameter (j₀ : ℤ) (hj : j₀ = 0 ∨ j₀ = 1728) :
    jInv_1 (weierstrass_curve_of_j_parameter j₀ (0 : ℂ)) = j₀ := by
  rcases hj with rfl | rfl <;>
    simp [jInv_1, weierstrass_curve_of_j_parameter, WeierstrassCurve.c₄, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
      WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈] <;> norm_num

private lemma curve_parameter_b_two (j₀ : ℤ) (t : ℂ) : (weierstrass_curve_of_j_parameter j₀ t).b₂ = 0 := by
  unfold weierstrass_curve_of_j_parameter; split_ifs <;> simp [WeierstrassCurve.b₂]

private lemma cast_ne_zero_of_pos_lt_prime {p k : ℕ} (matrix_comparison_of_local_data : 0 < k) (hkp : k < p) : (k : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h ↦ absurd (Nat.le_of_dvd matrix_comparison_of_local_data h) (by omega)

private lemma parameter_index_ne_zero {p : ℕ} (hp : p.Prime) {j₀ a b : ℤ} {l : ℕ} {θ : ℂ}
    (hab : weierstrass_parameter_condition p j₀ a b l θ) : (l : ZMod p) ≠ 0 := by
  intro h
  have mat_106 : (p : ℤ) ∣ (l : ℤ) := by exact_mod_cast (ZMod.natCast_eq_zero_iff l p).1 h
  have h1 : (p : ℤ) ∣ 1 := by
    rcases hab.1 with ⟨-, -, -, h1⟩ | ⟨-, -, -, h1⟩
    · exact (Int.dvd_add_right (dvd_pow mat_106 two_ne_zero)).1 h1
    · exact (Int.dvd_add_right (dvd_add (dvd_pow mat_106 two_ne_zero) mat_106)).1 h1
  exact hp.not_dvd_one (by exact_mod_cast h1)

theorem weierstrass_continuity_estimate : weierstrass_analytic_condition_6 := by
  intro hA hML h_loc_16342 h_loc_3782 j₀ p S f a b l θ hj hp h5 hab hf hS h_le_214
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨τ, μ, h_loc_878, h_loc_9494, h_le_4907, orbit_height⟩ := exists_analytic_curve_uniformization j₀ hj
  have h_loc_14085 : 0 < (τ 0).im := orbit_height.self_of_nhds.1
  have hμ0 : μ 0 ≠ 0 := orbit_height.self_of_nhds.2.1
  have h_exists_20 : ∀ t, ∃ L : PeriodPair, (0 < (τ t).im → μ t ≠ 0 →
      L.ω₁ = 2 * Real.pi / μ t * τ t ∧ L.ω₂ = 2 * Real.pi / μ t) := by
    intro t
    by_cases h : 0 < (τ t).im ∧ μ t ≠ 0
    · obtain ⟨L, h1, h2⟩ := exists_scaled_period_pair_1 h.1 h.2
      exact ⟨L, fun _ _ ↦ ⟨h1, h2⟩⟩
    · obtain ⟨L, -, -⟩ := exists_scaled_period_pair_1 (τ := Complex.I) (μ := 1) (by simp) one_ne_zero
      exact ⟨L, fun h1 h2 ↦ absurd ⟨h1, h2⟩ h⟩
  choose AffineLieMorphism h_finite_79 using h_exists_20
  have hL : ∀ᶠ t in 𝓝 (0 : ℂ), (AffineLieMorphism t).ω₁ = 2 * Real.pi / μ t * τ t ∧
      (AffineLieMorphism t).ω₂ = 2 * Real.pi / μ t := by
    filter_upwards [orbit_height] with t ht using h_finite_79 t ht.1 ht.2.1
  have hPL : ∀ᶠ t in 𝓝 (0 : ℂ), is_period_pair (weierstrass_curve_of_j_parameter j₀ t) (AffineLieMorphism t) := by
    filter_upwards [orbit_height, hL] with t ht hl
    obtain ⟨hμt, h4, abv_100⟩ := ht.2
    have h_loc_24378 : ((UpperHalfPlane.ofComplex (τ t) : UpperHalfPlane) : ℂ) = τ t := by
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos ht.1]
    have := hML (UpperHalfPlane.ofComplex (τ t)) (μ t) (AffineLieMorphism t) hμt (by rw [hl.1, h_loc_24378]) hl.2
    exact ⟨by rw [this.1, h4], by rw [this.2, abv_100]⟩
  have height_ratio_le : ∀ᶠ t in 𝓝 (0 : ℂ), ∃ a : Fin 2 → ZMod p, a ≠ 0 ∧ ∀ k : ℕ, (k : ZMod p) ≠ 0 →
      (k • S t).xRep 0 = (AffineLieMorphism t).weierstrassP (torsion_period_value (AffineLieMorphism t) p (k • a)) := by
    filter_upwards [hPL, hS] with t mat_106 hs
    obtain ⟨a, ha, hx⟩ := exists_torsion_vector_coordinates hA _ _ mat_106 p (S t) hs.1
    exact ⟨a, ha, fun k hk ↦ by rw [hx k hk, curve_parameter_b_two]; ring⟩
  obtain ⟨a₀, ha₀, hx₀⟩ := height_ratio_le.self_of_nhds
  have h_ne_197 : (1 : ℕ) < p := hp.one_lt
  have hf1 : ContinuousAt (f 1) 0 := (hf 1 one_pos h_ne_197).continuousAt
  have hg0 : f 1 0 = (AffineLieMorphism 0).weierstrassP (torsion_period_value (AffineLieMorphism 0) p a₀) := by
    rw [← (hS.self_of_nhds).2 1 one_pos h_ne_197]
    simpa using hx₀ 1 (by simp)
  have hconst := varying_period_function_continuity h_loc_3782 AffineLieMorphism h_loc_878.continuousAt h_loc_9494.continuousAt h_loc_14085 hμ0 hL hf1
    ha₀ hg0
  have h_loc_4009 : (AffineLieMorphism 0).weierstrassP (torsion_period_value (AffineLieMorphism 0) p (l • a₀)) =
      weierstrass_coordinate_1 j₀ θ ((AffineLieMorphism 0).weierstrassP (torsion_period_value (AffineLieMorphism 0) p a₀)) := by
    have e1 := hx₀ l (parameter_index_ne_zero hp hab)
    have e2 := hx₀ 1 (by simp)
    rw [one_smul, one_smul] at e2
    rw [← e1, ← e2, h_le_214]
  obtain ⟨a', b', c', d', dif_105, hfix⟩ := special_j_period_independence j₀ hj p a b l θ hab (AffineLieMorphism 0)
    (by rw [hL.self_of_nhds.1, h_le_4907]) hL.self_of_nhds.2 ha₀ h_loc_4009
  set i := torsion_vector_index a₀ with hi
  set A := elliptic_coefficient p i
  set B := modular_integer_coefficient p i
  set D := integer_coefficient p i
  have h_loc_14352 : ((D : ℤ) : ℂ) ≠ 0 := by exact_mod_cast (prime_diagonal_entries_pos hp i).2.ne'
  have hcd : c' ≠ 0 ∨ d' ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at dif_105
    simp at dif_105
  have hden : ∀ z : ℂ, 0 < (mobius_transform A B 0 D z).im →
      (c' : ℂ) * ((A * z + B) / D) + d' ≠ 0 := by
    intro z hz
    have := linear_denominator_ne_zero hcd hz
    simpa [mobius_transform] using this
  have hAD := complementary_indices_product p i
  have h_lt_388 : 0 < (mobius_transform A B 0 D (τ 0)).im := prime_mobius_im_pos hp i h_loc_14085
  refine ⟨τ, τ 0, a' * A, a' * B + b' * D, c' * A, c' * B + d' * D, h_loc_14085, ?_,
    h_loc_878.continuousAt, rfl, ?_, ?_, ?_, ?_⟩
  · rw [h_le_4907, complex_invariant_value]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  · linear_combination (A * D) * dif_105 + hAD
  · rw [modular_invariant_eq_j orbit_height.self_of_nhds.2, j_invariant_special_parameter j₀ hj]
  · rw [← mobius_comp_upper_triangular _ _ _ _ _ _ _ h_loc_14352 (hden _ h_lt_388), h_le_4907, hfix]
  · filter_upwards [orbit_height, hL, height_ratio_le, hS, hconst] with t hm hl hd hs hc
    obtain ⟨image_mem_target, hat, hxt⟩ := hd
    have hg : f 1 t = (AffineLieMorphism t).weierstrassP (torsion_period_value (AffineLieMorphism t) p image_mem_target) := by
      rw [← hs.2 1 one_pos h_ne_197]
      simpa using hxt 1 (by simp)
    have h_loc_17868 : torsion_vector_index image_mem_target = i := by
      rcases hc image_mem_target hat hg with h | h
      · rw [h]
      · rw [h, torsion_vector_index_neg]
    have hq := torsion_period_independence hML h_loc_16342 (weierstrass_curve_of_j_parameter j₀ t) p h5 (curve_parameter_b_two j₀ t) hm.1 hm.2
      (AffineLieMorphism t) hl.1 hl.2 image_mem_target hat (S t) fun k hk ↦ by
        rw [hxt k (cast_ne_zero_of_pos_lt_prime (by have := (Finset.mem_Ico.1 hk).1; omega)
          (Finset.mem_Ico.1 hk).2), curve_parameter_b_two]
        ring
    rw [h_loc_17868] at hq
    refine ⟨modular_invariant_eq_j hm.2, ?_⟩
    have h_subset_145 := prime_mobius_im_pos hp i hm.1
    rw [← mobius_comp_upper_triangular _ _ _ _ _ _ _ h_loc_14352 (hden _ h_subset_145), analytic_factor_mobius dif_105 h_subset_145,
      hq]

end Corollaries_1
