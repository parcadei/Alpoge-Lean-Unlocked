module
public import P.CurveLinearIndependenceCondition_M91306

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private lemma log_curve_height_ge_one (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    1 ≤ log (complex_curve_height (W.map (Int.castRingHom ℂ))) := by
  have hrel : (1728 : ℝ) * W.Δ = (W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2 := by
    exact_mod_cast W.c_relation
  have h_loc_7337 : (1 : ℝ) ≤ |(W.Δ : ℝ)| := by
    have h : (1 : ℤ) ≤ |W.Δ| := Int.one_le_abs hΔ
    exact_mod_cast h
  have hsize : complex_curve_height (W.map (Int.castRingHom ℂ)) =
      max (|(W.c₄ : ℝ)| ^ 3) (|(W.c₆ : ℝ)| ^ 2) := by
    simp [complex_curve_height, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Complex.norm_intCast]
  have h_loc_15676 : (864 : ℝ) ≤ complex_curve_height (W.map (Int.castRingHom ℂ)) := by
    rw [hsize]
    have h1 : (1728 : ℝ) ≤ |(W.c₄ : ℝ) ^ 3 - (W.c₆ : ℝ) ^ 2| := by
      rw [← hrel, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1728)]
      linarith
    have h2 := abs_sub ((W.c₄ : ℝ) ^ 3) ((W.c₆ : ℝ) ^ 2)
    rw [abs_pow, abs_pow] at h2
    by_contra h
    rw [not_le, max_lt_iff] at h
    linarith [h.1, h.2]
  rw [le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

open scoped Classical in
private lemma conductor_le_of_torsion_bound (W : WeierstrassCurve ℚ) {A B : ℤ}
    (e : W.toAffine.Point ≃+ weierstrass_model A B) (N : ℕ)
    (hN : ∀ s : Finset (weierstrass_model A B), (∀ P ∈ s, IsOfFinAddOrder P) → s.card ≤ N) :
    weierstrass_conductor W ≤ N := by
  unfold weierstrass_conductor
  by_cases hfin : Finite (AddCommGroup.torsion W.toAffine.Point)
  · obtain ⟨_⟩ := nonempty_fintype (AddCommGroup.torsion W.toAffine.Point)
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    have hinj : Function.Injective
        (fun x : AddCommGroup.torsion W.toAffine.Point => e (x : W.toAffine.Point)) :=
      e.injective.comp Subtype.val_injective
    rw [← Finset.card_image_of_injective _ hinj]
    apply hN
    intro P hP
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨n, hn, hx⟩ := (x.2 : IsOfFinAddOrder (x : W.toAffine.Point)).exists_nsmul_eq_zero
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, hn, by rw [← map_nsmul, hx, map_zero]⟩
  · have : Infinite (AddCommGroup.torsion W.toAffine.Point) := not_finite_iff_infinite.1 hfin
    rw [Nat.card_eq_zero_of_infinite]
    exact Nat.zero_le _

private lemma dvd_nat_abs_of_padic_bounds {n m : ℕ} {q : ℚ} {k : ℤ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hq : q ≠ 0) (hk : (m : ℚ) * q = k)
    (wed_100 : ∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p q) :
    n ∣ k.natAbs := by
  have matrix_comparison_of_local_data : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * q ≠ 0 := mul_ne_zero (by exact_mod_cast hm) hq
    exact this (by exact_mod_cast hk)
  rw [← Nat.factorization_le_iff_dvd hn (Int.natAbs_ne_zero.mpr matrix_comparison_of_local_data), Finsupp.le_def]
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    by_cases hpn : p ∣ n
    · have := Fact.mk hp
      have h1 := wed_100 p hp hpn
      have h2 : padicValRat p k = padicValRat p m + padicValRat p q := by
        rw [← hk, padicValRat.mul (by exact_mod_cast hm) hq]
      rw [padicValRat.of_int, padicValRat.of_nat] at h2
      have h3 : padicValInt p k = padicValNat p k.natAbs := rfl
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hpn]
      exact Nat.zero_le _
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private lemma log_sq_le_rpow_1 {M : ℝ} (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    log (2 * M) ^ 2 ≤ 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by
  have hX : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have h := log_le_rpow_div (x := 2 * M) (ε := δ / 4) (by linarith) (by positivity)
  have he : δ / 4 * ((2 : ℕ) : ℝ) = δ / 2 := by push_cast; ring
  have hsq : ((2 * M) ^ (δ / 4)) ^ 2 = 2 ^ (δ / 2) * M ^ (δ / 2) := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), he, mul_rpow (by norm_num) (by linarith)]
  calc log (2 * M) ^ 2 ≤ ((2 * M) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ hX h 2
    _ = 16 / δ ^ 2 * ((2 * M) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 * 2 ^ (δ / 2) / δ ^ 2 * M ^ (δ / 2) := by rw [hsq]; ring

private lemma hasse_card_bounds {l : ℕ} (hl : 2 ≤ l) {a : ℤ} (h : a ^ 2 ≤ 4 * l) :
    0 < (l : ℤ) + 1 - a ∧ (l : ℤ) + 1 - a ≤ 3 * l := by
  have hl' : (2 : ℤ) ≤ l := by exact_mod_cast hl
  constructor
  · by_contra hc
    nlinarith
  · by_contra hc
    nlinarith

private lemma prime_dvd_conductor_of_dvd_discriminant {W : WeierstrassCurve ℤ} {l : ℕ} (hl : l.Prime)
    (hΔ : W.Δ ≠ 0) (h : (l : ℤ) ∣ W.Δ) : l ∣ weierstrass_conductor_1 W := by
  have hmem : l ∈ W.Δ.natAbs.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hl, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hΔ⟩
  unfold weierstrass_conductor_1 integer_pair_size
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hmem)
  split_ifs
  · exact dvd_pow_self l two_ne_zero
  · exact dvd_rfl

private lemma real_lattice_is_cyclic (L : PeriodPair) :
    ∃ Ω : ℝ, ∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω := by
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ z ∈ L.lattice, ‖z‖ < ε → z = 0 := by
    have hopen : IsOpen ({0} : Set L.lattice) := isOpen_discrete _
    rw [Metric.isOpen_iff] at hopen
    obtain ⟨ε, hε, hsub⟩ := hopen 0 rfl
    refine ⟨ε, hε, fun z hz h_lt_767 => ?_⟩
    have hmem : (⟨z, hz⟩ : L.lattice) ∈ Metric.ball (0 : L.lattice) ε := by
      rw [Metric.mem_ball, Subtype.dist_eq]
      simpa using h_lt_767
    have h0 := hsub hmem
    simpa using congrArg Subtype.val h0
  let H : AddSubgroup ℝ := L.lattice.toAddSubgroup.comap Complex.ofRealHom.toAddMonoidHom
  have hH : ∀ x : ℝ, x ∈ H ↔ (x : ℂ) ∈ L.lattice := fun x => Iff.rfl
  have hd : Disjoint (H : Set ℝ) (Set.Ioo 0 ε) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨hx0, h_le_1241⟩
    have hx' : (x : ℂ) ∈ L.lattice := (hH x).1 hx
    have h0 := hball _ hx' (by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx0]; exact h_le_1241)
    exact hx0.ne' (by exact_mod_cast h0)
  obtain ⟨b, hb⟩ := AddSubgroup.cyclic_of_isolated_zero hε hd
  refine ⟨b, fun x => ?_⟩
  rw [← hH, hb, AddSubgroup.mem_closure_singleton]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, zsmul_eq_mul _ _⟩
  · rintro ⟨n, rfl⟩
    exact ⟨n, zsmul_eq_mul _ _⟩

open scoped Classical in
private lemma eventual_period_bound_of_independence (h_mem_2554 : weierstrass_analytic_condition) (hCoeff : admissible_weierstrass_coefficients)
    (h_arg_10203 : weierstrass_analytic_condition_2) (h_arg_4630 : elliptic_l_series_condition) (h_arg_1165 : sharp_szpiro_conjecture_5)
    (h_loc_18763 : l_series_weierstrass_condition) (h_loc_21809 : uniform_weierstrass_torsion_card_bound) (h_loc_1609 : weierstrass_l_series_condition_2) (r k : ℕ) (δ : ℝ)
    (hδ : 0 < δ) : ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
      (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), cusp_form_matches_curve W L f →
      l_series_condition_1 (W.baseChange ℚ).LFunction G → BoundedAdjointLattice f G θ →
      ∀ P : Fin k → (W.baseChange ℚ).toAffine.Point, LinearIndependent ℤ P →
        ‖iteratedDeriv r G 1‖ * (weierstrass_conductor (W.baseChange ℚ) : ℝ) ^ 2 ≤
          K * (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) *
            real_curve_invariant (W.map (Int.castRingHom ℝ)) * point_family_regulator (W.baseChange ℚ) P := by
  obtain ⟨C₁, hC₁⟩ := h_arg_4630 r (δ / 2) (by linarith)
  obtain ⟨c₂, hc₂, hC₂⟩ := h_arg_1165 (δ / 2) (by linarith)
  obtain ⟨c₃, hc₃, h_loc_13037⟩ := h_loc_1609 k
  obtain ⟨N₀, hN₀⟩ := h_loc_21809
  obtain ⟨_, _, hSM⟩ := h_loc_18763
  have h_le_3171 : 0 ≤ max C₁ 0 := le_max_right _ _
  have h_le_5097 : 0 < c₂ * c₃ := mul_pos hc₂ hc₃
  refine ⟨max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃), ?_⟩
  intro K hK W L M f G θ h_mem_328 hG hθ P hP
  obtain ⟨hΔ, stable_subspace_of_commuting_span, -, hM, hf⟩ := h_mem_328
  have hE := h_mem_2554 W hΔ stable_subspace_of_commuting_span
  have h_loc_24000 := hC₁ M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hθ
  have hdvd := h_arg_10203 W M f _ hΔ hE hf
  obtain ⟨A, B, e, hdisc, -, -, -⟩ := hSM W hΔ stable_subspace_of_commuting_span
  have hT : weierstrass_conductor (W.baseChange ℚ) ≤ N₀ := conductor_le_of_torsion_bound _ e N₀ (hN₀ A B hdisc)
  have h_mem_2487 := (hC₂ W hΔ stable_subspace_of_commuting_span).1
  have hR := h_loc_13037 W hΔ stable_subspace_of_commuting_span P hP
  have exh_100 := log_curve_height_ge_one W hΔ
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN1 : (1 : ℝ) ≤ weierstrass_conductor_1 W := by exact_mod_cast Nat.pos_of_dvd_of_pos hdvd hM
  have h_le_1119 : (0 : ℝ) < weierstrass_conductor_1 W := by linarith
  have hR' : c₃ ≤ point_family_regulator (W.baseChange ℚ) P := by
    have h1 : (1 : ℝ) ≤ log (complex_curve_height (W.map (Int.castRingHom ℂ))) ^ k := one_le_pow₀ exh_100
    nlinarith
  have h_loc_20061 : c₂ ≤ (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ) * real_curve_invariant (W.map (Int.castRingHom ℝ)) := by
    have hsplit : (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ) * (weierstrass_conductor_1 W : ℝ) ^ (-(1 / 2 + δ / 2)) =
        (weierstrass_conductor_1 W : ℝ) ^ (δ / 2) := by
      rw [← rpow_add h_le_1119]
      congr 1
      ring
    have h1 : (1 : ℝ) ≤ (weierstrass_conductor_1 W : ℝ) ^ (δ / 2) := one_le_rpow hN1 (by linarith)
    calc c₂ ≤ c₂ * (weierstrass_conductor_1 W : ℝ) ^ (δ / 2) := le_mul_of_one_le_right hc₂.le h1
      _ = (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ) *
            (c₂ * (weierstrass_conductor_1 W : ℝ) ^ (-(1 / 2 + δ / 2))) := by
          rw [← hsplit]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h_mem_2487 (rpow_nonneg h_le_1119.le _)
  have hPR : c₂ * c₃ ≤ (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ) *
      real_curve_invariant (W.map (Int.castRingHom ℝ)) * point_family_regulator (W.baseChange ℚ) P :=
    mul_le_mul h_loc_20061 hR' hc₃.le (hc₂.le.trans h_loc_20061)
  have hMp : 0 ≤ (M : ℝ) ^ (θ + δ) := rpow_nonneg (by linarith) _
  have h_lt_833 : (M : ℝ) ^ (θ + δ / 2) ≤ (M : ℝ) ^ (θ + δ) :=
    rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have h1 : ‖iteratedDeriv r G 1‖ ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ) :=
    h_loc_24000.trans (mul_le_mul (le_max_left _ _) h_lt_833 (rpow_nonneg (by linarith) _) h_le_3171)
  have h2 : (weierstrass_conductor (W.baseChange ℚ) : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have hK0 : 0 ≤ max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) :=
    div_nonneg (mul_nonneg h_le_3171 (sq_nonneg _)) h_le_5097.le
  calc ‖iteratedDeriv r G 1‖ * (weierstrass_conductor (W.baseChange ℚ) : ℝ) ^ 2
      ≤ max C₁ 0 * (M : ℝ) ^ (θ + δ) * (N₀ : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg h_le_3171 hMp)
    _ = max C₁ 0 * (N₀ : ℝ) ^ 2 / (c₂ * c₃) * (c₂ * c₃) * (M : ℝ) ^ (θ + δ) := by
        rw [div_mul_cancel₀ _ h_le_5097.ne']
        ring
    _ ≤ K * ((weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ) * real_curve_invariant (W.map (Int.castRingHom ℝ)) *
          point_family_regulator (W.baseChange ℚ) P) * (M : ℝ) ^ (θ + δ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hK hPR h_le_5097.le (hK0.trans hK)) hMp
    _ = _ := by ring

private lemma eventual_period_bound_of_szpiro (h_mem_2554 : weierstrass_analytic_condition) (hCoeff : admissible_weierstrass_coefficients)
    (h_arg_5855 : weierstrass_analytic_condition_1) (h_arg_10203 : weierstrass_analytic_condition_2) (h_arg_9889 : analytic_uniformization_condition_1)
    (h_loc_16063 : weierstrass_lseries_condition) (h_loc_5159 : elliptic_l_series_condition_2) (h_arg_4630 : elliptic_l_series_condition)
    (h_loc_3734 : sharp_szpiro_conjecture_5) (δ : ℝ) (hδ : 0 < δ) :
    ∃ K₀ : ℝ, ∀ K : ℝ, K₀ ≤ K → ∀ (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ)
      (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ), cusp_form_matches_curve W L f →
      l_series_condition_1 (W.baseChange ℚ).LFunction G → BoundedAdjointLattice f G θ → ∀ Ω : ℝ,
      (∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ n : ℤ, x = n * Ω) → ∀ r : ℚ, G 1 = r * Ω → G 1 ≠ 0 →
      ∀ n : ℕ, n ≠ 0 → (∀ p : ℕ, p.Prime → p ∣ n → (padicValNat p n : ℤ) ≤ padicValRat p r) →
        (n : ℝ) ≤ K * (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) := by
  obtain ⟨C₁, hC₁⟩ := h_arg_9889
  obtain ⟨C₂, hC₂⟩ := h_loc_5159
  obtain ⟨C₃, h_loc_13037⟩ := h_arg_4630 0 (δ / 4) (by positivity)
  obtain ⟨c₄, hc₄, h_loc_13704⟩ := h_loc_3734 (δ / 4) (by positivity)
  refine ⟨3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2) * max C₃ 0 / c₄, ?_⟩
  intro K hK W L M f G θ hW hG hθ Ω h_mem_2487 r hr continuous_matrix_eq n form_nonneg_of_mem hn
  obtain ⟨hΔ, stable_subspace_of_commuting_span, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction with ha
  have hE : weierstrass_coefficient_condition_1 W a := h_mem_2554 W hΔ stable_subspace_of_commuting_span
  have hR : admissible_coefficients a := hCoeff W a hE
  obtain ⟨c, hc1, h_loc_19548, h_loc_21733⟩ := hC₁ W L M f a hΔ hL hM hE hf
  obtain ⟨l, mul_map_div_of_fixed, h_le_912, h_loc_11375⟩ := hC₂ M hM
  have hNM : weierstrass_conductor_1 W ∣ M := h_arg_10203 W M f a hΔ hE hf
  have h_loc_24547 : ¬ (l : ℤ) ∣ W.Δ := fun h => h_le_912 (dvd_trans (prime_dvd_conductor_of_dvd_discriminant mul_map_div_of_fixed hΔ h) hNM)
  obtain ⟨γ, hγ, h_loc_11626⟩ := h_loc_16063 W M l f a G hM hE hf hG mul_map_div_of_fixed h_le_912 h_loc_24547
  obtain ⟨h_lt_269, h_le_5982⟩ := hasse_card_bounds mul_map_div_of_fixed.two_le ((h_arg_5855 W l mul_map_div_of_fixed).1 h_loc_24547)
  set t : ℤ := (l : ℤ) + 1 - frobenius_trace W l with ht
  have hmem := h_loc_21733 γ hγ I
  rw [← h_loc_11626] at hmem
  have h_loc_17422 : (((c : ℝ) * t * r * Ω : ℝ) : ℂ) ∈ L.lattice := by
    convert hmem using 1
    rw [hr]
    push_cast
    ring
  obtain ⟨k, hk⟩ := (h_mem_2487 _).mp h_loc_17422
  have h_ne_zero_348 : Ω ≠ 0 := by
    rintro rfl
    apply continuous_matrix_eq
    rw [hr]
    simp
  have hr0 : r ≠ 0 := by
    rintro rfl
    apply continuous_matrix_eq
    rw [hr]
    simp
  have h_loc_23798 : (c : ℝ) * t * r = k := mul_right_cancel₀ h_ne_zero_348 (by rw [hk])
  set m : ℕ := c * t.toNat with hm
  have hmt : (m : ℤ) = c * t := by
    rw [hm]
    push_cast
    rw [Int.toNat_of_nonneg h_lt_269.le]
  have h_loc_23855 : (m : ℝ) = c * t := by exact_mod_cast hmt
  have hm0 : m ≠ 0 := by
    rw [hm]
    exact Nat.mul_ne_zero (by omega) (by omega)
  have h_le_6249 : (m : ℚ) * r = k := by
    have : ((m : ℚ) : ℝ) * (r : ℝ) = ((k : ℚ) : ℝ) := by
      push_cast
      rw [h_loc_23855]
      exact h_loc_23798
    exact_mod_cast this
  have hdvd := dvd_nat_abs_of_padic_bounds form_nonneg_of_mem hm0 hr0 h_le_6249 hn
  have matrix_comparison_of_local_data : k ≠ 0 := by
    rintro rfl
    have : (m : ℚ) * r ≠ 0 := mul_ne_zero (by exact_mod_cast hm0) hr0
    exact this (by rw [h_le_6249]; simp)
  have hnk : (n : ℝ) ≤ |(k : ℝ)| := by
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr matrix_comparison_of_local_data) hdvd
    have h2 : (n : ℤ) ≤ |k| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    exact_mod_cast h2
  have h_le_7775 : ‖G 1‖ = |(r : ℝ)| * |Ω| := by
    rw [hr, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have h_loc_11690 : 0 < |Ω| := abs_pos.mpr h_ne_zero_348
  have projection_app_unit : (n : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := by
    have global_bound_of_local_estimates_1 : |(k : ℝ)| = m * |(r : ℝ)| := by
      rw [← h_loc_23798, ← h_loc_23855, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h_loc_19910 : |Ω| ≠ 0 := h_loc_11690.ne'
    have heq : (m : ℝ) * ‖G 1‖ * |Ω|⁻¹ = |(k : ℝ)| := by
      rw [h_le_7775, global_bound_of_local_estimates_1]
      field_simp
    rw [heq]
    exact hnk
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have first_period_eq : (0 : ℝ) < M := by linarith
  have hX : 0 < log (2 * (M : ℝ)) := log_pos (by linarith)
  have h_le_75 : 0 ≤ max C₁ 0 := le_max_right _ _
  have h_le_8250 : 0 ≤ max C₂ 0 := le_max_right _ _
  have h_le_3384 : 0 ≤ max C₃ 0 := le_max_right _ _
  have hmb : (m : ℝ) ≤
      3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    have height_affine_pair_le : (t : ℝ) ≤ 3 * l := by exact_mod_cast h_le_5982
    have h_loc_13473 : (c : ℝ) ≤ max C₁ 0 * log (2 * M) :=
      h_loc_19548.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX.le)
    have h_loc_20232 : (l : ℝ) ≤ max C₂ 0 * log (2 * M) :=
      h_loc_11375.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX.le)
    have nonvanishing_on_closed_ball_of_frequently : (c : ℝ) * l ≤ (max C₁ 0 * log (2 * M)) * (max C₂ 0 * log (2 * M)) :=
      mul_le_mul h_loc_13473 h_loc_20232 (Nat.cast_nonneg _) (mul_nonneg h_le_75 hX.le)
    have exh_100 := log_sq_le_rpow_1 hM1 hδ
    rw [h_loc_23855]
    calc (c : ℝ) * t ≤ c * (3 * l) := mul_le_mul_of_nonneg_left height_affine_pair_le (Nat.cast_nonneg _)
      _ = 3 * (c * l) := by ring
      _ ≤ 3 * ((max C₁ 0 * log (2 * M)) * (max C₂ 0 * log (2 * M))) := by linarith
      _ = 3 * max C₁ 0 * max C₂ 0 * log (2 * M) ^ 2 := by ring
      _ ≤ 3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left exh_100 (by positivity)
  have h_loc_1919 : ‖G 1‖ ≤ max C₃ 0 * (M : ℝ) ^ (θ + δ / 4) := by
    have := h_loc_13037 M f a G θ hM hf hE.2.1 hR hG hθ
    rw [iteratedDeriv_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (rpow_nonneg first_period_eq.le _))
  have hN1 : (1 : ℝ) ≤ weierstrass_conductor_1 W := by
    have := Nat.pos_of_dvd_of_pos hNM hM
    exact_mod_cast this
  have lie_103 : (0 : ℝ) < weierstrass_conductor_1 W := by linarith
  have h_le_8618 : |Ω|⁻¹ ≤ (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ / 4) / c₄ := by
    have h_loc_3002 : (Ω : ℂ) ∈ L.lattice := (h_mem_2487 Ω).mpr ⟨1, by simp⟩
    have h1 := (h_loc_13704 W hΔ stable_subspace_of_commuting_span).2 L hL (Ω : ℂ) h_loc_3002 (Complex.ofReal_ne_zero.mpr h_ne_zero_348)
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    have h4 : 0 < c₄ * (weierstrass_conductor_1 W : ℝ) ^ (-(1 / 2 + δ / 4)) := by positivity
    calc |Ω|⁻¹ ≤ (c₄ * (weierstrass_conductor_1 W : ℝ) ^ (-(1 / 2 + δ / 4)))⁻¹ := inv_anti₀ h4 h1
      _ = (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ / 4) / c₄ := by
        rw [rpow_neg lie_103.le]
        field_simp
  have ten_101 : (M : ℝ) ^ (θ + 3 * δ / 4) = (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (θ + δ / 4) := by
    rw [← rpow_add first_period_eq]
    congr 1
    ring
  have hK0 : 0 ≤ 3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2) * max C₃ 0 / c₄ := by
    positivity
  have h_lt_359 : (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ / 4) ≤ (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ) :=
    rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hMp : (M : ℝ) ^ (θ + 3 * δ / 4) ≤ (M : ℝ) ^ (θ + δ) :=
    rpow_le_rpow_of_exponent_le hM1 (by linarith)
  calc (n : ℝ) ≤ m * ‖G 1‖ * |Ω|⁻¹ := projection_app_unit
    _ ≤ (3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2 * (M : ℝ) ^ (δ / 2))) *
          (max C₃ 0 * (M : ℝ) ^ (θ + δ / 4)) *
            ((weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ / 4) / c₄) := by
        apply mul_le_mul (mul_le_mul hmb h_loc_1919 (norm_nonneg _) (le_trans (Nat.cast_nonneg _) hmb))
          h_le_8618 (inv_nonneg.mpr h_loc_11690.le)
        exact mul_nonneg (le_trans (Nat.cast_nonneg _) hmb) (le_trans (norm_nonneg _) h_loc_1919)
    _ = 3 * max C₁ 0 * max C₂ 0 * (16 * 2 ^ (δ / 2) / δ ^ 2) * max C₃ 0 / c₄ *
          (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ / 4) * (M : ℝ) ^ (θ + 3 * δ / 4) := by
        rw [ten_101]
        ring
    _ ≤ K * (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) :=
        mul_le_mul (mul_le_mul hK h_lt_359 (rpow_nonneg lie_103.le _) (hK0.trans hK)) hMp
          (rpow_nonneg first_period_eq.le _) (mul_nonneg (hK0.trans hK) (rpow_nonneg lie_103.le _))

theorem weierstrass_linear_independence_holds : weierstrass_independence_condition_2 := by
  intro h_mem_2554 hCoeff h_arg_5855 h_arg_10203 h_arg_9889 h_loc_16063 h_loc_5159 h_arg_4630 h_loc_3734 h_loc_18763 h_loc_21809 h_loc_1609 r k δ hδ
  obtain ⟨K₁, hK₁⟩ :=
    eventual_period_bound_of_independence h_mem_2554 hCoeff h_arg_10203 h_arg_4630 h_loc_3734 h_loc_18763 h_loc_21809 h_loc_1609 r k δ hδ
  obtain ⟨K₂, hK₂⟩ :=
    eventual_period_bound_of_szpiro h_mem_2554 hCoeff h_arg_5855 h_arg_10203 h_arg_9889 h_loc_16063 h_loc_5159 h_arg_4630 h_loc_3734 δ hδ
  refine ⟨max 1 (max K₁ K₂), le_max_left _ _, ?_⟩
  intro W L M f G θ B h_mem_328 hG hθ hB
  have hle₁ : K₁ ≤ max 1 (max K₁ K₂) := (le_max_left _ _).trans (le_max_right _ _)
  have hle₂ : K₂ ≤ max 1 (max K₁ K₂) := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨fun P hP => ?_, fun continuous_matrix_eq => ?_⟩
  · rw [hB]
    exact hK₁ _ hle₁ W L M f G θ h_mem_328 hG hθ P hP
  · obtain ⟨Ω, h_mem_2487⟩ := real_lattice_is_cyclic L
    refine ⟨Ω, h_mem_2487, fun s hs n hn wed_100 => ?_⟩
    rw [hB]
    exact hK₂ _ hle₂ W L M f G θ h_mem_328 hG hθ Ω h_mem_2487 s hs continuous_matrix_eq n hn wed_100

end Corollaries_1
