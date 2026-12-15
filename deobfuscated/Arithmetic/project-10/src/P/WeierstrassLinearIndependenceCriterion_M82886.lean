module
public import P.LinearIndependenceBound_M54080

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

private theorem log_curve_height_ge_one (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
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

private theorem conductor_le_of_torsion_bound (W : WeierstrassCurve ℚ) {A B : ℤ}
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

private lemma log_sq_le_rpow_1 {M : ℝ} (hM : 1 ≤ M) (n : ℕ) {δ : ℝ}
    (hδ : δ = 1 / ((n : ℝ) + 1)) :
    log (2 * M) ^ 2 ≤ 32 * ((n : ℝ) + 1) ^ 2 * M ^ (δ / 2) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have prime_bound_le : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ, div_le_one (by linarith)]; exact hn1
  have hX : 0 ≤ log (2 * M) := log_nonneg (by linarith)
  have h := log_le_rpow_div (x := 2 * M) (ε := δ / 4) (by linarith) (by positivity)
  have he : δ / 4 * ((2 : ℕ) : ℝ) = δ / 2 := by push_cast; ring
  have hsq : ((2 * M) ^ (δ / 4)) ^ 2 = 2 ^ (δ / 2) * M ^ (δ / 2) := by
    rw [← rpow_natCast, ← rpow_mul (by linarith), he, mul_rpow (by norm_num) (by linarith)]
  have h2 : (2 : ℝ) ^ (δ / 2) ≤ 2 := by
    calc (2 : ℝ) ^ (δ / 2) ≤ 2 ^ (1 : ℝ) :=
          rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 2 := rpow_one 2
  have hinv : 16 / δ ^ 2 = 16 * ((n : ℝ) + 1) ^ 2 := by
    rw [hδ]
    field_simp
  calc log (2 * M) ^ 2 ≤ ((2 * M) ^ (δ / 4) / (δ / 4)) ^ 2 := pow_le_pow_left₀ hX h 2
    _ = 16 / δ ^ 2 * ((2 * M) ^ (δ / 4)) ^ 2 := by field_simp; ring
    _ = 16 * ((n : ℝ) + 1) ^ 2 * (2 ^ (δ / 2) * M ^ (δ / 2)) := by rw [hsq, hinv]
    _ ≤ 16 * ((n : ℝ) + 1) ^ 2 * (2 * M ^ (δ / 2)) := by gcongr
    _ = 32 * ((n : ℝ) + 1) ^ 2 * M ^ (δ / 2) := by ring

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
private lemma eventual_period_bound_of_independence {C : ℕ → ℕ → ℕ} {P R : ℕ → ℕ} {s t : ℕ} (h_mem_2554 : weierstrass_analytic_condition)
    (hCoeff : admissible_weierstrass_coefficients) (h_arg_10203 : weierstrass_analytic_condition_2) (h_arg_4630 : uniform_weierstrass_bound C)
    (h_loc_3734 : szpiro_index_bound_condition P) (h_loc_18763 : uniform_independence_bound_2 s) (h_loc_21809 : weierstrass_level_condition_1 t)
    (h_loc_1609 : indexed_independence_bound R) (r k n : ℕ) {δ : ℝ} (hδ : δ = 1 / ((n : ℝ) + 1)) (K : ℝ)
    (hK : (quadratic_scale_independence_bound C P R t r k n : ℝ) ≤ K) (W : WeierstrassCurve ℤ) (L : PeriodPair)
    (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ) (θ : ℝ) (h_mem_328 : cusp_form_matches_curve W L f)
    (hG : l_series_condition_1 (W.baseChange ℚ).LFunction G) (hθ : BoundedAdjointLattice f G θ)
    (Q : Fin k → (W.baseChange ℚ).toAffine.Point) (hQ : LinearIndependent ℤ Q) :
    ‖iteratedDeriv r G 1‖ * (weierstrass_conductor (W.baseChange ℚ) : ℝ) ^ 2 ≤
      K * (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) *
        real_curve_invariant (W.map (Int.castRingHom ℝ)) * point_family_regulator (W.baseChange ℚ) Q := by
  obtain ⟨hΔ, stable_subspace_of_commuting_span, -, hM, hf⟩ := h_mem_328
  have hE := h_mem_2554 W hΔ stable_subspace_of_commuting_span
  have hidx : 1 / (((2 * n + 1 : ℕ) : ℝ) + 1) = δ / 2 := by
    rw [hδ]
    push_cast
    field_simp
    ring
  have h_loc_24000 := h_arg_4630 r (2 * n + 1) M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hθ
  rw [hidx] at h_loc_24000
  have hdvd := h_arg_10203 W M f _ hΔ hE hf
  obtain ⟨A, B, e, hdisc, -, -, -⟩ := h_loc_18763 W hΔ stable_subspace_of_commuting_span
  have hT : weierstrass_conductor (W.baseChange ℚ) ≤ t := conductor_le_of_torsion_bound _ e t (h_loc_21809 A B hdisc)
  have h_mem_2487 := (h_loc_3734 (2 * n + 1) W hΔ stable_subspace_of_commuting_span).1
  rw [hidx] at h_mem_2487
  have hR := h_loc_1609 k W hΔ stable_subspace_of_commuting_span Q hQ
  have exh_100 := log_curve_height_ge_one W hΔ
  have prime_bound_le : 0 < δ := by
    rw [hδ]
    positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN1 : (1 : ℝ) ≤ weierstrass_conductor_1 W := by exact_mod_cast Nat.pos_of_dvd_of_pos hdvd hM
  have h_le_1119 : (0 : ℝ) < weierstrass_conductor_1 W := by linarith
  set Ω := real_curve_invariant (W.map (Int.castRingHom ℝ))
  set ρ := point_family_regulator (W.baseChange ℚ) Q
  set N := (weierstrass_conductor_1 W : ℝ)
  have h_loc_8405 : 1 ≤ (R k : ℝ) * ρ := le_trans (one_le_pow₀ exh_100) hR
  have h_loc_22196 : 1 ≤ (P (2 * n + 1) : ℝ) * (N ^ (1 / 2 + δ) * Ω) := by
    have hsplit : N ^ (1 / 2 + δ) * N ^ (-(1 / 2 + δ / 2)) = N ^ (δ / 2) := by
      rw [← rpow_add h_le_1119]
      congr 1
      ring
    have h1 : (1 : ℝ) ≤ N ^ (δ / 2) := one_le_rpow hN1 (by linarith)
    calc (1 : ℝ) ≤ N ^ (1 / 2 + δ) * N ^ (-(1 / 2 + δ / 2)) := by rw [hsplit]; exact h1
      _ ≤ N ^ (1 / 2 + δ) * ((P (2 * n + 1) : ℝ) * Ω) :=
          mul_le_mul_of_nonneg_left h_mem_2487 (rpow_nonneg h_le_1119.le _)
      _ = _ := by ring
  have hX : 0 < N ^ (1 / 2 + δ) * Ω := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (P (2 * n + 1))) hc
    linarith
  have hρ : 0 < ρ := by
    by_contra hc
    rw [not_lt] at hc
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (R k)) hc
    linarith
  have hMp : 0 ≤ (M : ℝ) ^ (θ + δ) := rpow_nonneg (by linarith) _
  have h1 : ‖iteratedDeriv r G 1‖ ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ) :=
    h_loc_24000.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hM1 (by linarith))
      (Nat.cast_nonneg _))
  have h2 : (weierstrass_conductor (W.baseChange ℚ) : ℝ) ^ 2 ≤ (t : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hT) 2
  have hY : 0 ≤ N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ := by
    have h : N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ =
        N ^ (1 / 2 + δ) * Ω * ρ * (M : ℝ) ^ (θ + δ) := by ring
    rw [h]
    exact mul_nonneg (mul_nonneg hX.le hρ.le) hMp
  calc ‖iteratedDeriv r G 1‖ * (weierstrass_conductor (W.baseChange ℚ) : ℝ) ^ 2
      ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ) * (t : ℝ) ^ 2 :=
        mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hMp)
    _ ≤ (C r (2 * n + 1) : ℝ) * (M : ℝ) ^ (θ + δ) * (t : ℝ) ^ 2 *
          (((P (2 * n + 1) : ℝ) * (N ^ (1 / 2 + δ) * Ω)) * ((R k : ℝ) * ρ)) :=
        le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h_loc_22196 h_loc_8405)
    _ = (quadratic_scale_independence_bound C P R t r k n : ℝ) *
          (N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ) := by
        unfold quadratic_scale_independence_bound
        push_cast
        ring
    _ ≤ K * (N ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) * Ω * ρ) := mul_le_mul_of_nonneg_right hK hY
    _ = _ := by ring

private lemma eventual_period_bound_of_szpiro {m l : ℕ} {C : ℕ → ℕ → ℕ} {P : ℕ → ℕ} (h_mem_2554 : weierstrass_analytic_condition)
    (hCoeff : admissible_weierstrass_coefficients) (h_arg_5855 : weierstrass_analytic_condition_1) (h_arg_10203 : weierstrass_analytic_condition_2)
    (h_arg_9889 : uniform_curve_bound_condition m) (h_loc_16063 : weierstrass_lseries_condition) (h_loc_5159 : uniform_constant_condition_1 l)
    (h_arg_4630 : uniform_weierstrass_bound C) (h_loc_3734 : szpiro_index_bound_condition P) (n : ℕ) {δ : ℝ}
    (hδ : δ = 1 / ((n : ℝ) + 1)) (K : ℝ) (hK : (linear_independence_bound m l C P n : ℝ) ≤ K)
    (W : WeierstrassCurve ℤ) (L : PeriodPair) (M : ℕ) (f : CuspForm (Gamma0 M) 2) (G : ℂ → ℂ)
    (θ : ℝ) (hW : cusp_form_matches_curve W L f) (hG : l_series_condition_1 (W.baseChange ℚ).LFunction G)
    (hθ : BoundedAdjointLattice f G θ) (Ω : ℝ) (h_mem_2487 : ∀ x : ℝ, (x : ℂ) ∈ L.lattice ↔ ∃ j : ℤ, x = j * Ω)
    (r : ℚ) (hr : G 1 = r * Ω) (continuous_matrix_eq : G 1 ≠ 0) (q : ℕ) (tan_101 : q ≠ 0)
    (hq : ∀ p : ℕ, p.Prime → p ∣ q → (padicValNat p q : ℤ) ≤ padicValRat p r) :
    (q : ℝ) ≤ K * (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) := by
  obtain ⟨hΔ, stable_subspace_of_commuting_span, hL, hM, hf⟩ := hW
  set a : ℕ → ℤ := ⇑(W.baseChange ℚ).LFunction
  have hE : weierstrass_coefficient_condition_1 W a := h_mem_2554 W hΔ stable_subspace_of_commuting_span
  have hR : admissible_coefficients a := hCoeff W a hE
  obtain ⟨c, hc1, h_loc_19548, h_loc_21733⟩ := h_arg_9889 W L M f a hΔ hL hM hE hf
  obtain ⟨p₀, mul_map_div_of_fixed, h_le_912, h_loc_11375⟩ := h_loc_5159 M hM
  have hNM : weierstrass_conductor_1 W ∣ M := h_arg_10203 W M f a hΔ hE hf
  have h_loc_24547 : ¬ (p₀ : ℤ) ∣ W.Δ := fun h =>
    h_le_912 (dvd_trans (prime_dvd_conductor_of_dvd_discriminant mul_map_div_of_fixed hΔ h) hNM)
  obtain ⟨γ, hγ, h_loc_11626⟩ := h_loc_16063 W M p₀ f a G hM hE hf hG mul_map_div_of_fixed h_le_912 h_loc_24547
  obtain ⟨h_lt_269, h_le_5982⟩ := hasse_card_bounds mul_map_div_of_fixed.two_le ((h_arg_5855 W p₀ mul_map_div_of_fixed).1 h_loc_24547)
  set t : ℤ := (p₀ : ℤ) + 1 - frobenius_trace W p₀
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
  set u : ℕ := c * t.toNat with hu
  have hut : (u : ℤ) = c * t := by
    rw [hu]
    push_cast
    rw [Int.toNat_of_nonneg h_lt_269.le]
  have h_mem_55 : (u : ℝ) = c * t := by exact_mod_cast hut
  have hu0 : u ≠ 0 := by
    rw [hu]
    exact Nat.mul_ne_zero (by omega) (by omega)
  have h_le_6249 : (u : ℚ) * r = k := by
    have : ((u : ℚ) : ℝ) * (r : ℝ) = ((k : ℚ) : ℝ) := by
      push_cast
      rw [h_mem_55]
      exact h_loc_23798
    exact_mod_cast this
  have hdvd := dvd_nat_abs_of_padic_bounds tan_101 hu0 hr0 h_le_6249 hq
  have matrix_comparison_of_local_data : k ≠ 0 := by
    rintro rfl
    have : (u : ℚ) * r ≠ 0 := mul_ne_zero (by exact_mod_cast hu0) hr0
    exact this (by rw [h_le_6249]; simp)
  have h_ne_zero_1187 : (q : ℝ) ≤ |(k : ℝ)| := by
    have h1 := Nat.le_of_dvd (Int.natAbs_pos.mpr matrix_comparison_of_local_data) hdvd
    have h2 : (q : ℤ) ≤ |k| := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    exact_mod_cast h2
  have h_le_7775 : ‖G 1‖ = |(r : ℝ)| * |Ω| := by
    rw [hr, norm_mul, ← Complex.ofReal_ratCast, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
  have h_loc_11690 : 0 < |Ω| := abs_pos.mpr h_ne_zero_348
  have h_le_2893 : (q : ℝ) ≤ u * ‖G 1‖ * |Ω|⁻¹ := by
    have hku : |(k : ℝ)| = u * |(r : ℝ)| := by
      rw [← h_loc_23798, ← h_mem_55, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have h_loc_19910 : |Ω| ≠ 0 := h_loc_11690.ne'
    have heq : (u : ℝ) * ‖G 1‖ * |Ω|⁻¹ = |(k : ℝ)| := by
      rw [h_le_7775, hku]
      field_simp
    rw [heq]
    exact h_ne_zero_1187
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have first_period_eq : (0 : ℝ) < M := by linarith
  have hX : 0 < log (2 * (M : ℝ)) := log_pos (by linarith)
  have prime_bound_le : 0 < δ := by
    rw [hδ]
    positivity
  have hidx : 1 / (((4 * n + 3 : ℕ) : ℝ) + 1) = δ / 4 := by
    rw [hδ]
    push_cast
    field_simp
    ring
  have valuation_polynomial_data : (u : ℝ) ≤ 3 * m * l * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) := by
    have height_affine_pair_le : (t : ℝ) ≤ 3 * p₀ := by exact_mod_cast h_le_5982
    have nonvanishing_on_closed_ball_of_frequently : (c : ℝ) * p₀ ≤ (m * log (2 * M)) * (l * log (2 * M)) :=
      mul_le_mul h_loc_19548 h_loc_11375 (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hX.le)
    have exh_100 := log_sq_le_rpow_1 hM1 n hδ
    rw [h_mem_55]
    calc (c : ℝ) * t ≤ c * (3 * p₀) := mul_le_mul_of_nonneg_left height_affine_pair_le (Nat.cast_nonneg _)
      _ = 3 * (c * p₀) := by ring
      _ ≤ 3 * ((m * log (2 * M)) * (l * log (2 * M))) := by linarith
      _ = 3 * m * l * log (2 * M) ^ 2 := by ring
      _ ≤ 3 * m * l * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2)) :=
          mul_le_mul_of_nonneg_left exh_100 (by positivity)
  have h_loc_1919 : ‖G 1‖ ≤ (C 0 (4 * n + 3) : ℝ) * (M : ℝ) ^ (θ + δ / 4) := by
    have := h_arg_4630 0 (4 * n + 3) M f a G θ hM hf hE.2.1 hR hG hθ
    rw [iteratedDeriv_zero, hidx] at this
    exact this
  have hN1 : (1 : ℝ) ≤ weierstrass_conductor_1 W := by
    have := Nat.pos_of_dvd_of_pos hNM hM
    exact_mod_cast this
  have lie_103 : (0 : ℝ) < weierstrass_conductor_1 W := by linarith
  have h_le_8618 : |Ω|⁻¹ ≤ (P (4 * n + 3) : ℝ) * (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ / 4) := by
    have h_loc_3002 : (Ω : ℂ) ∈ L.lattice := (h_mem_2487 Ω).mpr ⟨1, by simp⟩
    have h1 := (h_loc_3734 (4 * n + 3) W hΔ stable_subspace_of_commuting_span).2 L hL (Ω : ℂ) h_loc_3002 (Complex.ofReal_ne_zero.mpr h_ne_zero_348)
    rw [hidx, Complex.norm_real, Real.norm_eq_abs] at h1
    have bounded_field_representation_one : 1 ≤ (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ / 4) * ((P (4 * n + 3) : ℝ) * |Ω|) := by
      have h2 : (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ / 4) *
          (weierstrass_conductor_1 W : ℝ) ^ (-(1 / 2 + δ / 4)) = 1 := by
        rw [← rpow_add lie_103]
        simp
      calc (1 : ℝ) = (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ / 4) *
            (weierstrass_conductor_1 W : ℝ) ^ (-(1 / 2 + δ / 4)) := h2.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (rpow_nonneg lie_103.le _)
    calc |Ω|⁻¹ = |Ω|⁻¹ * 1 := (mul_one _).symm
      _ ≤ |Ω|⁻¹ * ((weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ / 4) * ((P (4 * n + 3) : ℝ) * |Ω|)) :=
          mul_le_mul_of_nonneg_left bounded_field_representation_one (inv_nonneg.mpr h_loc_11690.le)
      _ = (P (4 * n + 3) : ℝ) * (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ / 4) := by
          field_simp
  have ten_101 : (M : ℝ) ^ (θ + 3 * δ / 4) = (M : ℝ) ^ (δ / 2) * (M : ℝ) ^ (θ + δ / 4) := by
    rw [← rpow_add first_period_eq]
    congr 1
    ring
  have hK0 : 0 ≤ (linear_independence_bound m l C P n : ℝ) := Nat.cast_nonneg _
  have h_lt_359 : (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ / 4) ≤ (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ) :=
    rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hMp : (M : ℝ) ^ (θ + 3 * δ / 4) ≤ (M : ℝ) ^ (θ + δ) :=
    rpow_le_rpow_of_exponent_le hM1 (by linarith)
  calc (q : ℝ) ≤ u * ‖G 1‖ * |Ω|⁻¹ := h_le_2893
    _ ≤ (3 * m * l * (32 * ((n : ℝ) + 1) ^ 2 * (M : ℝ) ^ (δ / 2))) *
          ((C 0 (4 * n + 3) : ℝ) * (M : ℝ) ^ (θ + δ / 4)) *
            ((P (4 * n + 3) : ℝ) * (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ / 4)) := by
        apply mul_le_mul (mul_le_mul valuation_polynomial_data h_loc_1919 (norm_nonneg _) (le_trans (Nat.cast_nonneg _) valuation_polynomial_data))
          h_le_8618 (inv_nonneg.mpr h_loc_11690.le)
        exact mul_nonneg (le_trans (Nat.cast_nonneg _) valuation_polynomial_data) (le_trans (norm_nonneg _) h_loc_1919)
    _ = (linear_independence_bound m l C P n : ℝ) * (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ / 4) *
          (M : ℝ) ^ (θ + 3 * δ / 4) := by
        rw [ten_101]
        unfold linear_independence_bound
        push_cast
        ring
    _ ≤ K * (weierstrass_conductor_1 W : ℝ) ^ (1 / 2 + δ) * (M : ℝ) ^ (θ + δ) :=
        mul_le_mul (mul_le_mul hK h_lt_359 (rpow_nonneg lie_103.le _) (hK0.trans hK)) hMp
          (rpow_nonneg first_period_eq.le _) (mul_nonneg (hK0.trans hK) (rpow_nonneg lie_103.le _))

theorem weierstrass_linear_independence_criterion : uniform_independence_condition_2 := by
  intro m l C P R s t h_mem_2554 hCoeff h_arg_5855 h_arg_10203 h_arg_9889 h_loc_16063 h_loc_5159 h_arg_4630 h_loc_3734 h_loc_18763 h_loc_21809 h_loc_1609
    r k n W L M f G θ B h_mem_328 hG hθ hB
  have hA : (quadratic_scale_independence_bound C P R t r k n : ℝ) ≤ (linear_independence_bound_4 m l C P R t r k n : ℝ) := by
    have h : quadratic_scale_independence_bound C P R t r k n ≤ linear_independence_bound_4 m l C P R t r k n := by
      unfold linear_independence_bound_4
      omega
    exact_mod_cast h
  have h_loc_20711 : (linear_independence_bound m l C P n : ℝ) ≤ (linear_independence_bound_4 m l C P R t r k n : ℝ) := by
    have h : linear_independence_bound m l C P n ≤ linear_independence_bound_4 m l C P R t r k n := by
      unfold linear_independence_bound_4
      omega
    exact_mod_cast h
  refine ⟨fun Q hQ => ?_, fun continuous_matrix_eq => ?_⟩
  · rw [hB]
    exact eventual_period_bound_of_independence h_mem_2554 hCoeff h_arg_10203 h_arg_4630 h_loc_3734 h_loc_18763 h_loc_21809 h_loc_1609 r k n rfl _ hA
      W L M f G θ h_mem_328 hG hθ Q hQ
  · obtain ⟨Ω, h_mem_2487⟩ := real_lattice_is_cyclic L
    refine ⟨Ω, h_mem_2487, fun q hq j hj wed_100 => ?_⟩
    rw [hB]
    exact eventual_period_bound_of_szpiro h_mem_2554 hCoeff h_arg_5855 h_arg_10203 h_arg_9889 h_loc_16063 h_loc_5159 h_arg_4630 h_loc_3734 n rfl _ h_loc_20711
      W L M f G θ h_mem_328 hG hθ Ω h_mem_2487 q hq continuous_matrix_eq j hj wed_100

end Corollaries_1
