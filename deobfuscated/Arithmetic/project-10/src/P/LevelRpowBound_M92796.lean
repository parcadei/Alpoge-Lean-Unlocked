module
public import P.ArithmeticComparisonCondition_M18146

@[expose] public section

namespace Corollaries_1

open Real UpperHalfPlane CongruenceSubgroup

private theorem real_period_lattice_cyclic (Λ : PeriodPair) :
    ∃ Ω : ℝ, ∀ x : ℝ, (x : ℂ) ∈ Λ.lattice ↔ ∃ n : ℤ, x = n * Ω := by
  let S : AddSubgroup ℝ := Λ.lattice.toAddSubgroup.comap Complex.ofRealHom.toAddMonoidHom
  have hS : ∀ x : ℝ, x ∈ S ↔ (x : ℂ) ∈ Λ.lattice := fun x => Iff.rfl
  have hdisc : DiscreteTopology S := by
    let e : S → Λ.lattice := fun x => ⟨((x : ℝ) : ℂ), (hS x).1 x.2⟩
    have hc : Continuous e :=
      (Complex.continuous_ofReal.comp continuous_subtype_val).subtype_mk _
    have hi : Function.Injective e := by
      intro x y h
      exact Subtype.ext (Complex.ofReal_injective (congrArg Subtype.val h))
    exact DiscreteTopology.of_continuous_injective hc hi
  have hcyc : IsAddCyclic S := AddSubgroup.discrete_iff_addCyclic.mpr hdisc
  obtain ⟨g, hg⟩ := hcyc.exists_generator
  refine ⟨(g : ℝ), fun x => ?_⟩
  rw [← hS]
  constructor
  · intro hx
    obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp (hg ⟨x, hx⟩)
    refine ⟨n, ?_⟩
    have h := congrArg Subtype.val hn
    simp only [AddSubgroup.coe_zsmul] at h
    rw [← h, zsmul_eq_mul]
  · rintro ⟨n, rfl⟩
    rw [← zsmul_eq_mul]
    exact S.zsmul_mem g.2 n

private theorem eq_on_half_plane_of_agree {L G : ℂ → ℂ} {σ : ℝ} (hσ : σ < 2)
    (hL : DifferentiableOn ℂ L {s : ℂ | σ < s.re}) (hG : Differentiable ℂ G)
    (h : ∀ s : ℂ, 2 < s.re → L s = G s) : ∀ s : ℂ, σ < s.re → L s = G s := by
  have hU : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have h_le_3234 := hL.analyticOnNhd hU
  have h_le_2568 : AnalyticOnNhd ℂ G {s : ℂ | σ < s.re} := fun s _ => hG.analyticAt s
  have hpre : IsPreconnected {s : ℂ | σ < s.re} := (convex_halfSpace_re_gt σ).isPreconnected
  have h3 : (3 : ℂ) ∈ {s : ℂ | σ < s.re} := by
    change σ < (3 : ℂ).re
    norm_num
    linarith
  have exi_115 : L =ᶠ[nhds (3 : ℂ)] G := by
    have hmem : {s : ℂ | (2 : ℝ) < s.re} ∈ nhds (3 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [hmem] with s hs
    exact h s hs
  intro s hs
  exact h_le_3234.eqOn_of_preconnected_of_eventuallyEq h_le_2568 hpre h3 exi_115 hs

open scoped Classical in
private theorem weierstrass_conductor_eq_prime_product (W : WeierstrassCurve ℤ) :
    weierstrass_conductor_1 W = ∏ p ∈ W.Δ.natAbs.primeFactors, if (p : ℤ) ∣ W.c₄ then p ^ 2 else p := by
  unfold weierstrass_conductor_1 integer_pair_size
  exact Finset.prod_congr rfl fun p _ => by split_ifs <;> rfl

private theorem one_le_weierstrass_conductor (W : WeierstrassCurve ℤ) : 1 ≤ weierstrass_conductor_1 W := by
  unfold weierstrass_conductor_1 integer_pair_size
  change 0 < _
  refine Finset.prod_pos fun p hp => ?_
  have := Nat.pos_of_mem_primeFactors hp
  split_ifs <;> positivity

private theorem log_scale_lt_twelve : Real.log 110592 < 12 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have he : Real.exp 12 = Real.exp 1 ^ 12 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he]
  calc (110592 : ℝ) < 2.7182818283 ^ 12 := by norm_num
    _ ≤ Real.exp 1 ^ 12 :=
        pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2.7182818283) Real.exp_one_gt_d9.le 12

private theorem log_bound_of_le_constant_mul {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (h : (M : ℝ) ≤ 110592 * N) :
    0 ≤ 1 + Real.log M ∧ 1 + Real.log M ≤ 13 + Real.log N := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : 0 ≤ Real.log M := Real.log_nonneg hM'
  refine ⟨by linarith, ?_⟩
  have h1 : Real.log M ≤ Real.log (110592 * N) := Real.log_le_log (by linarith) h
  rw [Real.log_mul (by norm_num) (by positivity)] at h1
  linarith [log_scale_lt_twelve]

private theorem nat_quarter_pow_scale_le {M N : ℕ} (h : (M : ℝ) ≤ 110592 * N) :
    (M : ℝ) ^ (1 / 4 : ℝ) ≤ 19 * (N : ℝ) ^ (1 / 4 : ℝ) := by
  calc (M : ℝ) ^ (1 / 4 : ℝ) ≤ (110592 * N : ℝ) ^ (1 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h (by norm_num)
    _ = (110592 : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 19 * (N : ℝ) ^ (1 / 4 : ℝ) := by
        gcongr
        calc (110592 : ℝ) ^ (1 / 4 : ℝ) ≤ ((19 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
          _ = 19 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
              norm_num

private theorem level_rpow_bound {M N : ℕ} (n : ℕ) (h : (M : ℝ) ≤ 110592 * N) :
    (M : ℝ) ^ (1 / (n + 1) : ℝ) ≤ 110592 * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by
  have he0 : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
  have he1 : (1 / (n + 1) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  calc (M : ℝ) ^ (1 / (n + 1) : ℝ) ≤ (110592 * N : ℝ) ^ (1 / (n + 1) : ℝ) :=
        Real.rpow_le_rpow (by positivity) h he0
    _ = (110592 : ℝ) ^ (1 / (n + 1) : ℝ) * (N : ℝ) ^ (1 / (n + 1) : ℝ) :=
        Real.mul_rpow (by norm_num) (by positivity)
    _ ≤ 110592 * (N : ℝ) ^ (1 / (n + 1) : ℝ) := by
        gcongr
        calc (110592 : ℝ) ^ (1 / (n + 1) : ℝ) ≤ (110592 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) he1
          _ = 110592 := Real.rpow_one _

private theorem quartic_weight_comparison {a b x y S : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hx0 : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x ≤ 19 * y) (hS : 0 ≤ S) :
    10 ^ 9 * a ^ 3 * (1 * 10 ^ 4 * 1 * x * a) * S ≤ 10 ^ 15 * b ^ 4 * y * S := by
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := ha0.trans hab
  have h1 : a ^ 4 * x ≤ b ^ 4 * (19 * y) := by gcongr
  have hP : 0 ≤ b ^ 4 * y * S := by positivity
  calc 10 ^ 9 * a ^ 3 * (1 * 10 ^ 4 * 1 * x * a) * S = 10 ^ 13 * (a ^ 4 * x) * S := by ring
    _ ≤ 10 ^ 13 * (b ^ 4 * (19 * y)) * S := by gcongr
    _ = 19 / 100 * (10 ^ 15 * b ^ 4 * y * S) := by ring
    _ ≤ 10 ^ 15 * b ^ 4 * y * S := by nlinarith

private theorem cubic_weight_comparison {C a b x y S : ℝ} (hC : 0 ≤ C) (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hx0 : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≤ 110592 * y) (hS : 0 ≤ S) :
    10 ^ 9 * a ^ 3 * (C * x) * S ≤ 10 ^ 15 * C * b ^ 3 * y * S := by
  have analytic_polynomial_condition_of_special_linear : 0 ≤ b := ha0.trans hab
  have hP : 0 ≤ C * b ^ 3 * y * S := by positivity
  calc 10 ^ 9 * a ^ 3 * (C * x) * S ≤ 10 ^ 9 * b ^ 3 * (C * (110592 * y)) * S := by gcongr
    _ = 110592 / 10 ^ 6 * (10 ^ 15 * C * b ^ 3 * y * S) := by ring
    _ ≤ 10 ^ 15 * C * b ^ 3 * y * S := by nlinarith

private theorem size_root_nonneg {ε K : ℝ} (hK : 1 ≤ K) (N : ℕ) : 0 ≤ sizeRoot_1 ε K N := by
  unfold sizeRoot_1
  have : 0 ≤ K * (36 * (N : ℝ)) ^ (1 + ε) := mul_nonneg (by linarith) (by positivity)
  positivity

private theorem period_bound_of_szpiro_and_abc (h_loc_20711 : period_ratio_numerator_bound) (h_le_5518 : weierstrass_uniformity) (backward_orbit_weight : weierstrass_height_condition_4)
    (h_loc_15089 : elliptic_series_condition_1) (h_loc_11706 : weierstrass_analytic_condition) {ε K : ℝ} (hε : 0 < ε) (h_le_8804 : ε < 1 / 5)
    (hK : 1 ≤ K) (h_loc_4785 : AbcStatement_1.NaturalInequalityAt_1 ε K) (W : WeierstrassCurve ℤ) (Λ : PeriodPair) (M : ℕ)
    (f : CuspForm (CongruenceSubgroup.Gamma0 M) 2) (w : ℤ) (σ : ℝ) (L : ℂ → ℂ) (hΔ : W.Δ ≠ 0)
    (stable_subspace_of_commuting_span : ∀ (C : WeierstrassCurve.VariableChange ℚ) (W' : WeierstrassCurve ℤ),
      W'.baseChange ℚ = C • W.baseChange ℚ → |W.Δ| ≤ |W'.Δ|)
    (hg₂ : Λ.g₂ = (W.c₄ : ℂ) / 12) (hg₃ : Λ.g₃ = (W.c₆ : ℂ) / 216) (hM : 1 ≤ M)
    (hq : ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n =
      (((W.baseChange ℚ).LFunction n : ℤ) : ℂ))
    (hw : w = 1 ∨ w = -1) (hf : ∀ τ τ' : UpperHalfPlane, (M : ℂ) * (τ : ℂ) * (τ' : ℂ) = -1 →
      f τ' = (w : ℂ) * (M : ℂ) * (τ : ℂ) ^ 2 * f τ)
    (hσ : σ < 1) (h_loc_13903 : DifferentiableOn ℂ L {s : ℂ | σ < s.re})
    (h_le_610 : ∀ s : ℂ, 3 / 2 < s.re → L s = (W.baseChange ℚ).LSeries s) (coefficient_norm_4 : L 1 ≠ 0) :
    ∃ G : ℂ → ℂ, (∀ s : ℂ, σ < s.re → L s = G s) ∧ cusp_form_condition f ∧
      (M : ℝ) ≤ 110592 * weierstrass_conductor_1 W ∧ ∀ B : ℝ, cusp_form_approximation f G 0 B →
        ∃ Ω : ℝ, (∀ x : ℝ, (x : ℂ) ∈ Λ.lattice ↔ ∃ n : ℤ, x = n * Ω) ∧ ∀ r : ℚ, L 1 = r * Ω →
          |(r.num : ℝ)| ≤ 10 ^ 9 * (1 + Real.log M) ^ 3 * B * sizeRoot_1 ε K (weierstrass_conductor_1 W) := by
  have hper : is_period_pair (W.map (Int.castRingHom ℂ)) Λ :=
    ⟨by rw [hg₂, WeierstrassCurve.map_c₄]; simp, by rw [hg₃, WeierstrassCurve.map_c₆]; simp⟩
  have h_mem_328 : cusp_form_matches_curve W Λ f := ⟨hΔ, stable_subspace_of_commuting_span, hper, hM, hq⟩
  have hfr : cusp_form_condition f := by
    rcases hw with rfl | rfl
    · exact ⟨1, by simpa using hf⟩
    · exact ⟨-1, by simpa using hf⟩
  have h_loc_4448 := h_loc_11706 W hΔ stable_subspace_of_commuting_span
  have h_loc_11777 := h_le_5518 M f _ hM hq (by rw [h_loc_4448.2.1]; norm_num) hfr
  have hdvd := backward_orbit_weight W _ M hΔ h_loc_4448 h_loc_11777
  have hN1 := one_le_weierstrass_conductor W
  have hMN : M ≤ 110592 * weierstrass_conductor_1 W :=
    Nat.le_of_dvd (by positivity) (by simpa using hdvd)
  obtain ⟨G, hG⟩ := (h_loc_15089 M f _ hM hq).1
  have h_loc_10339 : ∀ s : ℂ, σ < s.re → L s = G s := by
    refine eq_on_half_plane_of_agree (by linarith) h_loc_13903 hG.1 fun s hs => ?_
    rw [h_le_610 s (by linarith), hG.2 s hs]
    rfl
  refine ⟨G, h_loc_10339, hfr, by exact_mod_cast hMN, fun B hB => ?_⟩
  obtain ⟨Ω, h_mem_2487⟩ := real_period_lattice_cyclic Λ
  refine ⟨Ω, h_mem_2487, fun r hr => ?_⟩
  have h1 : L 1 = G 1 := h_loc_10339 1 (by simpa using hσ)
  rw [h1] at hr coefficient_norm_4
  exact h_loc_20711 ε K hε h_le_8804 hK h_loc_4785 W Λ M f G B h_mem_328 hG hB Ω h_mem_2487 r hr coefficient_norm_4

theorem weierstrass_l_series_condition_1 : arithmetic_comparison_condition_2 := by
  intro h_loc_20711 h_le_5518 backward_orbit_weight h_loc_15089 h_loc_11706 ε K hε h_le_8804 hK h_loc_4785
  refine ⟨?_, fun n => ?_⟩
  · intro W Λ M f w σ L hΔ stable_subspace_of_commuting_span hg₂ hg₃ hM hq hw hf hσ h_loc_13903 h_le_610 _ coefficient_norm_4
    obtain ⟨G, -, hfr, hMN, h_loc_3471⟩ := period_bound_of_szpiro_and_abc h_loc_20711 h_le_5518 backward_orbit_weight h_loc_15089 h_loc_11706 hε h_le_8804 hK h_loc_4785
      W Λ M f w σ L hΔ stable_subspace_of_commuting_span hg₂ hg₃ hM hq hw hf hσ h_loc_13903 h_le_610 coefficient_norm_4
    obtain ⟨Ω, h_mem_2487, noe_100⟩ := h_loc_3471 _ (Or.inl ⟨hfr, rfl⟩)
    refine ⟨Ω, h_mem_2487, fun r hr => (noe_100 r hr).trans ?_⟩
    rw [← weierstrass_conductor_eq_prime_product]
    obtain ⟨ha0, hab⟩ := log_bound_of_le_constant_mul hM (one_le_weierstrass_conductor W) hMN
    have hx := nat_quarter_pow_scale_le hMN
    have hS := size_root_nonneg (ε := ε) hK (weierstrass_conductor_1 W)
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, zero_add, pow_one]
    exact quartic_weight_comparison ha0 hab (by positivity) (by positivity) hx hS
  · intro W Λ M f w σ L hΔ stable_subspace_of_commuting_span hg₂ hg₃ hM hq hw hf hσ h_loc_13903 h_le_610 int_109 coefficient_norm_4
    obtain ⟨G, h_loc_10339, -, hMN, h_loc_3471⟩ := period_bound_of_szpiro_and_abc h_loc_20711 h_le_5518 backward_orbit_weight h_loc_15089 h_loc_11706 hε h_le_8804 hK h_loc_4785
      W Λ M f w σ L hΔ stable_subspace_of_commuting_span hg₂ hg₃ hM hq hw hf hσ h_loc_13903 h_le_610 coefficient_norm_4
    have h_loc_3456 : ∀ s : ℂ, 1 < s.re → G s ≠ 0 := fun s hs => by
      rw [← h_loc_10339 s (by linarith)]
      exact int_109 s hs
    obtain ⟨Ω, h_mem_2487, noe_100⟩ := h_loc_3471 _ (Or.inr ⟨h_loc_3456, n, rfl⟩)
    refine ⟨Ω, h_mem_2487, fun r hr => (noe_100 r hr).trans ?_⟩
    rw [← weierstrass_conductor_eq_prime_product]
    obtain ⟨ha0, hab⟩ := log_bound_of_le_constant_mul hM (one_le_weierstrass_conductor W) hMN
    have hx := level_rpow_bound n hMN
    have hS := size_root_nonneg (ε := ε) hK (weierstrass_conductor_1 W)
    exact cubic_weight_comparison (Nat.cast_nonneg _) ha0 hab (by positivity) (by positivity) hx hS

end Corollaries_1
