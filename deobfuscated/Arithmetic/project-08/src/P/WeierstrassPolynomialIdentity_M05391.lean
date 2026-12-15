module
public import P.LaurentCurve_M05031

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 PowerSeries WeierstrassCurve

private lemma map_weierstrass_curve_of_j_parameter {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ)
    (t : R) : (weierstrass_curve_of_j_parameter j₀ t).map f = weierstrass_curve_of_j_parameter j₀ (f t) := by
  unfold weierstrass_curve_of_j_parameter
  split_ifs <;> ext <;> simp [WeierstrassCurve.map, map_ofNat]

private lemma two_cubic_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (W : WeierstrassCurve R) (x : R) : twoCubic_1 (W.map f) (f x) = f (twoCubic_1 W x) := by
  simp [twoCubic_1, map_b₂, map_b₄, map_b₆, map_ofNat]

open Classical in
private lemma point_value_mul_discriminant_pow {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ)
    (P : W.toAffine.Point) (xs : ℕ → F) (hxs : ∀ k ∈ Finset.Ico 1 p, (k • P).xRep 0 = xs k)
    (hΔ : W.Δ ≠ 0) (hp : 0 < p) :
    weierstrass_point_value W p P * W.Δ ^ p =
      (W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p, (6 * xs k ^ 2 + W.b₂ * xs k + W.b₄)) ^ 3 *
        (∏ k ∈ Finset.Ico 1 p, twoCubic_1 W (xs k)) ^ 2 := by
  unfold weierstrass_point_value torsion_point_invariant
  rw [Finset.sum_congr rfl fun k hk => by rw [hxs k hk],
    Finset.prod_congr rfl fun k hk => by rw [hxs k hk]]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  field_simp
  ring

private lemma weierstrass_discriminant_at_zero_ne_zero (K : Type) [Field K] [CharZero K] (j₀ : ℤ) :
    (weierstrass_curve_of_j_parameter j₀ (0 : K)).Δ ≠ 0 := by
  unfold weierstrass_curve_of_j_parameter
  split_ifs <;> simp [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈]

open Classical in
private lemma quotient_of_torsion_series {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (hp : 0 < p) (T : (laurent_curve K j₀).toAffine.Point)
    (T₀ : (weierstrass_curve_of_j_parameter j₀ (0 : K)).toAffine.Point) (xs : ℕ → K⟦X⟧)
    (hxs : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = HahnSeries.ofPowerSeries ℤ K (xs k))
    (h_arg_2346 : ∀ k ∈ Finset.Ico 1 p, constantCoeff (xs k) = (k • T₀).xRep 0) (J : K⟦X⟧)
    (blo_104 : weierstrass_point_value (laurent_curve K j₀) p T = HahnSeries.ofPowerSeries ℤ K J) :
    constantCoeff J = weierstrass_point_value (weierstrass_curve_of_j_parameter j₀ (0 : K)) p T₀ := by
  set ψ := HahnSeries.ofPowerSeries ℤ K
  set W₀ : WeierstrassCurve K⟦X⟧ := weierstrass_curve_of_j_parameter j₀ (X : K⟦X⟧)
  have hE : laurent_curve K j₀ = W₀.map ψ := by
    rw [map_weierstrass_curve_of_j_parameter, HahnSeries.ofPowerSeries_X]
  have h_loc_16118 : weierstrass_curve_of_j_parameter j₀ (0 : K) = W₀.map constantCoeff := by
    rw [map_weierstrass_curve_of_j_parameter, constantCoeff_X]
  have h_loc_20836 : constantCoeff W₀.Δ ≠ 0 := by
    rw [← map_Δ, ← h_loc_16118]; exact weierstrass_discriminant_at_zero_ne_zero K j₀
  have h_ne_zero_654 : W₀.Δ ≠ 0 := fun h => h_loc_20836 (by rw [h, map_zero])
  have hc₄ : (laurent_curve K j₀).c₄ = ψ W₀.c₄ := by rw [hE, map_c₄]
  have hb₂ : (laurent_curve K j₀).b₂ = ψ W₀.b₂ := by rw [hE, map_b₂]
  have h_ne_zero_235 : (laurent_curve K j₀).b₄ = ψ W₀.b₄ := by rw [hE, map_b₄]
  have hΔ : (laurent_curve K j₀).Δ = ψ W₀.Δ := by rw [hE, map_Δ]
  have htc : ∀ x, twoCubic_1 (laurent_curve K j₀) (ψ x) = ψ (twoCubic_1 W₀ x) := by
    intro x; rw [hE, two_cubic_map]
  have h_loc_23782 : ψ W₀.Δ ≠ 0 := by
    rw [ne_eq, ← map_zero ψ]
    exact fun h => h_ne_zero_654 (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K) h)
  have hL := point_value_mul_discriminant_pow (laurent_curve K j₀) p T (fun k => ψ (xs k)) hxs
    (by rw [hΔ]; exact h_loc_23782) hp
  rw [blo_104, hc₄, hb₂, h_ne_zero_235, hΔ, Finset.prod_congr rfl fun k _ => htc (xs k)] at hL
  have hN : J * W₀.Δ ^ p = (W₀.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * xs k ^ 2 + W₀.b₂ * xs k + W₀.b₄)) ^ 3 *
        (∏ k ∈ Finset.Ico 1 p, twoCubic_1 W₀ (xs k)) ^ 2 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
    simpa [map_mul, map_pow, map_add, map_sum, map_prod, map_ofNat] using hL
  have hc := congrArg constantCoeff hN
  simp only [map_mul, map_pow, map_add, map_sum, map_prod, map_ofNat] at hc
  have hR := point_value_mul_discriminant_pow (weierstrass_curve_of_j_parameter j₀ (0 : K)) p T₀ (fun k => constantCoeff (xs k))
    (fun k hk => (h_arg_2346 k hk).symm) (weierstrass_discriminant_at_zero_ne_zero K j₀) hp
  have h_loc_5699 : (weierstrass_curve_of_j_parameter j₀ (0 : K)).c₄ = constantCoeff W₀.c₄ := by rw [h_loc_16118, map_c₄]
  have h_loc_6379 : (weierstrass_curve_of_j_parameter j₀ (0 : K)).b₂ = constantCoeff W₀.b₂ := by rw [h_loc_16118, map_b₂]
  have h_loc_2801 : (weierstrass_curve_of_j_parameter j₀ (0 : K)).b₄ = constantCoeff W₀.b₄ := by rw [h_loc_16118, map_b₄]
  have h_loc_12942 : (weierstrass_curve_of_j_parameter j₀ (0 : K)).Δ = constantCoeff W₀.Δ := by rw [h_loc_16118, map_Δ]
  have h_loc_10523 : ∀ x, twoCubic_1 (weierstrass_curve_of_j_parameter j₀ (0 : K)) (constantCoeff x) =
      constantCoeff (twoCubic_1 W₀ x) := by
    intro x; rw [h_loc_16118, two_cubic_map]
  rw [h_loc_5699, h_loc_6379, h_loc_2801, h_loc_12942, Finset.prod_congr rfl fun k _ => h_loc_10523 (xs k)] at hR
  exact mul_right_cancel₀ (pow_ne_zero p h_loc_20836) (hc.trans hR.symm)

private lemma power_series_curve_discr_ne_zero (K : Type) [Field K] [CharZero K] (j₀ : ℤ) :
    (weierstrass_curve_of_j_parameter j₀ (X : K⟦X⟧)).Δ ≠ 0 := by
  intro h
  apply weierstrass_discriminant_at_zero_ne_zero K j₀
  have e : weierstrass_curve_of_j_parameter j₀ (0 : K) = (weierstrass_curve_of_j_parameter j₀ (X : K⟦X⟧)).map constantCoeff := by
    rw [map_weierstrass_curve_of_j_parameter, constantCoeff_X]
  rw [e, map_Δ, h, map_zero]

private lemma laurent_curve_eq_map (K : Type) [Field K] (j₀ : ℤ) :
    laurent_curve K j₀ = (weierstrass_curve_of_j_parameter j₀ (X : K⟦X⟧)).map (HahnSeries.ofPowerSeries ℤ K) := by
  rw [map_weierstrass_curve_of_j_parameter, HahnSeries.ofPowerSeries_X]

private lemma laurent_curve_j_sub_const {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (S : K⟦X⟧)
    (h : (weierstrass_curve_of_j_parameter j₀ (X : K⟦X⟧)).c₄ ^ 3 = (S + (j₀ : K⟦X⟧)) * (weierstrass_curve_of_j_parameter j₀ (X : K⟦X⟧)).Δ) :
    jInv_1 (laurent_curve K j₀) - (j₀ : LaurentSeries K) = HahnSeries.ofPowerSeries ℤ K S := by
  have hΔ : HahnSeries.ofPowerSeries ℤ K (weierstrass_curve_of_j_parameter j₀ (X : K⟦X⟧)).Δ ≠ 0 := by
    rw [ne_eq, ← map_zero (HahnSeries.ofPowerSeries ℤ K)]
    exact fun h' => power_series_curve_discr_ne_zero K j₀
      (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K) h')
  unfold jInv_1
  rw [laurent_curve_eq_map, map_c₄, map_Δ, sub_eq_iff_eq_add, div_eq_iff hΔ, ← map_pow, h,
    map_mul, map_add, map_intCast]

private lemma j_shift_eq_quadratic_series (K : Type) [Field K] [CharZero K] :
    jInv_1 (laurent_curve K 1728) - ((1728 : ℤ) : LaurentSeries K) =
      HahnSeries.ofPowerSeries ℤ K ((1728 : K) • (X ^ 2 * (1 - X ^ 2)⁻¹)) := by
  apply laurent_curve_j_sub_const
  have wed_100 : (1 - X ^ 2 : K⟦X⟧) * (1 - X ^ 2)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  simp only [weierstrass_curve_of_j_parameter, ite_true, WeierstrassCurve.c₄, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈,
    smul_eq_C_mul, map_ofNat]
  push_cast
  linear_combination (-(2176782336 : K⟦X⟧) * X ^ 2) * wed_100

private lemma j_eq_cubic_series (K : Type) [Field K] [CharZero K] :
    jInv_1 (laurent_curve K 0) - ((0 : ℤ) : LaurentSeries K) =
      HahnSeries.ofPowerSeries ℤ K ((-1728 : K) • (X ^ 3 * (1 - X ^ 3)⁻¹)) := by
  apply laurent_curve_j_sub_const
  have wed_100 : (1 - X ^ 3 : K⟦X⟧) * (1 - X ^ 3)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  simp only [weierstrass_curve_of_j_parameter, show ((0 : ℤ) = 1728) = False by decide, ite_false,
    WeierstrassCurve.c₄, WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, smul_eq_C_mul, map_neg, map_ofNat]
  push_cast
  linear_combination (-(2176782336 : K⟦X⟧) * X ^ 3) * wed_100

private lemma sub_constant_eq_mk {K : Type} [Field K] (J : K⟦X⟧) (ζ : K) (e : ℕ) (he : e ≠ 0)
    (j : K) (blo_104 : rescale ζ J = J) (hζ : ∀ n, ¬ e ∣ n → ζ ^ n ≠ 1) (h0 : constantCoeff J = j) :
    J - C j =
      (PowerSeries.mk fun m => if m = 0 then 0 else coeff (e * m) J).subst ((X : K⟦X⟧) ^ e) := by
  ext n
  rw [coeff_subst_X_pow he, map_sub, coeff_C]
  by_cases hn : e ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [ite_eq_left_of_eq_true _ _ (eq_true (dvd_mul_right e m)), coeff_mk,
      Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero he)]
    by_cases hm : m = 0
    · subst hm; simp [h0]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hm),
        ite_eq_right_of_eq_false _ _ (eq_false (mul_ne_zero he hm)), sub_zero]
      rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hn),
      ite_eq_right_of_eq_false _ _ (eq_false (fun h : n = 0 => hn (h ▸ dvd_zero e))), sub_zero]
    have h1 := congrArg (coeff n) blo_104
    rw [coeff_rescale] at h1
    have h2 : (ζ ^ n - 1) * coeff n J = 0 := by rw [sub_mul, h1]; ring
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr (hζ n hn))

private lemma eq_trunc_add_pow_mul_tail {K : Type} [Field K] (φ : K⟦X⟧) (μ : ℕ) :
    φ = (trunc μ φ : K⟦X⟧) + X ^ μ * PowerSeries.mk fun n => coeff (n + μ) φ := by
  ext n
  rw [map_add, Polynomial.coeff_coe, coeff_trunc, coeff_X_pow_mul', coeff_mk]
  by_cases h : n < μ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega)), add_zero]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
      ite_eq_left_of_eq_true _ _ (eq_true (by omega)), zero_add, Nat.sub_add_cancel (by omega)]

private lemma subst_sub_eval_trunc {K : Type} [Field K] (φ S : K⟦X⟧) (hS : HasSubst S)
    (μ : ℕ) : φ.subst S - Polynomial.aeval S (trunc μ φ) =
      S ^ μ * (PowerSeries.mk fun n => coeff (n + μ) φ).subst S := by
  nth_rw 1 [eq_trunc_add_pow_mul_tail φ μ]
  rw [subst_add hS, subst_mul hS, subst_pow hS, subst_X hS, subst_coe hS]
  ring

private lemma exists_series_factorization {K : Type} [Field K] (J : K⟦X⟧) (j c ζ : K) (e : ℕ)
    (he : e ≠ 0) (hc : c ≠ 0) (blo_104 : rescale ζ J = J) (hζ : ∀ n, ¬ e ∣ n → ζ ^ n ≠ 1)
    (h0 : constantCoeff J = j) :
    ∃ φ : K⟦X⟧, constantCoeff φ = 0 ∧ HasSubst (c • (X ^ e * (1 - X ^ e)⁻¹) : K⟦X⟧) ∧
      φ.subst (c • (X ^ e * (1 - X ^ e)⁻¹) : K⟦X⟧) = J - C j := by
  have wed_100 : (1 - X : K⟦X⟧) * (1 - X)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  set σ : K⟦X⟧ := c • (X * (1 - X)⁻¹) with h_arg_14565
  have h_le_6533 : constantCoeff σ = 0 := by simp [σ]
  have h_loc_11744 : coeff 1 σ = c := by
    simp [σ, coeff_succ_X_mul]
  have hσ1 : IsUnit (coeff 1 σ) := by rw [h_loc_11744]; exact hc.isUnit
  have hXe : HasSubst ((X : K⟦X⟧) ^ e) := HasSubst.X_pow he
  have hw : (1 - X ^ e : K⟦X⟧) * (1 - X ^ e)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [zero_pow he])
  have h_loc_17533 : σ.subst ((X : K⟦X⟧) ^ e) = c • (X ^ e * (1 - X ^ e)⁻¹) := by
    have h1 : σ * (1 - X) = c • X := by
      rw [h_arg_14565, smul_mul_assoc, mul_assoc, mul_comm _ (1 - X), wed_100, mul_one]
    clear_value σ
    have h2 := congrArg (substAlgHom hXe) h1
    simp only [map_mul, map_sub, map_one, map_smul, substAlgHom_X, coe_substAlgHom] at h2
    calc σ.subst ((X : K⟦X⟧) ^ e)
        = σ.subst ((X : K⟦X⟧) ^ e) * (1 - X ^ e) * (1 - X ^ e)⁻¹ := by rw [mul_assoc, hw, mul_one]
      _ = c • (X ^ e * (1 - X ^ e)⁻¹) := by rw [h2, smul_mul_assoc]
  have h_mem_1940 : HasSubst (c • (X ^ e * (1 - X ^ e)⁻¹) : K⟦X⟧) :=
    HasSubst.of_constantCoeff_zero' (by simp [zero_pow he])
  set H : K⟦X⟧ := PowerSeries.mk fun m => if m = 0 then 0 else coeff (e * m) J
  have hH := sub_constant_eq_mk J ζ e he j blo_104 hζ h0
  refine ⟨H.subst (σ.substInvOfIsUnit hσ1), ?_, h_mem_1940, ?_⟩
  · exact constantCoeff_subst_eq_zero (constantCoeff_substInvOfIsUnit _ _) H (by simp [H])
  · rw [← h_loc_17533, ← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' h_le_6533) hXe,
      subst_comp_subst_apply (HasSubst.substInvOfIsUnit σ hσ1)
        (HasSubst.of_constantCoeff_zero' h_le_6533),
      subst_substInvOfIsUnit_left σ h_le_6533 hσ1, X_subst, hH]

private lemma hahn_series_aeval {K : Type} [Field K] (S : K⟦X⟧) (P : Polynomial K) :
    Polynomial.aeval (HahnSeries.ofPowerSeries ℤ K S) P =
      HahnSeries.ofPowerSeries ℤ K (Polynomial.aeval S P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | monomial n r =>
    simp only [Polynomial.aeval_monomial, map_mul, map_pow]
    congr 1

private lemma cube_root_pow_ne_one {K : Type} [Field K] [CharZero K] (θ : K)
    (hθ : θ ^ 2 + θ + 1 = 0) : ∀ n, ¬ 3 ∣ n → θ ^ n ≠ 1 := by
  have h3 : θ ^ 3 = 1 := by linear_combination (θ - 1) * hθ
  intro n hn h
  have orbit_height : θ ^ n = θ ^ (n % 3) := by
    conv_lhs => rw [← Nat.mod_add_div n 3]
    rw [pow_add, pow_mul, h3, one_pow, mul_one]
  have h_le_2863 : (3 : K) ≠ 0 := by norm_num
  rcases (by omega : n % 3 = 1 ∨ n % 3 = 2) with hr | hr
  · rw [orbit_height, hr, pow_one] at h
    exact h_le_2863 (by linear_combination hθ - (θ + 2) * h)
  · rw [orbit_height, hr] at h
    exact h_le_2863 (by linear_combination (θ - 1) * h - (θ - 2) * hθ)

private lemma neg_one_pow_ne_one {K : Type} [Field K] [CharZero K] :
    ∀ n, ¬ 2 ∣ n → (-1 : K) ^ n ≠ 1 := by
  intro n hn
  rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))]
  norm_num

open Classical in
theorem weierstrass_polynomial_identity_8 : weierstrass_degree_condition := by
  intro h_arg_7521 h_loc_8905 h_loc_11925 K _ _ p j₀ a b l θ T x₁ h_arg_11591 hp five_le_prime_1 hπ hT h₁ hₗ h_loc_21134
  obtain ⟨T₀, hT₀, hk⟩ := h_arg_7521 K j₀ p T x₁ hp five_le_prime_1 hT h₁
  choose! xs hxs h_arg_2346 using hk
  obtain ⟨J, blo_104, h_arg_4010⟩ := h_loc_8905 K p j₀ a b l θ T x₁ h_arg_11591 hp five_le_prime_1 hπ hT h₁ hₗ h_loc_21134
    fun k hk hkp => ⟨xs k, (hxs k hk hkp)⟩
  have hinj := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := K)
  have mul_map_div_of_fixed : 0 < l % p := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hdl : (p : ℤ) ∣ l := by exact_mod_cast Nat.dvd_of_mod_eq_zero h0
    have h1 : (p : ℤ) ∣ 1 := by
      rcases hπ.1 with ⟨-, -, -, hd⟩ | ⟨-, -, -, hd⟩
      · exact (Int.dvd_add_right (dvd_pow hdl two_ne_zero)).mp hd
      · exact (Int.dvd_add_right (dvd_add (dvd_pow hdl two_ne_zero) hdl)).mp hd
    have : p ∣ 1 := by exact_mod_cast h1
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have h_le_8368 : xs 1 = x₁ := by
    apply hinj
    rw [← hxs 1 one_pos hp.one_lt, one_smul, h₁]
  have h_loc_10420 : xs (l % p) = h_arg_11591 := by
    apply hinj
    rw [← hxs (l % p) mul_map_div_of_fixed (Nat.mod_lt _ hp.pos), ← hT, mod_addOrderOf_nsmul, hₗ]
  have h_loc_18654 : (l • T₀).xRep 0 = weierstrass_coordinate_1 j₀ θ (T₀.xRep 0) := by
    have e1 := h_arg_2346 1 one_pos hp.one_lt
    have el := h_arg_2346 (l % p) mul_map_div_of_fixed (Nat.mod_lt _ hp.pos)
    rw [h_le_8368, one_smul] at e1
    rw [h_loc_10420, ← hT₀, mod_addOrderOf_nsmul] at el
    rw [← el, ← e1]
    exact h_loc_21134
  have h_loc_16021 : constantCoeff J = j₀ := by
    rw [quotient_of_torsion_series j₀ p hp.pos T T₀ xs (fun k hk => hxs k (by
        simp at hk; omega) (by simp at hk; omega)) (fun k hk => h_arg_2346 k (by
        simp at hk; omega) (by simp at hk; omega)) J blo_104]
    exact h_loc_11925 K p j₀ a b l θ T₀ hp five_le_prime_1 hπ hT₀ h_loc_18654
  obtain ⟨c, ζ, e, he, hc, h_le_8544, hζ, h_arg_7640⟩ : ∃ (c ζ : K) (e : ℕ), e ≠ 0 ∧ c ≠ 0 ∧
      rescale ζ J = J ∧ (∀ n, ¬ e ∣ n → ζ ^ n ≠ 1) ∧
      jInv_1 (laurent_curve K j₀) - (j₀ : LaurentSeries K) =
        HahnSeries.ofPowerSeries ℤ K (c • (X ^ e * (1 - X ^ e)⁻¹)) := by
    rcases hπ.1 with ⟨rfl, -, -, -⟩ | ⟨rfl, hθ, -, -⟩
    · exact ⟨1728, -1, 2, two_ne_zero, by norm_num, by simpa using h_arg_4010,
        neg_one_pow_ne_one, j_shift_eq_quadratic_series K⟩
    · exact ⟨-1728, θ, 3, three_ne_zero, by norm_num, by simpa using h_arg_4010,
        cube_root_pow_ne_one θ hθ, j_eq_cubic_series K⟩
  obtain ⟨φ, h_le_170, hS, h_loc_13001⟩ := exists_series_factorization J (j₀ : K) c ζ e he hc h_le_8544 hζ h_loc_16021
  refine ⟨φ, h_le_170, fun μ => ⟨(PowerSeries.mk fun n => coeff (n + μ) φ).subst
    (c • (X ^ e * (1 - X ^ e)⁻¹) : K⟦X⟧), ?_⟩⟩
  have key := subst_sub_eval_trunc φ _ hS μ
  rw [h_loc_13001] at key
  simp only [map_intCast] at key
  rw [blo_104, h_arg_7640, hahn_series_aeval, ← map_pow, ← map_mul, ← key, map_sub, map_sub, map_intCast]

end Corollaries_1
