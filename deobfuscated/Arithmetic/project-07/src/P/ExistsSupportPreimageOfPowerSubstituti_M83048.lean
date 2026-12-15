module
public import P.HomogeneousVanishingBound_M88718

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.BinaryValues_1
open Polynomial

namespace PolynomialIntegral

theorem exists_support_preimage_of_power_substitution {f : BinaryPolynomial_1} {lam μ : ℚ} {j : ℕ} (hj : j ∈ (divided_difference_bound f lam μ).support) :
    ∃ m₁ : ℕ, (j : ℚ) * lam + m₁ = μ := by
  classical
  rw [Polynomial.mem_support_iff, divided_difference_bound, Polynomial.finsetSum_coeff] at hj
  obtain ⟨m, hm, eva_108⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  rw [Polynomial.coeff_monomial] at eva_108
  rw [Finset.mem_filter] at hm
  have h0 : m 0 = j := by
    by_contra h
    exact eva_108 (by simp [h])
  exact ⟨m 1, by rw [← hm.2, wt, h0]⟩

theorem exists_weighted_polynomial_representation {lam : ℚ} (h : 0 < lam) :
    ∃ P : ℕ, lam * lam.den = P ∧ Nat.Coprime lam.den P ∧ lam.num = P := by
  obtain ⟨P, hP⟩ := Int.eq_ofNat_of_zero_le (Rat.num_pos.mpr h).le
  refine ⟨P, ?_, ?_, hP⟩
  · rw [Rat.mul_den_eq_num, hP]
    rfl
  · have := lam.reduced
    rw [hP] at this
    simpa using this.symm

theorem denominator_dvd_support_gap {f : BinaryPolynomial_1} {lam μ : ℚ} {P : ℕ} (hP : lam * lam.den = P)
    (hcop : Nat.Coprime lam.den P) {i s : ℕ} (hi : i ∈ (divided_difference_bound f lam μ).support)
    (hj : i + s ∈ (divided_difference_bound f lam μ).support) : lam.den ∣ s := by
  obtain ⟨a, ha⟩ := exists_support_preimage_of_power_substitution hi
  obtain ⟨b, hb⟩ := exists_support_preimage_of_power_substitution hj
  have hq : ((s * P + b * lam.den : ℕ) : ℚ) = ((a * lam.den : ℕ) : ℚ) := by
    push_cast at hb ⊢
    linear_combination (lam.den : ℚ) * (hb - ha) - (s : ℚ) * hP
  have hq' : s * P + b * lam.den = a * lam.den := by exact_mod_cast hq
  have hdvd : lam.den ∣ s * P + b * lam.den := ⟨a, by rw [hq', mul_comm]⟩
  exact hcop.dvd_of_dvd_mul_right ((Nat.dvd_add_left (dvd_mul_left _ _)).mp hdvd)

theorem eq_x_pow_mul_expand_of_support {E : ℚ[X]} {q t : ℕ} (hq : 0 < q) (hei_109 : ∀ d < t, E.coeff d = 0)
    (commuting_matrix_polynomial_relation : ∀ j, E.coeff (j + t) ≠ 0 → q ∣ j) : ∃ G : ℚ[X], E = X ^ t * expand ℚ q G := by
  obtain ⟨E₁, h_loc_9427⟩ : X ^ t ∣ E := Polynomial.X_pow_dvd_iff.mpr hei_109
  refine ⟨contract q E₁, ?_⟩
  rw [h_loc_9427]
  congr 1
  ext n
  rw [coeff_expand hq, coeff_contract hq.ne']
  split_ifs with h
  · rw [Nat.div_mul_cancel h]
  · by_contra eva_108
    apply h
    apply commuting_matrix_polynomial_relation
    rw [h_loc_9427, coeff_X_pow_mul]
    exact eva_108

theorem root_multiplicity_pow_sub_le_one {a : ℝ} (ha : a ≠ 0) {q : ℕ} (hq : 0 < q) :
    (X ^ q - C (a ^ q) : ℝ[X]).rootMultiplicity a ≤ 1 := by
  by_contra h
  rw [not_le, one_lt_rootMultiplicity_iff_isRoot (X_pow_sub_C_ne_zero hq _)] at h
  have h2 := h.2
  simp only [IsRoot, derivative_sub, derivative_C, sub_zero, derivative_X_pow] at h2
  simp [ha, hq.ne'] at h2

theorem root_multiplicity_pow_le {F : ℝ[X]} (hF : F ≠ 0) {a : ℝ} (h1 : F.rootMultiplicity a ≤ 1) :
    ∀ m : ℕ, (F ^ m).rootMultiplicity a ≤ m
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hF) hF)]
    have := root_multiplicity_pow_le hF h1 m
    omega

theorem root_multiplicity_expand_le {H : ℝ[X]} (hH : H ≠ 0) {a : ℝ} (ha : a ≠ 0) {q : ℕ}
    (hq : 0 < q) : (expand ℝ q H).rootMultiplicity a ≤ H.rootMultiplicity (a ^ q) := by
  have hH₁ := eval_divByMonic_pow_rootMultiplicity_ne_zero (a ^ q) hH
  have hfac := pow_mul_divByMonic_rootMultiplicity_eq H (a ^ q)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : expand ℝ q H = (X ^ q - C (a ^ q)) ^ H.rootMultiplicity (a ^ q) *
      expand ℝ q (H /ₘ (X - C (a ^ q)) ^ H.rootMultiplicity (a ^ q)) := by
    conv_lhs => rw [← hfac]
    rw [map_mul, map_pow, map_sub, expand_X, expand_C]
  have eva_108 : expand ℝ q H ≠ 0 := (expand_ne_zero hq).mpr hH
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad] at eva_108 ⊢
  rw [rootMultiplicity_mul eva_108, rootMultiplicity_eq_zero (p := expand ℝ q _), add_zero]
  · exact root_multiplicity_pow_le (X_pow_sub_C_ne_zero hq _) (root_multiplicity_pow_sub_le_one ha hq) _
  · simpa [IsRoot] using hH₁

theorem minpoly_pow_dvd_of_root_multiplicity {b : ℝ} (hb : IsIntegral ℚ b) :
    ∀ (k : ℕ) (G : ℚ[X]), G ≠ 0 → k ≤ (G.map (algebraMap ℚ ℝ)).rootMultiplicity b →
      minpoly ℚ b ^ k ∣ G
  | 0, _, _, _ => by simp
  | k + 1, G, hG, hk => by
    have h_measurable_43 : G.map (algebraMap ℚ ℝ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hG
    have scaled_root_bound : aeval b G = 0 := by
      have h0 : 0 < (G.map (algebraMap ℚ ℝ)).rootMultiplicity b := by omega
      rw [rootMultiplicity_pos h_measurable_43] at h0
      rwa [aeval_def, eval₂_eq_eval_map]
    obtain ⟨G₁, rfl⟩ := minpoly.dvd ℚ b scaled_root_bound
    have hG₁ : G₁ ≠ 0 := right_ne_zero_of_mul hG
    have hsep : (minpoly ℚ b).Separable :=
      PerfectField.separable_of_irreducible (minpoly.irreducible hb)
    have h1 := rootMultiplicity_le_one_of_separable (hsep.map (f := algebraMap ℚ ℝ)) b
    rw [Polynomial.map_mul, rootMultiplicity_mul (by rwa [← Polynomial.map_mul])] at hk
    rw [pow_succ']
    exact mul_dvd_mul_left _ (minpoly_pow_dvd_of_root_multiplicity hb k G₁ hG₁ (by omega))

theorem weighted_multiplicity_degree_bound {lam μ : ℚ} {P q t D k d M₁ M₂ : ℕ} (h_le_6593 : 0 < lam) (h_le_5226 : lam ≤ 1)
    (hP : lam * q = P) (hq : 0 < q) (hcop : Nat.Coprime q P) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (has_deriv_at_linear_mul_difference : P = 1 → 2 ≤ d)
    (entry_bound_and_exists_pullback : k * d ≤ D) (h₁ : (t : ℚ) * lam + M₁ = μ) (h₂ : ((t + D * q : ℕ) : ℚ) * lam + M₂ = μ) :
    lam + k * (1 + lam) < μ ∨ (lam = 2 / 3 ∧ μ = 4 ∧ k = 2) ∨
      (lam = 1 ∧ μ = 2 * k + 1 ∧ (d = 2 ∨ d = 3)) ∨ (lam = 1 ∧ μ = 2 * k ∧ 2 ≤ k ∧ d = 2) ∨
      (μ = 2 ∧ k = 1 ∧ t = 0) := by
  have hM : ((M₁ : ℕ) : ℚ) = ((D * P + M₂ : ℕ) : ℚ) := by
    push_cast at h₂ ⊢
    linear_combination (h₁ - h₂) + (D : ℚ) * hP
  have h_loc_12930 : M₁ = D * P + M₂ := by exact_mod_cast hM
  have h_loc_13041 : P * k * d ≤ M₁ := by
    have : k * d * P ≤ D * P := Nat.mul_le_mul_right _ entry_bound_and_exists_pullback
    rw [h_loc_12930]
    calc P * k * d = k * d * P := by ring
      _ ≤ D * P + M₂ := by omega
  have h_loc_1783 : (0 : ℚ) < q := by exact_mod_cast hq
  have hP1 : 1 ≤ P := by
    have : (0 : ℚ) < P := by rw [← hP]; positivity
    have : 0 < P := by exact_mod_cast this
    omega
  have h_loc_3991 : P ≤ q := by
    have : (P : ℚ) ≤ q := by rw [← hP]; nlinarith
    exact_mod_cast this
  have bounded_field_representation_one : lam = 1 → P = 1 ∧ q = 1 := by
    intro h
    rw [h, one_mul] at hP
    have h_loc_17231 : q = P := by exact_mod_cast hP
    rw [h_loc_17231] at hcop ⊢
    have h1 : P = 1 := by simpa [Nat.Coprime] using hcop
    exact ⟨h1, h1⟩
  have h_le_8231 : 2 ≤ P * d := by
    rcases Nat.lt_or_ge P 2 with h | h
    · have h_ne_zero_1213 : P = 1 := by omega
      have := has_deriv_at_linear_mul_difference h_ne_zero_1213
      rw [h_ne_zero_1213]
      omega
    · nlinarith
  have h_le_6249 : (1 : ℚ) ≤ k := by exact_mod_cast hk
  rcases Nat.eq_zero_or_pos t with ht | ht
  · subst ht
    have hμ : μ = M₁ := by rw [← h₁]; push_cast; ring
    rcases (show 2 * k + 2 ≤ M₁ ∨ M₁ = 2 * k + 1 ∨ M₁ ≤ 2 * k by omega) with h | h | h
    · left
      have : ((2 * k + 2 : ℕ) : ℚ) ≤ M₁ := by exact_mod_cast h
      push_cast at this
      rw [hμ]
      nlinarith
    · rcases h_le_5226.lt_or_eq with hlt | heq
      · left
        have : ((M₁ : ℕ) : ℚ) = ((2 * k + 1 : ℕ) : ℚ) := by rw [h]
        push_cast at this
        rw [hμ, this]
        nlinarith
      · obtain ⟨hP', -⟩ := bounded_field_representation_one heq
        have hd' := has_deriv_at_linear_mul_difference hP'
        rw [hP', one_mul] at h_loc_13041
        have hlo_173 : d ≤ 3 := by
          by_contra h4
          have : k * 4 ≤ k * d := Nat.mul_le_mul_left _ (by omega)
          omega
        right; right; left
        refine ⟨heq, ?_, by omega⟩
        rw [hμ, h]
        push_cast
        ring
    · have h_le_6875 : P * d ≤ 2 := by
        have : P * d * k ≤ 2 * k := by
          calc P * d * k = P * k * d := by ring
            _ ≤ 2 * k := h_loc_13041.trans h
        exact Nat.le_of_mul_le_mul_right this hk
      have h_loc_21334 : P * d = 2 := by omega
      have hM2 : M₁ = 2 * k := by
        have : P * k * d = 2 * k := by
          calc P * k * d = P * d * k := by ring
            _ = 2 * k := by rw [h_loc_21334]
        omega
      have h_le_8774 : μ = 2 * k := by rw [hμ, hM2]; push_cast; ring
      rcases Nat.lt_or_ge k 2 with valuation_condition_of_analytic_hypotheses | valuation_condition_of_analytic_hypotheses
      · have val_151 : k = 1 := by omega
        right; right; right; right
        refine ⟨?_, val_151, rfl⟩
        rw [h_le_8774, val_151]
        norm_num
      · have h_loc_11391 : (2 : ℚ) ≤ k := by exact_mod_cast valuation_condition_of_analytic_hypotheses
        have hcases : (P = 1 ∧ d = 2) ∨   (P = 2 ∧ d = 1) := by
          rcases Nat.lt_or_ge P 2 with    h | h
          · left
            have hP' : P = 1 := by omega
            rw [hP'] at h_loc_21334
            omega
          · right
            have exists_normalized_moment_derivative : d ≤ 1 := by nlinarith
            have has_matrix_derivative_at_ratio : d ≠ 0 := by rintro rfl; simp at h_loc_21334
            have h_diff_20 : d = 1 := by omega
            rw [h_diff_20] at h_loc_21334
            omega
        rcases hcases with ⟨hP', hd'⟩ |   ⟨hP', hd'⟩
        · rcases h_le_5226.lt_or_eq with hlt | heq
          · left
            have rat_norm_inv_two_le_one : 2 ≤ q := by
              by_contra h2
              have tangent_size_one_of_height_axioms : q = 1 := by omega
              rw [tangent_size_one_of_height_axioms, hP'] at hP
              push_cast at hP
              linarith
            have h_loc_23659 : (2 : ℚ) ≤ q := by exact_mod_cast rat_norm_inv_two_le_one
            rw [hP'] at hP
            push_cast at hP
            have parabolic_lie_automorphism_exp_of_nilpotent_ad : (lam + k * (1 + lam)) * q = 1 + k * q + k := by
              linear_combination (1 + (k  : ℚ)) * hP
            refine lt_of_mul_lt_mul_right ?_ h_loc_1783.le
            rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, h_le_8774]
            nlinarith
          · right; right; right; left
            exact ⟨heq, h_le_8774, valuation_condition_of_analytic_hypotheses, hd'⟩
        · have hq3 : 3 ≤ q := by
            have rat_norm_inv_two_le_one : q ≠ 2 := by
              rintro rfl
              rw [hP'] at hcop
              norm_num at hcop
            omega
          rw [hP'] at hP
          push_cast at hP
          by_cases hc : q = 3 ∧ k = 2
          · obtain ⟨h_loc_15694, h_loc_10060⟩ := hc
            right; left
            refine ⟨?_, ?_, h_loc_10060⟩
            · rw [h_loc_15694] at hP
              push_cast at hP
              linarith
            · rw [h_le_8774, h_loc_10060]
              norm_num
          · left
            have h_le_5788 : 2 * k + 3 ≤ k * q := by
              rcases (show q = 3 ∨ 4 ≤    q by omega) with h3 | h4
              · have : k ≠ 2 := fun hk'   => hc ⟨h3, hk'⟩
                rw [h3]
                omega
              · nlinarith
            have h_loc_13522 : ((2 * k + 3 : ℕ) : ℚ) ≤ ((k * q : ℕ) : ℚ) := by exact_mod_cast h_le_5788
            push_cast at h_loc_13522
            have parabolic_lie_automorphism_exp_of_nilpotent_ad : (lam + k * (1 + lam)) * q = 2 + k * q + 2 * k := by
              linear_combination (1 + (k  : ℚ)) * hP
            refine lt_of_mul_lt_mul_right ?_ h_loc_1783.le
            rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, h_le_8774]
            nlinarith
  · have h_loc_8926 : (1 : ℚ) ≤ t := by exact_mod_cast ht
    have hμ : lam + M₁ ≤ μ := by rw   [← h₁]; nlinarith
    rcases h_le_5226.lt_or_eq with hlt  | heq
    · left
      have h_loc_4741 : 2 * k ≤ M₁ := by
        have : 2 * k ≤ P * k * d :=   by
          calc 2 * k ≤ P * d * k :=   Nat.mul_le_mul_right _ h_le_8231
            _ = P * k * d := by ring
        omega
      have : ((2 * k : ℕ) : ℚ) ≤ M₁   := by exact_mod_cast h_loc_4741
      push_cast at this
      nlinarith
    · obtain ⟨hP', -⟩ := bounded_field_representation_one heq
      have hd' := has_deriv_at_linear_mul_difference hP'
      rw [hP', one_mul] at h_loc_13041
      rw [heq] at hμ
      rcases (show d = 2 ∨ 3 ≤ d by   omega) with h_le_8625 | hlo_173
      · rw [h_le_8625] at h_loc_13041
        have : ((k * 2 : ℕ) : ℚ) ≤    M₁ := by exact_mod_cast h_loc_13041
        push_cast at this
        rcases (show 1 + (2 * k :     ℚ) < μ ∨ μ = 1 + 2 * k by
            rcases lt_or_eq_of_le     (show 1 + (2 * k : ℚ) ≤ μ by linarith) with h | h
            · exact Or.inl h
            · exact Or.inr h.symm)    with h | h
        · left
          rw [heq]
          linarith
        · right; right; left
          exact ⟨heq, by rw [h]; ring, Or.inl h_le_8625⟩
      · left
        have h_le_492 : 3 * k ≤ M₁ := by
          have : k * 3 ≤ k * d :=     Nat.mul_le_mul_left _ hlo_173
          omega
        have : ((3 * k : ℕ) : ℚ) ≤    M₁ := by exact_mod_cast h_le_492
        push_cast at this
        rw [heq]
        linarith

end PolynomialIntegral

open PolynomialIntegral in
theorem polynomial_complexity : polynomial_value_growth_1 := by
  intro f lam μ a _ h_le_6593 h_le_5226 ha0 hk hnot
  have h_ne_zero_549 : (divided_difference_bound f lam μ).map (algebraMap ℚ ℝ) ≠ 0 := by
    intro h
    simp [encard_ge_of_short_vector, h] at hk
  have hE : divided_difference_bound f lam μ ≠ 0 := fun h => h_ne_zero_549 (by simp [h])
  obtain ⟨P, hP, hcop, hnum⟩ := exists_weighted_polynomial_representation h_le_6593
  have hq : 0 < lam.den := lam.den_pos
  obtain ⟨G, hG⟩ := eq_x_pow_mul_expand_of_support (E := divided_difference_bound f lam μ) (t := (divided_difference_bound f lam μ).natTrailingDegree)
    hq (fun _ hd => coeff_eq_zero_of_lt_natTrailingDegree hd)
    (fun j hj => denominator_dvd_support_gap hP hcop (natTrailingDegree_mem_support_of_nonzero hE)
      (by rw [add_comm]; exact Polynomial.mem_support_iff.mpr hj))
  have hne_106 : G ≠ 0 := by
    rintro rfl
    simp only [map_zero, mul_zero] at hG
    exact hE hG
  have h_ne_zero_129 : G.map (algebraMap ℚ ℝ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ ℝ).injective).mpr hne_106
  have h_loc_213 : encard_ge_of_short_vector f lam μ a ≤ (G.map (algebraMap ℚ ℝ)).rootMultiplicity (a ^ lam.den) := by
    have height_bound_prod : (X ^ (divided_difference_bound f lam μ).natTrailingDegree * expand ℝ lam.den (G.map (algebraMap ℚ ℝ)) :
        ℝ[X]) ≠ 0 := mul_ne_zero (pow_ne_zero _ X_ne_zero) ((expand_ne_zero hq).mpr h_ne_zero_129)
    have h_loc_2456 : encard_ge_of_short_vector f lam μ a = ((divided_difference_bound f lam μ).map (algebraMap ℚ ℝ)).rootMultiplicity a := rfl
    rw [h_loc_2456]
    conv_lhs => rw [hG]
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, map_expand,
      rootMultiplicity_mul height_bound_prod, rootMultiplicity_eq_zero (p := X ^ _) (by simp [IsRoot, ha0.ne']),
      zero_add]
    exact root_multiplicity_expand_le h_ne_zero_129 ha0.ne' hq
  have scaled_root_bound : aeval (a ^ lam.den) G = 0 := by
    have h0 : 0 < (G.map (algebraMap ℚ ℝ)).rootMultiplicity (a ^ lam.den) := by omega
    rw [rootMultiplicity_pos h_ne_zero_129] at h0
    rwa [aeval_def, eval₂_eq_eval_map]
  have hint : IsIntegral ℚ (a ^ lam.den) := IsAlgebraic.isIntegral ⟨G, hne_106, scaled_root_bound⟩
  have exists_normalized_moment_derivative : 1 ≤ (minpoly ℚ (a ^ lam.den)).natDegree := minpoly.natDegree_pos hint
  have entry_bound_and_exists_pullback : encard_ge_of_short_vector f lam μ a * (minpoly ℚ (a ^ lam.den)).natDegree ≤ G.natDegree := by
    have hdvd := minpoly_pow_dvd_of_root_multiplicity hint _ G hne_106 h_loc_213
    have := natDegree_le_of_dvd hdvd hne_106
    rwa [natDegree_pow] at this
  have has_deriv_at_linear_mul_difference : P = 1 → 2 ≤ (minpoly ℚ (a ^ lam.den)).natDegree := by
    intro hP1
    by_contra hlt
    have hd : (minpoly ℚ (a ^ lam.den)).natDegree = 1 := by omega
    obtain ⟨r, hr⟩ := minpoly.natDegree_eq_one_iff.mp hd
    exact hnot ⟨by rw [hnum, hP1]; rfl, r, hr.symm⟩
  have hn : (divided_difference_bound f lam μ).natDegree =
      (divided_difference_bound f lam μ).natTrailingDegree + G.natDegree * lam.den := by
    conv_lhs => rw [hG]
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) ((expand_ne_zero hq).mpr hne_106), natDegree_X_pow,
      natDegree_expand]
  obtain ⟨M₁, hM₁⟩ := exists_support_preimage_of_power_substitution (natTrailingDegree_mem_support_of_nonzero hE)
  obtain ⟨M₂, hM₂⟩ := exists_support_preimage_of_power_substitution (natDegree_mem_support_of_nonzero hE)
  rw [hn] at hM₂
  rcases weighted_multiplicity_degree_bound h_le_6593 h_le_5226 hP hq hcop hk exists_normalized_moment_derivative has_deriv_at_linear_mul_difference entry_bound_and_exists_pullback hM₁ hM₂ with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · obtain ⟨h1, h2, h3⟩ := h
    have hden : lam.den = 1 := by rw [h1]; rfl
    rw [hden, pow_one] at h3
    exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
  · obtain ⟨h1, h2, h3, h4⟩ := h
    have hden : lam.den = 1 := by rw [h1]; rfl
    rw [hden, pow_one] at h4
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, h4⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

end w_arith.Deduction_1.BinaryValues_1
