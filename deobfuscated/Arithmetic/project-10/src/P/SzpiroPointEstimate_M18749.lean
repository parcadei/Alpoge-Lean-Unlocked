module
public import P.WeierstrassConditionOfPolynomialAndHei_M89754
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Northcott

namespace Corollaries_1

open Real Filter Topology WeierstrassCurve

private lemma weierstrass_height_nonneg_1 (A B : ℤ) : 0 ≤ weierstrass_height_1 A B :=
  Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))

private lemma szpiro_point_estimate (hL : weierstrass_polynomial_condition) {A B : ℤ} (hΔ : weierstrass_invariant A B ≠ 0)
    (P : weierstrass_model A B) : 0 ≤ binary_map_height P :=
  ge_of_tendsto (hL A B hΔ P) (Eventually.of_forall fun m ↦ div_nonneg
    (by rw [Affine.Point.naiveHeight_eq_logHeight]; exact Height.logHeight_nonneg _)
    (by positivity))

private lemma finite_weierstrass_height_sublevel (J₀ : ℝ) : {p : ℤ × ℤ | weierstrass_height_1 p.1 p.2 < J₀}.Finite := by
  set N : ℤ := ⌈exp J₀⌉
  refine ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset ?_
  rintro ⟨a, b⟩ hab
  replace hab : weierstrass_height_1 a b < J₀ := hab
  have hmax : max (max (|(a : ℝ)| ^ 3) ((b : ℝ) ^ 2)) 2 < exp J₀ :=
    (Real.log_lt_iff_lt_exp (by positivity)).mp hab
  have hN : exp J₀ ≤ (N : ℝ) := Int.le_ceil _
  have ha : |(a : ℝ)| ≤ |(a : ℝ)| ^ 3 := by
    rcases eq_or_ne a 0 with rfl | h
    · simp
    · exact le_self_pow₀ (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h) (by norm_num)
  have hb : |(b : ℝ)| ≤ (b : ℝ) ^ 2 := by
    rw [← sq_abs]
    rcases eq_or_ne b 0 with rfl | h
    · simp
    · exact le_self_pow₀ (by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h) (by norm_num)
  have ha' : |(a : ℝ)| ≤ N :=
    (ha.trans ((le_max_left _ _).trans (le_max_left _ _))).trans (hmax.le.trans hN)
  have hb' : |(b : ℝ)| ≤ N :=
    (hb.trans ((le_max_right _ _).trans (le_max_left _ _))).trans (hmax.le.trans hN)
  rw [← Int.cast_abs] at ha' hb'
  simp only [Set.mem_prod, Set.mem_Icc]
  exact ⟨abs_le.mp (by exact_mod_cast ha'), abs_le.mp (by exact_mod_cast hb')⟩

private lemma eventually_height_lower_bound_of_infinite_order (hL : weierstrass_polynomial_condition) (hC : weierstrass_coefficient_condition)
    (int_109 : weierstrass_multivariate_condition_2) {A B : ℤ} (hΔ : weierstrass_invariant A B ≠ 0) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P : weierstrass_model A B, ¬ IsOfFinAddOrder P → ε ≤ binary_map_height P := by
  obtain ⟨C, h_le_1259⟩ := hC
  let S : Set (weierstrass_model A B) := {P | ¬ IsOfFinAddOrder P ∧ binary_map_height P ≤ 1}
  have hS : S.Finite :=
    (Affine.finite_naiveHeight_le (curve_of_invariants A B).toAffine (1 + C * weierstrass_height_1 A B)).subset
      fun P hP ↦ by
        have := (abs_le.mp (h_le_1259 A B hΔ P)).1
        show P.naiveHeight ≤ 1 + C * weierstrass_height_1 A B
        linarith [hP.2]
  have hpos : ∀ P ∈ S, 0 < binary_map_height P := fun P hP ↦
    (szpiro_point_estimate hL hΔ P).lt_of_ne fun h ↦ hP.1 ((int_109 A B hΔ P).mp h.symm)
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 := nhdsWithin_le_nhds (eventually_le_nhds one_pos)
  have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P ∈ S, ε ≤ binary_map_height P :=
    hS.eventually_all.2 fun P hP ↦ nhdsWithin_le_nhds (eventually_le_nhds (hpos P hP))
  filter_upwards [h1, h2] with ε congruent_one_pow hε2 P hP
  by_cases h : binary_map_height P ≤ 1
  · exact hε2 P ⟨hP, h⟩
  · linarith [not_le.mp h]

public theorem weierstrass_height_lower_bound_1 : arithmetic_condition_13 := by
  intro hL hC int_109 h_loc_693
  obtain ⟨c₁, J₀, hc₁, h_loc_16619⟩ := h_loc_693
  let I : Set (ℤ × ℤ) := {p | weierstrass_invariant p.1 p.2 ≠ 0 ∧ weierstrass_height_1 p.1 p.2 < J₀}
  have hI : I.Finite := (finite_weierstrass_height_sublevel J₀).subset fun p hp ↦ hp.2
  have exi_115 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ p ∈ I, ∀ P : weierstrass_model p.1 p.2,
      ¬ IsOfFinAddOrder P → ε ≤ binary_map_height P :=
    hI.eventually_all.2 fun p hp ↦ eventually_height_lower_bound_of_infinite_order hL hC int_109 hp.1
  obtain ⟨m, hm, h_lt_203⟩ := (exi_115.and self_mem_nhdsWithin).exists
  have h_lt_941 : 0 < m := h_lt_203
  have hK : 0 < max J₀ 1 := one_pos.trans_le (le_max_right _ _)
  refine ⟨min c₁ (m / max J₀ 1), lt_min hc₁ (div_pos h_lt_941 hK), fun A B hΔ h_loc_10644 P hP ↦ ?_⟩
  have blo_104 := weierstrass_height_nonneg_1 A B
  by_cases h_loc_15676 : J₀ ≤ weierstrass_height_1 A B
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) blo_104).trans (h_loc_16619 A B hΔ h_loc_10644 h_loc_15676 P hP)
  · rw [not_le] at h_loc_15676
    calc min c₁ (m / max J₀ 1) * weierstrass_height_1 A B ≤ m / max J₀ 1 * max J₀ 1 :=
          mul_le_mul (min_le_right _ _) (h_loc_15676.le.trans (le_max_left _ _)) blo_104
            (div_pos h_lt_941 hK).le
      _ = m := div_mul_cancel₀ _ hK.ne'
      _ ≤ binary_map_height P := hm (A, B) ⟨hΔ, h_loc_15676⟩ P hP

end Corollaries_1
