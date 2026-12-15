module

public import P.WeierstrassCompletionCondition_M78359

@[expose] public section

namespace Corollaries_1

open IsDedekindDomain NumberField PowerSeries WeierstrassCurve

section Integral

variable {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K))

private noncomputable def integer_series_to_laurent :
    (w.valuation K).integer⟦X⟧ →+* LaurentSeries K :=
  (HahnSeries.ofPowerSeries ℤ K).comp (PowerSeries.map (w.valuation K).integer.subtype)

private lemma mem_integer_series_of_coeff (y : K⟦X⟧) (hy : ∀ n, w.valuation K (coeff n y) ≤ 1) :
    HahnSeries.ofPowerSeries ℤ K y ∈ (integer_series_to_laurent w).range := by
  refine ⟨PowerSeries.mk fun n => ⟨coeff n y, hy n⟩, ?_⟩
  simp only [integer_series_to_laurent, RingHom.coe_comp, Function.comp_apply]
  congr 1
  ext n
  simp

private lemma exists_integral_series_of_mem {f : LaurentSeries K}
    (hf : f ∈ (integer_series_to_laurent w).range) :
    ∃ G : K⟦X⟧, f = HahnSeries.ofPowerSeries ℤ K G ∧ ∀ n, w.valuation K (coeff n G) ≤ 1 := by
  obtain ⟨g, rfl⟩ := hf
  refine ⟨PowerSeries.map (w.valuation K).integer.subtype g, rfl, fun n => ?_⟩
  rw [coeff_map]
  exact (coeff n g).2

private lemma inv_mem_integer_series_range {g : (w.valuation K).integer⟦X⟧} (hg : IsUnit g) :
    (integer_series_to_laurent w g)⁻¹ ∈ (integer_series_to_laurent w).range := by
  obtain ⟨u, rfl⟩ := hg
  refine ⟨(u⁻¹ : (w.valuation K).integer⟦X⟧ˣ), ?_⟩
  symm
  apply inv_eq_of_mul_eq_one_right
  rw [← map_mul, Units.mul_inv, map_one]

private lemma is_unit_of_six_unit (abv_100 : w.valuation K (6 : K) = 1) :
    IsUnit (1259712 : (w.valuation K).integer) := by
  have h : IsUnit (6 : (w.valuation K).integer) := by
    by_contra hn
    have e : ((6 : (w.valuation K).integer) : K) = 6 :=
      map_ofNat (w.valuation K).integer.subtype 6
    have := Valuation.Integer.not_isUnit_iff_valuation_lt_one.1 hn
    rw [e, abv_100] at this
    exact lt_irrefl _ this
  have h23 : (6 : (w.valuation K).integer) = 2 * 3 := by norm_num
  rw [h23, IsUnit.mul_iff] at h
  have : (1259712 : (w.valuation K).integer) = 2 ^ 6 * 3 ^ 9 := by norm_num
  rw [this]
  exact (h.1.pow 6).mul (h.2.pow 9)

private lemma inv_discr_mem_integer_series (j₀ : ℤ) (abv_100 : w.valuation K (6 : K) = 1) :
    (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries K)).Δ⁻¹ ∈ (integer_series_to_laurent w).range := by
  have ht : (HahnSeries.single 1 1 : LaurentSeries K) = integer_series_to_laurent w X := by
    simp [integer_series_to_laurent, HahnSeries.ofPowerSeries_X]
  have hc := is_unit_of_six_unit w abv_100
  by_cases hj : j₀ = 1728
  · have hΔ : (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries K)).Δ =
        integer_series_to_laurent w (1259712 * (1 - X ^ 2)) := by
      simp only [weierstrass_curve_of_j_parameter, hj, ↓reduceIte, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, ht, map_mul, map_sub,
        map_pow, map_one, map_ofNat]
      ring
    rw [hΔ]
    refine inv_mem_integer_series_range w ?_
    rw [isUnit_iff_constantCoeff, map_mul, map_ofNat]
    simpa using hc
  · have hΔ : (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries K)).Δ =
        integer_series_to_laurent w (1259712 * (X ^ 3 - 1)) := by
      simp only [weierstrass_curve_of_j_parameter, hj, ↓reduceIte, WeierstrassCurve.Δ, WeierstrassCurve.b₂,
        WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, ht, map_mul, map_sub,
        map_pow, map_one, map_ofNat]
      ring
    rw [hΔ]
    refine inv_mem_integer_series_range w ?_
    rw [isUnit_iff_constantCoeff, map_mul, map_ofNat]
    simpa using hc.neg

private lemma curve_invariants_mem_integer_series (j₀ : ℤ) :
    (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries K)).c₄ ∈ (integer_series_to_laurent w).range ∧
    (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₂ ∈ (integer_series_to_laurent w).range ∧
    (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₄ ∈ (integer_series_to_laurent w).range ∧
    (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₆ ∈ (integer_series_to_laurent w).range := by
  have ht : (HahnSeries.single 1 1 : LaurentSeries K) ∈ (integer_series_to_laurent w).range :=
    ⟨X, by simp [integer_series_to_laurent, HahnSeries.ofPowerSeries_X]⟩
  have h₄ :
      (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₄ ∈ (integer_series_to_laurent w).range := by
    unfold weierstrass_curve_of_j_parameter; split_ifs <;> simp only <;>
      first | exact neg_mem (ofNat_mem _ _) | exact mul_mem (neg_mem (ofNat_mem _ _)) ht
  have h₆ :
      (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₆ ∈ (integer_series_to_laurent w).range := by
    unfold weierstrass_curve_of_j_parameter; split_ifs <;> simp only <;>
      first | exact neg_mem (ofNat_mem _ _) | exact mul_mem (neg_mem (ofNat_mem _ _)) ht
  have h₁ : (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₁ = 0 := by
    unfold weierstrass_curve_of_j_parameter; split_ifs <;> rfl
  have h₂ : (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₂ = 0 := by
    unfold weierstrass_curve_of_j_parameter; split_ifs <;> rfl
  have h₃ : (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries K)).a₃ = 0 := by
    unfold weierstrass_curve_of_j_parameter; split_ifs <;> rfl
  have hb₂ :
      (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₂ ∈ (integer_series_to_laurent w).range := by
    rw [WeierstrassCurve.b₂, h₁, h₂]; simp
  have h_ne_zero_235 :
      (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₄ ∈ (integer_series_to_laurent w).range := by
    rw [WeierstrassCurve.b₄, h₁, h₃]
    exact add_mem (mul_mem (ofNat_mem _ _) h₄) (by simp)
  have h_loc_19943 :
      (weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries K)).b₆ ∈ (integer_series_to_laurent w).range := by
    rw [WeierstrassCurve.b₆, h₃]
    exact add_mem (by simp) (mul_mem (ofNat_mem _ _) h₆)
  refine ⟨?_, hb₂, h_ne_zero_235, h_loc_19943⟩
  rw [WeierstrassCurve.c₄]
  exact sub_mem (pow_mem hb₂ 2) (mul_mem (ofNat_mem _ _) h_ne_zero_235)

end Integral

theorem height_one_number_field_criterion : weierstrass_completion_condition := by
  classical
  intro K _ _ w j₀ p T _ _ abv_100 hx
  have h_loc_15675 := inv_discr_mem_integer_series w j₀ abv_100
  obtain ⟨hc₄, hb₂, h_ne_zero_235, h_loc_19943⟩ := curve_invariants_mem_integer_series w j₀
  generalize weierstrass_curve_of_j_parameter j₀ (HahnSeries.single 1 1 : LaurentSeries K) = W at *
  have hk : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 ∈ (integer_series_to_laurent w).range := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    obtain ⟨y, hy, hyw⟩ := hx k (by omega) hk.2
    rw [hy]
    exact mem_integer_series_of_coeff w y hyw
  apply exists_integral_series_of_mem
  have hN : W.c₄ + 120 * ∑ k ∈ Finset.Ico 1 p,
      (6 * (k • T).xRep 0 ^ 2 + W.b₂ * (k • T).xRep 0 + W.b₄) ∈ (integer_series_to_laurent w).range := by
    refine add_mem hc₄ (mul_mem (ofNat_mem _ _) (sum_mem fun k hk' => ?_))
    have := hk k hk'
    exact add_mem (add_mem (mul_mem (ofNat_mem _ _) (pow_mem this 2)) (mul_mem hb₂ this)) h_ne_zero_235
  have hP : ∏ k ∈ Finset.Ico 1 p, twoCubic_1 W ((k • T).xRep 0) ∈ (integer_series_to_laurent w).range := by
    refine prod_mem fun k hk' => ?_
    have := hk k hk'
    unfold twoCubic_1
    exact add_mem (add_mem (add_mem (mul_mem (ofNat_mem _ _) (pow_mem this 3))
      (mul_mem hb₂ (pow_mem this 2))) (mul_mem (mul_mem (ofNat_mem _ _) h_ne_zero_235) this)) h_loc_19943
  rw [weierstrass_point_value, torsion_point_invariant, div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
  exact mul_mem (mul_mem (pow_mem hN 3) (mul_mem (pow_mem hP 2) (pow_mem h_loc_15675 _))) h_loc_15675

end Corollaries_1
