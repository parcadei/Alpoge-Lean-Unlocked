module
public import P.PowerSeriesValuationBound_M91289
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.Data.Int.WithZero
public import Mathlib.Data.Finsupp.Interval

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.affine_function_field_condition
open scoped WithZero

variable {L : Type} [Field L] {g : ℕ} (v : Valuation L ℤᵐ⁰) (q : ℤᵐ⁰)

def character_scale_condition (F : MvPowerSeries (Fin g) L) : Prop := ∀ α, v (MvPowerSeries.coeff α F) ≤ q ^ α.degree

variable {v q}

theorem power_series_valuation_bound_1.plane_interpolation_bound {F : MvPowerSeries (Fin g) L} {a b : ℤᵐ⁰} (ha : power_series_valuation_bound_1 v F a)
    (hb : power_series_valuation_bound_1 v F b) : a = b := by
  obtain ⟨α, hα⟩ := ha.2
  obtain ⟨β, hβ⟩ := hb.2
  exact le_antisymm (hα ▸ hb.1 α) (hβ ▸ ha.1 β)

theorem power_series_valuation_bound_1.valuation_bound_zero_iff {F : MvPowerSeries (Fin g) L} {a : ℤᵐ⁰} (ha : power_series_valuation_bound_1 v F a) :
    a = 0 ↔ F = 0 := by
  constructor
  · rintro rfl
    exact MvPowerSeries.ext fun n => by simpa using le_antisymm (ha.1 n) zero_le'
  · rintro rfl
    obtain ⟨α, hα⟩ := ha.2
    simpa using hα.symm

theorem power_series_valuation_zero : power_series_valuation_bound_1 v (0 : MvPowerSeries (Fin g) L) 0 :=
  ⟨fun β => by simp, 0, by simp⟩

theorem valuation_bound_one : power_series_valuation_bound_1 v (1 : MvPowerSeries (Fin g) L) 1 := by
  classical
  refine ⟨fun β => ?_, 0, by simp [MvPowerSeries.coeff_one]⟩
  rw [MvPowerSeries.coeff_one]
  split_ifs <;> simp

theorem valuation_bound_const_mul {F : MvPowerSeries (Fin g) L} {a : ℤᵐ⁰} (ha : power_series_valuation_bound_1 v F a) (c : L) :
    power_series_valuation_bound_1 v (MvPowerSeries.C c * F) (v c * a) := by
  refine ⟨fun β => ?_, ?_⟩
  · rw [MvPowerSeries.coeff_C_mul, map_mul]
    exact mul_le_mul' le_rfl (ha.1 β)
  · obtain ⟨α, hα⟩ := ha.2
    exact ⟨α, by rw [MvPowerSeries.coeff_C_mul, map_mul, hα]⟩

theorem exists_power_series_valuation_bound (hq : q < 1) {F : MvPowerSeries (Fin g) L} (hF : character_scale_condition v q F) :
    ∃ a, power_series_valuation_bound_1 v F a := by
  by_cases h0 : F = 0
  · exact ⟨0, h0 ▸ power_series_valuation_zero⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α, MvPowerSeries.coeff α F ≠ 0 := by
    by_contra! h
    exact h0 (MvPowerSeries.ext fun n => by simp [h n])
  have hc : v (MvPowerSeries.coeff α₀ F) ≠ 0 := (Valuation.ne_zero_iff v).2 hα₀
  obtain ⟨N, hN⟩ := exists_pow_lt₀ hq (Units.mk0 _ hc)
  let S : Finset (Fin g →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N)
  have h_loc_18716 : ∀ β ∉ S, v (MvPowerSeries.coeff β F) < v (MvPowerSeries.coeff α₀ F) := by
    intro β hβ
    have exists_weighted_homogeneous_monic_relation : N ≤ β.degree := by
      simp only [S, Finset.mem_Iic, Finsupp.le_def, not_forall, not_le] at hβ
      obtain ⟨j, hj⟩ := hβ
      rw [Finsupp.degree_eq_sum]
      exact (le_of_lt (by simpa using hj)).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j))
    calc v (MvPowerSeries.coeff β F) ≤ q ^ β.degree := hF β
      _ ≤ q ^ N := pow_le_pow_right_of_le_one' hq.le exists_weighted_homogeneous_monic_relation
      _ < _ := by simpa using hN
  have h_mem_1580 : α₀ ∈ S := by
    by_contra h
    exact lt_irrefl _ (h_loc_18716 α₀ h)
  obtain ⟨α₁, h_arg_988, hmax⟩ := Finset.exists_max_image S (fun β => v (MvPowerSeries.coeff β F)) ⟨α₀, h_mem_1580⟩
  refine ⟨v (MvPowerSeries.coeff α₁ F), fun β => ?_, α₁, rfl⟩
  by_cases hβ : β ∈ S
  · exact hmax β hβ
  · exact (h_loc_18716 β hβ).le.trans (hmax α₀ h_mem_1580)

open Classical in
variable (v) in
def power_series_valuation (F : MvPowerSeries (Fin g) L) : ℤᵐ⁰ :=
  if h : ∃ a, power_series_valuation_bound_1 v F a then h.choose else 0

theorem power_series_valuation_bound_1.power_series_valuation_eq {F : MvPowerSeries (Fin g) L} {a : ℤᵐ⁰} (ha : power_series_valuation_bound_1 v F a) :
    power_series_valuation v F = a := by
  have h : ∃ a, power_series_valuation_bound_1 v F a := ⟨a, ha⟩
  rw [power_series_valuation, dif_pos h]
  exact h.choose_spec.plane_interpolation_bound ha

theorem power_series_bound_of_character_scale (hq : q < 1) {F : MvPowerSeries (Fin g) L} (hF : character_scale_condition v q F) :
    power_series_valuation_bound_1 v F (power_series_valuation v F) := by
  obtain ⟨a, ha⟩ := exists_power_series_valuation_bound hq hF
  rwa [ha.power_series_valuation_eq]

variable {A : Type} [CommRing A] (τ : A →+* MvPowerSeries (Fin g) L)

def valuation_of_character_scale (hq : q < 1) (hτ : ∀ r, character_scale_condition v q (τ r)) (hG : dedekind_local_condition_2) : Valuation A ℤᵐ⁰ where
  toFun r := power_series_valuation v (τ r)
  map_zero' := by rw [map_zero]; exact power_series_valuation_zero.power_series_valuation_eq
  map_one' := by rw [map_one]; exact valuation_bound_one.power_series_valuation_eq
  map_mul' r s := by
    rw [map_mul]
    exact (hG L ℤᵐ⁰ g v _ _ _ _ (power_series_bound_of_character_scale hq (hτ r))
      (power_series_bound_of_character_scale hq (hτ s))).power_series_valuation_eq
  map_add_le_max' r s := by
    obtain ⟨α, hα⟩ := (power_series_bound_of_character_scale hq (hτ (r + s))).2
    show power_series_valuation v (τ (r + s)) ≤ max (power_series_valuation v (τ r)) (power_series_valuation v (τ s))
    rw [← hα, map_add, map_add]
    exact (v.map_add _ _).trans (max_le_max ((power_series_bound_of_character_scale hq (hτ r)).1 α)
      ((power_series_bound_of_character_scale hq (hτ s)).1 α))

theorem valuation_map_apply (hq : q < 1) (hτ : ∀ r, character_scale_condition v q (τ r)) (hG : dedekind_local_condition_2) (r : A) :
    valuation_of_character_scale τ hq hτ hG r = power_series_valuation v (τ r) := rfl

end w_arith.AbelianHeights_1.Neron_1.affine_function_field_condition
