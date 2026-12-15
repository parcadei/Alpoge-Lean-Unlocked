module
public import P.ExistsIntegralLiftOfInteger_M45933
public import P.FieldDegreeScaleBound_M80765
public import P.BoundOfGaloisAction_M48304
public import P.HouseLeIff_M35004

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1.FieldMeasureScaling
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {Y : ℕ} {ζ : ℝ}

theorem integral_height_bound_pos [NeZero Y] : 0 < w.card_root_scale Y := by
  unfold FlatUltrafilterModel.card_root_scale
  exact Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Y)) _

theorem inverse_denominator_house_bound_and_ne_zero (T : w.PrimeIndexedIdealData ω Y ζ) [NeZero Y] (hc : 0 < w.extension_set_of_finset) :
    house ((T.H : L)⁻¹) ≤ w.extension_set_of_finset / w.card_root_scale Y ∧ (T.H : L) ≠ 0 := by
  have hr : 0 < w.card_root_scale Y := integral_height_bound_pos
  have hH : ∀ φ : L →+* ℂ, w.card_root_scale Y / w.extension_set_of_finset ≤ ‖φ (T.H : L)‖ := fun φ => by
    rw [div_le_iff₀ hc]
    linarith [(T.emb φ).1]
  refine ⟨?_, ?_⟩
  · rw [com_125.house_le_iff (div_nonneg hc.le hr.le)]
    intro φ
    have hpos : 0 < ‖φ (T.H : L)‖ := lt_of_lt_of_le (div_pos hr hc) (hH φ)
    rw [map_inv₀, norm_inv, inv_le_comm₀ hpos (div_pos hc hr), inv_div]
    exact hH φ
  · intro h0
    have h1 := hH (Classical.arbitrary (InfinitePlace L)).embedding
    rw [h0, map_zero, norm_zero] at h1
    linarith [div_pos hr hc]

theorem coordinate_difference_house_le (T : w.PrimeIndexedIdealData ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : characteristic_locus) :
    house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L) ≤ w.extension_set_of_finset ^ 2 * ((Y : ℝ) * N') := by
  have hb := w.radial_contraction.bound_of_galois_action β
  have hj : ∀ j, (|(w.is_transcendence_basis_sum_elim β).repr (T.U' β N' o - T.U β N' o) j| : ℝ) ≤ (Y : ℝ) * N' := by
    intro j
    have e1 : (w.is_transcendence_basis_sum_elim β).repr (T.U' β N' o) j = ((T.galois_residue_coordinates β N' o j).val : ℤ) := repr_lift_apply _ _ _
    have e2 : (w.is_transcendence_basis_sum_elim β).repr (T.U β N' o) j = ((T.galois_coordinate_lift β N' o j).val : ℤ) := repr_lift_apply _ _ _
    have h1 : ((T.galois_residue_coordinates β N' o j).val : ℝ) < (Y : ℝ) * N' := by
      exact_mod_cast ZMod.val_lt (T.galois_residue_coordinates β N' o j)
    have h2 : ((T.galois_coordinate_lift β N' o j).val : ℝ) < (Y : ℝ) * N' := by
      exact_mod_cast ZMod.val_lt (T.galois_coordinate_lift β N' o j)
    have h3 : (0 : ℝ) ≤ ((T.galois_residue_coordinates β N' o j).val : ℝ) := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ ((T.galois_coordinate_lift β N' o j).val : ℝ) := Nat.cast_nonneg _
    rw [map_sub, Finsupp.sub_apply, e1, e2]
    push_cast
    rw [abs_le]
    constructor <;> linarith
  refine (hb.norm_embedding_le_mul_height_of_ne_zero _).trans ?_
  calc w.extension_set_of_finset * ∑ j, (|(w.is_transcendence_basis_sum_elim β).repr (T.U' β N' o - T.U β N' o) j| : ℝ)
      ≤ w.extension_set_of_finset * ∑ _j : w.D, ((Y : ℝ) * N') :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hj j) (by linarith [hb.one_le])
    _ = w.extension_set_of_finset * ((Fintype.card w.D : ℝ) * ((Y : ℝ) * N')) := by simp
    _ ≤ w.extension_set_of_finset * (w.extension_set_of_finset * ((Y : ℝ) * N')) := by
        gcongr
        · linarith [hb.one_le]
        · exact hb.card_le
    _ = w.extension_set_of_finset ^ 2 * ((Y : ℝ) * N') := by ring

theorem normalized_difference_house_le (T : w.PrimeIndexedIdealData ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] (o : characteristic_locus) :
    house ((T.upper_half_plane_quadruple β N' o : 𝓞 L) : L) ≤ w.extension_set_of_finset ^ 4 * ((Y : ℝ) * N') / w.card_root_scale Y := by
  classical
  have hb := w.radial_contraction.bound_of_galois_action β
  have hc : 0 < w.extension_set_of_finset := lt_of_lt_of_le one_pos hb.one_le
  have hr : 0 < w.card_root_scale Y := integral_height_bound_pos
  have hq : 0 ≤ (Y : ℝ) * N' := by positivity
  have hrhs : 0 ≤ w.extension_set_of_finset ^ 4 * ((Y : ℝ) * N') / w.card_root_scale Y := div_nonneg (mul_nonneg (by positivity) hq) hr.le
  obtain ⟨h_mem_1847, h_ne_zero_173⟩ := inverse_denominator_house_bound_and_ne_zero T hc
  unfold FlatUltrafilterModel.PrimeIndexedIdealData.upper_half_plane_quadruple
  split_ifs with h_loc_17015
  · have hspec := h_loc_17015.choose_spec
    have hcoe : (((T.m₀ : 𝓞 L) * (T.U' β N' o - T.U β N' o) : 𝓞 L) : L) =
        (T.H : L) * ((h_loc_17015.choose : 𝓞 L) : L) := by
      exact (congrArg (fun x : 𝓞 L => (x : L)) hspec).trans rfl
    have ht : ((h_loc_17015.choose : 𝓞 L) : L) =
        (T.H : L)⁻¹ * ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)) := by
      rw [← inv_mul_cancel_left₀ h_ne_zero_173 ((h_loc_17015.choose : 𝓞 L) : L), ← hcoe]
      congr 1
    rw [ht]
    have combine_arithmetic_bounds : (T.m₀ : ℝ) * house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L) ≤
        w.extension_set_of_finset * (w.extension_set_of_finset ^ 2 * ((Y : ℝ) * N')) :=
      mul_le_mul T.initial_size_le_extension_bound (coordinate_difference_house_le T β o) (house_nonneg _) hc.le
    calc house ((T.H : L)⁻¹ * ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)))
        ≤ house ((T.H : L)⁻¹) * house ((T.m₀ : L) * ((T.U' β N' o - T.U β N' o : 𝓞 L) : L)) :=
          house_mul_le _ _
      _ = house ((T.H : L)⁻¹) * ((T.m₀ : ℝ) * house (((T.U' β N' o - T.U β N' o : 𝓞 L)) : L)) := by
          rw [house_nat_mul]
      _ ≤ (w.extension_set_of_finset / w.card_root_scale Y) * (w.extension_set_of_finset * (w.extension_set_of_finset ^ 2 * ((Y : ℝ) * N'))) :=
          mul_le_mul h_mem_1847 combine_arithmetic_bounds (mul_nonneg (Nat.cast_nonneg _) (house_nonneg _)) (div_nonneg hc.le hr.le)
      _ = w.extension_set_of_finset ^ 4 * ((Y : ℝ) * N') / w.card_root_scale Y := by field_simp
  · have h0 : ((0 : 𝓞 L) : L) = 0 := rfl
    rw [h0]
    simpa [house] using hrhs

theorem small_house_integral_estimate (T : w.PrimeIndexedIdealData ω Y ζ) (β : L ≃ₐ[ℚ] L) {N' : ℕ} [NeZero Y] [NeZero N'] {S : ℝ}
    {P : Nat.Primes} (hP : P ∈ ω.S) (hY : 2 ≤ Y) (hN : 2 ≤ N') (hS : 100 ≤ S) (hζ : ζ ≤ S⁻¹ ^ 300) {u : 𝓞 L}
    (hu : NumberField.house (u : L) ≤ 3 * w.extension_set_of_finset ^ 2 * w.galois_degree_bound Y S) (o : characteristic_locus) (j : w.D) :
    (|(w.is_transcendence_basis_sum_elim β).repr (u * T.upper_half_plane_quadruple β N' o) j| : ℝ) ≤ 4 * w.extension_set_of_finset ^ 7 * S⁻¹ ^ 200 * ((Y : ℝ) * N') ∧
      (|(w.is_transcendence_basis_sum_elim β).repr ((u + T.u P) * T.upper_half_plane_quadruple β N' o) j| : ℝ) ≤ 4 * w.extension_set_of_finset ^ 7 * S⁻¹ ^ 200 * ((Y : ℝ) * N') := by
  have hb := w.radial_contraction.bound_of_galois_action β
  have hc1 : 1 ≤ w.extension_set_of_finset := hb.one_le
  have hc : 0 < w.extension_set_of_finset := lt_of_lt_of_le one_pos hc1
  have hr : 0 < w.card_root_scale Y := integral_height_bound_pos
  have hq : 0 ≤ (Y : ℝ) * N' := by positivity
  have hS0 : 0 < S := by linarith
  have hs0 : 0 ≤ S⁻¹ ^ 200 := by positivity
  have hs' : S⁻¹ ^ 300 ≤ S⁻¹ ^ 200 :=
    pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith)) (by norm_num)
  have h_le_7456 : (w.galois_degree_bound Y S : ℝ) ≤ w.card_root_scale Y * S⁻¹ ^ 200 := by
    unfold FlatUltrafilterModel.galois_degree_bound
    exact Nat.floor_le (mul_nonneg hr.le hs0)
  have h_loc_2056 := normalized_difference_house_le T β (N' := N') o
  have key : ∀ (x : 𝓞 L) (K : ℝ), 0 ≤ K → house (x : L) ≤ K * w.card_root_scale Y →
      (|(w.is_transcendence_basis_sum_elim β).repr (x * T.upper_half_plane_quadruple β N' o) j| : ℝ) ≤ w.extension_set_of_finset ^ 5 * K * ((Y : ℝ) * N') := by
    intro x K hK hx
    refine (hb.coeff_le_valuation_sum _ j).trans ?_
    have hm : ((x * T.upper_half_plane_quadruple β N' o : 𝓞 L) : L) = (x : L) * ((T.upper_half_plane_quadruple β N' o : 𝓞 L) : L) := rfl
    have h1 : house ((x * T.upper_half_plane_quadruple β N' o : 𝓞 L) : L) ≤ (K * w.card_root_scale Y) * (w.extension_set_of_finset ^ 4 * ((Y : ℝ) * N') / w.card_root_scale Y) := by
      rw [hm]
      exact (house_mul_le _ _).trans (mul_le_mul hx h_loc_2056 (house_nonneg _) (mul_nonneg hK hr.le))
    have h2 : (K * w.card_root_scale Y) * (w.extension_set_of_finset ^ 4 * ((Y : ℝ) * N') / w.card_root_scale Y) = w.extension_set_of_finset ^ 4 * K * ((Y : ℝ) * N') := by
      field_simp
    calc w.extension_set_of_finset * house ((x * T.upper_half_plane_quadruple β N' o : 𝓞 L) : L) ≤ w.extension_set_of_finset * (w.extension_set_of_finset ^ 4 * K * ((Y : ℝ) * N')) :=
          mul_le_mul_of_nonneg_left (h1.trans h2.le) hc.le
      _ = w.extension_set_of_finset ^ 5 * K * ((Y : ℝ) * N') := by ring
  have hu' : house (u : L) ≤ (3 * w.extension_set_of_finset ^ 2 * S⁻¹ ^ 200) * w.card_root_scale Y := by
    calc house (u : L) ≤ 3 * w.extension_set_of_finset ^ 2 * w.galois_degree_bound Y S := hu
      _ ≤ 3 * w.extension_set_of_finset ^ 2 * (w.card_root_scale Y * S⁻¹ ^ 200) := by gcongr
      _ = (3 * w.extension_set_of_finset ^ 2 * S⁻¹ ^ 200) * w.card_root_scale Y := by ring
  have h_le_5307 : w.extension_set_of_finset ^ 5 ≤ w.extension_set_of_finset ^ 7 := pow_le_pow_right₀ hc1 (by norm_num)
  have h_loc_9592 : 0 ≤ w.extension_set_of_finset ^ 5 := by positivity
  constructor
  · refine (key u _ (by positivity) hu').trans ?_
    have : w.extension_set_of_finset ^ 5 * (3 * w.extension_set_of_finset ^ 2 * S⁻¹ ^ 200) = 3 * w.extension_set_of_finset ^ 7 * S⁻¹ ^ 200 := by ring
    rw [this]
    have h7 : 0 ≤ w.extension_set_of_finset ^ 7 * S⁻¹ ^ 200 := by positivity
    nlinarith
  · have hsum : house ((u + T.u P : 𝓞 L) : L) ≤ (3 * w.extension_set_of_finset ^ 2 * S⁻¹ ^ 200 + S⁻¹ ^ 300) * w.card_root_scale Y := by
      have ha : ((u + T.u P : 𝓞 L) : L) = (u : L) + (T.u P : L) := rfl
      rw [ha]
      have height_linear_forms_le : house (T.u P : L) ≤ S⁻¹ ^ 300 * w.card_root_scale Y :=
        (T.house_le_scaled_bound P hP).trans (mul_le_mul_of_nonneg_right hζ hr.le)
      calc house ((u : L) + (T.u P : L)) ≤ house (u : L) + house (T.u P : L) := house_add_le _ _
        _ ≤ (3 * w.extension_set_of_finset ^ 2 * S⁻¹ ^ 200) * w.card_root_scale Y + S⁻¹ ^ 300 * w.card_root_scale Y := add_le_add hu' height_linear_forms_le
        _ = _ := by ring
    refine (key _ _ (by positivity) hsum).trans ?_
    have h_le_4445 : w.extension_set_of_finset ^ 5 * S⁻¹ ^ 300 ≤ w.extension_set_of_finset ^ 7 * S⁻¹ ^ 200 := mul_le_mul h_le_5307 hs' (by positivity) (by positivity)
    have : w.extension_set_of_finset ^ 5 * (3 * w.extension_set_of_finset ^ 2 * S⁻¹ ^ 200 + S⁻¹ ^ 300) =
        3 * w.extension_set_of_finset ^ 7 * S⁻¹ ^ 200 + w.extension_set_of_finset ^ 5 * S⁻¹ ^ 300 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) hq

end com_125.Field.Quantitative_1.FieldMeasureScaling
