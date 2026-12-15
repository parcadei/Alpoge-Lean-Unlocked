module
public import P.FiniteMeasureBoundPos_M41275
public import P.DepthLeExplicitBound_M14348

@[expose] public section

noncomputable section
namespace com_125.ValuativeRankOneBounds

open com_125.RealMeasure_1 MeasureTheory Set
open scoped ENNReal

def scale_cutoff_2 (B₁ : ℕ) (c μ : ℝ) : ℕ := ((Finset.range (finite_measure_bound_3 B₁)).filter fun i => c < indexed_mass_bound B₁ μ i).card

def hom_congruence_of_trace_nondegenerate (B₁ : ℕ) (c μ : ℝ) : ℕ := max 1 (scale_cutoff_2 B₁ c μ)

theorem lt_mass_of_lt_cutoff {B₁ : ℕ} {c μ : ℝ} {i : ℕ} (h : i < scale_cutoff_2 B₁ c μ) :
    c < indexed_mass_bound B₁ μ i := by
  by_contra hle
  push_neg at hle
  have hsub : (Finset.range (finite_measure_bound_3 B₁)).filter (fun j => c < indexed_mass_bound B₁ μ j) ⊆
      Finset.range i := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_range]
    by_contra hji
    push_neg at hji
    exact absurd (lt_of_lt_of_le hj.2 (indexed_mass_bound_antitone B₁ μ hji)) (not_lt.mpr hle)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have h_loc_18314 : scale_cutoff_2 B₁ c μ ≤ i := hcard
  omega

theorem lt_cutoff_of_lt_mass {B₁ : ℕ} {c μ : ℝ} {i : ℕ} (hi : i < finite_measure_bound_3 B₁)
    (h : c < indexed_mass_bound B₁ μ i) : i < scale_cutoff_2 B₁ c μ := by
  have hsub : Finset.range (i + 1) ⊆
      (Finset.range (finite_measure_bound_3 B₁)).filter (fun j => c < indexed_mass_bound B₁ μ j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, lt_of_lt_of_le h (indexed_mass_bound_antitone B₁ μ (by omega))⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  have h_loc_18314 : i + 1 ≤ scale_cutoff_2 B₁ c μ := hcard
  omega

theorem mass_le_of_cutoff_le {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) {j : ℕ}
    (hj : scale_cutoff_2 B₁ c μ ≤ j) : indexed_mass_bound B₁ μ j ≤ c := by
  by_contra hlt
  push_neg at hlt
  rcases lt_or_ge j (finite_measure_bound_3 B₁) with hjm | hjm
  · have h_loc_18314 := lt_cutoff_of_lt_mass hjm hlt
    omega
  · have h4 : 4 ≤ finite_measure_bound_3 B₁ := by unfold finite_measure_bound_3; omega
    have h_loc_17545 : (finite_measure_bound_3 B₁ : ℝ) / 8 + 2 ≤ j := by
      have a : (4 : ℝ) ≤ finite_measure_bound_3 B₁ := by exact_mod_cast h4
      have b : (finite_measure_bound_3 B₁ : ℝ) ≤ j := by exact_mod_cast hjm
      linarith
    rw [indexed_mass_bound_eq_zero hμ                  h_loc_17545] at hlt
    linarith

theorem finite_measure_bound_pos (B₁ : ℕ) : (0 : ℝ) < finite_measure_bound_3 B₁ := by
  have h : 0 < finite_measure_bound_3 B₁ := by unfold finite_measure_bound_3; omega
  exact_mod_cast h

theorem scale_cutoff_le_depth_add {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    μ * scale_cutoff_2 B₁ c μ ≤ depth (finite_measure_bound_3 B₁) c μ + 6 * μ := by
  have hd : 0 ≤ depth (finite_measure_bound_3 B₁) c μ := ENNReal.toReal_nonneg
  rcases le_or_gt (scale_cutoff_2 B₁ c μ) 6 with hk | hk
  · have abv_100 : (scale_cutoff_2 B₁ c μ : ℝ) ≤ 6 := by exact_mod_cast hk
    have := mul_le_mul_of_nonneg_left abv_100 hμ.le
    linarith
  · have h_le_3753 : 6 ≤ scale_cutoff_2 B₁ c μ - 1 := by omega
    have hW : c < indexed_mass_bound B₁ μ (scale_cutoff_2 B₁ c     μ - 1) := lt_mass_of_lt_cutoff (by omega)
    have h_loc_13875 : 0 < indexed_mass_bound B₁ μ (scale_cutoff_2 B₁  c μ - 1) := lt_of_le_of_lt hc hW
    have h1 : ENNReal.ofReal c < ENNReal.ofReal  (indexed_mass_bound B₁ μ (scale_cutoff_2 B₁ c μ - 1)) :=
      (ENNReal.ofReal_lt_ofReal_iff h_loc_13875).2 hW
    have h2 := mass_le_shifted_filtration hB₁ hμ h_le_3753
    have hcast : ((scale_cutoff_2 B₁ c μ - 1 : ℕ) :     ℝ) = (scale_cutoff_2 B₁ c μ : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    have abv_100 : (6 : ℝ) ≤ ((scale_cutoff_2 B₁ c μ - 1 : ℕ) : ℝ) := by exact_mod_cast h_le_3753
    have wed_100 : 0 < (((scale_cutoff_2 B₁ c μ - 1 : ℕ) : ℝ) - 5) * μ := mul_pos (by linarith) hμ
    have h3 := le_depth_of_lt_filtration_value (finite_measure_bound_pos                  B₁) wed_100 (lt_of_lt_of_le h1 h2)
    rw [hcast] at h3
    linarith

theorem depth_le_mul_count {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    depth (finite_measure_bound_3 B₁) c μ ≤ μ * hom_congruence_of_trace_nondegenerate B₁ c μ := by
  have hL : 1 ≤ hom_congruence_of_trace_nondegenerate B₁ c μ := le_max_left _ _
  have hW : indexed_mass_bound B₁ μ (hom_congruence_of_trace_nondegenerate B₁ c μ) ≤ c := mass_le_of_cutoff_le hc hμ (le_max_right _ _)
  by_contra hlt
  push_neg at hlt
  have hL' : (1 : ℝ) ≤ hom_congruence_of_trace_nondegenerate B₁ c μ := by exact_mod_cast hL
  have wed_100 : 0 < (hom_congruence_of_trace_nondegenerate B₁ c μ : ℝ) * μ := mul_pos (by linarith) hμ
  have h1 := of_real_lt_filtration_value (finite_measure_bound_pos B₁) wed_100 (by linarith)
  have h2 := filtration_le_indexed_mass hB₁ hμ hL
  have h3 : ENNReal.ofReal (indexed_mass_bound B₁ μ (hom_congruence_of_trace_nondegenerate B₁ c μ)) ≤ ENNReal.ofReal c :=
    ENNReal.ofReal_le_ofReal hW
  exact lt_irrefl _ (lt_of_lt_of_le h1 (h2.trans h3))

theorem mul_count_le_depth_add {B₁ : ℕ} (hB₁ : 2 ≤ B₁) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    μ * hom_congruence_of_trace_nondegenerate B₁ c μ ≤ depth (finite_measure_bound_3 B₁) c μ + 6 * μ := by
  have hd : 0 ≤ depth (finite_measure_bound_3 B₁) c μ := ENNReal.toReal_nonneg
  rcases Nat.eq_zero_or_pos (scale_cutoff_2 B₁ c μ) with h0 | hpos
  · have hl : hom_congruence_of_trace_nondegenerate B₁ c μ = 1 := by simp [hom_congruence_of_trace_nondegenerate, h0]
    rw [hl]
    push_cast
    linarith
  · have hl : hom_congruence_of_trace_nondegenerate B₁ c μ = scale_cutoff_2 B₁ c μ := by
      unfold hom_congruence_of_trace_nondegenerate
      exact max_eq_right hpos
    rw [hl]
    exact scale_cutoff_le_depth_add hB₁ hc hμ

theorem trace_congruence_antitone (B₁ : ℕ) (c : ℝ) : Antitone fun μ : ℝ => hom_congruence_of_trace_nondegenerate B₁ c μ := by
  intro μ μ' h
  show max 1 (scale_cutoff_2 B₁ c μ') ≤ max 1 (scale_cutoff_2 B₁ c μ)
  apply max_le_max le_rfl
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, lt_of_lt_of_le hi.2 (indexed_mass_antitone B₁ i h)⟩

theorem hom_congruence_eq_one_1 {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : (finite_measure_bound_3 B₁ : ℝ) / 3 ≤ μ) :
    hom_congruence_of_trace_nondegenerate B₁ c μ = 1 := by
  have h0 : scale_cutoff_2 B₁ c μ = 0 := by
    unfold scale_cutoff_2
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    rw [indexed_mass_eq_zero_of_large hμ i]
    exact not_lt.mpr hc
  simp [hom_congruence_of_trace_nondegenerate, h0]

theorem polynomial_cost_le_iterate {B₁ : ℕ} {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 < μ) :
    (hom_congruence_of_trace_nondegenerate B₁ c μ : ℝ) ≤ (finite_measure_bound_3 B₁ : ℝ) / 8 + 3 := by
  have hsub : (Finset.range (finite_measure_bound_3 B₁)).filter (fun i => c < indexed_mass_bound B₁ μ i) ⊆
      Finset.range ((B₁ + 6) / 2) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_range]
    have h_loc_17422 : (i : ℝ) < (finite_measure_bound_3 B₁ : ℝ) / 8 + 2 := by
      by_contra has_independent_restrictions
      push_neg at has_independent_restrictions
      have h0 := indexed_mass_bound_eq_zero hμ has_independent_restrictions
      rw [h0] at hi
      linarith [hi.2]
    have hw : (finite_measure_bound_3 B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by unfold finite_measure_bound_3; push_cast; ring
    rw [hw] at h_loc_17422
    have h2 : (2 * (i : ℝ)) < (B₁ : ℝ) + 5 := by linarith
    have h2' : 2 * i < B₁ + 5 := by exact_mod_cast h2
    omega
  have h_loc_20465 : scale_cutoff_2 B₁ c μ ≤ (B₁ + 6) / 2 := by
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    exact hcard
  have h_loc_9611 : hom_congruence_of_trace_nondegenerate B₁ c μ ≤ (B₁ + 6) / 2 := by
    unfold hom_congruence_of_trace_nondegenerate
    exact max_le (by omega) h_loc_20465
  have h1 : (((B₁ + 6) / 2 : ℕ) : ℝ) ≤ ((B₁ + 6 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) := Nat.cast_div_le
  have h2 : (hom_congruence_of_trace_nondegenerate B₁ c μ : ℝ) ≤ (((B₁ + 6) / 2 : ℕ) : ℝ) := Nat.cast_le.mpr h_loc_9611
  have hw : (finite_measure_bound_3 B₁ : ℝ) = 4 * ((B₁ : ℝ) + 1) := by unfold finite_measure_bound_3; push_cast; ring
  rw [hw]
  have h_loc_21736 : ((B₁ + 6 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) = ((B₁ : ℝ) + 6) / 2 := by push_cast; ring
  linarith

end com_125.ValuativeRankOneBounds
