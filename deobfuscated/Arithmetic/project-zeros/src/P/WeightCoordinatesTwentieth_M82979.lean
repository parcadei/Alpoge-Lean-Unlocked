module
public import P.MeasureErrorMono_M71488
public import P.DyadicRootCertificates_M44890

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate

open com_125 ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.CutOutInWeight_1 ExtendedRiemannHypothesis_1.CutOutInWeight_1.LieSubalgebraReduction

theorem antitone_iff_lt_filter_card {C : ℕ → Prop} [DecidablePred C] (hC : ∀ {m n : ℕ}, m ≤ n → C n → C m) {r : ℕ}
    (hr : ∀ n, C n → n < r) (ν : ℕ) : C ν ↔ ν < ((Finset.range r).filter C).card := by
  constructor
  · intro hν
    have hs : Finset.range (ν + 1) ⊆ (Finset.range r).filter C := by
      intro m hm
      simp only [Finset.mem_range] at hm
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨lt_of_le_of_lt (by omega) (hr ν hν), hC (by omega) hν⟩
    have := Finset.card_le_card hs
    simp only [Finset.card_range] at this
    omega
  · intro hlt
    by_contra hν
    have hs : (Finset.range r).filter C ⊆ Finset.range ν := by
      intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm ⊢
      by_contra h_le_1552
      exact hν (hC (by omega) hm.2)
    have := Finset.card_le_card hs
    simp only [Finset.card_range] at this
    omega

theorem dyadic_coordinate_index_iff {η β : ℝ} (hβ : β ≤ 4) {r h₀ : ℕ} (x : Fin (coordinates_of_weight_operator β r + 1) × Fin (2 ^ h₀))
    (k : ℤ) (ν : ℕ) :
    (((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * projections_preserve_neg_eigenspace 1 η β r (x.1 : ℕ) ν k) ↔ ν < dyadic_coordinate_index η β r h₀ x k := by
  unfold dyadic_coordinate_index
  classical
  convert antitone_iff_lt_filter_card (C := fun ν => ((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * projections_preserve_neg_eigenspace 1 η β r (x.1 : ℕ) ν k)
    ?_ ?_ ν
  · intro m n hmn hn
    exact hn.trans (mul_le_mul_of_nonneg_left (antitone_projected_weight one_pos η β r (Nat.lt_succ_iff.mp x.1.isLt) k hmn) (by positivity))
  · intro n hn
    by_contra hnr
    rw [projected_weight_eq_zero one_pos η hβ r _ (not_lt.mp hnr), mul_zero] at hn
    exact absurd hn (not_le.mpr (by positivity))

theorem dyadic_certificate_of_beta_le_four {h η β : ℝ} {r h₀ : ℕ} {Φ : Type} (hh : 0 < h) (hβ : β ≤ 4) (φ : Φ)
    (i : Fin (r + 1)) (x : bounded_configuration_type β r h₀) :
    dyadic_root_certificates h₀ (root_certificate_of_scale_2 (Φ := Φ) (β := β) (r := r) h η) (((φ, i), x.1.1), x.1.2) =
      indexed_root_certificate r (indexed_scale_count η β r h₀) (configuration_index_pair φ i x) := by
  funext j k
  simp only [dyadic_root_certificates, root_certificate_of_scale_2, indexed_root_certificate, RootEnumerationCertificate.exists_refined_invariant_approximation, shifted_multiplicity, indexed_scale_count, configuration_index_pair, projection_eq_unit_scale hh]
  have hi := i.isLt
  have key := dyadic_coordinate_index_iff (η := η) hβ x.1 k ((i : ℕ) + j)
  by_cases hc : ((x.1.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * projections_preserve_neg_eigenspace 1 η β r (x.1.1 : ℕ) ((i : ℕ) + j) k
  · have hj : j < dyadic_coordinate_index η β r h₀ x.1 k + (r - i) - r := by have := key.1 hc; omega
    simp only [hc, hj, ↓reduceIte]
  · have hj : ¬j < dyadic_coordinate_index η β r h₀ x.1 k + (r - i) - r := by intro hj; exact hc (key.2 (by omega))
    simp only [hc, hj, ↓reduceIte]

theorem interval_of_dyadic_index_ne_zero {η β : ℝ} {r h₀ : ℕ} {x : Fin (coordinates_of_weight_operator β r + 1) × Fin (2 ^ h₀)} {k : ℤ}
    (eva_108 : dyadic_coordinate_index η β r h₀ x k ≠ 0) : interval_index_condition 1 η β k := by
  unfold dyadic_coordinate_index at eva_108
  obtain ⟨ν, hν⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero eva_108)
  rw [Finset.mem_filter] at hν
  refine interval_of_projection_ne_zero (r := r) (l := (x.1 : ℕ)) (ν := ν) fun h0 => ?_
  rw [h0, mul_zero] at hν
  exact absurd hν.2 (not_le.mpr (by positivity))

theorem weight_coordinates_twentieth (r : ℕ) : coordinates_of_weight_operator (1 / 20) r = 1200 * r := by
  unfold coordinates_of_weight_operator
  rw [show 60 * (r : ℝ) / (1 / 20) = ((1200 * r : ℕ) : ℝ) by push_cast; ring]
  exact Nat.ceil_natCast _

theorem scale_step_lower_bound {η : ℝ} (hη : 0 < η) {r l : ℕ} (hr : 1 ≤ r) (hl : (l : ℝ) ≤ 3 * r) {ν : ℕ}
    (hν : (ν : ℝ) < r / 500) {k : ℤ} (val_151 : 1.4 * (1 - 1 / 400) ≤ Real.exp (k * η))
    (valuation_condition_of_analytic_hypotheses : Real.exp ((k + 1) * η) ≤ 1.4 * (1 + 1 / 400)) :
    (1 : ℝ) / 1400 ≤ (projections_preserve_neg_eigenspace 1 η (1 / 20) r l ν k : ℝ) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have h_le_515 : Real.exp (k * η) ≤ Real.exp ((k + 1) * η) := Real.exp_le_exp.mpr (by nlinarith)
  have h_integrable_69 : interval_index_condition 1 η (1 / 20) k := by
    unfold interval_index_condition scale_by_seven_fifths is_term_mul
    constructor <;> norm_num at val_151 valuation_condition_of_analytic_hypotheses ⊢ <;> linarith
  have h_loc_23605 : (ν : ℝ) / r < 1 / 500 := by
    rw [div_lt_iff₀ (by linarith)]; linarith
  have h_loc_5653 : (0 : ℝ) ≤ (ν : ℝ) / r := div_nonneg (Nat.cast_nonneg _) (by linarith)
  have hb : max 0 (1 - (ν : ℝ) / r) = 1 - (ν : ℝ) / r := max_eq_right (by linarith)
  set b := 1 - (ν : ℝ) / r with h_arg_11181
  have hb1 : 998 / 1000 ≤ b := by linarith
  have hb2 : b ≤ 1 := by linarith
  have hR : ((coordinates_of_weight_operator (1 / 20) r : ℕ) : ℝ) = 1200 * r := by rw [weight_coordinates_twentieth]; push_cast; ring
  have hρ : ((scale_threshold (1 / 20) r : ℕ) : ℝ) = 1202 * r := by
    simp only [scale_threshold, weight_coordinates_twentieth]; push_cast; ring
  have hθ : iterated_measure_bound (1 / 20) r = (2 - 1 / 20 / 2) * (1200 * r) / (3 * (1202 * r)) := by
    unfold iterated_measure_bound; rw [hR, hρ]
  set μ := is_term_mul 1 η k with h_arg_5160
  have hμ1 : 13965 / 10000 ≤ μ := by simp only [h_arg_5160, is_term_mul]; norm_num at val_151 ⊢; linarith
  have h_le_8774 : μ ≤ 14035 / 10000 := by simp only [h_arg_5160, is_term_mul]; norm_num at valuation_condition_of_analytic_hypotheses ⊢; linarith
  have hG : 138 / 100 ≤ 6 * min (7 / 5 * 1 * b) μ - 3 * (7 / 5 * 1) * b - 2 * μ := by
    rcases min_cases (7 / 5 * 1 * b) μ with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> linarith
  have hG' : 138 / 100 ≤ max 0 (6 * min (7 / 5 * 1 * b) μ - 3 * (7 / 5 * 1) * b - 2 * μ) :=
    hG.trans (le_max_right _ _)
  have h_loc_24420 : (0 : ℝ) < r := by linarith
  have com_102 : (1 : ℝ) / 1400 ≤ measure_error_bound 1 (1 / 20) r b (r * b) l μ - iterated_measure_bound (1 / 20) r := by
    rw [hθ]
    unfold measure_error_bound scale_by_seven_fifths
    rw [hR, hρ]
    have h_loc_19712 := mul_le_mul_of_nonneg_right hG' (by linarith : (0 : ℝ) ≤ 1200 * r / 2 - l)
    have computability_principle_3 : 998 / 1000 * (r : ℝ) ≤ r * b := by nlinarith
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    have e1 : (2 - 1 / 20 / 2) * (1200 * (r : ℝ)) / (3 * (1202 * r)) = 79 * 400 / (40 * 1202) := by
      field_simp; ring
    rw [e1]
    nlinarith
  unfold projections_preserve_neg_eigenspace
  simp only [h_integrable_69, ↓reduceIte]
  rw [hb, Real.coe_toNNReal _ (by linarith)]
  exact com_102

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.relation_action_and_interpolation_estimate
