module

public import P.ExistsRationalShiftDiagonal_M80313

@[expose] public section

open Finset Filter Topology

namespace Ari_102

open finite_index_family_2

namespace IndexedSum

def finite_ball_tensor_functional_bound (ε : ℝ) (m q : ℕ) : Prop := ∀ (h k : ℕ), 0 < h →
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (MarkedLabel → Q) → ℚ) (τ : IntegralityAndDegreeGrowthBounds (2 * m * h) k)
    (μ : EquivariantResidueModel (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : MonotoneTensorFunctional (FiniteSetWithZeroAndFinset m)) (σ : ℝ), finite_ball_distance_condition F.d →
    (∀ α, F.val (is_term_eval_section (L 0) (target α)) ≤ σ) →
    F.val (is_term_eval_section (bal_100 L τ) fun e => split_weight_coordinates (rescale_ultrascale e)) + h * k * q * Real.log (Fintype.card Q) * ball_distance_bound F.d ≤
      ((∑ s, (μ s : ℝ)) * σ + (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
      (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q)

abbrev valuation_operator_compatibility (g k : ℕ) := {p : IntegralityAndDegreeGrowthBounds g k × (EquivariantResidueModel g → Fin (k + 1)) // ∀ s, (p.2 s : ℕ) ≤ p.1 s 0}

def valuation_chart_of_transcendental {g k : ℕ} (p : valuation_operator_compatibility g k) : ℕ := ∑ s, (p.1.2 s : ℕ)

theorem card_residue_model (g : ℕ) : Fintype.card (EquivariantResidueModel g) = g ^ 2 := by simp

theorem valuation_index_le_dimension_squared_mul {g k : ℕ} (p : valuation_operator_compatibility g k) : valuation_chart_of_transcendental p ≤ k * g ^ 2 := by
  have : valuation_chart_of_transcendental p ≤ ∑ _s : EquivariantResidueModel g, k := sum_le_sum fun s _ => Nat.lt_succ_iff.1 (p.1.2 s).2
  rwa [sum_const, card_univ, card_residue_model, smul_eq_mul, mul_comm] at this

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q : ℕ} {ε : ℝ}

def finite_ball_functional (q : ℕ) (B : (Moc_101 (2 * m * h) → Fin k → Q) → ℚ) :
    (FiniteSetWithZeroAndFinset m → (Moc_101 (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℚ :=
  exists_bounded_integer_kernel_generators (push (fun e => split_weight_coordinates (rescale_ultrascale e)) B) (exists_rational_shift_diagonal m (Fin (h * k * q) → Q))

noncomputable def valuation_error_term (ε : ℝ) (q : ℕ) (p : valuation_operator_compatibility (2 * m * h) k) : ℝ :=
  (k * (2 * m * h : ℕ) ^ 2 - valuation_chart_of_transcendental p) * 4 / (2 * m * h : ℕ) + (5 * ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2))

theorem valuation_error_nonneg (hε : 0 ≤ ε) (p : valuation_operator_compatibility (2 * m * h) k) : 0 ≤ valuation_error_term ε q p := by
  have : (0 : ℝ) ≤ k * (2 * m * h : ℕ) ^ 2 - valuation_chart_of_transcendental p := sub_nonneg.2 (by exact_mod_cast valuation_index_le_dimension_squared_mul p)
  unfold valuation_error_term
  positivity

theorem log_weight_error_bound [Nonempty Q] (F : MonotoneTensorFunctional (FiniteSetWithZeroAndFinset m)) (B : (Moc_101 (2 * m * h) → Fin k → Q) → ℚ) :
    F.val (is_term_eval_section (finite_ball_functional q B) id) ≤
      F.val (is_term_eval_section B fun e => split_weight_coordinates (rescale_ultrascale e)) + h * k * q * Real.log (Fintype.card Q) * ball_distance_bound F.d := by
  refine (F.mat_101 _ _ _).trans (add_le_add (le_of_eq (F.push' _ _ _)) (le_of_eq ?_))
  rw [diagonal_tensor_log_card]
  simp [mul_comm]

theorem sum_log_choose_le {g : ℕ} (μ : EquivariantResidueModel g → ℕ) (hμ : ∀ s, μ s ≤ k) :
    ∑ s, Real.log (k.choose (μ s)) ≤ g ^ 2 * (k * Real.log 2) := by
  have : ∑ s, Real.log (k.choose (μ s)) ≤ ∑ _s : EquivariantResidueModel g, k * Real.log 2 := sum_le_sum fun s _ => by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.choose_pos (hμ s)) (by exact_mod_cast Nat.choose_le_two_pow ..)
  rwa [sum_const, card_univ, card_residue_model, nsmul_eq_mul, Nat.cast_pow] at this

theorem finite_ball_functional_bound [Nonempty Q] (hb : finite_ball_tensor_functional_bound ε m q) (hm : 0 < m) (hh : 0 < h)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (L : Fin 3 → (MarkedLabel → Q) → ℚ) (p : valuation_operator_compatibility (2 * m * h) k)
    (F : MonotoneTensorFunctional (FiniteSetWithZeroAndFinset m)) (σ : ℝ) (hF : finite_ball_distance_condition F.d) (hσ : ∀ α, F.val (is_term_eval_section (L 0) (target α)) ≤ σ) :
    F.val (is_term_eval_section (finite_ball_functional q (bal_100 L p.1.1)) id) ≤
      valuation_chart_of_transcendental p / (2 * m * h : ℕ) * σ + valuation_error_term ε q p * Real.log (Fintype.card Q) := by
  refine (log_weight_error_bound F _).trans ((hb h k hh Q L p.1.1 (fun s => p.1.2 s) p.2 F σ hF hσ).trans ?_)
  have h_loc_19636 := sum_log_choose_le (fun s => (p.1.2 s : ℕ)) fun s => Nat.lt_succ_iff.1 (p.1.2 s).2
  rw [← Nat.cast_sum, ← valuation_chart_of_transcendental, valuation_error_term]
  have hg : (0 : ℝ) < (2 * m * h : ℕ) := by positivity
  generalize ((2 * m * h : ℕ) : ℝ) = g at *
  generalize Real.log (Fintype.card Q) = u at *
  generalize ∑ s, Real.log (k.choose (p.1.2 s)) = names at *
  have h1 : names / g ≤ ε * k * g * u := by
    rw [div_le_iff₀ hg]
    have := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ g ^ 2 * k)
    nlinarith
  have h2 : (valuation_chart_of_transcendental p * σ + (k * g ^ 2 - valuation_chart_of_transcendental p) * (4 * u) + 4 * names) / g =
      valuation_chart_of_transcendental p / g * σ + (k * g ^ 2 - valuation_chart_of_transcendental p) * 4 / g * u + 4 * (names / g) := by ring
  rw [h2]
  nlinarith

theorem geodesic_tensor_case_analysis [Nonempty Q] (hb : finite_ball_tensor_functional_bound ε m q) (hm : 0 < m) (hh : 0 < h) (hε : 0 ≤ ε)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (L : Fin 3 → (MarkedLabel → Q) → ℚ) {D : (MarkedLabel → Q) → ℚ}
    (hD : ∀ (F : MonotoneTensorFunctional (FiniteSetWithZeroAndFinset m)) y, F.val (is_term_eval_section (L 0) y) ≤ F.val (is_term_eval_section D y)) (p : valuation_operator_compatibility (2 * m * h) k)
    (F : MonotoneTensorFunctional (FiniteSetWithZeroAndFinset m)) :
    F.val (is_term_eval_section (finite_ball_functional q (bal_100 L p.1.1)) id) ≤ valuation_chart_of_transcendental p / (2 * m * h : ℕ) * F.val (is_term_eval_section (eli_100 m D) id) +
      valuation_error_term ε q p * F.val (is_term_eval_section (affine_relation_bifiltration_transfer (finite_ball_pairs_1 m) ball_pair_distance (Real.log (Fintype.card Q))) id) := by
  obtain ⟨s, hs, hd, hgauge⟩ := F.exists_period_endomorphism (ball_pair_weight_pos hm)
  have hu0 : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  have hc := valuation_error_nonneg (q := q) hε p
  have h_loc_21325 := mul_le_mul_of_nonneg_left (hgauge _ hu0) hc
  have key : ∀ s', s < s' → F.val (is_term_eval_section (finite_ball_functional q (bal_100 L p.1.1)) id) ≤
      valuation_chart_of_transcendental p / (2 * m * h : ℕ) * F.val (is_term_eval_section (eli_100 m D) id) + valuation_error_term ε q p * Real.log (Fintype.card Q) * s' := by
    intro s' hs'
    have h0 : 0 < s' := hs.trans_lt hs'
    have hF := inverse_scale_ball_bound F h0 fun e he =>
      (hd e he).trans (mul_le_mul_of_nonneg_right hs'.le (ball_pair_weight_pos hm e he).le)
    have := finite_ball_functional_bound hb hm hh hu L p _ _ hF fun α => (hD _ _).trans (functional_le_elimination_bound _ D α)
    rw [MonotoneTensorFunctional.weighted_scale_apply, MonotoneTensorFunctional.weighted_scale_apply, inv_mul_le_iff₀ h0] at this
    refine this.trans_eq ?_
    field_simp
  have hlim : Tendsto (fun s' => valuation_chart_of_transcendental p / (2 * m * h : ℕ) * F.val (is_term_eval_section (eli_100 m D) id) +
      valuation_error_term ε q p * Real.log (Fintype.card Q) * s') (𝓝[>] s) (𝓝 (valuation_chart_of_transcendental p / (2 * m * h : ℕ) *
        F.val (is_term_eval_section (eli_100 m D) id) + valuation_error_term ε q p * Real.log (Fintype.card Q) * s)) :=
    (Continuous.tendsto (by fun_prop) s).mono_left nhdsWithin_le_nhds
  refine (ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)).trans ?_
  linarith

end IndexedSum

end Ari_102
