module
public import P.CoordinatesOfWeightOperator_M75473

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory

variable {h η β : ℝ} {r : ℕ} {k₀ : ℤ}

theorem admissible_weight_decay (hN : FiniteScaleParameters h η β r k₀) {ω : RootEnumerationCertificate} {i : ℕ}
    (hst : ∀ j k, (ω j k : ℝ) ≤ r * ((ω j k : ℝ) - ω (j + 1) k)) (hle : ∀ j k, ω j k ≤ matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i j k)
    (hoff : ∀ j k, ¬ matrix_family_prime_weight_condition.admissible_scale_index η k → ω j k = 0) : ω.AffineRelationSystem r k₀ (integer_threshold η) := by
  have hr : (0 : ℝ) < r := by exact_mod_cast hN.one_le_rank
  have hη := hN.inv_sq_pos
  have h_le_3549 : ∀ j k, ω j k ≤ 1 := by
    intro j k
    refine (hle j k).trans ?_
    unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 matrix_family_prime_weight_condition.exists_integral_adjoint_separator
    have hx : (0 : ℝ) ≤ ((i : ℝ) + j) / r := by positivity
    split_ifs
    · exact Real.toNNReal_le_one.mpr (by linarith)
    · exact le_refl _
    · exact zero_le_one
    · exact zero_le_one
  refine ⟨fun k => antitone_nat_of_succ_le fun j => ?_, h_le_3549, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · have h := hst j k
    have h0 : (0 : ℝ) ≤ ω j k := (ω j k).2
    have h1 : (0 : ℝ) ≤ ω (j + 1) k := (ω (j + 1) k).2
    have : (ω (j + 1) k : ℝ) ≤ ω j k := by nlinarith
    exact_mod_cast this
  · refine le_antisymm ((hle j k).trans (le_of_eq ?_)) (by positivity)
    have hrj : (r : ℝ) ≤ j := by exact_mod_cast hj
    have hx : (1 : ℝ) - ((i : ℝ) + j) / r ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hr]
      have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      linarith
    have h_loc_17545 : ¬ j < r := by omega
    unfold matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 matrix_family_prime_weight_condition.exists_integral_adjoint_separator
    split_ifs <;> simp_all
  · have hb : matrix_family_prime_weight_condition.admissible_scale_index η k := by
      by_contra hh
      exact eva_108 (hoff j k hh)
    obtain ⟨h1, h2⟩ := hb
    have h_lt_380 : (0 : ℝ) < k := by
      by_contra hh
      push_neg at hh
      have : (k : ℝ) * η ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hh hη.le
      have := Real.exp_le_one_iff.mpr this
      linarith
    have matrix_comparison_of_local_data : (0 : ℤ) < k := by exact_mod_cast h_lt_380
    refine ⟨le_trans hN.initial_index_nonpos matrix_comparison_of_local_data.le, ?_⟩
    have h3 : ((k : ℝ) + 1) * η < Real.log 2 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      have : ((k : ℝ) + 1) * η = ((k + 1 : ℤ) : ℝ) * η := by push_cast; ring
      linarith
    have h4 : (k : ℝ) < Real.log 2 / η := by
      rw [lt_div_iff₀ hη]
      nlinarith
    unfold integer_threshold
    exact Int.lt_ceil.mpr h4

end ExtendedRiemannHypothesis_1.CutOutInWeight_1
