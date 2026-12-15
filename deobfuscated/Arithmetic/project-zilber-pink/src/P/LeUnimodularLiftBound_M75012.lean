module

public import P.RationalConfigurationWeight_M66848
public import P.InertiaActionOfFiniteOrder_M07424
import P.RelationIntegralRescaling_M19788
import P.MatrixFamilySumBound_M83908

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
open FiniteAverages_2
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ}

set_option linter.unusedSectionVars false

omit [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] in
theorem theta_error_entry_apply (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (j : ℕ) : theta_error_entry s I E j = fun v a => statistic_error_matrix s I E j v a.1 := by
  funext v a
  rcases v with (_ | _) | _ <;> rcases a with ⟨_ | _, _⟩ <;> rfl

theorem centered_value_ne_zero [Nonempty ρ] {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {Q : configuration_space indexed_three_by_three_matrix → Prop} (hs : s.theta_value_entry_nonvanishing Q) {j : ℕ}
    (hj : #I ≤ j) :
    tendsto_centered_value_log s I E j ≠ 0 := by
  intro h0
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  obtain ⟨ω⟩ := CMFieldProperties_1.nonempty_blowup_comparison hj
  have := congrFun h0 (theta_pair_index_map s I E j r i ω)
  rw [centered_value_theta_pair, hi r] at this
  simp at this

theorem integral_centered_log_value (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (j : ℕ) : Integral (tendsto_centered_value_log s I E j) :=
  exponential_interval_indicator_integral

theorem nonzero_term_has_balanced_counts {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {j n : ℕ} {τ} (h : rational_configuration_weight_1 s I E j n τ ≠ 0) :
    ∑ i, left_exponent_1 τ i = n ∧ ∑ r, right_coordinate_count τ r = n := by
  obtain ⟨r, i, -, ho⟩ := exists_theta_index_pattern h
  exact ⟨by rw [← ho.homogeneous_gradient_estimate, sum_lift_eq], by rw [← ho.row, sum_lift_eq]⟩

private def unimodular_lift_bound_2 (E : Finset ℝ) : ℝ := ∑ e ∈ E, |e|

private theorem finite_set_bound_nonnegative (E : Finset ℝ) : 0 ≤ unimodular_lift_bound_2 E :=
  sum_nonneg fun e _ => abs_nonneg e

private theorem le_unimodular_lift_bound {e : ℝ} (he : e ∈ E) : e ≤ unimodular_lift_bound_2 E :=
  (le_abs_self e).trans (single_le_sum (f := fun e => |e|) (fun e _ => abs_nonneg e) he)

theorem planar_configuration_integral_le (hE : ∀ e ∈ E, 0 < e) : ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), 0 ≤ L →
    L ≤ Flat.half_support_integral (planar_configuration E j L) ∧ Flat.half_support_integral (planar_configuration E j L) ≤ L + K * det_scaled_evaluations_eq_smul j := by
  refine ⟨Real.pi * unimodular_lift_bound_2 E, fun j L hL => ?_⟩
  have hw : 0 ≤ det_scaled_evaluations_eq_smul j := Real.sqrt_nonneg _
  have hδ := mul_nonneg (finite_set_bound_nonnegative E) hw
  have h_loc_22810 : dist (0 : double_block_equiv) !₂[0, L] = L := by
    simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.sqrt_sq hL]
  have hp := half_support_integral_pair (0 : double_block_equiv) !₂[0, L]
  rw [half_support_integral_eq_range, h_loc_22810] at hp
  rw [half_support_integral_eq_range]
  refine ⟨h_loc_22810.symm.le.trans (dist_le_set_bound (Set.finite_range _).isBounded ⟨.inl false, rfl⟩
    ⟨.inl true, rfl⟩), ?_⟩
  have := width_le_add_pi_mul (K := Set.range (planar_configuration E j L))
    (Set.finite_range ![0, !₂[0, L]]).isBounded hδ ?_
  · linarith
  rintro _ ⟨(_ | _) | e, rfl⟩
  · exact ⟨_, ⟨0, rfl⟩, by simpa [planar_configuration] using hδ⟩
  · exact ⟨_, ⟨1, rfl⟩, by simpa [planar_configuration] using hδ⟩
  · refine ⟨_, ⟨0, rfl⟩, ?_⟩
    simpa [planar_configuration, EuclideanSpace.norm_eq, Fin.sum_univ_two, 
      Real.sqrt_sq (mul_nonneg (hE e e.2).le hw)] using
      mul_le_mul_of_nonneg_right (le_unimodular_lift_bound e.2) hw

section absolute_value_extension_estimate
variable {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {j n : ℕ} {τ : real_matrix_index E → κ ⊕ ρ → ℕ}

private theorem configuration_weight_bound (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) (hn : 0 < n) (h : rational_configuration_weight_1 s I E j n τ ≠ 0) :
    BoundedPermutationWeights (rational_configuration_weight_1 s I E j n τ) (fun e : E => e * det_scaled_evaluations_eq_smul j) (unimodular_lift_bound_2 E * det_scaled_evaluations_eq_smul j)
      (coordinate_stabilizer (rational_configuration_weight_1 s I E j n τ)) (coordinate_perm_hom _) := by
  obtain ⟨-, i, -, -⟩ := exists_theta_index_pattern h
  exact bounded_configuration_weights (fun c => (hs.1 c).2.1.mono) (finite_set_bound_nonnegative E)
    (fun e he => ⟨((hs.1 (i ⟨0, hn⟩)).2.2.1 e he).le, le_unimodular_lift_bound he⟩) h

private theorem configuration_influence_log_bound (hn : 0 < n) (h : rational_configuration_weight_1 s I E j n τ ≠ 0) :
    coordinate_influence (rational_configuration_weight_1 s I E j n τ) (.inl false) ≤
    coordinate_influence (rational_configuration_weight_1 s I E j n τ) (.inl true) + n * Real.log (Fintype.card κ) := by
  linarith [configuration_weight_false_le hn h, embedding_le_influence h]

private def matrix_family_bound (ρ κ : Type) [Fintype ρ] [Fintype κ] (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) : ℝ :=
  unimodular_lift_bound_2 E ^ 2 * (2 * (Real.log (Fintype.card (HomogeneousAdditionLaw I)) + Real.log (Fintype.card ρ) +
    Real.log (Fintype.card κ)))

private theorem scaled_influence_sq_le (hn : 0 < n) (h : rational_configuration_weight_1 s I E j n τ ≠ 0) (b : Bool) :
    coordinate_influence (rational_configuration_weight_1 s I E j n τ) (.inl b) * (unimodular_lift_bound_2 E * det_scaled_evaluations_eq_smul j) ^ 2 ≤ matrix_family_bound ρ κ I E * n := by
  have h1 := Real.log_natCast_nonneg (Fintype.card ρ)
  have h2 := Real.log_natCast_nonneg (Fintype.card κ)
  have hn' : (0 : ℝ) ≤ n := n.cast_nonneg
  have hL : coordinate_influence (rational_configuration_weight_1 s I E j n τ) (.inl b) ≤
      n * (CompatibleLieEmbedding I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) := by
    cases b
    · linarith [configuration_weight_false_le hn h, mul_nonneg hn' h1]
    · linarith [configuration_weight_true_le_log_card hn h, mul_nonneg hn' h2]
  have hc : 0 ≤ (n : ℝ) * unimodular_lift_bound_2 E ^ 2 := by positivity
  have h3 := mul_le_mul_of_nonneg_left (embedding_mul_sq_le_log_card I j) hc
  have h4 := mul_le_mul_of_nonneg_left (linear_coeff_sq_le_two j) (mul_nonneg hc (add_nonneg h1 h2))
  have h5 := mul_le_mul_of_nonneg_right hL (sq_nonneg (unimodular_lift_bound_2 E * det_scaled_evaluations_eq_smul j))
  unfold matrix_family_bound
  linarith

private theorem configuration_statistic_sum_bound (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) (hn : 0 < n)
    (h : rational_configuration_weight_1 s I E j n τ ≠ 0) :
    tensor_weight (rational_configuration_weight_1 s I E j n τ) (fun e : E => e * det_scaled_evaluations_eq_smul j) ≤
      ∑ c, left_exponent_1 τ c * configuration_statistic (s.x c) I j + unimodular_lift_bound_2 E * Real.log (Fintype.card κ) * n :=
  configuration_statistic_le_sum (fun c => (hs.1 c).2.1) (finite_set_bound_nonnegative E) (fun _ he => le_unimodular_lift_bound he) hn h

private theorem configuration_exponent_bound (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (j n : ℕ) (L D f : ℝ) τ, 2 ≤ L → 0 < n →
    0 ≤ D → rational_configuration_weight_1 s I E j n τ ≠ 0 →
    n * L * (CompatibleLieEmbedding I j + Real.log (Fintype.card ρ)) + ∑ i, left_exponent_1 τ i * configuration_statistic (s.x i) I j - D ≤ f →
    WronskianValuationBounds (rational_configuration_weight_1 s I E j n τ) (planar_configuration E j L) (f - 1)
      (coordinate_influence (rational_configuration_weight_1 s I E j n τ) (.inl true) - K * (D + n) / L) := by
  have hc := Real.log_natCast_nonneg (Fintype.card κ)
  have hM := finite_set_bound_nonnegative E
  have hQ : 0 ≤ matrix_family_bound ρ κ I E := by unfold matrix_family_bound; positivity
  have h_loc_10337 := mul_nonneg hM hc
  refine ⟨4 * (1 + unimodular_lift_bound_2 E * Real.log (Fintype.card κ) + Real.log (Fintype.card κ) +
    matrix_family_bound ρ κ I E), by linarith, fun j n L D f τ hL hn hD h hf => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have h_loc_3150 := (configuration_weight_bound hs hn h).wronskian_bounds_of_group_data (D := D + unimodular_lift_bound_2 E * Real.log (Fintype.card κ) * n + 1)
    (δ := n * Real.log (Fintype.card κ)) (Q := matrix_family_bound ρ κ I E * n) hL
    (by nlinarith [mul_nonneg h_loc_10337 (Nat.cast_nonneg (α := ℝ) n)]) (by positivity) (configuration_influence_log_bound hn h)
    (scaled_influence_sq_le hn h)
  rw [← planar_configuration_eq_axis E j L] at h_loc_3150
  have h2 := mul_le_mul_of_nonneg_left (configuration_weight_true_le_log_card hn h) (by linarith : (0 : ℝ) ≤ L)
  have h3 := configuration_statistic_sum_bound hs hn h
  intro G hG A _ _ _ k
  refine le_trans ?_ (h_loc_3150 G (by linarith) A k)
  gcongr _ + (_ - ?_ / _) * _
  all_goals nlinarith [half_support_integral_nonneg k, mul_nonneg h_loc_10337 hD, mul_nonneg hc hD, mul_nonneg hQ hD]

end absolute_value_extension_estimate

theorem rational_configuration_log_bound {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) :
    ∃ K : ℝ, ∀ (G : Flat) (j n : ℕ) (L : ℝ) τ,
    #I ≤ j → 1 ≤ L → 0 < n → rational_configuration_weight_1 s I E j n τ ≠ 0 →
    G.val (is_term_eval_section (rational_configuration_weight_1 s I E j n τ) (planar_configuration E j L)) ≤
      n * L * (CompatibleLieEmbedding I j + ∑ r, Real.negMulLog (right_coordinate_count τ r / n)) +
        ∑ i, left_exponent_1 τ i * configuration_statistic (s.x i) I j + K * n := by
  refine ⟨Real.log (Fintype.card κ) + unimodular_lift_bound_2 E * Real.log (Fintype.card κ) +
    matrix_family_bound ρ κ I E / 4,
    fun G j n L τ _ hL hn h => ?_⟩
  have h1 := (configuration_weight_bound hs hn h).val_eval_section_le G hL
  rw [← planar_configuration_eq_axis E j L] at h1
  have h2 := mul_le_mul_of_nonneg_left (influence_le_add_entropy hn h) (by linarith : (0 : ℝ) ≤ L)
  linarith [configuration_influence_log_bound hn h, configuration_statistic_sum_bound hs hn h, scaled_influence_sq_le hn h false]

open Classical in
private theorem integral_half_support_estimate (C : ClosedFlatFamily) {E : Type} [Fintype E] [DecidableEq E]
    {X : Bool ⊕ E → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    {y : Bool ⊕ E → double_block_equiv} {j h : ℝ} (hj : 0 ≤ j) (hy : 0 < Flat.half_support_integral y)
    (h_loc_3150 : WronskianValuationBounds T y (C.F.val (is_term_eval_section T y) - 1) (coordinate_influence T (.inl true) - j))
    (hh : ∀ a (W : Finset (∀ v, X v)), (∀ x ∈ W, x (.inl true) = a) →
      ∑ x ∈ W, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (is_term_eval_section T y) - tensor_functional_estimate_1 C.F.toMonotoneTensorFunctional ℓ (Flat.half_support_integral y) T y) ≤ h + j :=
  half_support_integral_estimate C hT h0 y (.inl true) {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a}
    (fun x hx => mem_filter.2 ⟨mem_univ _, x, hx, rfl⟩) one_pos hj le_rfl hy h_loc_3150
    (fun a => hh a _ fun _ hx => (mem_filter.1 hx).2) S hS

theorem configuration_weight_inequality (C : ClosedFlatFamily) {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) :
    ∃ K : ℝ, ∀ (j n : ℕ) (L D : ℝ) τ, #I ≤ j → 2 ≤ L → 0 < n → 0 ≤ D → rational_configuration_weight_1 s I E j n τ ≠ 0 →
      n * L * (CompatibleLieEmbedding I j + Real.log (Fintype.card ρ)) + ∑ i, left_exponent_1 τ i * configuration_statistic (s.x i) I j - D ≤
        C.F.val (is_term_eval_section (rational_configuration_weight_1 s I E j n τ) (planar_configuration E j L)) →
      ∃ π : ρ → κ → ℕ, (∀ r i, s.v r i = 0 → π r i = 0) ∧ (∀ r, ∑ i, π r i = right_coordinate_count τ r) ∧
        (∀ i, ∑ r, π r i = left_exponent_1 τ i) ∧ ∀ S : Finset ℕ, (∀ ℓ ∈ S, ℓ.Prime) →
        ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (is_term_eval_section (rational_configuration_weight_1 s I E j n τ) (planar_configuration E j L)) -
          tensor_functional_estimate_1 C.F.toMonotoneTensorFunctional ℓ (Flat.half_support_integral (planar_configuration E j L)) (rational_configuration_weight_1 s I E j n τ) (planar_configuration E j L)) ≤
        n * (∑ r, ∑ i, (π r i / n * Real.log |(s.v r i : ℝ)| + Real.negMulLog (π r i / n)) -
          ∑ r, Real.negMulLog (right_coordinate_count τ r / n)) + K * Real.log (n + 1) + K * (D + n) / L := by
  obtain ⟨K, hK0, hK⟩ := configuration_exponent_bound hs
  refine ⟨K + Fintype.card ρ * Fintype.card κ, fun j n L D τ _ hL hn hD h hf => ?_⟩
  obtain ⟨r₀, i₀, ho, hb⟩ := exists_theta_pattern_with_fiber_sum_bound hn h
  have height_bihomogeneous_le (r : ρ) : ∑ i, mem_and_valuation_lt_one_of_specialization r₀ i₀ r i = right_coordinate_count τ r :=
    (sum_multiplicity_eq_fiber_card r₀ i₀ r).trans (congrFun ho.row r)
  refine ⟨mem_and_valuation_lt_one_of_specialization r₀ i₀, fun r i wed_100 => pair_count_eq_zero_iff.2 fun k hk hik => ho.ne k (hk ▸ hik ▸ wed_100),
    height_bihomogeneous_le, fun i => (sum_pair_count_eq_count r₀ i₀ i).trans (congrFun ho.homogeneous_gradient_estimate i), fun S hS => ?_⟩
  obtain ⟨_, hV⟩ := planar_configuration_integral_le fun e he => (hs.1 (i₀ ⟨0, hn⟩)).2.2.1 e he
  have h_lt_325 : (0 : ℝ) < L := by linarith
  have h_exists_127 := add_nonneg hD n.cast_nonneg
  have h1 := integral_half_support_estimate C integral_configuration_weight h (div_nonneg (mul_nonneg hK0 h_exists_127) h_lt_325.le)
    (by linarith [(hV j L h_lt_325.le).1]) (hK j n L D _ τ hL hn hD h hf) hb S hS
  simp only [weighted_multiplicity_sum, theta_entry, height_bihomogeneous_le] at h1
  simp only [add_mul, add_div]
  linarith [mul_nonneg hK0 (Real.log_nonneg (by simp : (1 : ℝ) ≤ n + 1)),
    div_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ Fintype.card ρ * Fintype.card κ) h_exists_127) h_lt_325.le]

end Ari_102.FiniteConfigurations
