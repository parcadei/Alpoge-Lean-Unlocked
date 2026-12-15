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
variable {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] {I : Finset indexed_three_by_three_matrix} {E : Finset ℝ}

set_option linter.unusedSectionVars false

omit [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ] in
theorem theta_error_entry_apply (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (j : ℕ) : theta_error_entry s I E j = fun v a => statistic_error_matrix s I E j v a.1 := by
  funext v ⟨a, _⟩
  rcases v with (_ | _) | _ <;> rcases a with _ | _ <;> rfl

theorem centered_value_ne_zero [Nonempty ρ] {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {Q : configuration_space indexed_three_by_three_matrix → Prop} (hs : s.theta_value_entry_nonvanishing Q) {j : ℕ} (hj : #I ≤ j) :
    tendsto_centered_value_log s I E j ≠ 0 := by
  obtain ⟨r⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 r
  obtain ⟨ω⟩ := CMFieldProperties_1.nonempty_blowup_comparison hj
  refine Function.ne_iff.2 ⟨theta_pair_index_map s I E j r i ω, ?_⟩
  simp [centered_value_theta_pair, hi]

theorem integral_centered_log_value (s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ) (j : ℕ) : Integral (tendsto_centered_value_log s I E j) := exponential_interval_indicator_integral

theorem nonzero_term_has_balanced_counts {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {j n : ℕ} {τ} (h : rational_configuration_weight_1 s I E j n τ ≠ 0) :
    ∑ i, left_exponent_1 τ i = n ∧ ∑ r, right_coordinate_count τ r = n := by
  obtain ⟨r, i, -, ho⟩ := exists_theta_index_pattern h
  exact ⟨ho.homogeneous_gradient_estimate ▸ sum_lift_eq i, ho.row ▸ sum_lift_eq r⟩

private def unimodular_lift_bound_2 (E : Finset ℝ) : ℝ := ∑ e ∈ E, |e|

private theorem finite_set_bound_nonnegative (E : Finset ℝ) : 0 ≤ unimodular_lift_bound_2 E := sum_nonneg fun _ _ => abs_nonneg _

private theorem le_unimodular_lift_bound {e : ℝ} (he : e ∈ E) : e ≤ unimodular_lift_bound_2 E :=
  (le_abs_self e).trans (single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he)

theorem planar_configuration_integral_le (hE : ∀ e ∈ E, 0 < e) : ∃ K : ℝ, ∀ (j : ℕ) (L : ℝ), 0 ≤ L →
    L ≤ Flat.half_support_integral (planar_configuration E j L) ∧ Flat.half_support_integral (planar_configuration E j L) ≤ L + K * det_scaled_evaluations_eq_smul j := by
  refine ⟨Real.pi * unimodular_lift_bound_2 E, fun j L hL => ?_⟩
  have hd : dist (0 : double_block_equiv) !₂[0, L] = L := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq hL]
  have hb := (Set.finite_range (planar_configuration E j L)).isBounded
  have hδ : 0 ≤ unimodular_lift_bound_2 E * det_scaled_evaluations_eq_smul j := mul_nonneg (finite_set_bound_nonnegative E) (coordinate_weight_pos_1 j).le
  rw [half_support_integral_eq_range]
  refine ⟨hd.ge.trans (dist_le_set_bound hb ⟨.inl false, rfl⟩ ⟨.inl true, rfl⟩), ?_⟩
  have h := width_le_add_pi_mul (K := Set.range (planar_configuration E j L)) (Set.finite_range ![(0 : double_block_equiv), !₂[0, L]]).isBounded hδ ?_
  · rwa [← half_support_integral_eq_range ![(0 : double_block_equiv), !₂[0, L]], half_support_integral_pair, hd, ← mul_assoc] at h
  rintro _ ⟨(_ | _) | e, rfl⟩
  · exact ⟨0, ⟨0, rfl⟩, by simpa [planar_configuration] using hδ⟩
  · exact ⟨_, ⟨1, rfl⟩, by simpa [planar_configuration] using hδ⟩
  · have he : 0 ≤ e * det_scaled_evaluations_eq_smul j := mul_nonneg (hE e e.2).le (coordinate_weight_pos_1 j).le
    refine ⟨0, ⟨0, rfl⟩, le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_unimodular_lift_bound e.2) (coordinate_weight_pos_1 j).le)⟩
    simp [planar_configuration, EuclideanSpace.norm_eq, Real.sqrt_sq he]

section absolute_value_extension_estimate
variable {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} {j n : ℕ} {τ : real_matrix_index E → κ ⊕ ρ → ℕ}

private theorem configuration_weight_bound (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) (hn : 0 < n) (h : rational_configuration_weight_1 s I E j n τ ≠ 0) :
    BoundedPermutationWeights (rational_configuration_weight_1 s I E j n τ) (fun e : E => e * det_scaled_evaluations_eq_smul j) (unimodular_lift_bound_2 E * det_scaled_evaluations_eq_smul j)
      (coordinate_stabilizer (rational_configuration_weight_1 s I E j n τ)) (coordinate_perm_hom _) := by
  obtain ⟨-, ⟨i⟩, -⟩ := nonempty_of_weight_ne_zero hn h
  exact bounded_configuration_weights (fun c => (hs.1 c).2.1.mono) (finite_set_bound_nonnegative E)
    (fun e he => ⟨((hs.1 i).2.2.1 e he).le, le_unimodular_lift_bound he⟩) h

private theorem configuration_influence_log_bound (hn : 0 < n) (h : rational_configuration_weight_1 s I E j n τ ≠ 0) : coordinate_influence (rational_configuration_weight_1 s I E j n τ) (.inl false) ≤
    coordinate_influence (rational_configuration_weight_1 s I E j n τ) (.inl true) + n * Real.log (Fintype.card κ) :=
  (configuration_weight_false_le hn h).trans (add_le_add_left (embedding_le_influence h) _)

private def matrix_family_bound (ρ κ : Type) [Fintype ρ] [Fintype κ] (I : Finset indexed_three_by_three_matrix) (E : Finset ℝ) : ℝ :=
  unimodular_lift_bound_2 E ^ 2 * (2 * (Real.log (Fintype.card (HomogeneousAdditionLaw I)) + Real.log (Fintype.card ρ) + Real.log (Fintype.card κ)))

private theorem finite_family_quantity_nonneg : 0 ≤ matrix_family_bound ρ κ I E := by
  unfold matrix_family_bound
  positivity

private theorem scaled_influence_sq_le (hn : 0 < n) (h : rational_configuration_weight_1 s I E j n τ ≠ 0) (b : Bool) :
    coordinate_influence (rational_configuration_weight_1 s I E j n τ) (.inl b) * (unimodular_lift_bound_2 E * det_scaled_evaluations_eq_smul j) ^ 2 ≤ matrix_family_bound ρ κ I E * n := by
  have hρ : 0 ≤ Real.log (Fintype.card ρ) := Real.log_natCast_nonneg _
  have hκ : 0 ≤ Real.log (Fintype.card κ) := Real.log_natCast_nonneg _
  have h1 : coordinate_influence (rational_configuration_weight_1 s I E j n τ) (.inl b) ≤
      n * (CompatibleLieEmbedding I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) := by
    rcases b with _ | _
    · linarith [configuration_weight_false_le hn h, mul_nonneg n.cast_nonneg hρ]
    · linarith [configuration_weight_true_le_log_card hn h, mul_nonneg n.cast_nonneg hκ]
  have h2 : (CompatibleLieEmbedding I j + (Real.log (Fintype.card ρ) + Real.log (Fintype.card κ))) * det_scaled_evaluations_eq_smul j ^ 2 ≤
      2 * (Real.log (Fintype.card (HomogeneousAdditionLaw I)) + Real.log (Fintype.card ρ) + Real.log (Fintype.card κ)) := by
    linarith [embedding_mul_sq_le_log_card I j, mul_le_mul_of_nonneg_left (linear_coeff_sq_le_two j) (add_nonneg hρ hκ)]
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_nonneg n.cast_nonneg (sq_nonneg (unimodular_lift_bound_2 E)))
  rw [matrix_family_bound]
  linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg (unimodular_lift_bound_2 E * det_scaled_evaluations_eq_smul j))]

private theorem configuration_statistic_sum_bound (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) (hn : 0 < n) (h : rational_configuration_weight_1 s I E j n τ ≠ 0) :
    tensor_weight (rational_configuration_weight_1 s I E j n τ) (fun e : E => e * det_scaled_evaluations_eq_smul j) ≤
      ∑ c, left_exponent_1 τ c * configuration_statistic (s.x c) I j + unimodular_lift_bound_2 E * Real.log (Fintype.card κ) * n :=
  configuration_statistic_le_sum (fun c => (hs.1 c).2.1) (finite_set_bound_nonnegative E) (fun _ => le_unimodular_lift_bound) hn h

private theorem configuration_exponent_bound (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (j n : ℕ) (L D f : ℝ) τ, 2 ≤ L → 0 < n →
    0 ≤ D → rational_configuration_weight_1 s I E j n τ ≠ 0 →
    n * L * (CompatibleLieEmbedding I j + Real.log (Fintype.card ρ)) + ∑ i, left_exponent_1 τ i * configuration_statistic (s.x i) I j - D ≤ f →
    WronskianValuationBounds (rational_configuration_weight_1 s I E j n τ) (planar_configuration E j L) (f - 1)
      (coordinate_influence (rational_configuration_weight_1 s I E j n τ) (.inl true) - K * (D + n) / L) := by
  set c := Real.log (Fintype.card κ)
  have hc : 0 ≤ c := Real.log_natCast_nonneg _
  have h_loc_10337 : 0 ≤ unimodular_lift_bound_2 E * c := mul_nonneg (finite_set_bound_nonnegative E) hc
  have hq := finite_family_quantity_nonneg (ρ := ρ) (κ := κ) (I := I) (E := E)
  refine ⟨4 * (1 + (unimodular_lift_bound_2 E * c + c + matrix_family_bound ρ κ I E)), by positivity, fun j n L D f τ hL hn hD h hf => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have h_loc_3150 := (configuration_weight_bound hs hn h).wronskian_bounds_of_group_data (D := D + unimodular_lift_bound_2 E * c * n + 1) hL (by positivity) (by positivity)
    (configuration_influence_log_bound hn h) (scaled_influence_sq_le hn h)
  rw [← planar_configuration_eq_axis] at h_loc_3150
  intro G hG A _ _ _ k
  have hout := mul_le_mul_of_nonneg_left (configuration_weight_true_le_log_card hn h) (by linarith : 0 ≤ L)
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_sub_left ?_ _) (half_support_integral_nonneg k)) _)
    (h_loc_3150 G (by linarith [configuration_statistic_sum_bound hs hn h]) A k)
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  linarith [mul_nonneg hD (add_nonneg (add_nonneg h_loc_10337 hc) hq)]

end absolute_value_extension_estimate

theorem rational_configuration_log_bound {s : DerivationEmbeddingInvariance indexed_three_by_three_matrix ρ κ} (hs : s.theta_value_entry_nonvanishing (Local_1 I E)) : ∃ K : ℝ, ∀ (G : Flat) (j n : ℕ) (L : ℝ) τ,
    #I ≤ j → 1 ≤ L → 0 < n → rational_configuration_weight_1 s I E j n τ ≠ 0 →
    G.val (is_term_eval_section (rational_configuration_weight_1 s I E j n τ) (planar_configuration E j L)) ≤
      n * L * (CompatibleLieEmbedding I j + ∑ r, Real.negMulLog (right_coordinate_count τ r / n)) +
        ∑ i, left_exponent_1 τ i * configuration_statistic (s.x i) I j + K * n := by
  refine ⟨Real.log (Fintype.card κ) + unimodular_lift_bound_2 E * Real.log (Fintype.card κ) + matrix_family_bound ρ κ I E / 4,
    fun G j n L τ _ hL hn h => ?_⟩
  rw [planar_configuration_eq_axis]
  linarith [(configuration_weight_bound hs hn h).val_eval_section_le G hL, configuration_influence_log_bound hn h, configuration_statistic_sum_bound hs hn h,
    scaled_influence_sq_le hn h false, mul_le_mul_of_nonneg_left (influence_le_add_entropy hn h) (zero_le_one.trans hL)]

open Classical in
private theorem integral_half_support_estimate (C : ClosedFlatFamily) {E : Type} [Fintype E] [DecidableEq E] {X : Bool ⊕ E → Type}
    [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ} (hT : Integral T) (h0 : T ≠ 0) {y : Bool ⊕ E → double_block_equiv} {j h : ℝ}
    (hj : 0 ≤ j) (hy : 0 < Flat.half_support_integral y) (h_loc_3150 : WronskianValuationBounds T y (C.F.val (is_term_eval_section T y) - 1) (coordinate_influence T (.inl true) - j))
    (hh : ∀ a (W : Finset (∀ v, X v)), (∀ x ∈ W, x (.inl true) = a) → ∑ x ∈ W, |(T x : ℝ)| ≤ Real.exp h)
    (S : Finset ℕ) (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * (C.F.val (is_term_eval_section T y) - tensor_functional_estimate_1 C.F.toMonotoneTensorFunctional ℓ (Flat.half_support_integral y) T y) ≤ h + j :=
  half_support_integral_estimate C hT h0 y (.inl true) {a | ∃ x, T x ≠ 0 ∧ x (.inl true) = a} (fun x hx => by simpa using ⟨x, hx, rfl⟩)
    one_pos hj le_rfl hy h_loc_3150 (fun a => hh a _ (by simp)) S hS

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
  obtain ⟨K, hK, h_loc_3150⟩ := configuration_exponent_bound hs
  refine ⟨K + Fintype.card ρ * Fintype.card κ, fun j n L D τ _ hL hn hD h hf => ?_⟩
  obtain ⟨r, i, ho, height_bihomogeneous_le⟩ := exists_theta_pattern_with_fiber_sum_bound hn h
  have hν (a : ρ) : ∑ c, mem_and_valuation_lt_one_of_specialization r i a c = right_coordinate_count τ a := (sum_multiplicity_eq_fiber_card r i a).trans (congrFun ho.row a)
  refine ⟨mem_and_valuation_lt_one_of_specialization r i, fun a c h0 => pair_count_eq_zero_iff.2 fun k ha hc => ho.ne k (by rw [ha, hc, h0]), hν,
    fun c => (sum_pair_count_eq_count r i c).trans (congrFun ho.homogeneous_gradient_estimate c), fun S hS => ?_⟩
  obtain ⟨-, ⟨c⟩, -⟩ := nonempty_of_weight_ne_zero hn h
  obtain ⟨_, hV⟩ := planar_configuration_integral_le (hs.1 c).2.2.1
  have h_lt_325 : 0 < L := by linarith
  have hA := integral_half_support_estimate C integral_configuration_weight h (by positivity) (h_lt_325.trans_le (hV j L h_lt_325.le).1)
    (h_loc_3150 j n L D _ τ hL hn hD h hf) height_bihomogeneous_le S hS
  have exh_100 : 0 ≤ K * Real.log (n + 1) := mul_nonneg hK (Real.log_nonneg (by linarith [n.cast_nonneg (α := ℝ)]))
  have h_mem_588 : 0 ≤ (Fintype.card ρ * Fintype.card κ : ℝ) * (D + n) / L := by positivity
  simp only [weighted_multiplicity_sum, hν] at hA
  rw [add_mul, add_mul, add_div]
  linarith

end Ari_102.FiniteConfigurations
