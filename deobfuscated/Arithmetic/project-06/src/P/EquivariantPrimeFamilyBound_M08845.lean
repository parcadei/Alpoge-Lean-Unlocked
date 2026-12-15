module

public import P.RootedDirectionSystem_M59966

@[expose] public section

namespace Ari_102.PolynomialEliminationData.FiniteIncidence
open Finset FiniteCombinatorics_1 Classical
open W (F)
open Comp (depends_on_one_coordinate)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w : ℕ} {γ : ℝ} {J PrimeAdicLiftingHypotheses T : Type} [Fintype J] [Fintype PrimeAdicLiftingHypotheses] [Fintype T]
  (A : finite_window x w) (CompatibleTorsionAction : finite_index_family_3 J PrimeAdicLiftingHypotheses T x w) (c : J → Bool ⊕ PrimeAdicLiftingHypotheses → F)

abbrev finite_pair_index (J PrimeAdicLiftingHypotheses : Type) (x w : ℕ) := J × ((Bool ⊕ PrimeAdicLiftingHypotheses) ⊕ BranchedFiberData x w) ⊕ Bool × J × BranchedFiberData x w
def cut_out_in_weight_sum_prod : Prop := ∀ h a m,
  CutOutInWeight_1 (Sum.elim (fun q : Bool × (BranchedFiberData x w ⊕ HomogeneousMonomialCircuit x w) => q.2.elim (fun _ => false) fun r => !q.1 && r.1 == h)
          fun q : Bool × BranchedFiberData x w => q.1 == h)
    (x * w - ∑ c : Fin (x + 2), (if m (h, c) = 1 then (c.1 * w : ℝ) else 0) + 2 * w)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ)
      (Sum.elim (fun q => y (.inl (b, q))) fun q => y (.inr q)))
def local_exponent_sum_sub_correction (x w : ℕ) (α : J × finite_index_bound_2 (x + 1) → F) : ℝ :=
  (x + 2) * w * wt (fun r : J × Bool × Bool => α (r.1, .inl r.2)) - wt α * w / 4
def branched_fiber_weight_cutout (γ : ℝ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ PrimeAdicLiftingHypotheses) → F), lifting_coefficient_condition (fun j k => c (j, k)) →
  ∀ α : J × finite_index_bound_2 (x + 1) → F, CutOutInWeight_1 (fun r : J × BranchedFiberData κ w => decide (c (r.1, .inl false) = 1))
    (wt (fun j => c (j, .inl true)) * (κ.1 * w / 2 + 2 * w) + γ + local_exponent_sum_sub_correction x w α)
    fun z => ∑ y, algebraic_independent_of_adjoin_eq_top (∀ j, y (j, .inl (.inl true)) = α j) * (CompatibleTorsionAction κ (Sum.elim (Sum.elim c z) y) * IntegralFieldRealization y)
def Core (m : J → CompatibleLevelCorrespondences x → F) (α : PrimitiveIdempotentData x → J × finite_index_bound_2 (x + 1) → F) (z : finite_pair_index J PrimeAdicLiftingHypotheses x w → F) : DifferentialHeightData :=
  ∑ σ : J × HomogeneousMonomialCircuit x w → F, (∑ θ : J → arithmetic_compatibility_of_three_comparisons x × Fin w → F, algebraic_independent_of_adjoin_eq_top (∀ j, θ j = θ (bool_pair_map c j)) *
    projective_residue_value A c (fun j k => z (.inl (j, .inr k))) (fun j q => z (.inr (q.1, j, q.2))) (fun j => Sum.elim (m j) (θ j))
      fun j q => σ (j, q)) *
    ∏ κ, ∑ Y, algebraic_independent_of_adjoin_eq_top (∀ j, Y (j, .inl (.inl true)) = α κ j) * (trdeg_of_independent_coordinate_polynomials CompatibleTorsionAction c m (fun j q => σ (j, q)) κ Y * IntegralFieldRealization Y)

lemma cut_out_correspondence {Λ : Type} (sd : Λ → Bool) (r : Bool × BranchedFiberData x w → Λ) : CutOutInWeight_1 sd (x * w) fun z => LevelCorrespondenceLifting fun q => z (r q) :=
  ((CutOutInWeight_1.witt_filtration_finset_prod fun k => (CutOutInWeight_1.transfer_coordinates (sd := sd) (r (false, k)) (r (true, k))).mono (b' := 1)
    (by split_ifs <;> norm_num)).mono (by simp)).congr fun z => (prod_indicator_eq_indicator_forall _).symm

def exists_uniform_differential_point_bound (h : Bool) : finite_pair_index J PrimeAdicLiftingHypotheses x w ⊕ J × HomogeneousMonomialCircuit x w → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun q => q.1 == h) fun q => decide (c q.1 (.inl false) = 1) && q.2.1 == h
def equivariant_prime_family_bound (h : Bool) (m : CompatibleLevelCorrespondences x → F) (w : ℕ) : ℝ :=
  x * w - (∑ c : Fin (x + 2), if m (.inr (h, c)) = 1 then (c.1 * w : ℝ) else 0) / 2 + w
def correspondence_height_data (m : J → CompatibleLevelCorrespondences x → F) (z : finite_pair_index J PrimeAdicLiftingHypotheses x w ⊕ J × HomogeneousMonomialCircuit x w → F) (j : J) (θ : arithmetic_compatibility_of_three_comparisons x × Fin w → F) : DifferentialHeightData :=
  exists_scaled_comparison_maps A (c j) (Sum.elim (m j) θ) (fun q => z (.inr (j, q))) (fun k => z (.inl (.inl (j, .inr k))))
    fun q => z (.inl (.inr (q.1, j, q.2)))

variable {A CompatibleTorsionAction c} {π : J → J} {m : J → CompatibleLevelCorrespondences x → F}
lemma sum_cut_out_in_weight (h : Bool) {j : J} (a : c j (.inl true) ≠ 1) (z : m j = 0) :
    CutOutInWeight_1 (exists_uniform_differential_point_bound c h) (equivariant_prime_family_bound h (m j) w) fun y => ∑ θ, correspondence_height_data A c m y j θ := by
  refine (((CutOutInWeight_1.witt_filtration_finset_prod fun q => CutOutInWeight_1.exists_column_choice_for_det_product (T := fun y => algebraic_independent_of_adjoin_eq_top (y (.inr (j, q)) = 0)) _ fun y y' e => by
    rw [e _ rfl]).mul (cut_out_correspondence (exists_uniform_differential_point_bound c h) fun q => .inl (.inr (q.1, j, q.2)))).mono
    (by simp [equivariant_prime_family_bound, z])).congr fun y => ?_
  have e : ∀ θ : arithmetic_compatibility_of_three_comparisons x × Fin w → F, Sum.elim (0 : CompatibleLevelCorrespondences x → F) θ = 0 ↔ θ = 0 := by simp [funext_iff]
  simp only [correspondence_height_data, exists_scaled_comparison_maps, a, z, ite_false, e, ← indicator_mul_indicator, mul_assoc, sum_indicator_eq_mul, prod_indicator_eq_indicator_forall,
    funext_iff (g := (0 : HomogeneousMonomialCircuit x w → F)), Pi.zero_apply]

lemma equivariant_family_bound (h0 : relation_supported_on A) (h2 : cut_out_in_weight_sum_prod A) (h : Bool) {j j' : J} (k : c j (.inl true) = 1 ∧ c j (.inl false) = 1 ∧
    c j' (.inl true) = 1 ∧ c j' (.inl false) ≠ 1) (e : m j = m j') :
    CutOutInWeight_1 (exists_uniform_differential_point_bound c h) (equivariant_prime_family_bound h (m j) w + equivariant_prime_family_bound h (m j') w) fun y => ∑ θ, correspondence_height_data A c m y j θ * correspondence_height_data A c m y j' θ := by
  refine ((((h2 h (m j ∘ .inl) (m j ∘ .inr)).exists_polynomial_lift_with_support (h_loc_505 := exists_uniform_differential_point_bound c h) (Sum.elim (fun p => p.2.elim
    (fun i => .inl (.inl (cond p.1 j' j, .inr i))) fun q => .inr (cond p.1 j' j, q))
    fun q => .inl (.inr (q.1, j, q.2))) (by rintro (⟨_ | _, _ | _⟩ | _) <;> simp [exists_uniform_differential_point_bound, k])).mul
    (cut_out_correspondence (exists_uniform_differential_point_bound c h) fun q => .inl (.inr (q.1, j', q.2)))).mono
    (by simp only [equivariant_prime_family_bound, ← e, Function.comp_def]; linarith)).congr fun y => ?_
  simp only [correspondence_height_data, exists_scaled_comparison_maps, k, ite_true, ite_false, ← e, Sum.elim_comp_inl_inr, Fintype.prod_bool, sum_mul, ← mul_assoc,
    mul_comm (A true _) (A false _)]
  refine sum_congr rfl fun θ _ => ?_
  rw [h0 _ _ _ fun q => y (.inl (.inr (q.1, j, q.2)))]
  congr 5 <;> ext (_ | _) <;> rfl

lemma coordinate_weight_bound_1 (h3 : branched_fiber_weight_cutout CompatibleTorsionAction γ) (h : Bool) (κ : PrimitiveIdempotentData x) (v : lifting_coefficient_condition fun j k => arithmetic_analytic_parametrization_base_change c (fun j => m j (.inr κ)) (j, k))
    (α : J × finite_index_bound_2 (x + 1) → F) : CutOutInWeight_1 (exists_uniform_differential_point_bound c h)
      (if κ.1 = h then wt (fun j => m j (.inr κ)) * (κ.2.1 * w / 2 + 2 * w) + γ + local_exponent_sum_sub_correction x w α else 0)
      fun y => ∑ Y, algebraic_independent_of_adjoin_eq_top (∀ j, Y (j, .inl (.inl true)) = α j) * (trdeg_of_independent_coordinate_polynomials CompatibleTorsionAction c m (fun j q => y (.inr (j, q))) κ Y * IntegralFieldRealization Y) := by
  split_ifs with e
  · exact (h3 κ.2 _ v α).exists_polynomial_lift_with_support (h_loc_505 := exists_uniform_differential_point_bound c h) (fun p => .inr (p.1, κ.1, ⟨κ.2, p.2⟩)) fun p => by
      simp [exists_uniform_differential_point_bound, e, arithmetic_analytic_parametrization_base_change]
  · refine CutOutInWeight_1.exists_column_choice_for_det_product false fun y y' o => ?_
    have : ∀ q : J × BranchedFiberData κ.2 w, y (.inr (q.1, κ.1, ⟨κ.2, q.2⟩)) = y' (.inr (q.1, κ.1, ⟨κ.2, q.2⟩)) := fun q =>
      o _ (by simp [exists_uniform_differential_point_bound, e])
    simp only [trdeg_of_independent_coordinate_polynomials, this]

lemma sum_weight_le_card_mul (h : Bool) (z : ∀ j, wt (fun κ => m j (.inr (h, κ))) ≤ 1) :
    ∑ j, equivariant_prime_family_bound h (m j) w + ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w / 2 + 2 * w) ≤
      card J * (x * w) + 3 * card J * w := by
  have blm_100 : ∑ κ, wt (fun j => m j (.inr (h, κ))) ≤ card J := by
    rw [← sum_weight_transpose fun j κ => m j (.inr (h, κ))]
    simpa using sum_le_sum fun j (_ : j ∈ univ) => z j
  have def_100 : ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w) =
      ∑ j, ∑ κ : Fin (x + 2), if m j (.inr (h, κ)) = 1 then (κ.1 * w : ℝ) else 0 := by
    rw [sum_comm]; simp only [wt, ← sum_filter, sum_const, nsmul_eq_mul]
  rify at blm_100
  simp only [equivariant_prime_family_bound, mul_add, sum_add_distrib, sum_sub_distrib, ← mul_div_assoc, ← sum_div, ← sum_mul, def_100, sum_const,
    card_univ, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right blm_100 w.cast_nonneg]

lemma boolean_cut_out_in_weight (h0 : relation_supported_on A) (h2 : cut_out_in_weight_sum_prod A) (h3 : branched_fiber_weight_cutout CompatibleTorsionAction γ) (v : lifting_coefficient_condition c) (z : ∀ j, level_correspondence_condition (c j (.inl true)) (m j))
    (e : ∀ j, m j = m (bool_pair_map c j)) (α : PrimitiveIdempotentData x → J × finite_index_bound_2 (x + 1) → F) (h : Bool) :
    CutOutInWeight_1 (Sum.elim (fun _ => false) fun q : Bool × J × BranchedFiberData x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ + ∑ κ, local_exponent_sum_sub_correction x w (α (h, κ))) (Core A CompatibleTorsionAction c m α) := by
  have hi := positive_trace_bool_pair c v
  have one : ∀ j : {j // SubmoduleLimitModel c j}, CutOutInWeight_1 (exists_uniform_differential_point_bound c h)
      (equivariant_prime_family_bound h (m j) w + if bool_pair_map c j = j then 0 else equivariant_prime_family_bound h (m (bool_pair_map c j)) w)
      fun y => ∑ θ, correspondence_height_data A c m y j θ * if bool_pair_map c j = j then 1 else correspondence_height_data A c m y (bool_pair_map c j) θ := fun ⟨j, a⟩ => by
    by_cases n : bool_pair_map c j = j
    · simpa only [n, ite_true, add_zero, mul_one] using sum_cut_out_in_weight h (fixed_coefficient_ne_one hi n) ((z j).1 (fixed_coefficient_ne_one hi n))
    · simpa only [n, ite_false] using equivariant_family_bound h0 h2 h (limit_model_coordinates hi n a) (e j)
  refine ((CutOutInWeight_1.pol_100 _ ((CutOutInWeight_1.witt_filtration_finset_prod one).mul (CutOutInWeight_1.witt_filtration_finset_prod fun κ =>
    coordinate_weight_bound_1 h3 h κ (matrix_base_change_criterion (L := Unit) hi z e κ).1 (α κ)))).mono ?_).congr fun y => sum_congr rfl fun σ _ => ?_
  · have := sum_weight_le_card_mul (w := w) h fun j => (z j).2.1 h
    rw [← sum_pair (permutation_label_dichotomy hi) fun j => equivariant_prime_family_bound h (m j) w, Fintype.sum_prod_type_right]
    simp only [sum_ite_eq', mem_univ, ite_true, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    linarith
  · rw [← factorial_mem_prime_of_log_norm_bound (permutation_label_dichotomy hi) fun j θ => correspondence_height_data A c m (Sum.elim y σ) j θ]
    rfl

end
end Ari_102.PolynomialEliminationData.FiniteIncidence
