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
  CutOutInWeight_1 (Sum.elim (fun q : Bool × (BranchedFiberData x w ⊕ HomogeneousMonomialCircuit x w) => q.2.elim (fun _ => false) fun r => !q.1 && r.1
          == h)
          fun q : Bool × BranchedFiberData x w => q.1 == h)
    (x * w - ∑ c : Fin (x + 2), (if m (h, c) = 1 then (c.1 * w : ℝ) else 0) + 2 * w)
    fun y => ∑ θ, ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ)
      (Sum.elim (fun q => y (.inl (b, q))) fun q => y (.inr q)))
def local_exponent_sum_sub_correction (x w : ℕ) (α : J × finite_index_bound_2 (x + 1) → F) : ℝ :=
  (x + 2) * w * wt (fun r : J × Bool × Bool => α (r.1, .inl r.2)) - wt α * w / 4
def branched_fiber_weight_cutout (γ : ℝ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ PrimeAdicLiftingHypotheses) → F), lifting_coefficient_condition (fun j k => c (j, k))
    →
  ∀ α : J × finite_index_bound_2 (x + 1) → F, CutOutInWeight_1 (fun r : J × BranchedFiberData κ w => decide (c (r.1, .inl false) = 1))
    (wt (fun j => c (j, .inl true)) * (κ.1 * w / 2 + 2 * w) + γ + local_exponent_sum_sub_correction x w α)
    fun z => ∑ y, algebraic_independent_of_adjoin_eq_top (∀ j, y (j, .inl (.inl true)) = α j) * (CompatibleTorsionAction κ (Sum.elim (Sum.elim c z) y) * IntegralFieldRealization
        y)
def Core (m : J → CompatibleLevelCorrespondences x → F) (α : PrimitiveIdempotentData x → J × finite_index_bound_2 (x + 1) → F) (z : finite_pair_index J PrimeAdicLiftingHypotheses x w → F) : DifferentialHeightData :=
  ∑ σ : J × HomogeneousMonomialCircuit x w → F, (∑ θ : J → arithmetic_compatibility_of_three_comparisons x × Fin w → F, algebraic_independent_of_adjoin_eq_top (∀ j, θ j = θ (bool_pair_map c j)) *
    projective_residue_value A c (fun j k => z (.inl (j, .inr k))) (fun j q => z (.inr (q.1, j, q.2))) (fun j =>
            Sum.elim (m j) (θ j))
      fun j q => σ (j, q)) *
    ∏ κ, ∑ Y, algebraic_independent_of_adjoin_eq_top (∀ j, Y (j, .inl (.inl true)) = α κ j) * (trdeg_of_independent_coordinate_polynomials CompatibleTorsionAction c m (fun j q => σ (j, q)) κ Y *
        IntegralFieldRealization Y)

lemma cut_out_correspondence {Λ : Type} (sd : Λ → Bool) (r : Bool × BranchedFiberData x w → Λ) : CutOutInWeight_1 sd (x * w) fun z => LevelCorrespondenceLifting fun q
    => z (r q) := by
  refine ((CutOutInWeight_1.witt_filtration_finset_prod fun k : BranchedFiberData x w => CutOutInWeight_1.transfer_coordinates (sd := sd) (r (false, k)) (r (true, k))).mono
      ?_).congr
    fun z => ?_
  · calc _ ≤ ∑ _k : BranchedFiberData x w, (1 : ℝ) := sum_le_sum fun k _ => by split_ifs <;> norm_num
      _ = x * w := by simp
  · simp only [LevelCorrespondenceLifting, prod_indicator_eq_indicator_forall]

def exists_uniform_differential_point_bound (h : Bool) : finite_pair_index J PrimeAdicLiftingHypotheses x w ⊕ J × HomogeneousMonomialCircuit x w → Bool :=
  Sum.elim (Sum.elim (fun _ => false) fun q => q.1 == h) fun q => decide (c q.1 (.inl false) = 1)
      && q.2.1 == h
def equivariant_prime_family_bound (h : Bool) (m : CompatibleLevelCorrespondences x → F) (w : ℕ) : ℝ :=
  x * w - (∑ c : Fin (x + 2), if m (.inr (h, c)) = 1 then (c.1 * w : ℝ) else 0) / 2 + w
def correspondence_height_data (m : J → CompatibleLevelCorrespondences x → F) (z : finite_pair_index J PrimeAdicLiftingHypotheses x w ⊕ J × HomogeneousMonomialCircuit x w → F) (j : J) (θ : arithmetic_compatibility_of_three_comparisons x × Fin w → F) : DifferentialHeightData
    :=
  exists_scaled_comparison_maps A (c j) (Sum.elim (m j) θ) (fun q => z (.inr (j, q))) (fun k => z (.inl (.inl (j, .inr k))))
    fun q => z (.inl (.inr (q.1, j, q.2)))

variable {A CompatibleTorsionAction c} {π : J → J} {m : J → CompatibleLevelCorrespondences x → F}
lemma sum_cut_out_in_weight (h : Bool) {j : J} (a : c j (.inl true) ≠ 1) (z : m j = 0) :
    CutOutInWeight_1 (exists_uniform_differential_point_bound c h) (equivariant_prime_family_bound h (m j) w) fun y => ∑ θ, correspondence_height_data A c m y j θ := by
  refine (((CutOutInWeight_1.witt_filtration_finset_prod fun q : HomogeneousMonomialCircuit x w => CutOutInWeight_1.exists_column_choice_for_det_product (sd := exists_uniform_differential_point_bound c h) (T := fun y => algebraic_independent_of_adjoin_eq_top (y (.inr (j,
      q)) = 0))
      (exists_uniform_differential_point_bound c h (.inr (j, q))) fun y y' hy => by rw [hy _ rfl]).mul
    (cut_out_correspondence (exists_uniform_differential_point_bound c h) fun q => .inl (.inr (q.1, j, q.2)))).mono ?_).congr fun y => ?_
  · simp [equivariant_prime_family_bound, z]
  · rw [Fintype.sum_eq_single 0]
    · simp [correspondence_height_data, exists_scaled_comparison_maps, a, z, prod_indicator_eq_indicator_forall, funext_iff]
    · intro θ n
      simp only [correspondence_height_data, exists_scaled_comparison_maps, if_neg a, z]
      rw [indicator_eq_zero_of_not fun p => n (funext fun k => by simpa using congrFun p.1 (.inr k)), zero_mul]

lemma equivariant_family_bound (h0 : relation_supported_on A) (h2 : cut_out_in_weight_sum_prod A) (h : Bool) {j j' : J} (k : c j (.inl true) = 1 ∧ c j
    (.inl false) = 1 ∧
    c j' (.inl true) = 1 ∧ c j' (.inl false) ≠ 1) (e : m j = m j') :
    CutOutInWeight_1 (exists_uniform_differential_point_bound c h) (equivariant_prime_family_bound h (m j) w + equivariant_prime_family_bound h (m j') w) fun y => ∑ θ, correspondence_height_data A c m y j θ * correspondence_height_data A
            c m y j' θ := by
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩ := k
  refine (((h2 h (fun r => m j (.inl r)) fun κ => m j (.inr κ)).exists_polynomial_lift_with_support (h_loc_505 := exists_uniform_differential_point_bound c h)
    (Sum.elim (fun q => q.2.elim (fun l => .inl (.inl (cond q.1 j' j, .inr l)))
      fun s => .inr (cond q.1 j' j, s)) fun q => .inl (.inr (q.1, j, q.2))) ?_).mul
    (cut_out_correspondence (exists_uniform_differential_point_bound c h) fun q => .inl (.inr (q.1, j', q.2)))).mono ?_ |>.congr fun y => ?_
  · rintro (⟨_ | _, _ | _⟩ | _) <;> simp [exists_uniform_differential_point_bound, mul_106, scaled_product_le_scaled_sq]
  · rw [← e]; simp only [equivariant_prime_family_bound]; linarith
  · simp only [correspondence_height_data, exists_scaled_comparison_maps, if_pos shifted_commutator_sandwich_eq_zero, if_pos mul_106, if_pos ad_mul_vec_eq_inclusion_mul_ad_mul_projection, if_neg scaled_product_le_scaled_sq, ← e, sum_mul,
      Fintype.prod_bool]
    refine sum_congr rfl fun θ _ => ?_
    rw [h0 _ _ (fun q => y (.inl (.inr (q.1, j', q.2)))) fun q => y (.inl (.inr (q.1, j, q.2))),
      ← mul_assoc, mul_comm (A false _)]
    congr 3 <;> funext p <;> rcases p with ((_ | _) | _) | ((_ | _) | _) <;> rfl

lemma coordinate_weight_bound_1 (h3 : branched_fiber_weight_cutout CompatibleTorsionAction γ) (h : Bool) (κ : PrimitiveIdempotentData x) (v : lifting_coefficient_condition fun j k => arithmetic_analytic_parametrization_base_change c (fun j => m j (.inr
    κ)) (j, k))
    (α : J × finite_index_bound_2 (x + 1) → F) : CutOutInWeight_1 (exists_uniform_differential_point_bound c h)
      (if κ.1 = h then wt (fun j => m j (.inr κ)) * (κ.2.1 * w / 2 + 2 * w) + γ + local_exponent_sum_sub_correction x w α else 0)
      fun y => ∑ Y, algebraic_independent_of_adjoin_eq_top (∀ j, Y (j, .inl (.inl true)) = α j) * (trdeg_of_independent_coordinate_polynomials CompatibleTorsionAction c m (fun j q => y (.inr (j,
          q))) κ Y * IntegralFieldRealization Y) := by
  by_cases hκ : κ.1 = h
  · rw [if_pos hκ]
    exact (h3 κ.2 (arithmetic_analytic_parametrization_base_change c fun j => m j (.inr κ)) v α).exists_polynomial_lift_with_support (h_loc_505 := exists_uniform_differential_point_bound c h)
      (fun p => .inr (p.1, (κ.1, ⟨κ.2, p.2⟩))) fun p => by simp [exists_uniform_differential_point_bound, arithmetic_analytic_parametrization_base_change, hκ]
  · rw [if_neg hκ]
    exact CutOutInWeight_1.exists_column_choice_for_det_product false fun y y' hy => by
      simp only [trdeg_of_independent_coordinate_polynomials, fun p : J × BranchedFiberData κ.2 w => hy (.inr (p.1, κ.1, ⟨κ.2, p.2⟩)) (by simp [exists_uniform_differential_point_bound, hκ])]

lemma sum_weight_le_card_mul (h : Bool) (z : ∀ j, wt (fun κ => m j (.inr (h, κ))) ≤ 1) :
    ∑ j, equivariant_prime_family_bound h (m j) w + ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w / 2
        + 2 * w) ≤
      card J * (x * w) + 3 * card J * w := by
  have h1 : (∑ κ : Fin (x + 2), wt (fun j => m j (.inr (h, κ))) : ℝ) ≤ card J := by
    exact_mod_cast (sum_weight_transpose fun j κ => m j (.inr (h, κ))).symm.trans_le
      ((sum_le_sum fun j _ => z j).trans (by simp))
  have h2 : ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) * (κ.1 * w / 2 + 2 * w) =
      (∑ j, ∑ c : Fin (x + 2), if m j (.inr (h, c)) = 1 then (c.1 * w : ℝ) else 0) / 2 +
        2 * w * ∑ κ : Fin (x + 2), (wt (fun j => m j (.inr (h, κ))) : ℝ) := by
    rw [sum_comm]
    simp only [weight_equals_sum_over_fibers, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul, mul_sum,
      sum_div, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split_ifs <;> ring
  simp only [equivariant_prime_family_bound, sum_add_distrib, sum_sub_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
  rw [h2]
  nlinarith [(Nat.cast_nonneg w : (0 : ℝ) ≤ w)]

lemma boolean_cut_out_in_weight (h0 : relation_supported_on A) (h2 : cut_out_in_weight_sum_prod A) (h3 : branched_fiber_weight_cutout CompatibleTorsionAction γ) (v : lifting_coefficient_condition c) (z : ∀ j, level_correspondence_condition (c j (.inl
    true)) (m j))
    (e : ∀ j, m j = m (bool_pair_map c j)) (α : PrimitiveIdempotentData x → J × finite_index_bound_2 (x + 1) → F) (h : Bool) :
    CutOutInWeight_1 (Sum.elim (fun _ => false) fun q : Bool × J × BranchedFiberData x w => q.1 == h)
      (card J * (x * w) + 3 * card J * w + (x + 2) * γ + ∑ κ, local_exponent_sum_sub_correction x w (α (h, κ))) (Core A CompatibleTorsionAction c m
          α) := by
  have wed_100 := positive_trace_bool_pair c v
  have hP : ∀ j : {j // SubmoduleLimitModel c j}, CutOutInWeight_1 (exists_uniform_differential_point_bound c h)
      (equivariant_prime_family_bound h (m j) w + if bool_pair_map c j.1 = j.1 then 0 else equivariant_prime_family_bound h (m (bool_pair_map c j)) w)
      fun y => ∑ θ, correspondence_height_data A c m y j θ * if bool_pair_map c j.1 = j.1 then 1 else correspondence_height_data A c m y (bool_pair_map c j) θ
          :=
    fun j => if n : bool_pair_map c j.1 = j.1 then by
      simpa only [if_pos n, mul_one, add_zero] using sum_cut_out_in_weight h (fixed_coefficient_ne_one wed_100 n) ((z j).1 (fixed_coefficient_ne_one
          wed_100 n))
    else by simpa only [if_neg n] using equivariant_family_bound h0 h2 h (limit_model_coordinates wed_100 n j.2) (e j)
  have ha := sum_weight_le_card_mul (m := m) (w := w) h fun j => (z j).2.1 h
  refine (CutOutInWeight_1.pol_100 (sd := Sum.elim (fun _ => false) fun q : Bool × J × BranchedFiberData x w => q.1 == h)
    (fun q : J × HomogeneousMonomialCircuit x w => decide (c q.1 (.inl false) = 1) && q.2.1 == h) (((CutOutInWeight_1.witt_filtration_finset_prod hP).mul
      (CutOutInWeight_1.witt_filtration_finset_prod fun κ => coordinate_weight_bound_1 h3 h κ ((rows_eq_of_compatible (L := Unit) (b := fun j => m j (.inr κ)) wed_100 fun j =>
        ⟨fun a => by rw [(z j).1 a]; rfl, congrFun (e j) (.inr κ)⟩).1) (α κ))).mono ?_)).congr
    fun y => sum_congr rfl fun σ _ =>
      congrArg₂ (· * ·) (factorial_mem_prime_of_log_norm_bound (permutation_label_dichotomy wed_100) fun j => correspondence_height_data A c m (Sum.elim y σ) j) rfl
  rw [← sum_pair (permutation_label_dichotomy wed_100) fun j => equivariant_prime_family_bound h (m j) w]
  cases h <;> simp [Fintype.sum_prod_type, sum_add_distrib] at ha ⊢ <;> linarith
end
end Ari_102.PolynomialEliminationData.FiniteIncidence
