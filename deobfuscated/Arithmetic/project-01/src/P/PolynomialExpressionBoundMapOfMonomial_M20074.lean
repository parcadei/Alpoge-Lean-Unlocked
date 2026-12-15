module

public import P.HalfSupportIntegralEqRange_M85615
import P.BlockInclusionsTransposeRecover_M76324

@[expose] public section

open Finset Bornology MeasureTheory
noncomputable section
namespace Ari_102.FiniteConfigurations.ContinuousIntegral
variable {A B C : Type}

structure MaximizingSelection (pos : A → double_block_equiv) (T : Set A) (s : ℝ → A) : Prop where
  mem : ∀ θ, s θ ∈ T
  max : ∀ θ, ∀ a ∈ T, block_angle_weight θ (pos a) ≤ block_angle_weight θ (pos (s θ))
  mea_102 : ∀ a, MeasurableSet {θ | s θ = a}

theorem exists_maximizing_selection (pos : A → double_block_equiv) {T : Set A} (hT : T.Finite) (eva_108 : T.Nonempty) :
    ∃ s, MaximizingSelection pos T s := by
  classical
  let _ : MeasurableSpace A := ⊤
  lift T to Finset A using hT
  suffices h : ∃ s : ℝ → A, (∀ θ, s θ ∈ T) ∧ (∀ θ, ∀ a ∈ T, block_angle_weight θ (pos a) ≤ block_angle_weight θ (pos (s θ))) ∧
      Measurable s by
    obtain ⟨s, h1, h2, h3⟩ := h
    exact ⟨s, h1, h2, fun a => h3 (t := {a}) trivial⟩
  have hne' : T.Nonempty := eva_108
  clear eva_108
  induction hne' using Finset.Nonempty.cons_induction with
  | singleton a => exact ⟨fun _ => a, by simp, by simp, measurable_const⟩
  | cons a T ha _ ih =>
    obtain ⟨s, hmem, hmax, hmeas⟩ := ih
    have h_loc_4613 : MeasurableSet {θ | ∀ a' ∈ T, block_angle_weight θ (pos a') ≤ block_angle_weight θ (pos a)} := by
      simp only [Set.ofPred_forall]
      exact (isClosed_iInter fun a' => isClosed_iInter fun _ =>
        isClosed_le (FiniteIntegration_1.continuous_block_parameter _) (FiniteIntegration_1.continuous_block_parameter _)).measurableSet
    refine ⟨fun θ => if ∀ a' ∈ T, block_angle_weight θ (pos a') ≤ block_angle_weight θ (pos a) then a else s θ, fun θ => ?_,
      fun θ a' ha' => ?_, Measurable.ite h_loc_4613 measurable_const hmeas⟩
    · beta_reduce
      split_ifs
      · exact mem_cons_self a T
      · exact mem_cons_of_mem (hmem θ)
    · beta_reduce
      split_ifs with hc
      · exact (mem_cons.1 ha').elim (fun h => h ▸ le_rfl) (hc a')
      · push Not at hc
        obtain ⟨a'', ha'', hlt⟩ := hc
        exact (mem_cons.1 ha').elim (fun h => h ▸ hlt.le.trans (hmax θ a'' ha'')) (hmax θ a')

theorem MaximizingSelection.maximizing_selection_attains {pos : A → double_block_equiv} {T : Set A} {s : ℝ → A} (h : MaximizingSelection pos T s) (hT : T.Finite) (θ : ℝ) :
    ultrametric_theta_torsion_criterion (pos '' T) θ = block_angle_weight θ (pos (s θ)) :=
  le_antisymm (FiniteIntegration_1.torsion_bound_of_weight_bound ⟨_, Set.mem_image_of_mem pos (h.mem θ)⟩ (by rintro _ ⟨a, ha, rfl⟩; exact h.max θ a ha))
    (FiniteIntegration_1.theta_value_le_uniform_bound (hT.image pos).isBounded ⟨_, h.mem θ, rfl⟩ θ)

variable (node : A → B) (pos : A → double_block_equiv) (partial_map : A → Option C) (output_map : C → B)

def finite_exceptional_primes_1 (i : C) : Set A := {a | node a = output_map i ∧ partial_map a ≠ some i}

def Pair : Type := {j : C × A × A // partial_map j.2.1 = some j.1 ∧ j.2.2 ∈ finite_exceptional_primes_1 node partial_map output_map j.1}

variable {node partial_map output_map}

namespace Pair
variable (j : Pair node partial_map output_map)

def linear_independence_field_intersection : C := j.1.1
def kronecker_mul_vec_apply_1 : A := j.1.2.1
def definable_exists_coordinates : A := j.1.2.2

theorem partial_map_apply : partial_map j.kronecker_mul_vec_apply_1 = some j.linear_independence_field_intersection := j.2.1
theorem definable_coordinate_output : j.definable_exists_coordinates ∈ finite_exceptional_primes_1 node partial_map output_map j.linear_independence_field_intersection := j.2.2

theorem ext' {j j' : Pair node partial_map output_map} (hk : j.kronecker_mul_vec_apply_1 = j'.kronecker_mul_vec_apply_1) (hx : j.linear_independence_field_intersection = j'.linear_independence_field_intersection → j.definable_exists_coordinates = j'.definable_exists_coordinates) : j = j' := by
  have hc : j.linear_independence_field_intersection = j'.linear_independence_field_intersection := Option.some.inj (j.partial_map_apply.symm.trans (hk ▸ j'.partial_map_apply))
  exact Subtype.ext (Prod.ext hc (Prod.ext hk (hx hc)))

theorem exists_finite_generators_affine_image [Finite A] [Finite C] : Finite (Pair node partial_map output_map) := Subtype.finite

variable (k : B → ℝ → A) (x : C → ℝ → A)

def angle_set : Set ℝ := {θ | k (node j.kronecker_mul_vec_apply_1) θ = j.kronecker_mul_vec_apply_1 ∧ x j.linear_independence_field_intersection θ = j.definable_exists_coordinates}

def vanishing_of_torsion_vanishing : ℝ → ℝ := (j.angle_set k x).indicator fun θ => block_angle_weight θ (pos j.kronecker_mul_vec_apply_1) - block_angle_weight θ (pos j.definable_exists_coordinates)

def weighted_norm_mul_le : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, j.vanishing_of_torsion_vanishing pos k x θ) / 2

end Pair

variable {pos} {k : B → ℝ → A} {x : C → ℝ → A}

structure FiberNodeCompatibility (node : A → B) (pos : A → double_block_equiv) (partial_map : A → Option C) (output_map : C → B) (k : B → ℝ → A)
    (x : C → ℝ → A) : Prop where
  node_eq_of_some : ∀ a i, partial_map a = some i → node a = output_map i
  top : ∀ b, MaximizingSelection pos {a | node a = b} (k b)
  out : ∀ i, MaximizingSelection pos (finite_exceptional_primes_1 node partial_map output_map i) (x i)

namespace FiberNodeCompatibility
variable (h : FiberNodeCompatibility node pos partial_map output_map k x)
include h

theorem pair_node_eq_output (j : Pair node partial_map output_map) : node j.kronecker_mul_vec_apply_1 = output_map j.linear_independence_field_intersection := h.node_eq_of_some _ _ j.partial_map_apply

theorem pair_vanishing_weight_nonneg (j : Pair node partial_map output_map) (θ : ℝ) : 0 ≤ j.vanishing_of_torsion_vanishing pos k x θ := by
  refine Set.indicator_nonneg (fun θ hθ => sub_nonneg.2 ?_) θ
  have := (h.top (node j.kronecker_mul_vec_apply_1)).max θ j.definable_exists_coordinates (j.definable_coordinate_output.1.trans (h.pair_node_eq_output j).symm)
  rwa [hθ.1] at this

theorem angle_difference_interval_integrable (j : Pair node partial_map output_map) :
    IntervalIntegrable (j.vanishing_of_torsion_vanishing pos k x) volume 0 (2 * Real.pi) := by
  have hm : MeasurableSet (j.angle_set k x) := ((h.top _).mea_102 _).inter ((h.out _).mea_102 _)
  have hi : IntervalIntegrable (fun θ => block_angle_weight θ (pos j.kronecker_mul_vec_apply_1) - block_angle_weight θ (pos j.definable_exists_coordinates)) volume 0 (2 * Real.pi) :=
    ((FiniteIntegration_1.continuous_block_parameter _).fun_sub (FiniteIntegration_1.continuous_block_parameter _)).intervalIntegrable _ _
  exact ⟨hi.1.indicator hm, hi.2.indicator hm⟩

theorem weight_nonneg_of_depth_bound (j : Pair node partial_map output_map) : 0 ≤ j.weighted_norm_mul_le pos k x :=
  div_nonneg (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ => h.pair_vanishing_weight_nonneg j θ) zero_le_two

def pair_of_node_eq_some {b : B} {θ : ℝ} {i : C} (hi : partial_map (k b θ) = some i) : Pair node partial_map output_map :=
  ⟨(i, k b θ, x i θ), hi, (h.out i).mem θ⟩

theorem angle_difference_eq {b : B} {θ : ℝ} {i : C} (hi : partial_map (k b θ) = some i) :
    (h.pair_of_node_eq_some hi).vanishing_of_torsion_vanishing pos k x θ = block_angle_weight θ (pos (k b θ)) - block_angle_weight θ (pos (x i θ)) := by
  have hb : node (k b θ) = b := (h.top b).mem θ
  exact Set.indicator_of_mem (s := (h.pair_of_node_eq_some hi).angle_set k x) ⟨congrArg (k · θ) hb, rfl⟩ _

theorem pair_contribution_eq_zero {b : B} {θ : ℝ} {j : Pair node partial_map output_map} (hb : node j.kronecker_mul_vec_apply_1 = b)
    (hj : ∀ hi : partial_map (k b θ) = some j.linear_independence_field_intersection, j ≠ h.pair_of_node_eq_some hi) : j.vanishing_of_torsion_vanishing pos k x θ = 0 := by
  refine Set.indicator_of_notMem (fun hθ => ?_) _
  have hk : k b θ = j.kronecker_mul_vec_apply_1 := hb ▸ hθ.1
  exact hj (hk ▸ j.partial_map_apply) (Pair.ext' hk.symm fun _ => hθ.2.symm)

variable [Finite A] [Fintype (Pair node partial_map output_map)]

private theorem theta_criterion_image_bound [DecidableEq C] (i : C) (θ : ℝ) :
    ∑ j : Pair node partial_map output_map with j.linear_independence_field_intersection = i, j.vanishing_of_torsion_vanishing pos k x θ =
      ultrametric_theta_torsion_criterion (pos '' {a | node a = output_map i}) θ - ultrametric_theta_torsion_criterion (pos '' finite_exceptional_primes_1 node partial_map output_map i) θ := by
  rw [(h.top _).maximizing_selection_attains (Set.toFinite _), (h.out _).maximizing_selection_attains (Set.toFinite _)]
  by_cases hi : partial_map (k (output_map i) θ) = some i
  · have hcap : (h.pair_of_node_eq_some hi).linear_independence_field_intersection = i := rfl
    rw [sum_eq_single_of_mem (h.pair_of_node_eq_some hi) (mem_filter.2 ⟨mem_univ _, hcap⟩), h.angle_difference_eq]
    intro j hj eva_108
    obtain rfl := (mem_filter.1 hj).2
    exact h.pair_contribution_eq_zero (h.pair_node_eq_output j) fun _ => eva_108
  · rw [sum_eq_zero, eq_comm, sub_eq_zero]
    · exact le_antisymm ((h.out i).max θ _ ⟨(h.top _).mem θ, hi⟩) ((h.top _).max θ _ ((h.out i).mem θ).1)
    · intro j hj
      obtain rfl := (mem_filter.1 hj).2
      exact h.pair_contribution_eq_zero (h.pair_node_eq_output j) fun hi' => absurd hi' hi

theorem sum_pair_weights_eq_difference [DecidableEq C] (i : C) :
    ∑ j : Pair node partial_map output_map with j.linear_independence_field_intersection = i, j.weighted_norm_mul_le pos k x =
    witt_lift_binary_variable_weight (pos '' {a | node a = output_map i}) - witt_lift_binary_variable_weight (pos '' finite_exceptional_primes_1 node partial_map output_map i) := by
  have hc : ∀ T : Set A, IntervalIntegrable (ultrametric_theta_torsion_criterion (pos '' T)) volume 0 (2 * Real.pi) := fun T =>
    (continuous_of_bounded_set ((Set.toFinite T).image pos).isBounded).intervalIntegrable _ _
  simp only [Pair.weighted_norm_mul_le, witt_lift_binary_variable_weight]
  rw [← sum_div, ← intervalIntegral.integral_finsetSum fun j _ => h.angle_difference_interval_integrable j, ← sub_div,
    ← intervalIntegral.integral_sub (hc _) (hc _)]
  simp only [h.theta_criterion_image_bound]

abbrev block_position_set (pos : A → double_block_equiv) (t : Pair node partial_map output_map → ℝ) (b : B) : Set double_block_equiv :=
  pos '' {a | node a = b ∧ partial_map a = none} ∪
    (fun j => AffineMap.lineMap (pos j.kronecker_mul_vec_apply_1) (pos j.definable_exists_coordinates) (t j)) '' {j : Pair node partial_map output_map | node j.kronecker_mul_vec_apply_1 = b}

private theorem theta_vanishing_le_block [DecidableEq B] (t : Pair node partial_map output_map → ℝ) (b : B) (θ : ℝ) :
    ultrametric_theta_torsion_criterion (pos '' {a | node a = b}) θ - ∑ j with node (Pair.kronecker_mul_vec_apply_1 j) = b, t j * Pair.vanishing_of_torsion_vanishing pos j k x θ ≤
      ultrametric_theta_torsion_criterion (block_position_set pos t b) θ := by
  have noe_100 : IsBounded (block_position_set pos t b) := (Set.toFinite _).isBounded
  have hb : node (k b θ) = b := (h.top b).mem θ
  rw [(h.top _).maximizing_selection_attains (Set.toFinite _)]
  rcases hi : partial_map (k b θ) with _ | i
  · rw [sum_eq_zero, sub_zero]
    · exact FiniteIntegration_1.theta_value_le_uniform_bound noe_100 (Or.inl ⟨_, ⟨hb, hi⟩, rfl⟩) θ
    · intro j hj
      rw [h.pair_contribution_eq_zero (mem_filter.1 hj).2 fun hi' => by simp [hi] at hi', mul_zero]
  · rw [sum_eq_single_of_mem (h.pair_of_node_eq_some hi) (mem_filter.2 ⟨mem_univ _, hb⟩), h.angle_difference_eq]
    · refine le_trans (le_of_eq ?_) (FiniteIntegration_1.theta_value_le_uniform_bound noe_100 (Or.inr ⟨h.pair_of_node_eq_some hi, hb, rfl⟩) θ)
      beta_reduce
      rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, FiniteIntegration_1.block_angle_weight_add, FiniteIntegration_1.block_angle_weight_smul, FiniteIntegration_1.block_angle_weight_sub]
      change _ = _ * (block_angle_weight θ (pos (x i θ)) - block_angle_weight θ (pos (k b θ))) + block_angle_weight θ (pos (k b θ))
      ring
    · intro j hj eva_108
      rw [h.pair_contribution_eq_zero (mem_filter.1 hj).2 fun hi' => ?_, mul_zero]
      obtain rfl : i = j.linear_independence_field_intersection := Option.some.inj (hi.symm.trans hi')
      exact eva_108

theorem polynomial_expression_bound_map_of_monomials [DecidableEq B] (t : Pair node partial_map output_map → ℝ) (b : B) :
    witt_lift_binary_variable_weight (pos '' {a | node a = b}) - ∑ j with node (Pair.kronecker_mul_vec_apply_1 j) = b, t j * Pair.weighted_norm_mul_le pos j k x ≤
      witt_lift_binary_variable_weight (block_position_set pos t b) := by
  have wed_100 : IntervalIntegrable (ultrametric_theta_torsion_criterion (pos '' {a | node a = b})) volume 0 (2 * Real.pi) :=
    (continuous_of_bounded_set (Set.toFinite _).isBounded).intervalIntegrable _ _
  have hs : IntervalIntegrable (ultrametric_theta_torsion_criterion (block_position_set pos t b)) volume 0 (2 * Real.pi) :=
    (continuous_of_bounded_set (Set.toFinite _).isBounded).intervalIntegrable _ _
  have hd : ∀ j ∈ univ.filter fun j => node (Pair.kronecker_mul_vec_apply_1 j) = b,
      IntervalIntegrable (fun θ => t j * Pair.vanishing_of_torsion_vanishing pos j k x θ) volume 0 (2 * Real.pi) :=
    fun j _ => (h.angle_difference_interval_integrable j).const_mul _
  have hsum := IntervalIntegrable.sum _ hd
  have hint := intervalIntegral.integral_mono_on Real.two_pi_pos.le (wed_100.sub hsum) hs fun θ _ => by
    simpa only [Finset.sum_apply] using h.theta_vanishing_le_block t b θ
  rw [intervalIntegral.integral_sub wed_100 hsum] at hint
  simp only [Finset.sum_apply] at hint
  rw [intervalIntegral.integral_finsetSum hd] at hint
  simp only [intervalIntegral.integral_const_mul] at hint
  simp only [Pair.weighted_norm_mul_le, witt_lift_binary_variable_weight, ← mul_div_assoc, ← sum_div]
  linarith

end FiberNodeCompatibility

end Ari_102.FiniteConfigurations.ContinuousIntegral
