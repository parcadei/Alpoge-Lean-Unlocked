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
  have key (S : Finset A) (hS : S.Nonempty) : ∃ s, MaximizingSelection pos (S : Set A) s := by
    refine hS.cons_induction
      (fun a => ⟨fun _ => a, fun _ => by simp, by simp, fun _ => .const _⟩) ?_
    rintro a S ha - ⟨s, hs⟩
    set P : Set ℝ := {θ | ∀ b ∈ S, block_angle_weight θ (pos b) ≤ block_angle_weight θ (pos a)} with h_loc_20177
    have hP : MeasurableSet P := by
      simp only [h_loc_20177, Set.setOf_forall]
      exact S.measurableSet_biInter fun b _ => (isClosed_le (FiniteIntegration_1.continuous_block_parameter _)
        (FiniteIntegration_1.continuous_block_parameter _)).measurableSet
    refine ⟨fun θ => if θ ∈ P then a else s θ, fun θ => ?_, fun θ b hb => ?_, fun c => ?_⟩
    · split_ifs <;> simp [Finset.mem_coe.1 (hs.mem θ)]
    · obtain rfl | hb := Finset.mem_cons.1 hb <;> split_ifs with hθ
      · exact le_rfl
      · simp only [h_loc_20177, Set.mem_ofPred_eq, not_forall, not_le] at hθ
        obtain ⟨c, hc, hlt⟩ := hθ
        exact hlt.le.trans (hs.max θ c hc)
      · exact hθ b hb
      · exact hs.max θ b hb
    · simp only [ite_eq_iff]
      exact (hP.inter (.const _)).union (hP.compl.inter (hs.mea_102 c))
  simpa using key hT.toFinset (by simpa using eva_108)

theorem MaximizingSelection.maximizing_selection_attains {pos : A → double_block_equiv} {T : Set A} {s : ℝ → A} (h : MaximizingSelection pos T s)
    (hT : T.Finite) (θ : ℝ) :
    ultrametric_theta_torsion_criterion (pos '' T) θ = block_angle_weight θ (pos (s θ)) :=
  le_antisymm (FiniteIntegration_1.torsion_bound_of_weight_bound ⟨_, Set.mem_image_of_mem pos (h.mem θ)⟩
      fun _ ⟨a, ha, e⟩ => e ▸ h.max θ a ha)
    (FiniteIntegration_1.theta_value_le_uniform_bound (hT.image pos).isBounded (Set.mem_image_of_mem pos (h.mem θ)) θ)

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

theorem exists_finite_generators_affine_image [Finite A] [Finite C] : Finite (Pair node partial_map output_map) := by
  unfold Pair; infer_instance

variable (k : B → ℝ → A) (x : C → ℝ → A)

def angle_set : Set ℝ := {θ | k (node j.kronecker_mul_vec_apply_1) θ = j.kronecker_mul_vec_apply_1 ∧ x j.linear_independence_field_intersection θ = j.definable_exists_coordinates}

def vanishing_of_torsion_vanishing : ℝ → ℝ := (j.angle_set k x).indicator fun θ => block_angle_weight θ (pos j.kronecker_mul_vec_apply_1) - block_angle_weight θ (pos j.definable_exists_coordinates)

def weighted_norm_mul_le : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, j.vanishing_of_torsion_vanishing pos k x θ) / 2

end Pair

variable {pos} {k : B → ℝ → A} {x : C → ℝ → A}

structure FiberNodeCompatibility (node : A → B) (pos : A → double_block_equiv) (partial_map : A → Option C) (output_map : C → B)
    (k : B → ℝ → A) (x : C → ℝ → A) : Prop where
  node_eq_of_some : ∀ a i, partial_map a = some i → node a = output_map i
  top : ∀ b, MaximizingSelection pos {a | node a = b} (k b)
  out : ∀ i, MaximizingSelection pos (finite_exceptional_primes_1 node partial_map output_map i) (x i)

namespace FiberNodeCompatibility
variable (h : FiberNodeCompatibility node pos partial_map output_map k x)
include h

theorem pair_node_eq_output (j : Pair node partial_map output_map) : node j.kronecker_mul_vec_apply_1 = output_map j.linear_independence_field_intersection :=
  h.node_eq_of_some _ _ j.partial_map_apply

theorem angle_difference_interval_integrable (j : Pair node partial_map output_map) :
    IntervalIntegrable (j.vanishing_of_torsion_vanishing pos k x) volume 0 (2 * Real.pi) :=
  intervalIntegrable_iff.2 <| (intervalIntegrable_iff.1 <|
    ((FiniteIntegration_1.continuous_block_parameter _).sub (FiniteIntegration_1.continuous_block_parameter _)
      ).intervalIntegrable _ _).indicator (((h.top _).mea_102 _).inter ((h.out _).mea_102 _))

theorem weight_nonneg_of_depth_bound (j : Pair node partial_map output_map) : 0 ≤ j.weighted_norm_mul_le pos k x := by
  unfold Pair.weighted_norm_mul_le Pair.vanishing_of_torsion_vanishing
  refine div_nonneg (intervalIntegral.integral_nonneg (by positivity) fun θ _ =>
    Set.indicator_nonneg (fun θ hθ => ?_) θ) zero_le_two
  obtain ⟨h1, -⟩ := hθ
  have := (h.top _).max θ j.definable_exists_coordinates (j.definable_coordinate_output.1.trans (h.pair_node_eq_output j).symm)
  rw [h1] at this
  exact sub_nonneg.2 this

def pair_of_node_eq_some {b : B} {θ : ℝ} {i : C} (hi : partial_map (k b θ) = some i) : Pair node partial_map output_map :=
  ⟨(i, k b θ, x i θ), hi, (h.out i).mem θ⟩

theorem angle_difference_eq {b : B} {θ : ℝ} {i : C} (hi : partial_map (k b θ) = some i) :
    (h.pair_of_node_eq_some hi).vanishing_of_torsion_vanishing pos k x θ = block_angle_weight θ (pos (k b θ)) - block_angle_weight θ (pos (x i θ)) := by
  have hb : node (k b θ) = b := (h.top b).mem θ
  unfold Pair.vanishing_of_torsion_vanishing
  rw [Set.indicator_of_mem]
  · rfl
  · exact ⟨show k (node (k b θ)) θ = k b θ by rw [hb], rfl⟩

theorem pair_contribution_eq_zero {b : B} {θ : ℝ} {j : Pair node partial_map output_map} (hb : node j.kronecker_mul_vec_apply_1 = b)
    (hj : ∀ hi : partial_map (k b θ) = some j.linear_independence_field_intersection, j ≠ h.pair_of_node_eq_some hi) : j.vanishing_of_torsion_vanishing pos k x θ = 0 := by
  unfold Pair.vanishing_of_torsion_vanishing
  refine Set.indicator_of_notMem (fun hm => ?_) _
  obtain ⟨h1, h2⟩ := hm
  rw [hb] at h1
  exact hj (by rw [h1]; exact j.partial_map_apply) (Subtype.ext (Prod.ext rfl (Prod.ext h1.symm h2.symm)))

variable [Finite A] [Fintype (Pair node partial_map output_map)]

private theorem theta_criterion_image_bound [DecidableEq C] (i : C) (θ : ℝ) :
    ∑ j : Pair node partial_map output_map with j.linear_independence_field_intersection = i, j.vanishing_of_torsion_vanishing pos k x θ =
      ultrametric_theta_torsion_criterion (pos '' {a | node a = output_map i}) θ - ultrametric_theta_torsion_criterion (pos '' finite_exceptional_primes_1 node partial_map output_map i) θ := by
  rw [(h.top (output_map i)).maximizing_selection_attains (Set.toFinite _), (h.out i).maximizing_selection_attains (Set.toFinite _)]
  by_cases hi : partial_map (k (output_map i) θ) = some i
  · rw [Finset.sum_eq_single_of_mem (s := univ.filter fun j : Pair node partial_map output_map => j.linear_independence_field_intersection = i)
      (h.pair_of_node_eq_some hi) (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) fun j hj eva_108 => ?_]
    · exact h.angle_difference_eq hi
    · have hc : j.linear_independence_field_intersection = i := (Finset.mem_filter.1 hj).2
      exact h.pair_contribution_eq_zero (hc ▸ h.pair_node_eq_output j) fun hi' e =>
        eva_108 (e.trans (Subtype.ext (by simp [pair_of_node_eq_some, hc])))
  · rw [Finset.sum_eq_zero fun j hj => ?_, eq_comm, sub_eq_zero]
    · exact le_antisymm ((h.out i).max θ _ (And.intro ((h.top _).mem θ) hi))
        ((h.top _).max θ _ ((h.out i).mem θ).1)
    · have hc : j.linear_independence_field_intersection = i := (Finset.mem_filter.1 hj).2
      exact h.pair_contribution_eq_zero (hc ▸ h.pair_node_eq_output j) fun hi' => absurd (hc ▸ hi') hi

theorem sum_pair_weights_eq_difference [DecidableEq C] (i : C) :
    ∑ j : Pair node partial_map output_map with j.linear_independence_field_intersection = i, j.weighted_norm_mul_le pos k x =
    witt_lift_binary_variable_weight (pos '' {a | node a = output_map i}) - witt_lift_binary_variable_weight (pos '' finite_exceptional_primes_1 node partial_map output_map i) := by
  have hI : ∀ K : Set double_block_equiv, IsBounded K → IntervalIntegrable (ultrametric_theta_torsion_criterion K) volume 0 (2 * Real.pi) :=
    fun K hK => (continuous_of_bounded_set hK).intervalIntegrable _ _
  unfold Pair.weighted_norm_mul_le witt_lift_binary_variable_weight
  rw [← Finset.sum_div, ← sub_div, ← intervalIntegral.integral_finsetSum
      fun j _ => h.angle_difference_interval_integrable j, ← intervalIntegral.integral_sub
      (hI _ ((Set.toFinite _).image _).isBounded) (hI _ ((Set.toFinite _).image _).isBounded)]
  exact congrArg (· / 2) (intervalIntegral.integral_congr fun θ _ => h.theta_criterion_image_bound i θ)

abbrev block_position_set (pos : A → double_block_equiv) (t : Pair node partial_map output_map → ℝ) (b : B) : Set double_block_equiv :=
  pos '' {a | node a = b ∧ partial_map a = none} ∪
    (fun j => AffineMap.lineMap (pos j.kronecker_mul_vec_apply_1) (pos j.definable_exists_coordinates) (t j)) ''
      {j : Pair node partial_map output_map | node j.kronecker_mul_vec_apply_1 = b}

omit h in
private theorem bounded_block_positions (t : Pair node partial_map output_map → ℝ) (b : B) :
    IsBounded (block_position_set pos t b) :=
  (((Set.toFinite _).image _).union ((Set.toFinite _).image _)).isBounded

private theorem theta_vanishing_le_block [DecidableEq B] (t : Pair node partial_map output_map → ℝ) (b : B) (θ : ℝ) :
    ultrametric_theta_torsion_criterion (pos '' {a | node a = b}) θ - ∑ j with node (Pair.kronecker_mul_vec_apply_1 j) = b, t j * Pair.vanishing_of_torsion_vanishing pos j k x θ ≤
      ultrametric_theta_torsion_criterion (block_position_set pos t b) θ := by
  rw [(h.top b).maximizing_selection_attains (Set.toFinite _)]
  have residue_matrix_finset_property : node (k b θ) = b := (h.top b).mem θ
  rcases hc : partial_map (k b θ) with _ | i
  · rw [Finset.sum_eq_zero fun j hj => ?_, sub_zero]
    · exact FiniteIntegration_1.theta_value_le_uniform_bound (bounded_block_positions t b)
        (Set.mem_union_left _ ⟨k b θ, ⟨residue_matrix_finset_property, hc⟩, rfl⟩) θ
    · rw [h.pair_contribution_eq_zero (Finset.mem_filter.1 hj).2 fun hi => absurd (hc.symm.trans hi) (by simp),
        mul_zero]
  · rw [Finset.sum_eq_single_of_mem
      (s := univ.filter fun j : Pair node partial_map output_map => node j.kronecker_mul_vec_apply_1 = b) (h.pair_of_node_eq_some hc)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, residue_matrix_finset_property⟩) fun j hj eva_108 => ?_]
    · have hy := FiniteIntegration_1.theta_value_le_uniform_bound (bounded_block_positions (pos := pos) t b)
        (Set.mem_union_right _ ⟨h.pair_of_node_eq_some hc, residue_matrix_finset_property, rfl⟩) θ
      rw [h.angle_difference_eq hc]
      simp only [Pair.kronecker_mul_vec_apply_1, Pair.definable_exists_coordinates, pair_of_node_eq_some, AffineMap.lineMap_apply_module,
        FiniteIntegration_1.block_angle_weight_add, FiniteIntegration_1.block_angle_weight_smul] at hy ⊢
      linarith
    · rw [h.pair_contribution_eq_zero (Finset.mem_filter.1 hj).2 fun hi' e => eva_108 (e.trans
        (Subtype.ext (by simp [pair_of_node_eq_some, Option.some.inj (hi'.symm.trans hc)]))), mul_zero]

theorem polynomial_expression_bound_map_of_monomials [DecidableEq B] (t : Pair node partial_map output_map → ℝ) (b : B) :
    witt_lift_binary_variable_weight (pos '' {a | node a = b}) - ∑ j with node (Pair.kronecker_mul_vec_apply_1 j) = b, t j * Pair.weighted_norm_mul_le pos j k x ≤
      witt_lift_binary_variable_weight (block_position_set pos t b) := by
  set s := univ.filter fun j : Pair node partial_map output_map => node j.kronecker_mul_vec_apply_1 = b
  have hI : ∀ j ∈ s, IntervalIntegrable (fun θ => t j * Pair.vanishing_of_torsion_vanishing pos j k x θ) volume 0
      (2 * Real.pi) := fun j _ => (h.angle_difference_interval_integrable j).const_mul (t j)
  have hS := IntervalIntegrable.sum s hI
  rw [Finset.sum_fn] at hS
  have hK := (continuous_of_bounded_set ((Set.toFinite {a | node a = b}).image pos).isBounded
    ).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
  have key := intervalIntegral.integral_mono_on Real.two_pi_pos.le (hK.sub hS)
    ((continuous_of_bounded_set (bounded_block_positions t b)).intervalIntegrable _ _)
    fun θ _ => h.theta_vanishing_le_block t b θ
  rw [intervalIntegral.integral_sub hK hS, intervalIntegral.integral_finsetSum hI] at key
  simp only [intervalIntegral.integral_const_mul] at key
  unfold witt_lift_binary_variable_weight Pair.weighted_norm_mul_le
  simp only [← mul_div_assoc, ← Finset.sum_div]
  linarith

end FiberNodeCompatibility

end Ari_102.FiniteConfigurations.ContinuousIntegral
