module

public import P.NonnegOfInvariantApproximation_M05191
import P.FiniteFiberApproximation_M10131
import P.PolynomialExpressionBoundMapOfMonomial_M20074

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {B : Type} [Fintype B] [DecidableEq B]

structure FiniteFamilyData (B : Type) : Type 1 where
  A : Type
  C : Type
  J : Type
  [h_loc_21527 : Fintype A]
  [h_arg_11304 : DecidableEq A]
  [h_arg_7621 : Fintype C]
  [h_arg_361 : DecidableEq C]
  [h_arg_5232 : Fintype J]
  [h_arg_1784 : DecidableEq J]
  node : A → B
  pos : A → double_block_equiv
  partial_map : A → Option C
  output_map : C → B
  kronecker_mul_vec_apply_1 : J → A
  index_map_1 : J → C
  tripotent_period_estimate : J → double_block_equiv
  γ : J → ℝ
  pt : B → Bool

attribute [instance] FiniteFamilyData.h_loc_21527 FiniteFamilyData.h_arg_11304 FiniteFamilyData.h_arg_7621 FiniteFamilyData.h_arg_361 FiniteFamilyData.h_arg_5232 FiniteFamilyData.h_arg_1784

namespace FiniteFamilyData
variable (D : FiniteFamilyData B)

def exists_finite_valuation_test (b : B) : Set double_block_equiv := recursive_specialization D.node D.pos b
def indexed_value (j : D.J) : B := D.node (D.kronecker_mul_vec_apply_1 j)
def sum_nat_abs_coeff_le (j : D.J) : ℝ := dist (D.pos (D.kronecker_mul_vec_apply_1 j)) (D.tripotent_period_estimate j)
def component_weight (i : D.C) : ℝ := ∑ j with D.index_map_1 j = i, D.γ j
def map_of_equiv_add_smul (j : D.J) (t : ℝ) : double_block_equiv := AffineMap.lineMap (D.pos (D.kronecker_mul_vec_apply_1 j)) (D.tripotent_period_estimate j) t
def block_position_set (t : D.J → ℝ) (b : B) : Set double_block_equiv :=
  D.pos '' {a | D.node a = b ∧ D.partial_map a = none} ∪ (fun j => D.map_of_equiv_add_smul j (t j)) '' {j | D.indexed_value j = b}
def com_108 (i : D.C) : Set double_block_equiv :=
  D.pos '' {a | D.node a = D.output_map i ∧ D.partial_map a ≠ some i} ∪ D.tripotent_period_estimate '' {j | D.index_map_1 j = i}
def ValuativeInterpolationHypotheses (a : D.A) : Prop := D.partial_map a ≠ none ∨ D.pt (D.node a) = true

structure Num_100 (ε γ₀ : ℝ) : Prop where
  exists_theta_mem_mul_with_smul_identity : Function.Surjective D.node
  node_eq_of_some : ∀ a i, D.partial_map a = some i → D.node a = D.output_map i
  lookup_eq_some : ∀ j, D.partial_map (D.kronecker_mul_vec_apply_1 j) = some (D.index_map_1 j)
  point_eq_false : ∀ i, D.pt (D.output_map i) = false
  prepend_apply_zero : ∀ b, D.pt b = true → witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) = 0
  coordinate_mem_1 : ∀ j, D.tripotent_period_estimate j ∈ convexHull ℝ (D.exists_finite_valuation_test (D.indexed_value j))
  coefficient_list_length_pos : ∀ j, 0 < D.sum_nat_abs_coeff_le j
  gamma_nonneg : ∀ j, 0 ≤ D.γ j
  gamma_le_weight : ∀ i, γ₀ ≤ D.component_weight i
  lin : ∀ t : D.J → ℝ, (∀ j, t j ∈ Set.Icc (0 : ℝ) 1) → ∀ b,
    witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) - ∑ j with D.indexed_value j = b, t j * D.γ j ≤ witt_lift_binary_variable_weight (D.block_position_set t b)
  rem : ∀ i, witt_lift_binary_variable_weight (D.com_108 i) ≤ witt_lift_binary_variable_weight (D.exists_finite_valuation_test (D.output_map i)) - D.component_weight i
  small : ∑ i, witt_lift_binary_variable_weight (D.pos '' {a | D.partial_map a = some i}) ≤ ε
  rational_functional_value : ∀ b, (∃ a, D.node a = b ∧ D.ValuativeInterpolationHypotheses a) ∧ witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) - ε ≤ witt_lift_binary_variable_weight (D.pos '' {a | D.node a = b ∧ D.ValuativeInterpolationHypotheses a})

end FiniteFamilyData

section h_arg_2765
open ContinuousIntegral
variable {K : B → Set double_block_equiv} {ε r γ₀ : ℝ} {P : B → Finset double_block_equiv}

private theorem mem_chart_ball_iff (hC : FiniteFiberApproximation K ε P r γ₀) (V : B → Finset double_block_equiv) :
    ∃ partial_map : (Σ b, V b) → Option (Σ b, P b),
      ∀ a i, partial_map a = some i ↔ a.1 = i.1 ∧ (a.2 : double_block_equiv) ∈ Metric.ball (i.2 : double_block_equiv) r := by
  classical
  refine ⟨fun a => if h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : double_block_equiv) ∈ Metric.ball (i.2 : double_block_equiv) r then some h.choose
    else none, fun a i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · beta_reduce at hi
    split_ifs at hi with h
    exact Option.some.inj hi ▸ h.choose_spec
  · have h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : double_block_equiv) ∈ Metric.ball (i.2 : double_block_equiv) r := ⟨i, hi⟩
    have huniq : ∀ i' : Σ b, P b, a.1 = i'.1 ∧ (a.2 : double_block_equiv) ∈ Metric.ball (i'.2 : double_block_equiv) r → i' = i := by
      obtain ⟨b, p, hp⟩ := i
      rintro ⟨b', p', hp'⟩ ⟨hb', hd'⟩
      obtain rfl : b = b' := hi.1.symm.trans hb'
      by_contra eva_108
      have h_le_8549 := hC.exists_uniform_weight_relation b p' hp' p hp fun hpp => eva_108 (by subst hpp; rfl)
      linarith [dist_triangle_left p' p (a.2 : double_block_equiv), Metric.mem_ball.1 hd', Metric.mem_ball.1 hi.2]
    simp only [h, dite_true, huniq _ h.choose_spec]

private theorem weighted_finset_estimate (hC : FiniteFiberApproximation K ε P r γ₀) (hε : 0 < ε) (hK : ∀ b, Bornology.IsBounded (K b))
    (V : B → Finset double_block_equiv) (eva_108 : ∀ b, (V b).Nonempty) (h_loc_4065 : ∀ b, P b ⊆ V b) (hVK : ∀ b, (V b : Set double_block_equiv) ⊆ K b)
    (h_cont_47 : ∀ b, witt_lift_binary_variable_weight (K b) - γ₀ ≤ witt_lift_binary_variable_weight (V b)) (hout : ∀ b, ∀ p ∈ P b, ∃ q ∈ V b, q ∉ Metric.ball p r) :
    ∃ D : FiniteFamilyData B, D.Num_100 ε γ₀ ∧ ∀ b, D.exists_finite_valuation_test b = V b := by
  classical
  obtain ⟨partial_map, hcap⟩ := mem_chart_ball_iff hC V
  let pos : (Σ b, V b) → double_block_equiv := fun a => a.2
  have h_loc_10805 : ∀ a : Σ b, V b, pos a ∈ K a.1 := fun a => hVK a.1 a.2.2
  have h_loc_9241 : ∀ b, pos '' {a | a.1 = b} = V b := fun b => Set.Subset.antisymm
    (by rintro _ ⟨a, rfl, rfl⟩; exact a.2.2) fun q hq => ⟨⟨b, q, hq⟩, rfl, rfl⟩
  have h_loc_462 : Function.Surjective (Sigma.fst : (Σ b, V b) → B) := fun b => ⟨⟨b, _, (eva_108 b).choose_spec⟩, rfl⟩
  have h_loc_4285 : ∀ (i : Σ b, P b) a, a ∈ finite_exceptional_primes_1 Sigma.fst partial_map Sigma.fst i ↔
      a.1 = i.1 ∧ pos a ∉ Metric.ball (i.2 : double_block_equiv) r := fun i a =>
    and_congr_right fun ha => by simp only [ne_eq, hcap, ha, true_and, pos]
  choose k hk using fun b => exists_maximizing_selection pos (Set.toFinite {a : Σ b, V b | a.1 = b}) (h_loc_462 b)
  choose x hx using fun i : Σ b, P b => exists_maximizing_selection pos (Set.toFinite (finite_exceptional_primes_1 Sigma.fst partial_map Sigma.fst i)) <|
    let ⟨q, hq, h_loc_22326⟩ := hout i.1 i.2 i.2.2
    ⟨⟨i.1, q, hq⟩, (h_loc_4285 _ _).2 ⟨rfl, h_loc_22326⟩⟩
  have hM : FiberNodeCompatibility Sigma.fst pos partial_map Sigma.fst k x := ⟨fun a i h => ((hcap a i).1 h).1, hk, hx⟩
  have := Pair.exists_finite_generators_affine_image (node := Sigma.fst) (partial_map := partial_map) (output_map := Sigma.fst)
  let _ := Fintype.ofFinite (Pair Sigma.fst partial_map Sigma.fst)
  let D : FiniteFamilyData B :=
    { A := Σ b, V b, C := Σ b, P b, J := Pair Sigma.fst partial_map Sigma.fst, node := Sigma.fst, pos := pos,
      partial_map := partial_map, output_map := Sigma.fst, kronecker_mul_vec_apply_1 := Pair.kronecker_mul_vec_apply_1, index_map_1 := Pair.linear_independence_field_intersection, tripotent_period_estimate := fun j => pos j.definable_exists_coordinates,
      γ := fun j => j.weighted_norm_mul_le pos k x, pt := fun b => decide (K b).Subsingleton }
  have hγ : ∀ i, D.component_weight i = witt_lift_binary_variable_weight (D.exists_finite_valuation_test i.1) - witt_lift_binary_variable_weight (pos '' finite_exceptional_primes_1 Sigma.fst partial_map Sigma.fst i) := hM.sum_pair_weights_eq_difference
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ b, (K b).Subsingleton → witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) = 0 := fun b hb => by
    obtain ⟨q, hq⟩ := eva_108 b
    have hsub : (V b : Set double_block_equiv).Subsingleton := hb.anti (hVK b)
    exact (congrArg witt_lift_binary_variable_weight ((h_loc_9241 b).trans (hsub.eq_singleton_of_mem hq))).trans (singleton_content_eq_zero q)
  have h_loc_20637 : ∀ b p (hp : p ∈ P b), D.ValuativeInterpolationHypotheses ⟨b, p, h_loc_4065 b hp⟩ := fun b p hp => Or.inl <| by
    have : partial_map ⟨b, p, h_loc_4065 b hp⟩ = some ⟨b, p, hp⟩ := (hcap _ _).2 ⟨rfl, Metric.mem_ball_self hC.r_pos⟩
    exact this.trans_ne (Option.some_ne_none _)
  refine ⟨D, ⟨h_loc_462, hM.node_eq_of_some, Pair.partial_map_apply, fun i => ?_, fun b hb => exists_ad_nilpotent_eigenvector_of_row_pairings b (of_decide_eq_true hb),
    fun j => ?_, fun j => ?_, hM.weight_nonneg_of_depth_bound, fun i => ?_, fun t _ b => hM.polynomial_expression_bound_map_of_monomials t b, fun i => ?_, ?_,
    fun b => ?_⟩, h_loc_9241⟩
  ·
    exact decide_eq_false fun hb => eq_empty_iff_forall_notMem.1 (hC.point i.1 hb) _ i.2.2
  ·
    exact subset_convexHull ℝ _ ⟨j.definable_exists_coordinates, j.definable_coordinate_output.1.trans (hM.pair_node_eq_output j).symm, rfl⟩
  ·
    refine dist_pos.2 fun heq => ((h_loc_4285 _ _).1 j.definable_coordinate_output).2 ?_
    exact (show pos j.kronecker_mul_vec_apply_1 = pos j.definable_exists_coordinates from heq) ▸ ((hcap _ _).1 j.partial_map_apply).2
  ·
    have h_mem_588 : witt_lift_binary_variable_weight (pos '' finite_exceptional_primes_1 Sigma.fst partial_map Sigma.fst i) ≤ witt_lift_binary_variable_weight (K i.1 \ Metric.ball i.2 r) := by
      refine bounded_set_bound_mono ?_ ((hK i.1).subset Set.sdiff_subset)
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨((h_loc_4285 _ _).1 ha).1 ▸ h_loc_10805 a, ((h_loc_4285 _ _).1 ha).2⟩
    have hV : witt_lift_binary_variable_weight (D.exists_finite_valuation_test i.1) = witt_lift_binary_variable_weight (V i.1) := congrArg witt_lift_binary_variable_weight (h_loc_9241 i.1)
    linarith [hγ i, hC.field_tower_derivation_property_of_uniformity i.1 i.2 i.2.2, h_cont_47 i.1]
  ·
    have h_mem_588 : D.com_108 i = pos '' finite_exceptional_primes_1 Sigma.fst partial_map Sigma.fst i := by
      refine Set.union_eq_self_of_subset_right ?_
      rintro _ ⟨j, rfl, rfl⟩
      exact ⟨j.definable_exists_coordinates, j.definable_coordinate_output, rfl⟩
    rw [h_mem_588, hγ, sub_sub_cancel]
  ·
    have h_loc_12755 : ∀ i : Σ b, P b, witt_lift_binary_variable_weight (pos '' {a | partial_map a = some i}) ≤ Real.pi * r := fun i => by
      have h := width_le_add_pi_mul (K := pos '' {a | partial_map a = some i}) (K' := {(i.2 : double_block_equiv)})
        Bornology.isBounded_singleton hC.r_pos.le
        (by rintro _ ⟨a, ha, rfl⟩; exact ⟨_, rfl, (Metric.mem_ball.1 ((hcap a i).1 ha).2).le⟩)
      rwa [singleton_content_eq_zero, zero_add] at h
    refine (sum_le_card_nsmul univ _ _ fun i _ => h_loc_12755 i).trans ?_
    simpa using hC.small
  ·
    have noe_100 : Bornology.IsBounded (pos '' {a | a.1 = b ∧ D.ValuativeInterpolationHypotheses a}) := (Set.toFinite _).isBounded
    by_cases hb : (K b).Subsingleton
    · obtain ⟨a, rfl⟩ := h_loc_462 b
      exact ⟨⟨a, rfl, Or.inr (decide_eq_true hb)⟩, by linarith [exists_ad_nilpotent_eigenvector_of_row_pairings _ hb, bounded_set_functional_nonneg noe_100]⟩
    · obtain ⟨⟨p, hp⟩, h_loc_12449⟩ := hC.full b hb
      have h1 : witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) ≤ witt_lift_binary_variable_weight (K b) := bounded_set_bound_mono ((h_loc_9241 b).subset.trans (hVK b)) (hK b)
      have h2 : witt_lift_binary_variable_weight (P b) ≤ witt_lift_binary_variable_weight (pos '' {a | a.1 = b ∧ D.ValuativeInterpolationHypotheses a}) :=
        bounded_set_bound_mono (fun q hq => ⟨⟨b, q, h_loc_4065 b hq⟩, ⟨rfl, h_loc_20637 b q hq⟩, rfl⟩) noe_100
      exact ⟨⟨_, rfl, h_loc_20637 b p hp⟩, by linarith⟩

end h_arg_2765

theorem exists_prime_power_window (K : B → Set double_block_equiv) (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b)) {ε : ℝ}
    (hε : 0 < ε) : ∃ γ₀ > 0, ∀ S : B → Finset double_block_equiv, (∀ b, (S b : Set double_block_equiv) ⊆ K b) →
      ∃ D : FiniteFamilyData B, D.Num_100 ε γ₀ ∧ ∀ b, (S b : Set double_block_equiv) ⊆ D.exists_finite_valuation_test b ∧ D.exists_finite_valuation_test b ⊆ K b := by
  have hK' : ∀ b, (K b).Nonempty ∧ IsCompact (K b) := fun b => ⟨(hK b).1, (hK b).2.1⟩
  obtain ⟨P, r, γ₀, hC⟩ := ContinuousIntegral.exists_finite_fiber_approximation K hK' hε
  refine ⟨γ₀, hC.gamma_pos_1, fun S hS => ?_⟩
  choose V eva_108 h_mem_2400 h_loc_4065 hVK h_cont_47 hout using hC.exists_finite_fiber_cover hK' S hS
  obtain ⟨D, hD, h_loc_9241⟩ := weighted_finset_estimate hC hε (fun b => (hK b).2.1.isBounded) V eva_108 h_loc_4065 hVK h_cont_47 hout
  exact ⟨D, hD, fun b => h_loc_9241 b ▸ ⟨coe_subset.2 (h_mem_2400 b), hVK b⟩⟩

end Ari_102.FiniteConfigurations
