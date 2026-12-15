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
  rational_functional_value : ∀ b, (∃ a, D.node a = b ∧ D.ValuativeInterpolationHypotheses a) ∧
    witt_lift_binary_variable_weight (D.exists_finite_valuation_test b) - ε ≤ witt_lift_binary_variable_weight (D.pos '' {a | D.node a = b ∧ D.ValuativeInterpolationHypotheses a})

end FiniteFamilyData

section h_arg_2765
open ContinuousIntegral
variable {K : B → Set double_block_equiv} {ε r γ₀ : ℝ} {P : B → Finset double_block_equiv}

private theorem mem_chart_ball_iff (hC : FiniteFiberApproximation K ε P r γ₀) (V : B → Finset double_block_equiv) :
    ∃ partial_map : (Σ b, V b) → Option (Σ b, P b),
      ∀ a i, partial_map a = some i ↔ a.1 = i.1 ∧ (a.2 : double_block_equiv) ∈ Metric.ball (i.2 : double_block_equiv) r := by
  classical
  have uniq : ∀ (a : Σ b, V b) (i i' : Σ b, P b),
      a.1 = i.1 ∧ (a.2 : double_block_equiv) ∈ Metric.ball (i.2 : double_block_equiv) r →
      a.1 = i'.1 ∧ (a.2 : double_block_equiv) ∈ Metric.ball (i'.2 : double_block_equiv) r → i = i' := by
    rintro ⟨b, v⟩ ⟨c, p, hp⟩ ⟨c', q, hq⟩ ⟨rfl, h⟩ ⟨rfl, h'⟩
    rw [Metric.mem_ball] at h h'
    by_contra eva_108
    have hpq : p ≠ q := fun e => eva_108 (by subst e; rfl)
    linarith [hC.exists_uniform_weight_relation _ p hp q hq hpq, dist_triangle_left p q (v : double_block_equiv)]
  refine ⟨fun a => if h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : double_block_equiv) ∈ Metric.ball (i.2 : double_block_equiv) r
    then some h.choose else none, fun a i => ?_⟩
  dsimp only
  by_cases h : ∃ i : Σ b, P b, a.1 = i.1 ∧ (a.2 : double_block_equiv) ∈ Metric.ball (i.2 : double_block_equiv) r
  · rw [dif_pos h, Option.some_inj]
    exact ⟨fun e => (by subst e; exact h.choose_spec), fun hi => uniq a _ _ h.choose_spec hi⟩
  · rw [dif_neg h]
    exact ⟨fun e => (nomatch e), fun hi => (h ⟨i, hi⟩).elim⟩

private theorem weighted_finset_estimate (hC : FiniteFiberApproximation K ε P r γ₀) (hε : 0 < ε)
    (hK : ∀ b, Bornology.IsBounded (K b)) (V : B → Finset double_block_equiv) (eva_108 : ∀ b, (V b).Nonempty)
    (h_loc_4065 : ∀ b, P b ⊆ V b) (hVK : ∀ b, (V b : Set double_block_equiv) ⊆ K b)
    (h_cont_47 : ∀ b, witt_lift_binary_variable_weight (K b) - γ₀ ≤ witt_lift_binary_variable_weight (V b))
    (hout : ∀ b, ∀ p ∈ P b, ∃ q ∈ V b, q ∉ Metric.ball p r) :
    ∃ D : FiniteFamilyData B, D.Num_100 ε γ₀ ∧ ∀ b, D.exists_finite_valuation_test b = V b := by
  classical
  obtain ⟨partial_map, hcap⟩ := mem_chart_ball_iff hC V
  let pos : (Σ b, V b) → double_block_equiv := fun a => a.2
  have h_loc_9241 : ∀ b, pos '' {a | a.1 = b} = V b := fun b => by
    ext q
    refine ⟨?_, fun hq => ⟨⟨b, q, hq⟩, rfl, rfl⟩⟩
    rintro ⟨⟨c, v, wed_100⟩, rfl, rfl⟩
    exact wed_100
  have noe_100 : ∀ T, Bornology.IsBounded (pos '' T) := fun T => ((Set.toFinite T).image _).isBounded
  have ind_103 : ∀ b, {a : Σ b, V b | a.1 = b}.Nonempty := fun b =>
    let ⟨v, wed_100⟩ := eva_108 b; ⟨⟨b, v, wed_100⟩, rfl⟩
  have h_loc_20637 : ∀ b, ∀ p (hp : p ∈ P b), partial_map ⟨b, p, h_loc_4065 b hp⟩ ≠ none := fun b p hp => by
    rw [(hcap _ ⟨b, p, hp⟩).2 ⟨rfl, Metric.mem_ball_self hC.r_pos⟩]
    exact Option.some_ne_none _
  have h_loc_11528 : ∀ i : Σ b, P b, (finite_exceptional_primes_1 Sigma.fst partial_map Sigma.fst i).Nonempty := fun i => by
    obtain ⟨q, hq, hqr⟩ := hout i.1 i.2 i.2.2
    exact ⟨⟨i.1, q, hq⟩, rfl, fun h => hqr ((hcap _ _).1 h).2⟩
  choose k hk using fun b => exists_maximizing_selection pos (Set.toFinite _) (ind_103 b)
  choose x hx using fun i => exists_maximizing_selection pos (Set.toFinite _) (h_loc_11528 i)
  have hM : FiberNodeCompatibility Sigma.fst pos partial_map Sigma.fst k x :=
    ⟨fun a i h => ((hcap a i).1 h).1, hk, hx⟩
  letI : Fintype (Pair (Sigma.fst : (Σ b, V b) → B) partial_map Sigma.fst) :=
    @Fintype.ofFinite _ Pair.exists_finite_generators_affine_image
  refine ⟨{
      A := (Σ b, V b), C := (Σ b, P b), J := Pair (Sigma.fst : (Σ b, V b) → B) partial_map Sigma.fst,
      node := Sigma.fst, pos := pos, partial_map := partial_map, output_map := Sigma.fst, kronecker_mul_vec_apply_1 := Pair.kronecker_mul_vec_apply_1,
      index_map_1 := Pair.linear_independence_field_intersection, tripotent_period_estimate := fun j => pos j.definable_exists_coordinates, γ := fun j => j.weighted_norm_mul_le pos k x,
      pt := fun b => decide (K b).Subsingleton },
    ⟨fun b => ind_103 b, fun a i h => ((hcap a i).1 h).1, fun j => j.partial_map_apply, fun i =>
      decide_eq_false fun hs => Finset.ne_empty_of_mem i.2.2 (hC.point _ hs), fun b hb => ?_,
      fun j => subset_convexHull ℝ _ ⟨j.definable_exists_coordinates, j.definable_coordinate_output.1.trans (hM.pair_node_eq_output j).symm, rfl⟩, fun j => ?_,
      fun j => hM.weight_nonneg_of_depth_bound j, fun i => ?_, fun t _ b => hM.polynomial_expression_bound_map_of_monomials t b, fun i => ?_, ?_,
      fun b => ?_⟩, fun b => h_loc_9241 b⟩
  · obtain ⟨v, wed_100⟩ := eva_108 b
    dsimp only [FiniteFamilyData.exists_finite_valuation_test, recursive_specialization]
    rw [h_loc_9241, ((of_decide_eq_true hb).anti (hVK b)).eq_singleton_of_mem wed_100, singleton_content_eq_zero]
  · refine dist_pos.2 fun he => j.definable_coordinate_output.2 ((hcap _ _).2 ⟨j.definable_coordinate_output.1, ?_⟩)
    rw [← show (j.kronecker_mul_vec_apply_1.2 : double_block_equiv) = j.definable_exists_coordinates.2 from he]
    exact ((hcap _ _).1 j.partial_map_apply).2
  · dsimp only [FiniteFamilyData.component_weight]
    rw [hM.sum_pair_weights_eq_difference i, h_loc_9241]
    refine le_trans ?_ (sub_le_sub_left (bounded_set_bound_mono ?_
      ((hK i.1).subset (Set.diff_subset (t := Metric.ball (i.2 : double_block_equiv) r)))) _)
    · linarith [h_cont_47 i.1, hC.field_tower_derivation_property_of_uniformity i.1 i.2 i.2.2]
    · rintro _ ⟨⟨c, v, wed_100⟩, ⟨rfl, hc⟩, rfl⟩
      exact ⟨hVK _ wed_100, fun hb => hc ((hcap _ _).2 ⟨rfl, hb⟩)⟩
  · dsimp only [FiniteFamilyData.com_108, FiniteFamilyData.exists_finite_valuation_test, FiniteFamilyData.component_weight, recursive_specialization]
    rw [hM.sum_pair_weights_eq_difference i, sub_sub_cancel]
    refine (congrArg witt_lift_binary_variable_weight (Set.union_eq_left.2 ?_)).le
    rintro _ ⟨j, rfl, rfl⟩
    exact ⟨j.definable_exists_coordinates, j.definable_coordinate_output, rfl⟩
  · refine (Finset.sum_le_sum (g := fun _ => Real.pi * r) fun i _ => ?_).trans
      (le_of_eq_of_le ?_ hC.small)
    · refine (width_le_add_pi_mul (Bornology.isBounded_singleton (x := (i.2 : double_block_equiv))) hC.r_pos.le
        ?_).trans (by rw [singleton_content_eq_zero, zero_add])
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨_, rfl, (Metric.mem_ball.1 ((hcap a i).1 ha).2).le⟩
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sigma, Fintype.card_coe,
        nsmul_eq_mul, Nat.cast_sum]
  · dsimp only [FiniteFamilyData.exists_finite_valuation_test, recursive_specialization]
    rw [h_loc_9241]
    by_cases hs : (K b).Subsingleton
    · obtain ⟨a, ha⟩ := ind_103 b
      obtain ⟨v, wed_100⟩ := eva_108 b
      refine ⟨⟨a, ha, Or.inr (decide_eq_true (by subst ha; exact hs))⟩, ?_⟩
      rw [(hs.anti (hVK b)).eq_singleton_of_mem wed_100, singleton_content_eq_zero]
      exact le_trans (by linarith) (bounded_set_functional_nonneg (noe_100 _))
    · obtain ⟨⟨p, hp⟩, h_loc_12449⟩ := hC.full b hs
      refine ⟨⟨⟨b, p, h_loc_4065 b hp⟩, rfl, Or.inl (h_loc_20637 b p hp)⟩,
        le_trans ?_ (bounded_set_bound_mono (K := P b) (fun q hq => ?_) (noe_100 _))⟩
      · linarith [bounded_set_bound_mono (hVK b) (hK b)]
      · exact ⟨⟨b, q, h_loc_4065 b hq⟩, ⟨rfl, Or.inl (h_loc_20637 b q hq)⟩, rfl⟩

end h_arg_2765

theorem exists_prime_power_window (K : B → Set double_block_equiv)
    (hK : ∀ b, (K b).Nonempty ∧ IsCompact (K b) ∧ Convex ℝ (K b)) {ε : ℝ}
    (hε : 0 < ε) : ∃ γ₀ > 0, ∀ S : B → Finset double_block_equiv, (∀ b, (S b : Set double_block_equiv) ⊆ K b) →
      ∃ D : FiniteFamilyData B, D.Num_100 ε γ₀ ∧ ∀ b, (S b : Set double_block_equiv) ⊆ D.exists_finite_valuation_test b ∧ D.exists_finite_valuation_test b ⊆ K b := by
  classical
  have hK' : ∀ b, (K b).Nonempty ∧ IsCompact (K b) := fun b => ⟨(hK b).1, (hK b).2.1⟩
  obtain ⟨P, r, γ₀, hC⟩ := ContinuousIntegral.exists_finite_fiber_approximation K hK' hε
  refine ⟨γ₀, hC.gamma_pos_1, fun S hS => ?_⟩
  choose V eva_108 h_mem_2400 h_loc_4065 hVK h_cont_47 hout using hC.exists_finite_fiber_cover hK' S hS
  obtain ⟨D, hD, wed_100⟩ :=
    weighted_finset_estimate hC hε (fun b => (hK b).2.1.isBounded) V eva_108 h_loc_4065 hVK h_cont_47 hout
  exact ⟨D, hD, fun b => by rw [wed_100]; exact ⟨Finset.coe_subset.2 (h_mem_2400 b), hVK b⟩⟩

end Ari_102.FiniteConfigurations
