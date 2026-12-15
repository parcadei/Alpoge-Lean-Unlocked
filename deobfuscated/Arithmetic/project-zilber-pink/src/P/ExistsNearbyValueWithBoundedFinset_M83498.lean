module
public import P.ExistsGroupFactorization_M33883

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100 int_102 int_102.Sub
namespace weighted_atlas_transform.PolynomialMatrixIntegration
variable {K : Type} [Field K] {M : Fin_101.{0} K}

def filtered_matrix_bound (K : Type) [Field K] (n : ℕ) : Matrix Unit (Fin n) K := fun _ _ => 1

theorem action_sum_matrix {n : ℕ} (x : Fin n → M.W) : arithmeticAction_1 M.W (filtered_matrix_bound K n) x () = ∑ i, x i := by
  simp [binary_map_apply_eq_sum, filtered_matrix_bound]

variable (c : CoreHypotheses M) (n : ℕ) (N : ℤ)

def exists_rational_shift_diagonal : M.Sub (Fin n) := exists_group_factorization (fun m => optional_place_transition c.z m ⊓ optional_place_transition c.z' (-m)) n N

def lead (S : M.Sub (Fin n)) : M.Sub Unit :=
    ((S ⊔ exists_group_factorization (optional_place_transition c.z) n (N + 1)) ⊓ exists_rational_shift_diagonal c n N).map (filtered_matrix_bound K n)

def combine_coordinates (x : Fin n → M.W) : M.W := ∑ i : Fin n, thi_100 c (N - i) (x i)

variable {c n N}

theorem frame_projection_combine_coordinates (x : Fin n → M.W) (i : Fin n) : thi_100 c (N - i) (combine_coordinates c n N x) =
    thi_100 c (N - i) (x i) := by
  rw [combine_coordinates, map_sum, Finset.sum_eq_single i
    (fun j _ hj => frame_action_comp_eq_zero_of_ne c (fun h => hj (Fin.ext (by omega))) _) (by simp), frame_projection_idempotent]

theorem variable_condition_monotone {S S' : M.Sub (Fin n)} (h : S ≤ S') : lead c n N S ≤ lead c n N S' :=
  int_102.Sub.map_monomial_1 _ (inf_le_inf_right _ (sup_le_sup_right h _))

private theorem coordinate_mem_transition_bound {x : Fin n → M.W} :
    x ∈ (exists_group_factorization (optional_place_transition c.z) n (N + 1)).1 ↔ ∀ i : Fin n, x i ∈ (optional_place_transition c.z (N - i + 1)).bounded_aeval_of_common_denominator := by
  rw [mem_exp_cover_of_bounds]; simp only [add_sub_right_comm]

private theorem frame_matrix_mul_apply_eq_zero {x : Fin n → M.W} (hx : x ∈ (exists_group_factorization (optional_place_transition c.z) n (N + 1)).1) (i : Fin n) :
    thi_100 c (N - i) (x i) = 0 :=
  denominator_membership_via_vanishing.1 (coordinate_mem_transition_bound.1 hx i) _ (lt_add_one _)

private theorem frame_fixes_shift_coordinate {d : Fin n → M.W} (hd : d ∈ (exists_rational_shift_diagonal c n N).1) (i : Fin n) :
    thi_100 c (N - i) (d i) = d i := by
  have h : d i ∈ (optional_place_transition c.z (N - i) ⊓ optional_place_transition c.z' (-(N - i))).bounded_aeval_of_common_denominator := mem_exp_cover_of_bounds.1 hd i
  exact frame_matrix_fixes_intersection (int_102.Sub.mem_inf_iff_2.1 h).1 (int_102.Sub.mem_inf_iff_2.1 h).2

private theorem frame_vector_mem_shift_diagonal (x : Fin n → M.W) : (fun i : Fin n => thi_100 c (N - i) (x i)) ∈ (exists_rational_shift_diagonal c n N).1 := by
  unfold exists_rational_shift_diagonal
  exact mem_exp_cover_of_bounds.2 fun i => int_102.Sub.mem_inf_iff_2.2 ⟨lie_action_mem c _ _, transition_denominator_bound c _ _⟩

private theorem combine_coordinates_eq_sum {d : Fin n → M.W} (hd : d ∈ (exists_rational_shift_diagonal c n N).1) :
    combine_coordinates c n N d = ∑ i, d i :=
  Finset.sum_congr rfl fun i _ => frame_fixes_shift_coordinate hd i

private theorem sub_frame_projection_mem {x : Fin n → M.W} (hx : x ∈ (exists_group_factorization (optional_place_transition c.z) n N).1) :
    x - (fun i : Fin n => thi_100 c (N - i) (x i)) ∈ (exists_group_factorization (optional_place_transition c.z) n (N + 1)).1 :=
  coordinate_mem_transition_bound.2 fun i => mem_transition_succ (mem_exp_cover_of_bounds.1 hx i)

variable {S : M.Sub (Fin n)} (hS : S ≤ exists_group_factorization (optional_place_transition c.z) n N)
include hS

theorem mem_lead_iff {w : M.W} : w ∈ (lead c n N S).bounded_aeval_of_common_denominator ↔ ∃ x ∈ S.1, combine_coordinates c n N x = w := by
  rw [lead, int_102.Sub.mem_image_iff_exists_action]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨hy, hd⟩ := int_102.Sub.mem_inf_iff_1.1 hy
    obtain ⟨s, hs, u, hu, rfl⟩ := int_102.Sub.mem_adjoin_inv_iff_mul_pow_mem.1 hy
    refine ⟨s, hs, ?_⟩
    rw [action_sum_matrix, ← combine_coordinates_eq_sum hd]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.add_apply, map_add, frame_matrix_mul_apply_eq_zero hu i, add_zero]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun i => thi_100 c (N - i) (x i), int_102.Sub.mem_inf_iff_1.2 ⟨int_102.Sub.mem_adjoin_inv_iff_mul_pow_mem.2
      ⟨x, hx, _, neg_mem (sub_frame_projection_mem (hS hx)), by abel⟩, frame_vector_mem_shift_diagonal x⟩, ?_⟩
    rw [action_sum_matrix]
    rfl

theorem lead_measure_eq_sub : Fin_101.eta_100 (lead c n N S) =
    Fin_101.eta_100 S - Fin_101.eta_100 (M := M) (S ⊓ exists_group_factorization (optional_place_transition c.z) n (N + 1)) := by
  have exists_det_difference_representation : (S ⊔ exists_group_factorization (optional_place_transition c.z) n (N + 1)) ⊓ exists_rational_shift_diagonal c n N ⊓ int_102.Sub.exi_108 (filtered_matrix_bound K n) ⊥ = ⊥ := by
    refine le_bot_iff.1 (int_102.Sub.subobject_le_iff.2 fun y hy => int_102.Sub.mem_bot_of_empty_variables.2 ?_)
    obtain ⟨hT, h0⟩ := int_102.Sub.mem_inf_iff_1.1 hy
    have hd := (int_102.Sub.mem_inf_iff_1.1 hT).2
    have hs : ∑ j, y j = 0 := (action_sum_matrix (K := K) y).symm.trans (congrFun (int_102.Sub.mem_bot_of_empty_variables.1 h0) ())
    refine funext fun i => ?_
    show y i = 0
    rw [← frame_fixes_shift_coordinate hd i, ← frame_projection_combine_coordinates, combine_coordinates_eq_sum hd, hs, map_zero]
  have hinf : (S ⊔ exists_group_factorization (optional_place_transition c.z) n (N + 1)) ⊓ exists_rational_shift_diagonal c n N ⊓ exists_group_factorization (optional_place_transition c.z) n (N + 1) = ⊥ := by
    refine le_bot_iff.1 (int_102.Sub.subobject_le_iff.2 fun y hy => int_102.Sub.mem_bot_of_empty_variables.2 (funext fun i => ?_))
    obtain ⟨hT, hy⟩ := int_102.Sub.mem_inf_iff_1.1 hy
    rw [← frame_fixes_shift_coordinate (int_102.Sub.mem_inf_iff_1.1 hT).2 i]
    exact frame_matrix_mul_apply_eq_zero hy i
  have hsup : (S ⊔ exists_group_factorization (optional_place_transition c.z) n (N + 1)) ⊓ exists_rational_shift_diagonal c n N ⊔ exists_group_factorization (optional_place_transition c.z) n (N + 1) =
      S ⊔ exists_group_factorization (optional_place_transition c.z) n (N + 1) := by
    refine le_antisymm (sup_le inf_le_left le_sup_right) (sup_le ?_ le_sup_right)
    refine int_102.Sub.subobject_le_iff.2 fun x hx => int_102.Sub.mem_adjoin_inv_iff_mul_pow_mem.2 ⟨fun i => thi_100 c (N - i) (x i),
      int_102.Sub.mem_inf_iff_1.2 ⟨int_102.Sub.mem_adjoin_inv_iff_mul_pow_mem.2 ⟨x, hx, _, neg_mem (sub_frame_projection_mem (hS hx)), by abel⟩,
        frame_vector_mem_shift_diagonal x⟩, _, sub_frame_projection_mem (hS hx), by abel⟩
  have h1 := Fin_101.weight_eq_map_add_inf_ker (filtered_matrix_bound K n) ((S ⊔ exists_group_factorization (optional_place_transition c.z) n (N + 1)) ⊓ exists_rational_shift_diagonal c n N)
  have h2 := Fin_101.weight_sup_add_weight_inf ((S ⊔ exists_group_factorization (optional_place_transition c.z) n (N + 1)) ⊓ exists_rational_shift_diagonal c n N) (exists_group_factorization (optional_place_transition c.z) n (N + 1))
  have h3 := Fin_101.weight_sup_add_weight_inf S (exists_group_factorization (optional_place_transition c.z) n (N + 1))
  rw [exists_det_difference_representation, Fin_101.bottom_weight_eq_zero] at h1
  rw [hsup, hinf, Fin_101.bottom_weight_eq_zero] at h2
  rw [lead]
  linarith
omit hS

private theorem coordinate_image_eq_of_mem_iff {n' : ℕ} {N' : ℤ} {A : M.Sub (Fin n)} {A' : M.Sub (Fin n')}
    (hA : A ≤ exists_group_factorization (optional_place_transition c.z) n N) (hA' : A' ≤ exists_group_factorization (optional_place_transition c.z) n' N')
    (h : ∀ w, (∃ x ∈ A.1, combine_coordinates c n N x = w) ↔ ∃ x ∈ A'.1, combine_coordinates c n' N' x = w) :
    lead c n N A = lead c n' N' A' :=
  le_antisymm (int_102.Sub.le_of_test_set_subset fun w hw => (mem_lead_iff hA').2 ((h w).1 ((mem_lead_iff hA).1 hw)))
    (int_102.Sub.le_of_test_set_subset fun w hw => (mem_lead_iff hA).2 ((h w).2 ((mem_lead_iff hA').1 hw)))

private theorem combine_coordinates_cons_zero (x : Fin n → M.W) :
    combine_coordinates c (n + 1) (N + 1) (Fin.cons 0 x : Fin (n + 1) → M.W) = combine_coordinates c n N x := by
  rw [combine_coordinates, combine_coordinates, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, map_zero, zero_add, Fin.val_succ, Nat.cast_add,
      Nat.cast_one,
    add_sub_add_right_eq_sub]

private theorem combine_coordinates_trunc (h : N - n < -(c.R : ℤ)) (y : Fin (n + 1) → M.W) :
    combine_coordinates c n N (arithmeticAction_1 M.W (trunc K n (n + 1)) y) = combine_coordinates c (n + 1) N y := by
  rw [trunc_apply_1 (Nat.le_succ n), combine_coordinates, combine_coordinates, Fin.sum_univ_castSucc, Fin.val_last,
      frame_matrix_mul_eq_zero_below_range h, add_zero]
  rfl

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : SaturatedSiegelFamilyData M)

def exists_nearby_value_with_bounded_finset (g : Matrix (Fin 2) (Fin 2) K) (c : CoreHypotheses M) : M.Sub Unit :=
  lead c (2 * c.R + 1) c.R (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g (2 * c.R + 1) c.R)

private theorem derivation_bound_transition :
    valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g n N ⊓ exists_group_factorization (optional_place_transition c.z) n (N + 1) = valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g n (N + 1) := by
  rw [valuation_bound_of_derivation_stability, valuation_bound_of_derivation_stability, inf_assoc, inf_eq_right.2 (group_factorization_succ_le (optional_place_transition_antitone c.z) n N)]

variable (hg : g.det ≠ 0)
include hg

theorem zero_locus_rank_eq (c : CoreHypotheses M) : Fin_101.eta_100 (exists_nearby_value_with_bounded_finset 𝔟 g c) = 𝔟.exi_111 := by
  rw [exists_nearby_value_with_bounded_finset, lead_measure_eq_sub (matrix_index_le_uniform_bound 𝔟 (optional_place_transition c.z)), derivation_bound_transition]
  exact valuation_submodule_succ_rank 𝔟 (optional_place_transition c.z) hg (transition_eq_bot_of_lt_index c.int (by omega)) (transition_eq_top_of_le_neg c.int (by omega))

private theorem lead_stable_of_cutoff_succ (h : (c.R : ℤ) ≤ N) :
    lead c (n + 1) (N + 1) (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g (n + 1) (N + 1)) =
        lead c n N (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g n N) := by
  refine coordinate_image_eq_of_mem_iff (matrix_index_le_uniform_bound 𝔟 _) (matrix_index_le_uniform_bound 𝔟 _) fun w => ?_
  rw [valuation_submodule_map_mul_var 𝔟 (optional_place_transition c.z) hg (transition_eq_bot_of_lt_index c.int (m := N + 1) (by omega))]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
    exact ⟨x, hx, by rw [companion_action_prepends_zero, combine_coordinates_cons_zero]⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, Submodule.mem_map_of_mem hx, by rw [companion_action_prepends_zero, combine_coordinates_cons_zero]⟩

private theorem lead_stable_of_order_succ (h : N - n < -(c.R : ℤ)) :
    lead c (n + 1) N (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g (n + 1) N) = lead c n N (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g n N) := by
  refine coordinate_image_eq_of_mem_iff (matrix_index_le_uniform_bound 𝔟 _) (matrix_index_le_uniform_bound 𝔟 _) fun w => ?_
  rw [← valuation_submodule_map_trunc 𝔟 (optional_place_transition c.z) hg (transition_eq_top_of_le_neg c.int (m := N - n) h.le)]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨_, Submodule.mem_map_of_mem hy, combine_coordinates_trunc h y⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    exact ⟨y, hy, (combine_coordinates_trunc h y).symm⟩

theorem lead_eq_zero_locus_estimate (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) : lead c n N (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g n N) =
    exists_nearby_value_with_bounded_finset 𝔟 g c := by
  induction n generalizing N with
  | zero => omega
  | succ n ih =>
    rcases h₀.lt_or_eq with h | rfl
    · obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by ring⟩
      rw [lead_stable_of_cutoff_succ 𝔟 hg (n := n) (N := N') (by omega)]
      apply ih <;> omega
    · by_cases hn : n = 2 * c.R
      · subst hn
        rfl
      · rw [lead_stable_of_order_succ 𝔟 hg (n := n) (N := c.R) (by omega)]
        apply ih <;> omega

end weighted_atlas_transform.PolynomialMatrixIntegration
end Ari_102
