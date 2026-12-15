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
  simp only [binary_map_apply_eq_sum, filtered_matrix_bound, one_smul]

variable (c : CoreHypotheses M) (n : ℕ) (N : ℤ)

def exists_rational_shift_diagonal : M.Sub (Fin n) := exists_group_factorization (fun m => optional_place_transition c.z m ⊓ optional_place_transition c.z' (-m)) n N

def lead (S : M.Sub (Fin n)) : M.Sub Unit := ((S ⊔ exists_group_factorization (optional_place_transition c.z) n (N + 1)) ⊓ exists_rational_shift_diagonal c n N).map (filtered_matrix_bound K n)

def combine_coordinates (x : Fin n → M.W) : M.W := ∑ i : Fin n, thi_100 c (N - i) (x i)

variable {c n N}

theorem frame_projection_combine_coordinates (x : Fin n → M.W) (i : Fin n) : thi_100 c (N - i) (combine_coordinates c n N x) = thi_100 c (N - i) (x i) := by
  rw [combine_coordinates, map_sum, Finset.sum_eq_single i (fun k _ hk => frame_action_comp_eq_zero_of_ne c (by omega) _) (by simp), frame_projection_idempotent]

theorem variable_condition_monotone {S S' : M.Sub (Fin n)} (h : S ≤ S') : lead c n N S ≤ lead c n N S' :=
  map_monomial_1 _ (inf_le_inf_right _ (sup_le_sup_right h _))

private theorem coordinate_mem_reverse_transition {x : Fin n → M.W} :
    x ∈ (exists_group_factorization (optional_place_transition c.z) n (N + 1)).1 ↔ ∀ i : Fin n, x i ∈ (optional_place_transition c.z (N - i + 1)).bounded_aeval_of_common_denominator := by
  simp only [mem_exp_cover_of_bounds, add_sub_right_comm]

private theorem frame_fixes_shift_coordinate {d : Fin n → M.W} (hd : d ∈ (exists_rational_shift_diagonal c n N).1) (i : Fin n) :
    thi_100 c (N - i) (d i) = d i := frame_matrix_fixes_intersection (mem_exp_cover_of_bounds.1 hd i).1 (mem_exp_cover_of_bounds.1 hd i).2

private theorem frame_vector_mem_shift_diagonal (x : Fin n → M.W) : (fun i : Fin n => thi_100 c (N - i) (x i)) ∈ (exists_rational_shift_diagonal c n N).1 :=
  mem_exp_cover_of_bounds.2 fun _ => mem_inf_iff_2.2 ⟨lie_action_mem c _ _, transition_denominator_bound c _ _⟩

variable {S : M.Sub (Fin n)} (hS : S ≤ exists_group_factorization (optional_place_transition c.z) n N)
include hS

theorem mem_lead_iff {w : M.W} : w ∈ (lead c n N S).bounded_aeval_of_common_denominator ↔ ∃ x ∈ S.1, combine_coordinates c n N x = w := by
  simp only [lead, mem_image_iff_exists_action, action_sum_matrix]
  constructor
  · rintro ⟨d, ⟨hd, hd'⟩, rfl⟩
    obtain ⟨x, hx, t, ht, rfl⟩ := mem_adjoin_inv_iff_mul_pow_mem.1 hd
    refine ⟨x, hx, Finset.sum_congr rfl fun i _ => ?_⟩
    rw [← frame_fixes_shift_coordinate hd' i, Pi.add_apply, map_add, denominator_membership_via_vanishing.1 (coordinate_mem_reverse_transition.1 ht i) _ (by omega), add_zero]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨_, ⟨mem_adjoin_inv_iff_mul_pow_mem.2 ⟨x, hx, _, ?_, add_sub_cancel x _⟩, frame_vector_mem_shift_diagonal x⟩, rfl⟩
    rw [← neg_sub]
    exact Submodule.neg_mem _ (coordinate_mem_reverse_transition.2 fun i => mem_transition_succ (mem_exp_cover_of_bounds.1 (hS hx) i))

theorem lead_measure_eq_sub : Fin_101.eta_100 (lead c n N S) = Fin_101.eta_100 S - Fin_101.eta_100 (M := M) (S ⊓ exists_group_factorization (optional_place_transition c.z) n (N + 1)) := by
  set P := exists_group_factorization (optional_place_transition c.z) n (N + 1)
  have ker : (S ⊔ P) ⊓ exists_rational_shift_diagonal c n N ⊓ Sub.exi_108 (filtered_matrix_bound K n) ⊥ = ⊥ := le_bot_iff.1 fun d hd => by
    have h₀ : combine_coordinates c n N d = 0 := by
      have := congrFun (mem_bot_of_empty_variables.1 (mem_matrix_preimage_iff.1 hd.2)) ()
      rw [action_sum_matrix] at this
      exact (Finset.sum_congr rfl fun i _ => frame_fixes_shift_coordinate hd.1.2 i).trans this
    refine mem_bot_of_empty_variables.2 (funext fun i => ?_)
    rw [← frame_fixes_shift_coordinate hd.1.2 i, ← frame_projection_combine_coordinates, h₀, map_zero, Pi.zero_apply]
  have disjoint_span_image_1 : (S ⊔ P) ⊓ exists_rational_shift_diagonal c n N ⊓ P = ⊥ := le_bot_iff.1 fun d hd =>
    mem_bot_of_empty_variables.2 (funext fun i => vanishes_on_multiples_closure (coordinate_mem_reverse_transition.1 hd.2 i) (mem_exp_cover_of_bounds.1 hd.1.2 i).2)
  have span : (S ⊔ P) ⊓ exists_rational_shift_diagonal c n N ⊔ P = S ⊔ P := by
    refine le_antisymm (sup_le inf_le_left le_sup_right) (sup_le (fun x hx => ?_) le_sup_right)
    have ht : (x - fun i : Fin n => thi_100 c (N - i) (x i)) ∈ P.1 :=
      coordinate_mem_reverse_transition.2 fun i => mem_transition_succ (mem_exp_cover_of_bounds.1 (hS hx) i)
    refine mem_adjoin_inv_iff_mul_pow_mem.2 ⟨_, ⟨mem_adjoin_inv_iff_mul_pow_mem.2 ⟨x, hx, _, P.1.neg_mem ht, ?_⟩, frame_vector_mem_shift_diagonal x⟩, _, ht, add_sub_cancel _ x⟩
    rw [neg_sub, add_sub_cancel]
  have h₁ := Fin_101.weight_eq_map_add_inf_ker (filtered_matrix_bound K n) ((S ⊔ P) ⊓ exists_rational_shift_diagonal c n N)
  have h₂ := Fin_101.weight_sup_add_weight_inf ((S ⊔ P) ⊓ exists_rational_shift_diagonal c n N) P
  have h₃ := Fin_101.weight_sup_add_weight_inf S P
  rw [ker, Fin_101.bottom_weight_eq_zero] at h₁
  rw [disjoint_span_image_1, span, Fin_101.bottom_weight_eq_zero] at h₂
  rw [lead]
  linarith
omit hS

variable {g : Matrix (Fin 2) (Fin 2) K} (𝔟 : SaturatedSiegelFamilyData M)

def exists_nearby_value_with_bounded_finset (g : Matrix (Fin 2) (Fin 2) K) (c : CoreHypotheses M) : M.Sub Unit :=
  lead c (2 * c.R + 1) c.R (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g (2 * c.R + 1) c.R)

variable (hg : g.det ≠ 0)
include hg

theorem zero_locus_rank_eq (c : CoreHypotheses M) : Fin_101.eta_100 (exists_nearby_value_with_bounded_finset 𝔟 g c) = 𝔟.exi_111 := by
  rw [exists_nearby_value_with_bounded_finset, lead_measure_eq_sub (matrix_index_le_uniform_bound _ _), ← valuation_submodule_succ_rank 𝔟 (optional_place_transition c.z) hg (N := c.R) (n := 2 * c.R)
    (transition_eq_bot_of_lt_index c.int (by omega)) (transition_eq_top_of_le_neg c.int (by omega)), valuation_bound_of_derivation_stability, inf_assoc,
    inf_eq_right.2 (group_factorization_succ_le (optional_place_transition_antitone _) _ _), valuation_bound_of_derivation_stability]

private theorem lead_stable_of_cutoff_succ (h : (c.R : ℤ) ≤ N) :
    lead c (n + 1) (N + 1) (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g (n + 1) (N + 1)) = lead c n N (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g n N) := by
  have cons : ∀ x : Fin n → M.W, combine_coordinates c (n + 1) (N + 1) (Fin.cons 0 x) = combine_coordinates c n N x := fun x => by
    simp [combine_coordinates, Fin.sum_univ_succ]
  refine Sub.ext fun w => ?_
  rw [mem_iff_eval_unit_mem, mem_iff_eval_unit_mem, mem_lead_iff (matrix_index_le_uniform_bound _ _), mem_lead_iff (matrix_index_le_uniform_bound _ _),
    valuation_submodule_map_mul_var 𝔟 _ hg (transition_eq_bot_of_lt_index c.int (by omega))]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    exact ⟨x, hx, by rw [← e, companion_action_prepends_zero, cons]⟩
  · rintro ⟨x, hx, e⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← e, companion_action_prepends_zero, cons]⟩

private theorem lead_stable_of_order_succ (h : N - n < -c.R) :
    lead c (n + 1) N (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g (n + 1) N) = lead c n N (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g n N) := by
  have init : ∀ x : Fin (n + 1) → M.W, combine_coordinates c (n + 1) N x = combine_coordinates c n N (arithmeticAction_1 M.W (trunc K n (n + 1)) x) :=
    fun x => by
      rw [trunc_apply_1 n.le_succ, combine_coordinates, Fin.sum_univ_castSucc, Fin.val_last, frame_matrix_mul_eq_zero_below_range h, add_zero]
      rfl
  refine Sub.ext fun w => ?_
  rw [mem_iff_eval_unit_mem, mem_iff_eval_unit_mem, mem_lead_iff (matrix_index_le_uniform_bound _ _), mem_lead_iff (matrix_index_le_uniform_bound _ _),
    ← valuation_submodule_map_trunc 𝔟 _ hg (transition_eq_top_of_le_neg c.int h.le)]
  constructor
  · rintro ⟨x, hx, e⟩
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← e, init]⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, e⟩
    exact ⟨x, hx, by rw [← e, init]⟩

theorem lead_eq_zero_locus_estimate (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) : lead c n N (valuation_bound_of_derivation_stability 𝔟 (optional_place_transition c.z) g n N) = exists_nearby_value_with_bounded_finset 𝔟 g c := by
  obtain ⟨a, rfl⟩ := Int.le.dest h₀
  obtain ⟨b, rfl⟩ : ∃ b, n = 2 * c.R + 1 + a + b := ⟨n - (2 * c.R + 1 + a), by omega⟩
  clear h₀ h₁
  induction b with
  | succ b ih => rw [← add_assoc, lead_stable_of_order_succ 𝔟 hg (by omega), ih]
  | zero =>
    induction a with
    | zero => simp only [exists_nearby_value_with_bounded_finset, add_zero, Nat.cast_zero]
    | succ a ih =>
      rw [← ih, ← lead_stable_of_cutoff_succ 𝔟 hg (N := c.R + a) (by omega), Nat.cast_succ, add_assoc (c.R : ℤ)]
      rfl

end weighted_atlas_transform.PolynomialMatrixIntegration
end Ari_102
