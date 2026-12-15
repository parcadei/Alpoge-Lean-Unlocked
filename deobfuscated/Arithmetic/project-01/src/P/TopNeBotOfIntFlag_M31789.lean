import P.ModelLiftingPrinciples_M89658
import P.ValueEqOneOffRange_M16899

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone PrimeSetMetric

section Pair
variable {A : MaskedCoefficientBounds} {n : ℕ} {S : SubobjectIntervalQuotient A n} {P : A.IntegralFieldRealization} {𝒜 σ B : Type} [Fintype 𝒜]
  [DecidableEq 𝒜] [Fintype σ] [DecidableEq σ] [Fintype B] {w : σ → 𝒜 → A.Pol_101} {E : prime_power_residue_family_condition A n P 𝒜}
  {top bot : B → σ} {o : σ → ℕ}

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem endpoint_order_condition.top_endpoint_injective (polynomial_bound_of_height_one : endpoint_order_condition top bot o) : Function.Injective top :=
  fun β β' e => Sum.inl_injective (polynomial_bound_of_height_one.1 (a₁ := .inl β) (a₂ := .inl β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem endpoint_order_condition.bottom_injective (polynomial_bound_of_height_one : endpoint_order_condition top bot o) : Function.Injective bot :=
  fun β β' e => Sum.inr_injective (polynomial_bound_of_height_one.1 (a₁ := .inr β) (a₂ := .inr β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem endpoint_order_condition.top_ne_bot_of_int_flag (polynomial_bound_of_height_one : endpoint_order_condition top bot o) (β β' : B) : top β ≠ bot β' :=
  fun e => Sum.inl_ne_inr (polynomial_bound_of_height_one.1 (a₁ := .inl β) (a₂ := .inr β') e)

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem endpoint_order_condition.swap_blocks_involutive_of_endpoint_order (polynomial_bound_of_height_one : endpoint_order_condition top bot o) :
    Function.Involutive (swap_blocks top bot) :=
  swap_blocks_involutive_of_disjoint_ranges polynomial_bound_of_height_one.top_endpoint_injective polynomial_bound_of_height_one.bottom_injective polynomial_bound_of_height_one.top_ne_bot_of_int_flag

omit [DecidableEq σ] in
private theorem sum_min_swap_add_total_order (polynomial_bound_of_height_one : endpoint_order_condition top bot o) :
    ∑ α, min (o α) (o (swap_blocks top bot α)) + total_order top o = ∑ α, o α := by
  classical
  have ht := polynomial_bound_of_height_one.top_endpoint_injective
  have key : ∀ α, min (o α) (o (swap_blocks top bot α)) +
      ∑ β, (if top β = α ∧ o α ≠ 0 then 1 else 0) = o α := by
    intro α
    by_cases h : ∃ β, top β = α
    · obtain ⟨β, rfl⟩ := h
      rw [swap_blocks_apply_top ht, polynomial_bound_of_height_one.2 β,
        Finset.sum_eq_single β (fun β' _ h' => by simp [ht.ne h']) (by simp)]
      simp only [true_and]
      split_ifs <;> omega
    by_cases h' : ∃ β, bot β = α
    · obtain ⟨β, rfl⟩ := h'
      rw [swap_blocks_apply_bot polynomial_bound_of_height_one.bottom_injective polynomial_bound_of_height_one.top_ne_bot_of_int_flag, polynomial_bound_of_height_one.2 β,
        Finset.sum_eq_zero (fun β' _ => by simp [polynomial_bound_of_height_one.top_ne_bot_of_int_flag β' β])]
      omega
    simp only [not_exists] at h h'
    rw [swap_blocks_fixed h h', Finset.sum_eq_zero (fun β _ => by simp [h β])]
    simp
  have count : ∑ α, ∑ β, (if top β = α ∧ o α ≠ 0 then 1 else 0) = total_order top o := by
    rw [Finset.sum_comm, total_order, Finset.card_filter]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_eq_single (top β) (fun α _ h => by simp [Ne.symm h]) (by simp)]
    simp
  rw [← count, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => key α

omit [Fintype σ] [DecidableEq σ] [Fintype B] in
private theorem bottom_coordinate_norm_le (polynomial_bound_of_height_one : endpoint_order_condition top bot o)
    (h_loc_9611 : ∀ α l, norm_kronecker_eq_mul (fun j : Fin n => relation_of_nonmembership o (α, j)) l = if l < o α then 1 else 0) (β : B)
    (l : ℕ) :
    norm_kronecker_eq_mul (fun j : Fin n => relation_of_nonmembership o (bot β, j)) l ≤
      norm_kronecker_eq_mul (fun j : Fin n => relation_of_nonmembership o (top β, j)) l := by
  rw [h_loc_9611, h_loc_9611, polynomial_bound_of_height_one.2 β]
  split_ifs <;> first | exact le_rfl | exact zero_le_one | omega

private theorem degree_pairing_add_right (S : SubobjectIntervalQuotient A n) (f g h : σ × Fin n → ℝ) :
    map_111 S f (fun q => g q + h q) = map_111 S f g + map_111 S f h := by
  simp only [map_111, mul_add, Finset.sum_add_distrib]

private theorem degree_pairing_add_left (S : SubobjectIntervalQuotient A n) (f g h : σ × Fin n → ℝ) :
    map_111 S (fun q => f q + g q) h = map_111 S f h + map_111 S g h := by
  simp only [map_111, add_mul, Finset.sum_add_distrib]

omit [Fintype B] in
private theorem weighted_sum_eq_squared_derivation_estimate (order : arithmetic_mv_polynomial_condition) (S : SubobjectIntervalQuotient A n) (ho : ∀ α, o α ≤ n) :
    map_111 S (fun q => (relation_of_nonmembership o q : ℝ)) (fun q => (relation_of_nonmembership o q : ℝ)) = g_of_lefschetz_and_symmetric_operators S (relation_of_nonmembership o) 0 ^ 2 := by
  rw [(order S o ho).2.2.2.1 o ho, (order S o ho).1]
  simp

private theorem order_pairing_eq_estimate_sq_sub (order : arithmetic_mv_polynomial_condition) (S : SubobjectIntervalQuotient A n) (polynomial_bound_of_height_one : endpoint_order_condition top bot o)
    (ho : ∀ α, o α ≤ n) :
    map_111 S (fun q => (relation_of_nonmembership o q : ℝ)) (fun q => (relation_of_nonmembership (o ∘ swap_blocks top bot) q : ℝ)) =
      g_of_lefschetz_and_symmetric_operators S (relation_of_nonmembership o) 0 ^ 2 - total_order top o * S.κ := by
  rw [(order S o ho).2.2.2.1 (o ∘ swap_blocks top bot) (fun α => ho _), (order S o ho).1,
    ← sum_min_swap_add_total_order polynomial_bound_of_height_one]
  push_cast
  simp only [Function.comp_apply]
  ring

private theorem order_self_pairing_eq_estimate_sq_sub (order : arithmetic_mv_polynomial_condition) (S : SubobjectIntervalQuotient A n) (polynomial_bound_of_height_one : endpoint_order_condition top bot o)
    (ho : ∀ α, o α ≤ n) :
    map_111 S (fun q => (relation_of_nonmembership (o ∘ swap_blocks top bot) q : ℝ)) (fun q => (relation_of_nonmembership o q : ℝ)) =
      g_of_lefschetz_and_symmetric_operators S (relation_of_nonmembership o) 0 ^ 2 - total_order top o * S.κ := by
  rw [(order S (o ∘ swap_blocks top bot) (fun α => ho _)).2.2.2.1 o ho, (order S o ho).1,
    ← sum_min_swap_add_total_order polynomial_bound_of_height_one]
  push_cast
  simp only [Function.comp_apply, min_comm]
  ring

omit [Fintype B] in
private theorem swap_order_pairing_eq_estimate_sq_sub (order : arithmetic_mv_polynomial_condition) (S : SubobjectIntervalQuotient A n) (polynomial_bound_of_height_one : endpoint_order_condition top bot o)
    (ho : ∀ α, o α ≤ n) :
    map_111 S (fun q => (relation_of_nonmembership (o ∘ swap_blocks top bot) q : ℝ))
      (fun q => (relation_of_nonmembership (o ∘ swap_blocks top bot) q : ℝ)) = g_of_lefschetz_and_symmetric_operators S (relation_of_nonmembership o) 0 ^ 2 := by
  rw [(order S (o ∘ swap_blocks top bot) (fun α => ho _)).2.2.2.1 (o ∘ swap_blocks top bot)
    (fun α => ho _), (order S o ho).1]
  simp only [Function.comp_apply, min_self]
  congr 1
  exact_mod_cast Equiv.sum_comp (polynomial_bound_of_height_one.swap_blocks_involutive_of_endpoint_order.toPerm _) o

variable (point : number_field_prime_condition_7) (order : arithmetic_mv_polynomial_condition) (hP : P ∈ S.W) (eventually_norm_sub_fderiv_le_second_variable : siegel_uniformization_1 fun ω α => E α ω)
  (polynomial_bound_of_height_one : endpoint_order_condition top bot o) (ho : ∀ α, o α ≤ n)

omit [Fintype σ] in
include point hP eventually_norm_sub_fderiv_le_second_variable polynomial_bound_of_height_one in
private theorem weighted_incidence_preserves_condition [Finite σ] (frame : projective_direction_relation P w) (t : A.Pol_101) :
    projective_direction_relation P (weighted_incidence_operator top bot (fun _ => t) w) :=
  have := Fintype.ofFinite σ
  ((point S P w E hP frame eventually_norm_sub_fderiv_le_second_variable).finite_polynomial_system_estimate top bot (fun _ => t)
    ⟨polynomial_bound_of_height_one.top_endpoint_injective, polynomial_bound_of_height_one.top_ne_bot_of_int_flag⟩).1

include point order hP eventually_norm_sub_fderiv_le_second_variable polynomial_bound_of_height_one ho in
private theorem splitting_preserves_projective_frame (frame : projective_direction_relation P w) (x y : A.Pol_101)
    (hd : IsUnit (P.2 (y - x))) :
    projective_direction_relation P (splitting_coordinates top bot x y w) ∧ S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => x) w) (relation_of_nonmembership o) P E =
      S.field_range_le_of_ratios_generate (splitting_coordinates top bot x y w) (relation_of_nonmembership o) P E := by
  have f1 := weighted_incidence_preserves_condition point hP eventually_norm_sub_fderiv_le_second_variable polynomial_bound_of_height_one frame x
  have hu := is_unit_transformed_coefficient P polynomial_bound_of_height_one.bottom_injective hd
  have f2 := projective_direction_scale P f1 hu
  obtain ⟨map_ring_bifiltration_exp_mul_exp, spe_100⟩ := (point S P _ E hP f2 eventually_norm_sub_fderiv_le_second_variable).finite_polynomial_system_estimate bot top (fun _ => 1)
    ⟨polynomial_bound_of_height_one.bottom_injective, fun β β' e => polynomial_bound_of_height_one.top_ne_bot_of_int_flag β' β e.symm⟩
  refine ⟨map_ring_bifiltration_exp_mul_exp, ?_⟩
  rw [splitting_coordinates, spe_100 _ fun β => .inr (bottom_coordinate_norm_le polynomial_bound_of_height_one (order S o ho).2.2.1 β),
    residue_unit_weight_estimate S hP eventually_norm_sub_fderiv_le_second_variable f1 hu]

include point hP eventually_norm_sub_fderiv_le_second_variable polynomial_bound_of_height_one in
private theorem relation_preserved_by_block_swap (x y : A.Pol_101) (f : projective_direction_relation P (splitting_coordinates top bot x y w)) :
    S.field_range_le_of_ratios_generate (splitting_coordinates top bot y x w) (relation_of_nonmembership o) P E =
      S.field_range_le_of_ratios_generate (splitting_coordinates top bot x y w) (relation_of_nonmembership (o ∘ swap_blocks top bot)) P E := by
  have inv := polynomial_bound_of_height_one.swap_blocks_involutive_of_endpoint_order
  obtain ⟨-, e⟩ := (point S P _ E hP f eventually_norm_sub_fderiv_le_second_variable).sub (swap_blocks top bot)
    (relation_of_nonmembership (o ∘ swap_blocks top bot))
    (relation_of_nonmembership o) inv.injective (fun β j => by simp [relation_of_nonmembership, inv β])
    (fun q hq => absurd ⟨swap_blocks top bot q.1, inv q.1⟩ hq)
  rw [e, splitting_coordinates_comp_swap polynomial_bound_of_height_one.top_endpoint_injective polynomial_bound_of_height_one.bottom_injective polynomial_bound_of_height_one.top_ne_bot_of_int_flag]

include point order hP eventually_norm_sub_fderiv_le_second_variable polynomial_bound_of_height_one ho in
private theorem projective_frame_derivation_identity (frame : projective_direction_relation P w) (x y : A.Pol_101) (hd : IsUnit (P.2 (y - x))) :
    matrix_family_bilinear_form (S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => x) w) (relation_of_nonmembership o) P E)
      (S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => y) w) (relation_of_nonmembership o) P E) =
      g_of_lefschetz_and_symmetric_operators S (relation_of_nonmembership o) 0 ^ 2 - total_order top o * S.κ := by
  obtain ⟨f, ex⟩ := splitting_preserves_projective_frame point order hP eventually_norm_sub_fderiv_le_second_variable polynomial_bound_of_height_one ho frame x y hd
  obtain ⟨-, specialize_coefficients⟩ := splitting_preserves_projective_frame point order hP eventually_norm_sub_fderiv_le_second_variable polynomial_bound_of_height_one ho frame y x
    (by rw [← neg_sub, map_neg]; exact hd.neg)
  rw [ex, specialize_coefficients, relation_preserved_by_block_swap point hP eventually_norm_sub_fderiv_le_second_variable polynomial_bound_of_height_one x y f,
    ((point S P _ E hP f eventually_norm_sub_fderiv_le_second_variable).metric _ _).2.2.2, order_pairing_eq_estimate_sq_sub order S polynomial_bound_of_height_one ho]

include point hP eventually_norm_sub_fderiv_le_second_variable polynomial_bound_of_height_one in
private theorem splitting_coordinates_derivation_estimate (x y s : A.Pol_101) (hd : IsUnit (P.2 (y - x)))
    (he : IsUnit (P.2 (s - x)))
    (f : projective_direction_relation P (splitting_coordinates top bot x y w)) (f' : projective_direction_relation P (splitting_coordinates top bot x s w)) :
    S.field_range_le_of_ratios_generate (splitting_coordinates top bot x y w) (relation_of_nonmembership o + relation_of_nonmembership (o ∘ swap_blocks top bot)) P E =
      S.field_range_le_of_ratios_generate (splitting_coordinates top bot x s w) (relation_of_nonmembership o + relation_of_nonmembership (o ∘ swap_blocks top bot)) P E := by
  have ht := polynomial_bound_of_height_one.top_endpoint_injective
  have hb := polynomial_bound_of_height_one.bottom_injective
  have disjoint_span_image_1 := polynomial_bound_of_height_one.top_ne_bot_of_int_flag
  have hu := is_unit_transformed_coefficient P hb he
  have f2 := projective_direction_scale P f hu
  have sym : ∀ β,
      (fun j : Fin n => (relation_of_nonmembership o + relation_of_nonmembership (o ∘ swap_blocks top bot) : σ × Fin n → ℝ≥0) (bot β, j)) =
      fun j : Fin n => (relation_of_nonmembership o + relation_of_nonmembership (o ∘ swap_blocks top bot) : σ × Fin n → ℝ≥0) (top β, j) :=
    fun β => by
    funext j
    simp only [Pi.add_apply, relation_of_nonmembership, Function.comp_apply, swap_blocks_apply_top ht, swap_blocks_apply_bot hb disjoint_span_image_1]
    exact add_comm _ _
  obtain ⟨-, spe_100⟩ := (point S P _ E hP f2 eventually_norm_sub_fderiv_le_second_variable).finite_polynomial_system_estimate bot top (fun _ => (y - x) - (s - x))
    ⟨hb, fun β β' e => disjoint_span_image_1 β' β e.symm⟩
  have key : weighted_incidence_operator bot top (fun _ => (y - x) - (s - x))
      (scale_family (bottom_coordinate_function bot (s - x)) (splitting_coordinates top bot x y w)) =
      scale_family (bottom_coordinate_function bot (y - x)) (splitting_coordinates top bot x s w) := by
    refine eq_of_top_bot_and_compl (top := top) (bot := bot) (fun β => funext fun l => ?_)
      (fun β => funext fun l => ?_) (fun α h h' => funext fun l => ?_)
    · rw [incidence_operator_eq_of_not_top _ _ _ (fun β' => (disjoint_span_image_1 β β').symm)]
      simp only [scale_family, value_eq_one_off_range _ (fun β' => (disjoint_span_image_1 β β').symm),
        top_coordinate_update ht disjoint_span_image_1]
    · rw [incidence_operator_top hb]
      simp only [scale_family, diagonal_weight_bot hb, value_eq_one_off_range _ (fun β' => (disjoint_span_image_1 β β').symm),
        top_coordinate_update ht disjoint_span_image_1, splitting_coordinates_bot ht hb disjoint_span_image_1]
      ring
    · rw [incidence_operator_eq_of_not_top _ _ _ h']
      simp only [scale_family, value_eq_one_off_range _ h', splitting_coordinates_apply_other _ _ _ h h']
  rw [← residue_unit_weight_estimate S hP eventually_norm_sub_fderiv_le_second_variable f hu, ← spe_100 _ fun β => .inr fun l => (congrArg (norm_kronecker_eq_mul · l) (sym β)).le,
    key, residue_unit_weight_estimate S hP eventually_norm_sub_fderiv_le_second_variable f' (is_unit_transformed_coefficient P hb hd)]

include point order hP eventually_norm_sub_fderiv_le_second_variable polynomial_bound_of_height_one ho in
private theorem projective_direction_residue_bound (frame : projective_direction_relation P w) (k Q : ℕ) (N : Fin k → ℤ)
    (u : Fin k → (A.exists_residue_specialization P).M.F) (s : A.Pol_101) (t : witt_vector_ring P.1) (hQ : IsUnit (Q : witt_vector_ring P.1))
    (polynomial_criterion_of_level_bounds : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : witt_vector_ring P.1))) :
    ∑ v, g_of_lefschetz_and_symmetric_operators S (relation_of_nonmembership o) 0 * (g_of_lefschetz_and_symmetric_operators S (relation_of_nonmembership o) 0 -
        dist (u v) (S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => (N v : A.Pol_101) * Q) w) (relation_of_nonmembership o) P E)) -
      total_order top o * S.κ ≤
      matrix_family_bilinear_form (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1)) u (witt_to_projective_point t))
        (S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => s) w) (relation_of_nonmembership o) P E) := by
  have hQ' : IsUnit (P.2 (Q : A.Pol_101)) := by rwa [map_natCast]
  have hq := is_unit_transformed_coefficient P polynomial_bound_of_height_one.bottom_injective hQ'
  have weighted_polynomial_value := projective_direction_scale P frame hq
  have node : ∀ (c : A.Pol_101) (t' : witt_vector_ring P.1), P.2 (Q : A.Pol_101) * t' = P.2 c →
      S.ξ P.1 E (paired_row_transform top bot t'
        (Matrix.of fun α l => P.2 (scale_family (bottom_coordinate_function bot (Q : A.Pol_101)) w α l)))
        (relation_of_nonmembership o) = S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => c) w) (relation_of_nonmembership o) P E := fun c t' h => by
    rw [paired_row_transform_of_factorization P polynomial_bound_of_height_one.bottom_injective polynomial_bound_of_height_one.top_ne_bot_of_int_flag w _ c t' h]
    exact residue_unit_weight_estimate S hP eventually_norm_sub_fderiv_le_second_variable (weighted_incidence_preserves_condition point hP eventually_norm_sub_fderiv_le_second_variable polynomial_bound_of_height_one frame c) hq _
  have ind_103 : ∀ v, S.ξ P.1 E (paired_row_transform top bot (N v : witt_vector_ring P.1)
      (Matrix.of fun α l => P.2 (scale_family (bottom_coordinate_function bot (Q : A.Pol_101)) w α l))) (relation_of_nonmembership o) =
      S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => (N v : A.Pol_101) * Q) w) (relation_of_nonmembership o) P E := fun v =>
    node _ _ (by rw [map_mul, map_intCast, map_natCast, mul_comm])
  have hs := node s t (by rw [map_natCast]; exact polynomial_criterion_of_level_bounds)
  have h0 : MetricCone.isi_100
      (S.ξ P.1 E (Matrix.of fun α l => P.2 (scale_family (bottom_coordinate_function bot (Q : A.Pol_101)) w α l))
      (relation_of_nonmembership o)) = g_of_lefschetz_and_symmetric_operators S (relation_of_nonmembership o) 0 := by
    rw [← ((point S P w E hP frame eventually_norm_sub_fderiv_le_second_variable).metric (relation_of_nonmembership o) (relation_of_nonmembership o)).2.1]
    exact congrArg MetricCone.isi_100 (residue_unit_weight_estimate S hP eventually_norm_sub_fderiv_le_second_variable frame hq _)
  have facts := (order S o ho).2.2.2.2 top bot polynomial_bound_of_height_one
  have law := (S.cont P hP).has_100 E _ (relation_of_nonmembership o) top bot k N u t eventually_norm_sub_fderiv_le_second_variable weighted_polynomial_value polynomial_bound_of_height_one.1 facts.1 hN hu
  beta_reduce at law
  rw [hs, facts.2] at law
  simpa only [ind_103, h0] using law


include point order hP eventually_norm_sub_fderiv_le_second_variable polynomial_bound_of_height_one ho in
private theorem exists_quadratic_etale_chart (frame : projective_direction_relation P w) (k Q : ℕ) (N : Fin (k + 2) → ℤ)
    (c : Fin (k + 2) → ℝ≥0) (s : A.Pol_101) (t : witt_vector_ring P.1) (hQ : IsUnit (Q : witt_vector_ring P.1))
    (polynomial_criterion_of_level_bounds : Q * t = P.2 s) (hN : Function.Injective (fun v => (N v : ZMod P.1)))
    (hu : ∀ v, IsUnit (t - (N v : witt_vector_ring P.1))) (c0 : c 0 = 1) (c1 : c 1 = 1) (le_of_le_off_zero : ∀ v, c v ≤ 1) :
    dist (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1))
        (fun v => c v • S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => (N v : A.Pol_101) * Q) w) (relation_of_nonmembership o) P E)
        (witt_to_projective_point t))
      ((∑ v, c v) • S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => s) w) (relation_of_nonmembership o) P E) ≤
      √(2 * (total_order top o * S.κ)) := by
  have hr : ∀ x : A.Pol_101, MetricCone.isi_100 (S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => x) w) (relation_of_nonmembership o) P E) =
      g_of_lefschetz_and_symmetric_operators S (relation_of_nonmembership o) 0 := fun x =>
    ((point S P _ E hP (weighted_incidence_preserves_condition point hP eventually_norm_sub_fderiv_le_second_variable polynomial_bound_of_height_one frame x) eventually_norm_sub_fderiv_le_second_variable).metric (relation_of_nonmembership o)
      (relation_of_nonmembership o)).2.1
  have hc := projective_direction_residue_bound point order hP eventually_norm_sub_fderiv_le_second_variable polynomial_bound_of_height_one ho frame (k + 2) Q N
    (fun v => c v • S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => (N v : A.Pol_101) * Q) w) (relation_of_nonmembership o) P E) s t hQ polynomial_criterion_of_level_bounds
    hN hu
  simp only [dist_smul_self (le_of_le_off_zero _), hr] at hc
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, c0, c1]
    ring
  have h_mem_1513 : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  have h_loc_11649 : (((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2) *
      MetricCone.isi_100 (S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => s) w) (relation_of_nonmembership o) P E) ^ 2 -
      total_order top o * S.κ ≤
      matrix_family_bilinear_form (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1))
        (fun v => c v • S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => (N v : A.Pol_101) * Q) w) (relation_of_nonmembership o) P E)
        (witt_to_projective_point t)) (S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => s) w) (relation_of_nonmembership o) P E) := by
    have e : ∑ v, g_of_lefschetz_and_symmetric_operators S (relation_of_nonmembership o) 0 * (g_of_lefschetz_and_symmetric_operators S (relation_of_nonmembership o) 0 - (1 - (c v : ℝ)) * g_of_lefschetz_and_symmetric_operators S (relation_of_nonmembership o) 0) =
        (∑ v, (c v : ℝ)) * g_of_lefschetz_and_symmetric_operators S (relation_of_nonmembership o) 0 ^ 2 := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e, h_mem_1513] at hc
    rw [hr]
    exact hc
  have eva_108 : (N 1 : ZMod P.1) ≠ (N 0 : ZMod P.1) := fun e => by
    have := congrArg Fin.val (hN e)
    simp at this
  have is_unit_of_matrix_base_change : ∀ v, P.2 ((N v : A.Pol_101) * Q) = (Q : witt_vector_ring P.1) * (N v : witt_vector_ring P.1) := fun v => by
    rw [map_mul, map_intCast, map_natCast, mul_comm]
  have hxy : IsUnit (P.2 ((N 1 : A.Pol_101) * Q - (N 0 : A.Pol_101) * Q)) := by
    rw [map_sub, is_unit_of_matrix_base_change, is_unit_of_matrix_base_change, ← mul_sub]
    exact hQ.mul (is_unit_sub_of_distinct_residues eva_108)
  have hyx : IsUnit (P.2 ((N 0 : A.Pol_101) * Q - (N 1 : A.Pol_101) * Q)) := by
    rw [← neg_sub, map_neg]
    exact hxy.neg
  have hxs : IsUnit (P.2 (s - (N 0 : A.Pol_101) * Q)) := by
    rw [map_sub, is_unit_of_matrix_base_change, ← polynomial_criterion_of_level_bounds, ← mul_sub]
    exact hQ.mul (hu 0)
  have hsx : IsUnit (P.2 ((N 0 : A.Pol_101) * Q - s)) := by
    rw [← neg_sub, map_neg]
    exact hxs.neg
  have h_loc_1188 := witt_pair_sum_bound (A.exists_residue_specialization P) k N
    (fun v => c v • S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => (N v : A.Pol_101) * Q) w) (relation_of_nonmembership o) P E) t hN
  simp only [c0, c1, one_smul, gauss_valuation_smul, hr] at h_loc_1188
  rw [← Finset.sum_mul] at h_loc_1188
  obtain ⟨fxy, h_ne_zero_765⟩ := splitting_preserves_projective_frame point order hP eventually_norm_sub_fderiv_le_second_variable polynomial_bound_of_height_one ho frame _ _ hxy
  obtain ⟨-, h_ne_zero_242⟩ := splitting_preserves_projective_frame point order hP eventually_norm_sub_fderiv_le_second_variable polynomial_bound_of_height_one ho frame _ _ hyx
  obtain ⟨prime_integral_valuation_criterion, -⟩ := splitting_preserves_projective_frame point order hP eventually_norm_sub_fderiv_le_second_variable polynomial_bound_of_height_one ho frame _ _ hxs
  obtain ⟨-, h_arg_13600⟩ := splitting_preserves_projective_frame point order hP eventually_norm_sub_fderiv_le_second_variable polynomial_bound_of_height_one ho frame _ _ hsx
  have hV : S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => (N 0 : A.Pol_101) * Q) w) (relation_of_nonmembership o) P E ⊞₂
      S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => (N 1 : A.Pol_101) * Q) w) (relation_of_nonmembership o) P E =
      S.field_range_le_of_ratios_generate (splitting_coordinates top bot ((N 0 : A.Pol_101) * Q) s w)
        (relation_of_nonmembership o + relation_of_nonmembership (o ∘ swap_blocks top bot)) P E := by
    rw [← splitting_coordinates_derivation_estimate point hP eventually_norm_sub_fderiv_le_second_variable polynomial_bound_of_height_one _ _ s hxy hxs fxy prime_integral_valuation_criterion, h_ne_zero_765, h_ne_zero_242,
      relation_preserved_by_block_swap point hP eventually_norm_sub_fderiv_le_second_variable polynomial_bound_of_height_one _ _ fxy]
    exact ((S.cont P hP).exists_nonsingular_derivative_matrix.add E _ _ _ eventually_norm_sub_fderiv_le_second_variable fxy).symm
  have hzs : S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => s) w) (relation_of_nonmembership o) P E =
      S.field_range_le_of_ratios_generate (splitting_coordinates top bot ((N 0 : A.Pol_101) * Q) s w) (relation_of_nonmembership (o ∘ swap_blocks top bot)) P E := by
    rw [h_arg_13600, relation_preserved_by_block_swap point hP eventually_norm_sub_fderiv_le_second_variable polynomial_bound_of_height_one _ _ prime_integral_valuation_criterion]
  have eventually_eq_local_chart_test := (point S P _ E hP prime_integral_valuation_criterion eventually_norm_sub_fderiv_le_second_variable).metric
  have coe : (fun q => ((relation_of_nonmembership o + relation_of_nonmembership (o ∘ swap_blocks top bot) : σ × Fin n → ℝ≥0) q : ℝ)) =
      fun q => (relation_of_nonmembership o q : ℝ) + (relation_of_nonmembership (o ∘ swap_blocks top bot) q : ℝ) := by
    funext q
    simp
  have hzV : matrix_family_bilinear_form (S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => s) w) (relation_of_nonmembership o) P E)
      (S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => (N 0 : A.Pol_101) * Q) w) (relation_of_nonmembership o) P E ⊞₂
        S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => (N 1 : A.Pol_101) * Q) w) (relation_of_nonmembership o) P E) =
      2 * MetricCone.isi_100 (S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => s) w) (relation_of_nonmembership o) P E) ^ 2 -
        total_order top o * S.κ := by
    rw [hr, hV, hzs, (eventually_eq_local_chart_test _ _).2.2.2, coe, degree_pairing_add_right, order_self_pairing_eq_estimate_sq_sub order S polynomial_bound_of_height_one ho,
      swap_order_pairing_eq_estimate_sq_sub order S polynomial_bound_of_height_one ho]
    ring
  have h_le_4700 : matrix_family_bilinear_form (S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => (N 0 : A.Pol_101) * Q) w) (relation_of_nonmembership o) P E ⊞₂
        S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => (N 1 : A.Pol_101) * Q) w) (relation_of_nonmembership o) P E)
      (S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => (N 0 : A.Pol_101) * Q) w) (relation_of_nonmembership o) P E ⊞₂
        S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => (N 1 : A.Pol_101) * Q) w) (relation_of_nonmembership o) P E) +
      4 * MetricCone.isi_100 (S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => s) w) (relation_of_nonmembership o) P E) ^ 2 -
      4 * matrix_family_bilinear_form (S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => s) w) (relation_of_nonmembership o) P E)
        (S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => (N 0 : A.Pol_101) * Q) w) (relation_of_nonmembership o) P E ⊞₂
          S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => (N 1 : A.Pol_101) * Q) w) (relation_of_nonmembership o) P E) =
      2 * (total_order top o * S.κ) := by
    rw [hzV, hr, hV, (eventually_eq_local_chart_test _ _).2.2.2, coe, degree_pairing_add_right, degree_pairing_add_left, degree_pairing_add_left,
      order_self_pairing_eq_estimate_sq_sub order S polynomial_bound_of_height_one ho, swap_order_pairing_eq_estimate_sq_sub order S polynomial_bound_of_height_one ho, order_pairing_eq_estimate_sq_sub order S polynomial_bound_of_height_one ho,
      weighted_sum_eq_squared_derivation_estimate order S ho]
    ring
  have hdist : dist (perfect_field_interpolant P.1 (fun v => residue_point_over_closure (N v : ZMod P.1))
        (fun v => c v • S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => (N v : A.Pol_101) * Q) w) (relation_of_nonmembership o) P E)
        (witt_to_projective_point t))
      (S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => (N 0 : A.Pol_101) * Q) w) (relation_of_nonmembership o) P E ⊞₂
        S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => (N 1 : A.Pol_101) * Q) w) (relation_of_nonmembership o) P E) ≤
      ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) *
        MetricCone.isi_100 (S.field_range_le_of_ratios_generate (weighted_incidence_operator top bot (fun _ => s) w) (relation_of_nonmembership o) P E) := by
    rw [hr, NNReal.coe_sum]
    exact h_loc_1188
  rw [hsum]
  exact quadratic_form_estimate h_loc_11649 hdist hzV h_le_4700

end Pair

theorem modular_matrix_property : configuration_condition := by
  intro point order A n S P 𝒜 σ B _ _ _ _ _ w E top bot o hP frame eventually_norm_sub_fderiv_le_second_variable polynomial_bound_of_height_one ho
  refine ⟨fun s hs => ?_, fun k Q N u s t hQ polynomial_criterion_of_level_bounds hN hu => ?_,
    fun k Q N c s t hQ polynomial_criterion_of_level_bounds hN hu c0 c1 le_of_le_off_zero => ?_⟩
  · exact projective_frame_derivation_identity point order hP eventually_norm_sub_fderiv_le_second_variable polynomial_bound_of_height_one ho frame s 0
      (by rw [zero_sub, map_neg]; exact hs.neg)
  · exact projective_direction_residue_bound point order hP eventually_norm_sub_fderiv_le_second_variable polynomial_bound_of_height_one ho frame k Q N u s t hQ polynomial_criterion_of_level_bounds hN hu
  · exact exists_quadratic_etale_chart point order hP eventually_norm_sub_fderiv_le_second_variable polynomial_bound_of_height_one ho frame k Q N c s t hQ polynomial_criterion_of_level_bounds hN hu c0 c1 le_of_le_off_zero

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
