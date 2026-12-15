module

public import P.ExistsUniformWitnesses_M41636
public import P.EtaleSolutionCongr_M94262

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteEnumeration_1
open Flat (half_support_integral)

variable (F : Flat) {A : Type} [Fintype A] (c u : Moc_101 A) (n : ℕ) (l : ℝ) (q : double_block_equiv)

def sym : FiniteVariableFamily :=
  { modular_coefficient 0 (refine_local_transfer c n 0 0) u with
    y := Sum.elim (Sum.elim (fun b => bif b then !₂[0, l] else q) fun p => c.d p.2) u.d }

abbrev symmetric_space_element : (sym c u n l q).V := .inl (.inl false)

section derivation_minor_term
variable {c u n l q} (z : ∀ v, (sym c u n l q).X v)
def exists_common_coordinate_indexing : Fin (n + 1) := z (.inl (.inl false))
def top : Fin (n + 1) → A := z (.inl (.inl true))
def exists_approx_of_decomposition_invariant (p : Fin n) (v : c.L) : c.X v := z (.inl (.inr (p, v)))
def rational_bound_of_scaled_adjoint_pair (v : u.L) : u.X v := z (.inr v)

theorem succ_above_approximation : (sym c u n l q).T z =
    u.T (top z (exists_common_coordinate_indexing z)) (rational_bound_of_scaled_adjoint_pair z) * ∏ p, c.T (top z ((exists_common_coordinate_indexing z).succAbove p)) (exists_approx_of_decomposition_invariant z p) := by
  refine (modular_coefficient_apply 0 _ u z).trans ((sum_congr rfl fun ω _ => ?_).trans ((sum_indicator_mul_eq (top z (exists_common_coordinate_indexing z)) fun ω =>
    (∏ p, c.T (top z ((exists_common_coordinate_indexing z).succAbove p)) (exists_approx_of_decomposition_invariant z p)) * u.T ω (rational_bound_of_scaled_adjoint_pair z)).trans (mul_comm ..)))
  exact (congrArg (· * _) (ite_eq_indicator_mul _)).trans (mul_assoc ..)

theorem norm_sum_bound_of_decomposition : (sym c u n l q).norm_sum_le_homogeneous_card z = u.norm_sum_le_homogeneous_card (rational_bound_of_scaled_adjoint_pair z) + ∑ p, c.norm_sum_le_homogeneous_card (exists_approx_of_decomposition_invariant z p) := by
  refine (sum_transfer_norm_eq_add 0 (refine_local_transfer c n 0 0) u (fun β α => exists_bounded_eliminant_of_invariant_family (β = α)) z).trans ((add_comm ..).trans (congrArg _ ?_))
  refine (congrArg (· + n * c.wei_121) (Fintype.sum_sum_type
    fun v => (refine_local_transfer c n 0 0).wt v (z (.inl v)))).trans ?_
  have h₁ : ∑ b : Bool, (refine_local_transfer c n 0 0).wt (.inl b) (z (.inl (.inl b))) = 0 := sum_const_zero
  have h₂ : ∑ p : Fin n × c.L, (refine_local_transfer c n 0 0).wt (.inr p) (z (.inl (.inr p))) =
      ∑ p, ∑ v, c.wt v (exists_approx_of_decomposition_invariant z p v) := Fintype.sum_prod_type _
  rw [h₁, h₂]
  simp [Moc_101.norm_sum_le_homogeneous_card, sum_add_distrib]
end derivation_minor_term

variable {c u} in
theorem sym_nonzero (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l q).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hc
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  obtain ⟨ω', h_loc_10146⟩ := hu
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 h_loc_10146
  let z : ∀ v, (sym c u n l q).X v := Sum.rec (Sum.rec
    (fun b => Bool.rec (0 : Fin (n + 1)) (Fin.cons ω' fun _ => ω : Fin (n + 1) → A) b) fun p => x p.2) x'
  exact Function.ne_iff.2 ⟨z, (succ_above_approximation z).trans_ne (mul_ne_zero hx' (prod_ne_zero_iff.2 fun _ _ => hx))⟩

theorem modular_coefficient_refine (δ h : ℝ) : modular_coefficient δ (refine_local_transfer c n δ h) u = sym c u n (δ + h) !₂[0, δ] := by
  refine etale_solution_congr_1 (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | p) | v)
  · exact zero_add _
  · exact (second_block_add h δ).trans (by rw [add_comm]; rfl)
  · exact sub_add_cancel ..
  · rfl

theorem transfer_shift_eq_sym (δ h : ℝ) :
    (modular_coefficient 0 (refine_local_transfer c n δ h) u).shift !₂[0, δ] = sym c (u.shift !₂[0, δ]) n (δ + h) !₂[0, δ] := by
  have h0 (p : double_block_equiv) : p + !₂[0, 0] + !₂[0, δ] = p + !₂[0, δ] := by rw [double_block_eq_zero_of_eq_zero, add_zero]
  refine etale_solution_congr_1 (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | p) | v)
  · exact (h0 _).trans (zero_add _)
  · exact (h0 _).trans ((second_block_add h δ).trans (by rw [add_comm]; rfl))
  · exact (h0 _).trans (sub_add_cancel ..)
  · rfl

variable {c u} in
theorem symmetric_value_le_add_dist (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) (q' : double_block_equiv) :
    (sym c u n l q').is_analytic_over_of_involution_preserving F ≤ (sym c u n l q).is_analytic_over_of_involution_preserving F + dist q q' * Real.log (n + 1) := by
  have h := linear_form_le_add_dist F (sym c u n l q) (sym_nonzero n l q hc hu) (symmetric_space_element c u n l q) (sym c u n l q').y (by
    rintro (((_ | _) | p) | v) wed_100
    exacts [absurd rfl wed_100, rfl, rfl, rfl])
  have e : Fintype.card ((sym c u n l q).X (symmetric_space_element c u n l q)) = n + 1 := Fintype.card_fin (n + 1)
  rw [e, Nat.cast_succ] at h
  exact h

theorem marked_weight_product_relation : (sym c u n l !₂[0, l]).labelled_configuration_relation ((modular_coefficient l (Moc_101.finite_family_of_curried_bounds A) u).mul (marked_label_weight_1 l c n)) := by
  refine transfer_of_fiberwise_map (fun z => Sum.rec (transfer_coordinates l u (top z (exists_common_coordinate_indexing z)) (rational_bound_of_scaled_adjoint_pair z))
    (marked_product_point l c (fun p => top z ((exists_common_coordinate_indexing z).succAbove p)) (exists_approx_of_decomposition_invariant z))) ?_ (fun z => ?_) fun z _ => ?_
  · have hloc (x₁ x₂ : ∀ v, (sym c u n l !₂[0, l]).X v)
        (h : ∀ v, (sym c u n l !₂[0, l]).y v = 0 + !₂[0, l] → x₁ v = x₂ v) : top x₁ = top x₂ ∧ exists_common_coordinate_indexing x₁ = exists_common_coordinate_indexing x₂ :=
      ⟨h (.inl (.inl true)) (zero_add _).symm, h (.inl (.inl false)) (zero_add _).symm⟩
    rintro ((_ | v) | ⟨p, _ | v⟩) x₁ x₂ h
    · exact congr($((hloc x₁ x₂ h).1) $((hloc x₁ x₂ h).2))
    · exact h (.inr v) rfl
    · exact congr($((hloc x₁ x₂ h).1) (Fin.succAbove $((hloc x₁ x₂ h).2) p))
    · exact h (.inl (.inr (p, v))) rfl
  · exact (succ_above_approximation z).trans (congrArg₂ (· * ·) (transfer_coordinates_apply l u ..) (marked_label_eval_eq_prod l c n ..)).symm
  · exact ((norm_sum_bound_of_decomposition z).trans
      ((FiniteFamilies_4.product_family_value ..).trans (congrArg₂ (· + ·) (transfer_coordinates_preserve_norm l u ..) (marked_label_norm_eq_sum l c n ..))).symm).le

variable {c u} in
theorem symmetric_value_transfer_bound (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l !₂[0, l]).is_analytic_over_of_involution_preserving F ≤
    (modular_coefficient l (Moc_101.finite_family_of_curried_bounds A) u).is_analytic_over_of_involution_preserving F + n * (modular_coefficient l (Moc_101.finite_family_of_curried_bounds A) c).is_analytic_over_of_involution_preserving F := by
  have h := (marked_weight_product_relation c u n l).linear_forms_le_twice_bound F (sym_nonzero n l _ hc hu)
  rwa [FiniteVariableFamily.degree_mul_of_ne_zero F (modular_coefficient_ne_zero l hu) (marked_label_tensor_ne_zero l n hc), modular_coefficient_linear_forms_mem F l n hc] at h

abbrev finite_variable_system_1 : FiniteVariableFamily := (sym c c n l 0).variable_condition_extend (M := Fin (n + 1)) (symmetric_space_element c c n l 0) (fun i => i) c.d

abbrev extract_weighted_indices : FiniteVariableFamily := FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover (Fin (n + 1)) fun o : Option c.L => o.elim 0 c.d

theorem successor_marked_weight_relation : (finite_variable_system_1 c n l).labelled_configuration_relation ((extract_weighted_indices c n).mul (marked_label_weight_1 l c (n + 1))) := by
  let s (z : ∀ v, (finite_variable_system_1 c n l).X v) : ∀ v, (sym c c n l 0).X v := fun v => z (.inl v)
  let i (z : ∀ v, (finite_variable_system_1 c n l).X v) (v : c.L) : Fin (n + 1) := z (.inr v)
  let w (z : ∀ v, (finite_variable_system_1 c n l).X v) (j : Fin (n + 1)) (v : c.L) : c.X v :=
    Fin.insertNth (α := fun _ => c.X v) (i z v) (rational_bound_of_scaled_adjoint_pair (s z) v) (fun p => exists_approx_of_decomposition_invariant (s z) p v) j
  have hw (z) (h : ∀ v, i z v = exists_common_coordinate_indexing (s z)) :
      w z (exists_common_coordinate_indexing (s z)) = rational_bound_of_scaled_adjoint_pair (s z) ∧ ∀ p, w z ((exists_common_coordinate_indexing (s z)).succAbove p) = exists_approx_of_decomposition_invariant (s z) p :=
    ⟨funext fun v => by simp only [w, h v, Fin.insertNth_apply_same],
      fun p => funext fun v => by simp only [w, h v, Fin.insertNth_apply_succAbove]⟩
  have hT (z) : (finite_variable_system_1 c n l).T z = exists_bounded_eliminant_of_invariant_family (∀ v, i z v = exists_common_coordinate_indexing (s z)) * (sym c c n l 0).T (s z) := ite_eq_indicator_mul _
  refine transfer_of_fiberwise_map (fun z => Sum.rec (Option.rec (exists_common_coordinate_indexing (s z)) (i z)) (marked_product_point l c (top (s z)) (w z)))
    ?_ (fun z => ?_) fun z hz => ?_
  · rintro ((_ | v) | ⟨j, _ | v⟩) x₁ x₂ h
    · exact h (.inl (.inl (.inl false))) rfl
    · exact h (.inr v) rfl
    · exact congrFun (h (.inl (.inl (.inl true))) (zero_add _).symm) j
    · have h₁ : i x₁ v = i x₂ v := h (.inr v) rfl
      have h₂ : rational_bound_of_scaled_adjoint_pair (s x₁) v = rational_bound_of_scaled_adjoint_pair (s x₂) v := h (.inl (.inr v)) rfl
      have h₃ (p) : exists_approx_of_decomposition_invariant (s x₁) p v = exists_approx_of_decomposition_invariant (s x₂) p v := h (.inl (.inl (.inr (p, v)))) rfl
      change w x₁ j v = w x₂ j v
      simp only [w, h₁, h₂, h₃]
  · have hU : (extract_weighted_indices c n).T (Option.rec (exists_common_coordinate_indexing (s z)) (i z)) = exists_bounded_eliminant_of_invariant_family (∀ v, i z v = exists_common_coordinate_indexing (s z)) := by
      refine (ite_eq_indicator_mul 1).trans ((mul_one _).trans (congrArg exists_bounded_eliminant_of_invariant_family (propext ⟨fun h v => h (some v) none, ?_⟩)))
      rintro h (_ | v) (_ | v')
      exacts [rfl, (h v').symm, h v, (h v).trans (h v').symm]
    refine (hT z).trans (Eq.symm ((congrArg₂ (· * ·) hU (marked_label_eval_eq_prod l c (n + 1) ..)).trans ?_))
    by_cases h : ∀ v, i z v = exists_common_coordinate_indexing (s z)
    · rw [succ_above_approximation, Fin.prod_univ_succAbove _ (exists_common_coordinate_indexing (s z)), (hw z h).1]
      simp only [(hw z h).2]
    · rw [indicator_of_not h, zero_mul, zero_mul]
  · have h : ∀ v, i z v = exists_common_coordinate_indexing (s z) := indicator_ne_zero_iff.1 (left_ne_zero_of_mul ((hT z).symm.trans_ne hz))
    have hU (x) : (extract_weighted_indices c n).norm_sum_le_homogeneous_card x = 0 := (add_zero _).trans sum_const_zero
    refine (FiniteVariableFamily.extended_family_value _ _ _ _ z).trans_le (ge_of_eq
      ((FiniteFamilies_4.product_family_value ..).trans ((congrArg₂ (· + ·) (hU _) (marked_label_norm_eq_sum l c (n + 1) ..)).trans ?_)))
    rw [zero_add, Fin.sum_univ_succAbove _ (exists_common_coordinate_indexing (s z)), (hw z h).1]
    simp only [(hw z h).2]
    exact (norm_sum_bound_of_decomposition (s z)).symm

variable {c} in
theorem symmetric_trace_log_bound (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.inv_product_pos_and_le_inv_mul_pow ≤ R) : (sym c c n l 0).is_analytic_over_of_involution_preserving F ≤
    (n + 1) * (modular_coefficient l (Moc_101.finite_family_of_curried_bounds A) c).is_analytic_over_of_involution_preserving F + Real.pi * R * Real.log (n + 1) := by
  have h := ((FiniteVariableFamily.labelled_relation_extend ..).trans (successor_marked_weight_relation c n l)).linear_forms_le_twice_bound F (sym_nonzero n l 0 hc hc)
  have h0 : 0 ≤ R := c.valuation_cover_nonneg.trans hR
  have hU : (extract_weighted_indices c n).T ≠ 0 := Function.ne_iff.2 ⟨fun _ => (0 : Fin (n + 1)),
    ((ite_eq_indicator_mul 1).trans (mul_one _)).trans_ne (indicator_ne_zero_iff.2 fun _ _ => rfl)⟩
  have hV : half_support_integral (fun o : Option c.L => o.elim 0 c.d) ≤ Real.pi * R := by
    refine (half_support_integral_le_add_pi_mul _ (fun _ => 0) h0 ?_).trans_eq (by rw [half_support_integral_const, zero_add])
    rintro (_ | v)
    exacts [(dist_self _).trans_le h0, (dist_zero_right _).trans_le ((c.norm_component_le_bound v).trans hR)]
  rw [FiniteVariableFamily.degree_mul_of_ne_zero F hU (marked_label_tensor_ne_zero l _ hc), modular_coefficient_linear_forms_mem F l _ hc, FiniteVariableFamily.support_integral_log_card, Fintype.card_fin, Nat.cast_succ] at h
  have hl : 0 ≤ Real.log (n + 1) := Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg)
  linarith [mul_le_mul_of_nonneg_right hV hl]

variable {c} in
theorem symmetric_trace_convex_bound (hc : ∃ ω, c.T ω ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (sym c (c.eval_weighted_homogeneous_scale s) n l !₂[0, t * l]).is_analytic_over_of_involution_preserving F ≤
      s * (sym c c n l 0).is_analytic_over_of_involution_preserving F + t * (sym c (c.eval_weighted_homogeneous_scale 0) n l !₂[0, l]).is_analytic_over_of_involution_preserving F := by
  let b := sym c (c.eval_weighted_homogeneous_scale 0) n l !₂[0, l]
  refine le_of_eq_of_le (congrArg (FiniteVariableFamily.is_analytic_over_of_involution_preserving F) (etale_solution_congr_1 (sym c c n l 0) (funext ?_) (funext ?_) ?_))
    (degree_convex_combination_le F (sym c c n l 0) (sym_nonzero n l 0 hc hc) _ b.y _ b.wt _ b.wei_121 hs ht hst)
  · rintro (((_ | _) | p) | v)
    · change !₂[0, t * l] = s • (0 : double_block_equiv) + t • !₂[0, l]
      rw [smul_zero, zero_add, smul_double_block]
    · exact (Convex.combo_self hst _).symm
    · exact (Convex.combo_self hst _).symm
    · change s • c.d v = s • c.d v + t • (0 : ℝ) • c.d v
      rw [zero_smul, smul_zero, add_zero]
  · rintro (v | v)
    · exact (Convex.combo_self hst _).symm
    · funext x
      change s * c.wt v x = s * c.wt v x + t * (0 * c.wt v x)
      ring
  · change n * c.wei_121 + s * c.wei_121 = s * (n * c.wei_121 + c.wei_121) + t * (n * c.wei_121 + 0 * c.wei_121)
    linear_combination -(n * c.wei_121) * hst

end Ari_102.FiniteConfigurations.FiniteEnumeration_1
