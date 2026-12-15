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
  refine (modular_coefficient_apply 0 (refine_local_transfer c n 0 0) u z).trans ?_
  simp only [refine_local_transfer, ite_eq_indicator_mul, mul_assoc, sum_indicator_mul_eq]
  exact mul_comm _ _

theorem norm_sum_bound_of_decomposition : (sym c u n l q).norm_sum_le_homogeneous_card z = u.norm_sum_le_homogeneous_card (rational_bound_of_scaled_adjoint_pair z) + ∑ p, c.norm_sum_le_homogeneous_card (exists_approx_of_decomposition_invariant z p) := by
  refine (sum_transfer_norm_eq_add 0 (refine_local_transfer c n 0 0) u (fun β α => exists_bounded_eliminant_of_invariant_family (β = α)) z).trans ?_
  rw [add_comm]
  congr 1
  refine (congrArg (· + _) (Fintype.sum_sum_type (α₁ := Bool) (α₂ := Fin n × c.L) _)).trans ?_
  simp [Moc_101.norm_sum_le_homogeneous_card, refine_local_transfer, exists_approx_of_decomposition_invariant, Fintype.sum_prod_type, sum_add_distrib]
end derivation_minor_term

variable {c u} in
theorem sym_nonzero (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l q).T ≠ 0 := by
  obtain ⟨ω, h⟩ := hc
  obtain ⟨x, hx⟩ := Function.ne_iff.1 h
  obtain ⟨ω', h'⟩ := hu
  obtain ⟨x', hx'⟩ := Function.ne_iff.1 h'
  refine Function.ne_iff.2 ⟨fun
    | .inl (.inl false) => (0 : Fin (n + 1))
    | .inl (.inl true) => (Fin.cons ω' fun _ => ω : Fin (n + 1) → A)
    | .inl (.inr p) => x p.2
    | .inr v => x' v, ?_⟩
  rw [succ_above_approximation]
  refine mul_ne_zero hx' (prod_ne_zero_iff.2 fun p _ => ?_)
  exact hx

theorem modular_coefficient_refine (δ h : ℝ) : modular_coefficient δ (refine_local_transfer c n δ h) u = sym c u n (δ + h) !₂[0, δ] := by
  refine etale_solution_congr_1 (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | _) | _)
  · exact zero_add _
  · show !₂[0, h] + !₂[0, δ] = !₂[0, δ + h]
    rw [second_block_add, add_comm h δ]
  · exact sub_add_cancel _ _
  · rfl

theorem transfer_shift_eq_sym (δ h : ℝ) :
    (modular_coefficient 0 (refine_local_transfer c n δ h) u).shift !₂[0, δ] = sym c (u.shift !₂[0, δ]) n (δ + h) !₂[0, δ] := by
  refine etale_solution_congr_1 (sym c u n 0 0) (funext ?_) rfl rfl
  rintro (((_ | _) | _) | _)
  · show 0 + !₂[0, 0] + !₂[0, δ] = !₂[0, δ]
    rw [double_block_eq_zero_of_eq_zero, zero_add, zero_add]
  · show !₂[0, h] + !₂[0, 0] + !₂[0, δ] = !₂[0, δ + h]
    rw [double_block_eq_zero_of_eq_zero, add_zero, second_block_add, add_comm h δ]
  · show c.d _ - !₂[0, δ] + !₂[0, 0] + !₂[0, δ] = c.d _
    rw [double_block_eq_zero_of_eq_zero, add_zero, sub_add_cancel]
  · rfl

variable {c u} in
theorem symmetric_value_le_add_dist (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) (q' : double_block_equiv) :
    (sym c u n l q').is_analytic_over_of_involution_preserving F ≤ (sym c u n l q).is_analytic_over_of_involution_preserving F + dist q q' * Real.log (n + 1) := by
  refine (linear_form_le_add_dist F (sym c u n l q) (sym_nonzero n l q hc hu) (symmetric_space_element c u n l q) (sym c u n l q').y
    (by rintro (((_ | _) | _) | _) h <;> first | exact (h rfl).elim | rfl)).trans_eq ?_
  show _ + dist q q' * Real.log (Fintype.card (Fin (n + 1))) = _
  rw [Fintype.card_fin, Nat.cast_succ]

theorem marked_weight_product_relation : (sym c u n l !₂[0, l]).labelled_configuration_relation ((modular_coefficient l (Moc_101.finite_family_of_curried_bounds A) u).mul (marked_label_weight_1 l c n)) := by
  refine transfer_of_fiberwise_map (fun z v => match v with
    | .inl v => transfer_coordinates l u (top z (exists_common_coordinate_indexing z)) (rational_bound_of_scaled_adjoint_pair z) v
    | .inr v => marked_product_point l c (fun p => top z ((exists_common_coordinate_indexing z).succAbove p)) (exists_approx_of_decomposition_invariant z) v) ?_
    (fun z => (succ_above_approximation z).trans (congrArg₂ (· * ·) (transfer_coordinates_apply l u _ _).symm (marked_label_eval_eq_prod l c n _ _).symm))
    fun z _ => by
      rw [FiniteFamilies_4.product_family_value, norm_sum_bound_of_decomposition]
      exact (congrArg₂ (· + ·) (transfer_coordinates_preserve_norm l u (top z (exists_common_coordinate_indexing z)) (rational_bound_of_scaled_adjoint_pair z))
        (marked_label_norm_eq_sum l c n (fun p => top z ((exists_common_coordinate_indexing z).succAbove p)) (exists_approx_of_decomposition_invariant z))).ge
  rintro ((⟨⟩ | v) | ⟨p, ⟨⟩ | v⟩) x₁ x₂ h
  · show top x₁ (exists_common_coordinate_indexing x₁) = top x₂ (exists_common_coordinate_indexing x₂)
    exact congr (h (.inl (.inl true)) (zero_add _).symm) (h (.inl (.inl false)) (zero_add _).symm)
  · exact h (.inr v) rfl
  · show top x₁ ((exists_common_coordinate_indexing x₁).succAbove p) = top x₂ ((exists_common_coordinate_indexing x₂).succAbove p)
    exact congr (h (.inl (.inl true)) (zero_add _).symm)
      (congrArg (fun i : Fin (n + 1) => i.succAbove p) (h (.inl (.inl false)) (zero_add _).symm))
  · exact h (.inl (.inr (p, v))) rfl

variable {c u} in
theorem symmetric_value_transfer_bound (hc : ∃ ω, c.T ω ≠ 0) (hu : ∃ ω, u.T ω ≠ 0) : (sym c u n l !₂[0, l]).is_analytic_over_of_involution_preserving F ≤
    (modular_coefficient l (Moc_101.finite_family_of_curried_bounds A) u).is_analytic_over_of_involution_preserving F + n * (modular_coefficient l (Moc_101.finite_family_of_curried_bounds A) c).is_analytic_over_of_involution_preserving F :=
  ((marked_weight_product_relation c u n l).linear_forms_le_twice_bound F (sym_nonzero n l _ hc hu)).trans_eq (by
    rw [FiniteVariableFamily.degree_mul_of_ne_zero F (modular_coefficient_ne_zero l hu) (marked_label_tensor_ne_zero l n hc), modular_coefficient_linear_forms_mem F l n hc])

abbrev finite_variable_system_1 : FiniteVariableFamily := (sym c c n l 0).variable_condition_extend (M := Fin (n + 1)) (symmetric_space_element c c n l 0) (fun i => i) c.d

abbrev extract_weighted_indices : FiniteVariableFamily := FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover (Fin (n + 1)) fun o : Option c.L => o.elim 0 c.d

theorem successor_marked_weight_relation : (finite_variable_system_1 c n l).labelled_configuration_relation ((extract_weighted_indices c n).mul (marked_label_weight_1 l c (n + 1))) := by
  classical
  let w (z : ∀ v, (finite_variable_system_1 c n l).X v) (j : Fin (n + 1)) (v : c.L) : c.X v :=
    Fin.insertNth (α := fun _ => c.X v) (z (.inr v)) (z (.inl (.inr v)))
      (fun p => z (.inl (.inl (.inr (p, v))))) j
  have hw (z : ∀ v, (finite_variable_system_1 c n l).X v)
      (hz : ∀ v, z (.inr v) = z (.inl (.inl (.inl false)))) :
      w z (z (.inl (.inl (.inl false)))) = (fun v => z (.inl (.inr v))) ∧
        ∀ p, w z (Fin.succAbove (z (.inl (.inl (.inl false)))) p) =
          fun v => z (.inl (.inl (.inr (p, v)))) :=
    ⟨funext fun v => by simp only [w, hz v]; exact Fin.insertNth_apply_same _ _ _,
      fun p => funext fun v => by simp only [w, hz v]; exact Fin.insertNth_apply_succAbove _ _ _ _⟩
  refine transfer_of_fiberwise_map (fun z v => match v with
    | .inl o => o.elim (z (.inl (.inl (.inl false)))) fun v => z (.inr v)
    | .inr v => marked_product_point l c (z (.inl (.inl (.inl true)))) (w z) v) ?_ (fun z => ?_) fun z h0 => ?_
  · rintro ((_ | v) | ⟨j, ⟨⟩ | v⟩) x₁ x₂ h
    · exact h (.inl (.inl (.inl false))) rfl
    · exact h (.inr v) rfl
    · exact congrFun (h (.inl (.inl (.inl true))) (zero_add _).symm) j
    · have spe_100 : ∀ p, x₁ (.inl (.inl (.inr (p, v)))) = x₂ (.inl (.inl (.inr (p, v)))) :=
        fun p => h _ rfl
      show w x₁ j v = w x₂ j v
      simp only [w, h (.inr v) rfl, h (.inl (.inr v)) rfl, spe_100]
  · show (if _ then _ else _) = (if _ then _ else _) * (marked_label_weight_1 l c (n + 1)).T (marked_product_point l c _ (w z))
    refine Eq.trans ?_ (congrArg (_ * ·) (marked_label_eval_eq_prod l c (n + 1) _ _).symm)
    split_ifs with hA hB hB
    · obtain ⟨h1, h2⟩ := hw z hA
      rw [one_mul]
      refine (succ_above_approximation _).trans ?_
      rw [Fin.prod_univ_succAbove _ (z (.inl (.inl (.inl false)))), h1]
      simp only [h2]
      rfl
    · refine absurd ?_ hB
      rintro (_ | a) (_ | b)
      exacts [rfl, (hA b).symm, hA a, (hA a).trans (hA b).symm]
    · exact (hA fun v => hB (some v) none).elim
    · rw [zero_mul]
  · have hz : ∀ v, z (.inr v) = z (.inl (.inl (.inl false))) := by
      by_contra hz
      exact h0 (by
        show (if _ then _ else _) = _
        split_ifs with h <;> first | rfl | exact (hz h).elim)
    obtain ⟨h1, h2⟩ := hw z hz
    refine le_of_eq (((FiniteVariableFamily.extended_family_value _ _ _ _ z).trans (norm_sum_bound_of_decomposition _)).trans
      (Eq.trans ?_ (FiniteFamilies_4.product_family_value _ _ _).symm))
    refine Eq.trans ?_ ((congrArg (· + _)
      (by simp [extract_weighted_indices, FiniteVariableFamily.norm_sum_le_homogeneous_card, FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover] : (extract_weighted_indices c n).norm_sum_le_homogeneous_card _ = 0)).trans (zero_add _)).symm
    refine Eq.trans ?_ (marked_label_norm_eq_sum l c (n + 1) (z (.inl (.inl (.inl true)))) (w z)).symm
    rw [Fin.sum_univ_succAbove _ (z (.inl (.inl (.inl false)))), h1]
    simp only [h2]
    rfl

variable {c} in
theorem symmetric_trace_log_bound (hc : ∃ ω, c.T ω ≠ 0) {R : ℝ} (hR : c.inv_product_pos_and_le_inv_mul_pow ≤ R) : (sym c c n l 0).is_analytic_over_of_involution_preserving F ≤
    (n + 1) * (modular_coefficient l (Moc_101.finite_family_of_curried_bounds A) c).is_analytic_over_of_involution_preserving F + Real.pi * R * Real.log (n + 1) := by
  have hlo_118 : 0 ≤ R := c.valuation_cover_nonneg.trans hR
  have hL : 0 ≤ Real.log (n + 1) := Real.log_nonneg (le_add_of_nonneg_left n.cast_nonneg)
  have hV : half_support_integral (fun o : Option c.L => o.elim 0 c.d) ≤ Real.pi * R := by
    refine (half_support_integral_le_add_pi_mul _ (fun _ => 0) hlo_118 ?_).trans_eq (by rw [half_support_integral_const, zero_add])
    rintro (_ | v)
    · simpa using hlo_118
    · simpa using (c.norm_component_le_bound v).trans hR
  have eva_108 : (extract_weighted_indices c n).T ≠ 0 :=
    Function.ne_iff.2 ⟨fun _ => (0 : Fin (n + 1)), by simp [extract_weighted_indices, FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover]; exact one_ne_zero⟩
  have h1 := ((FiniteVariableFamily.labelled_relation_extend (sym c c n l 0) (symmetric_space_element c c n l 0) (fun i : Fin (n + 1) => i)
    c.d).trans (successor_marked_weight_relation c n l)).linear_forms_le_twice_bound F (sym_nonzero n l 0 hc hc)
  rw [FiniteVariableFamily.degree_mul_of_ne_zero F eva_108 (marked_label_tensor_ne_zero l (n + 1) hc), FiniteVariableFamily.support_integral_log_card F, modular_coefficient_linear_forms_mem F l (n + 1) hc,
    Fintype.card_fin, Nat.cast_succ] at h1
  linarith [mul_le_mul_of_nonneg_right hV hL]

variable {c} in
theorem symmetric_trace_convex_bound (hc : ∃ ω, c.T ω ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (sym c (c.eval_weighted_homogeneous_scale s) n l !₂[0, t * l]).is_analytic_over_of_involution_preserving F ≤
      s * (sym c c n l 0).is_analytic_over_of_involution_preserving F + t * (sym c (c.eval_weighted_homogeneous_scale 0) n l !₂[0, l]).is_analytic_over_of_involution_preserving F := by
  refine le_of_eq_of_le (congrArg (FiniteVariableFamily.is_analytic_over_of_involution_preserving F) (etale_solution_congr_1 (sym c c n l 0) (funext ?_) (funext ?_) ?_))
    (degree_convex_combination_le F (sym c c n l 0) (sym_nonzero n l 0 hc hc) _ (sym c (c.eval_weighted_homogeneous_scale 0) n l !₂[0, l]).y _
      (sym c (c.eval_weighted_homogeneous_scale 0) n l !₂[0, l]).wt _ (sym c (c.eval_weighted_homogeneous_scale 0) n l !₂[0, l]).wei_121 hs ht hst)
  · rintro (((_ | _) | _) | v)
    · show !₂[0, t * l] = s • (0 : double_block_equiv) + t • !₂[0, l]
      rw [smul_zero, zero_add, smul_double_block]
    · exact (Convex.combo_self hst _).symm
    · exact (Convex.combo_self hst _).symm
    · show s • c.d v = s • c.d v + t • (0 : ℝ) • c.d v
      rw [zero_smul, smul_zero, add_zero]
  · rintro (((_ | _) | ⟨p, v⟩) | v) <;> funext x
    · show (0 : ℝ) = s * 0 + t * 0
      ring
    · show (0 : ℝ) = s * 0 + t * 0
      ring
    · show c.wt v x = s * c.wt v x + t * c.wt v x
      linear_combination (-c.wt v x) * hst
    · show s * c.wt v x = s * c.wt v x + t * (0 * c.wt v x)
      ring
  · show (n : ℝ) * c.wei_121 + s * c.wei_121 = s * (n * c.wei_121 + c.wei_121) + t * (n * c.wei_121 + 0 * c.wei_121)
    linear_combination (-(n * c.wei_121)) * hst

end Ari_102.FiniteConfigurations.FiniteEnumeration_1
