import P.AuxiliaryPolynomialBoundsPow_M59493
import P.DetInvariantFormNeZero_M29287
import P.ExistsIntegralAdjointSeparator_M20730

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.P
open SiegelGeometry Matrix Complex
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule right_index_finset sym scalar_tower_polynomial_comparison weight_submonoid)
open double_block_equiv

theorem automorphic_coordinate_identities_of_tm : analytic_extension_condition_7 := fun exists_eq_of_mixed_moments tm eval_sum_smul_basis g M hM => by
  obtain ⟨Λ₁, Λ₂⟩ := mat_110 hM
  have N := (analytic_constant_lower_bounds g).2
  have h_loc_22922 : (((M / 2 : ℕ) : ℝ))⁻¹ ≤ (o153732 g : ℝ) ^ (-16 : ℤ) := by
    rw [_root_.zpow_neg, zpow_ofNat]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Λ₂)
  have h_loc_16474 : (o153732 g : ℝ) ^ (-16 : ℤ) ≤ 1 / 2 := (zpow_le_zpow_right₀ (by linarith) (show -16 ≤ -1 by norm_num)).trans (by
    rw [_root_.zpow_neg_one, one_div]
    exact inv_anti₀ two_pos (by linarith))
  have ke : ∀ (i i' : Option (Fin g)) j, (0 : ℝ) ≤ (eval_product_coeff_relation i + eval_product_coeff_relation i') j ∧ ((eval_product_coeff_relation i + eval_product_coeff_relation i') j : ℝ) ≤ 2 := fun i i' j => by
    have : ∀ i : Option (Fin g), 0 ≤ eval_product_coeff_relation i j ∧ eval_product_coeff_relation i j ≤ 1 := fun i => by
      cases i
      exacts [⟨le_rfl, zero_le_one⟩, by rw [eval_product_coeff_relation, Option.elim, Pi.single_apply]; split_ifs <;> omega]
    have a := this i
    have b := this i'
    rw [Pi.add_apply]
    exact ⟨by exact_mod_cast (by omega), by exact_mod_cast (by omega)⟩
  have ne : ∀ v ∈ ReductionCompatible g, ∀ i j c, EvenAutomorphicFunctionConditions M (eval_product_coeff_relation i + eval_product_coeff_relation j) c 1 v ≠ 0 := fun v wed_100 i j c z => by
    have a := (eval_sum_smul_basis g _ (fun l => (eval_product_coeff_relation i + eval_product_coeff_relation j) l - (c (.inr l) % 2 : ℕ) / M) (fun l => (c (.inl l) % 2 : ℕ) / M) [] Λ₁
      (fun l => by
        have : ((c (.inr l) % 2 : ℕ) : ℝ) / M ≤ 1 := div_le_one_of_le₀ (Nat.cast_le.2 (by
          have := (Nat.two_pow_pos _).trans_le Λ₁
          omega)) M.cast_nonneg
        have : 0 ≤ ((c (.inr l) % 2 : ℕ) : ℝ) / M := by positivity
        exact abs_le.2 ⟨by linarith [ke i j l], by linarith [ke i j l]⟩) (by simp) v wed_100).2.1
    simp only [if_true, List.map_nil, List.prod_nil, one_div] at a
    rw [show cont_diff_at_smul_fderiv_apply _ _ _ (fun _ => 1) v = 0 from z, zero_div, zero_sub, norm_neg, norm_one] at a
    linarith
  obtain ⟨L, hL⟩ : ∃ L : (Fin g → ℤ) → invariant_forms_submodule g → ℂ, ∀ k v,
    ex ((fun j => (k j : ℂ)) ⬝ᵥ sym v *ᵥ (fun j => (k j : ℂ)) / 2) = L k v := ⟨_, fun _ _ => rfl⟩
  have h_loc_19327 : ∀ k v, L k v ≠ 0 := fun k v => hL k v ▸ number_field_prime_condition_16.ex_pow_succ_ne_zero _
  have e : ∀ i i' (l : List (Fin g)), l.length ≤ 2 → IsTerm (fun v => (o153732 g : ℝ) ^ (-16 : ℤ) * (l.map fun j =>
      (analytic_jet_coordinates v j j ^ 2)⁻¹).prod) fun v => EvenAutomorphicFunctionConditions M (eval_product_coeff_relation i + eval_product_coeff_relation i') 0 (fun u => (l.map fun j => u j - (eval_product_coeff_relation i + eval_product_coeff_relation i') j).prod) v /
        L (eval_product_coeff_relation i + eval_product_coeff_relation i') v - if l = [] then 1 else 0 := fun i i' l hl => by
    have a := eval_sum_smul_basis g _ (fun j => (eval_product_coeff_relation i + eval_product_coeff_relation i') j) 0 l Λ₁ (fun j => abs_le.2 ⟨by linarith [ke i i' j], by
      linarith [ke i i' j]⟩) hl
    generalize eval_product_coeff_relation i + eval_product_coeff_relation i' = k at a
    refine congr tm (mono tm a fun v _ => ?_) fun v _ => by simp [EvenAutomorphicFunctionConditions, ← hL, Pi.zero_def]
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right h_loc_22922 (List.prod_nonneg fun x hx => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      positivity)
  have e₀ := fun i i' => ((tm g _ 0 _ 0).2.2.1 (e i i' [] (by simp))).2.2.2 fun _ _ => (mul_one _).trans_le h_loc_16474
  simp only [if_true, add_sub_cancel, List.map_nil, List.prod_nil, mul_one] at e₀
  have padic_power_estimate : ∀ i i', IsTerm (fun _ => 4 * (o153732 g : ℝ) ^ (-16 : ℤ)) (eta_100 M (eval_product_coeff_relation i + eval_product_coeff_relation i')) := fun i i' =>
    congr tm (mono tm (mul tm (e₀ i i').2 (const tm (2 * Real.pi * I)⁻¹)) fun v _ => by
      have : ‖(2 * Real.pi * I : ℂ)⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_gt_three])
      have := mul_le_of_le_one_right (show 0 ≤ (o153732 g : ℝ) ^ (-16 : ℤ) by positivity) this
      simp only [Pi.mul_apply, Pi.ofNat_apply]
      linarith) fun v _ => by rw [eta_100, hL, div_eq_mul_inv (log _)]; rfl
  have z : eval_product_coeff_relation (none : Option (Fin g)) = 0 := rfl
  have ψ : ∀ p, IsTerm (fun _ => 16 * (o153732 g : ℝ) ^ (-16 : ℤ)) fun v : invariant_forms_submodule g => exists_bounded_degree_map M v p := fun p =>
    congr tm (mono tm (add tm (add tm (add tm (padic_power_estimate (some p.1.1) (some p.1.2)) (exi_106 (padic_power_estimate (some p.1.1) none)))
      (exi_106 (padic_power_estimate (some p.1.2) none))) (padic_power_estimate none none)) fun _ _ => by linarith) fun v _ => by
        simp only [exists_bounded_degree_map, z, add_zero, sub_eq_add_neg]
  have Ψ : InvolutionPreservingRepresentation (-15) 0 0 fun v : invariant_forms_submodule g => sym (exists_bounded_degree_map M v) := .con_101 tm (n := -16) N fun i j => by
    simp only [sym, of_apply, zpow_zero, mul_one]
    split_ifs <;> exact ψ _
  have ψ' : ∀ p, IsTerm (fun _ => 1 / (o153732 g : ℝ) ^ 4) fun v : invariant_forms_submodule g => exists_bounded_degree_map M v p := fun p => by
    simpa [sym, p.2, zpow_ofNat] using (Ψ.le tm : InvolutionPreservingRepresentation (-4) 0 0 _) p.1.1 p.1.2
  have D : InvolutionPreservingRepresentation (-15) 0 (-1) fun v : invariant_forms_submodule g => transpose_pair_matrix_mul_self M v - 1 := .con_101 tm (n := -16) (κ := 4) (by linarith) fun i j =>
    congr tm (mono tm (mul tm (e (some i) none [j] (by simp)) (e₀ (some i) none).1) fun v _ => by
      simp only [List.map, List.prod_cons, List.prod_nil, Pi.ofNat_apply, zpow_zero, _root_.zpow_neg_one]
      linarith) fun v wed_100 => by
      have a := (automorphic_norm_analytic exists_eq_of_mixed_moments hM (eval_product_coeff_relation (some i)) 0).sub' exists_eq_of_mixed_moments (mem_weight_submonoid_of_reduction exists_eq_of_mixed_moments wed_100) (bounded_correction_coordinate exists_eq_of_mixed_moments j) (exp_condition_const exists_eq_of_mixed_moments (eval_product_coeff_relation (some i) j))
      have b := (automorphic_norm_analytic exists_eq_of_mixed_moments hM (eval_product_coeff_relation (some i)) 0).coeff_mul_sub_extremes_mem (v := v) (eval_product_coeff_relation (some i) j) fun _ => 1
      have n := ne v wed_100 (some i) none 0
      have l := h_loc_19327 (eval_product_coeff_relation (some i)) v
      simp only [z, add_zero, List.map, List.prod_cons, List.prod_nil, mul_one, Pi.one_def] at b n ⊢
      rw [a, b, if_neg (by simp), Matrix.sub_apply, show (1 : WittCoordinateLift g) i j = eval_product_coeff_relation (some i) j by
        simp [eval_product_coeff_relation, one_apply, Pi.single_apply, eq_comm], transpose_pair_matrix_mul_self, of_apply, Pi.one_def]
      field
  have m : InvolutionPreservingRepresentation (-15) (-1) (-1) (local_number_field_estimate (g := g) M) := .con_101 tm (n := -16) (κ := 4) (by linarith) fun i j =>
    congr tm (mono tm (mul tm (e none none [i, j] (by simp)) (e₀ none none).1) fun v _ => by
      simp only [List.map, List.prod_cons, List.prod_nil, Pi.ofNat_apply, _root_.zpow_neg_one]
      linarith) fun v wed_100 => by
      have l := h_loc_19327 0 v
      simp only [z, add_zero, List.map, List.prod_cons, List.prod_nil, mul_one, Pi.zero_apply, Int.cast_zero, sub_zero]
      rw [if_neg (by simp), local_number_field_estimate, of_apply, adjoint_relation_of_local_coordinates, Pi.one_def]
      field
  obtain ⟨d, G⟩ := auxiliary_polynomial_bounds_pow tm D (H := fun v => (2 * Real.pi * I : ℂ) • local_number_field_estimate M v) (.con_101 tm (n := -15)
    (κ := 2 * ‖(2 * Real.pi * I : ℂ)‖) (by simp [abs_of_pos Real.pi_pos]; linarith [Real.pi_lt_four]) fun i j =>
      mono tm (mul tm (const tm _) (m i j)) fun _ _ => (mul_assoc _ _ _).ge) Ψ
  simp only [add_sub_cancel] at d G
  refine ⟨ψ', fun i j => congr tm (G i j) fun v _ => by rw [configuration_permutation_subgroup, show sym (v + _) = _ from invariant_form_coordinates_1.map_add _ _]; rfl,
    fun v wed_100 => ⟨ne v wed_100, d v wed_100, det_invariant_form_ne_zero wed_100 (d v wed_100) ψ', fun p => ?_⟩⟩
  have x : ∀ i i', EvenAutomorphicFunctionConditions M (eval_product_coeff_relation i + eval_product_coeff_relation i') 0 1 v = ex (eta_100 M (eval_product_coeff_relation i + eval_product_coeff_relation i') v) * L (eval_product_coeff_relation i + eval_product_coeff_relation i') v := fun i i' => by
    rw [eta_100, hL, ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log (div_ne_zero (ne v wed_100 _ _ _) (h_loc_19327 _ _)),
      div_mul_cancel₀ _ (h_loc_19327 _ _)]
  have x₁ := fun i => x i none
  have n := fun i => ne v wed_100 i none 0
  simp only [z, add_zero] at x₁ n
  have s : ∀ i : Fin g, (fun j => (eval_product_coeff_relation (some i) j : ℂ)) = Pi.single i 1 := fun i => funext fun j => by
    simp [eval_product_coeff_relation, Pi.single_apply]
  rw [eq_div_iff (mul_ne_zero (n _) (n _)), adjoint_relation_of_local_coordinates, ← z, x, x₁, x₁, x₁]
  simp only [← hL, ← number_field_prime_condition_16.determinant_product_equations_add, Pi.add_apply, Int.cast_add]
  rw [show (fun j => (eval_product_coeff_relation (some p.1.1) j : ℂ) + eval_product_coeff_relation (some p.1.2) j) = _ from congrArg₂ (· + ·) (s _) (s _), s, s, exists_bounded_degree_map,
    show v p = sym v p.1.1 p.1.2 by simp [sym, p.2]]
  refine congrArg _ ?_
  simp [z, mulVec_add, succ_above_approximation v p.1.1 p.1.2, ← Pi.zero_def]
  ring

end PolynomialMatrix_4.P
