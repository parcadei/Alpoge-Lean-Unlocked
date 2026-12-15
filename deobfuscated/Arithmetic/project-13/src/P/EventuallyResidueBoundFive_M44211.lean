module

public import P.ExistsBoundedIntegerKernelGenerators_M94061
public import P.WeightedLinearCombinationBound_M31534

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteIntegral
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]

section tensor_functional_bound_1
variable {P : Type}

def tensor_functional_bound_1 (F : MonotoneTensorFunctional P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ := F.val (is_term_eval_section T y) - is_algebraic_of_mem_adjoin_1 F ℓ G T y

variable {F : MonotoneTensorFunctional P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (hne_106 : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
include hℓ hG hne_106

theorem tensor_functional_bound_congr (h : rational_weight_compatibility S T) (hT : T ≠ 0) : tensor_functional_bound_1 F ℓ G S y = tensor_functional_bound_1 F ℓ G T y := by
  rw [tensor_functional_bound_1, tensor_functional_bound_1, F.congr h,
    le_antisymm (subspace_divisor_of_le hℓ hG hne_106 h.1 (ne_zero_of_weight_compatibility h hT)) (subspace_divisor_of_le hℓ hG hne_106 h.2 hT)]

theorem tensor_bound_le_product (hS : S ≠ 0) (hT : T ≠ 0) (hint : Integral T) :
    tensor_functional_bound_1 F ℓ G S y ≤ tensor_functional_bound_1 F ℓ G (exists_bounded_integer_kernel_generators S T) y := by
  rw [tensor_functional_bound_1, tensor_functional_bound_1, F.mul _ _ y hS hT]
  linarith [lift_bound_union_le hℓ hG hne_106 hS hT, quadratic_form_sub_le hℓ hG hne_106 hint hT]

theorem tensor_functional_comparison {ι : Type} [Fintype ι] [DecidableEq ι] {z : ι → WeightedFiniteSets V} {w : WeightedFiniteSets V}
    (hw : rational_weight_compatibility w.exists_ring_model_of_product_independence (family_comparison_of_pointwise fun i => (z i).exists_ring_model_of_product_independence)) (hS : S ≠ 0) (i : ι) :
    tensor_functional_bound_1 F ℓ G (exists_bounded_integer_kernel_generators S (z i).exists_ring_model_of_product_independence) y ≤ tensor_functional_bound_1 F ℓ G (exists_bounded_integer_kernel_generators S w.exists_ring_model_of_product_independence) y := by
  let r := family_comparison_of_pointwise fun k : {k // k ≠ i} => (z k).exists_ring_model_of_product_independence
  have hr : r ≠ 0 := product_form_ne_zero fun k => (z k).model_ne_zero_of_coeff_ne_zero
  have hsplit : rational_weight_compatibility (family_comparison_of_pointwise fun i => (z i).exists_ring_model_of_product_independence) (exists_bounded_integer_kernel_generators (z i).exists_ring_model_of_product_independence r) :=
    rational_weight_compatibility.finite_blowup_sequence_of_relation (fun _ => Equiv.piSplitAt i _) fun _ => Fintype.prod_eq_mul_prod_subtype_ne _ i
  have he : rational_weight_compatibility (exists_bounded_integer_kernel_generators (exists_bounded_integer_kernel_generators S (z i).exists_ring_model_of_product_independence) r) (exists_bounded_integer_kernel_generators S w.exists_ring_model_of_product_independence) := rational_weight_compatibility_trans (kernel_generators_assoc ..)
    (kernel_generator_comparison ⟨tensor_comparison.exists_root_reflection_matrix S, tensor_comparison.exists_root_reflection_matrix S⟩ (rational_weight_compatibility_symm (rational_weight_compatibility_trans hw hsplit)))
  rw [← tensor_functional_bound_congr hℓ hG hne_106 he (siegel_product_ne_zero hS w.model_ne_zero_of_coeff_ne_zero)]
  exact tensor_bound_le_product hℓ hG hne_106 (siegel_product_ne_zero hS (z i).model_ne_zero_of_coeff_ne_zero) hr (Integral.family_comparison_of_pointwise fun k => (z k).finite_monomial_family_bound)

end tensor_functional_bound_1

theorem section_evaluation_eq_value (F G : Flat) (z : WeightedFiniteSets V) (y : V → double_block_equiv) : F.val (is_term_eval_section z.exists_ring_model_of_product_independence y) = G.val (is_term_eval_section z.exists_ring_model_of_product_independence y) := by
  rw [WeightedFiniteSets.exists_ring_model_of_product_independence, F.family_comparison_of_pointwise _ fun _ => finite_assignment_bound _, G.family_comparison_of_pointwise _ fun _ => finite_assignment_bound _]
  refine sum_congr rfl fun i _ => ?_
  rw [F.eval_section_val, G.eval_section_val]
  rcases isEmpty_or_nonempty (z.S i) with hS | hS
  · rw [MonotoneTensorFunctional.g, MonotoneTensorFunctional.g, F.number_field_polynomial_of_local_data _ _ fun u => hS.elim u, G.number_field_polynomial_of_local_data _ _ fun u => hS.elim u]
  · rw [F.eval_eq_half_support_integral, G.eval_eq_half_support_integral]

private theorem le_of_eventually_nat_mul_le_add {a b c : ℝ} (h : ∀ᶠ n : ℕ in atTop, n * a ≤ n * b + c) : a ≤ b := by
  by_contra! hab
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (a - b)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 hab)
  obtain ⟨n, h1, h2⟩ := (h.and (hlim.eventually_gt_atTop c)).exists
  linarith

private theorem le_sqrt_of_quadratic_bound {D L c : ℝ} (h : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, (1 - κ) * (D - κ * L) ≤ c) : D ≤ c := by
  have hlim : Tendsto (fun κ : ℝ => (1 - κ) * (D - κ * L)) (𝓝[>] 0) (𝓝 ((1 - 0) * (D - 0 * L))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) 0)
  simpa using le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT one_pos) h)

private theorem eventually_residue_bound_five {x : ℝ} (hx : 0 ≤ x) :
    ∃ R : ℕ, 0 < R ∧ x ≤ Real.log R ∧ Real.log R ≤ x + Real.log 2 := by
  have h1 := Nat.le_ceil (Real.exp x)
  have h2 := (Nat.ceil_lt_add_one (Real.exp_pos x).le).le
  have hpos : (0 : ℝ) < ⌈Real.exp x⌉₊ := (Real.exp_pos x).trans_le h1
  refine ⟨⌈Real.exp x⌉₊, by exact_mod_cast hpos, (Real.le_log_iff_exp_le hpos).2 h1,
    (Real.log_le_iff_le_exp hpos).2 ?_⟩
  rw [Real.exp_add, Real.exp_log two_pos]
  linarith [Real.one_le_exp hx]

section oriented
variable {satisfies_polynomial_system_1 Wo : V → Type} [∀ v, Fintype (satisfies_polynomial_system_1 v)] [∀ v, Fintype (Wo v)] {O : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ}
  {y : V → double_block_equiv} {ord : V → ℕ} {h_loc_230 h j c G : ℝ}

private def pi_prod_equiv (n : ℕ) (v : V) : (Fin n → satisfies_polynomial_system_1 v) × (Fin n → Wo v) ≃ (Fin n → satisfies_polynomial_system_1 v × Wo v) :=
  (Equiv.arrowProdEquivProdArrow _ _ _).symm

omit [Fintype V] [DecidableEq V] [∀ v, Fintype (satisfies_polynomial_system_1 v)] [∀ v, Fintype (Wo v)] in
private theorem tensor_power_height_bound_apply (n : ℕ) (x) : tensor_power_height_bound n O x = exists_uniform_valuation_bound_of_is_algebraic n O fun v => pi_prod_equiv n v (x v) := rfl

private theorem valuation_tensor_power (F : MonotoneTensorFunctional double_block_equiv) (n : ℕ) : F.val (is_term_eval_section (tensor_power_height_bound n O) y) = n * F.val (is_term_eval_section O y) := by
  rw [F.congr (rational_weight_compatibility.finite_blowup_sequence_of_relation _ (tensor_power_height_bound_apply n)), F.pow]

private theorem tensor_power_functional_estimate {F : MonotoneTensorFunctional double_block_equiv} (h0 : O ≠ 0) (parameter_pos_1 : 0 < h_loc_230) (h_loc_3150 : WronskianValuationBounds O y (F.val (is_term_eval_section O y) - h_loc_230) c)
    {n : ℕ} (hn : 1 ≤ n) : WronskianValuationBounds (tensor_power_height_bound n O) y (F.val (is_term_eval_section (tensor_power_height_bound n O) y) - h_loc_230) (n * c) := by
  intro G hG
  refine differential_order_mono_2 _ (tensor_power_height_bound_apply n) ((h_loc_3150 G ?_).exists_uniform_valuation_bound_of_is_algebraic h0 n)
  rw [valuation_tensor_power, valuation_tensor_power] at hG
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_contra! hlt
  nlinarith

omit [DecidableEq V] in
private theorem finite_family_fin_fun (n : ℕ) : finite_family_weight (fun v => Fin n → Wo v) = n * finite_family_weight Wo := by
  simp [finite_family_weight, mul_sum]

variable (C : ClosedFlatFamily) [Nonempty V] (hO : Integral O) (h0 : O ≠ 0) (hh : rational_family_order_bound O ord h) (parameter_pos_1 : 0 < h_loc_230)
  (hj : 0 ≤ j) (h_loc_3150 : WronskianValuationBounds O y (C.F.val (is_term_eval_section O y) - h_loc_230) (finite_family_weight Wo - j)) (hG : Flat.half_support_integral y ≤ G) (hne_106 : 0 < G)
  {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
include hO h0 hh parameter_pos_1 hj h_loc_3150 hG hne_106 hS

private theorem weighted_log_sum_bound_3 {κ η : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1) (hη : Flat.half_support_integral y * Real.log 4 < κ * η) :
    ∀ᶠ n : ℕ in atTop, (1 - κ) * ∑ ℓ ∈ S, Real.log ℓ * (n * (tensor_functional_bound_1 C.F.toMonotoneTensorFunctional ℓ G O y - κ) - η) ≤
      n * (h + j) + Real.log 2 := by
  have hg : C.F.g y ≤ G := (C.F.eval_eq_half_support_integral y).trans_le hG
  have szp_100 := (eventually_all_finset S).2 fun ℓ hℓ => FiniteConfigurations.eventually_integral_polynomial_approximation (hS ℓ hℓ) hg hne_106 hO h0 hκ.1
  filter_upwards [szp_100, eventually_ge_atTop 1] with n hn hn1
  choose! b U hU h_loc_24305 hb com_102 using fun ℓ hℓ => hn ℓ hℓ η
  obtain ⟨R, hR, hei_109, height_linear_forms_le⟩ := eventually_residue_bound_five (mul_nonneg n.cast_nonneg hj)
  have he := rational_weight_compatibility.finite_blowup_sequence_of_relation _ (tensor_power_height_bound_apply (O := O) n)
  have core := closed_flat_wronskian_estimate C (he.1.finite_monomial_family_bound (hO.exists_uniform_valuation_bound_of_is_algebraic n)) (ne_zero_of_weight_compatibility he (siegel_pow_ne_zero h0 n)) y (hh.tensor_power_height_bound n) parameter_pos_1
    (tensor_power_functional_estimate h0 parameter_pos_1 h_loc_3150 hn1) hR ((finite_family_fin_fun n).trans_le (by linarith)) S hS
    (fun ℓ x => U ℓ fun v => pi_prod_equiv n v (x v)) b (η := η)
    (fun ℓ hℓ => ⟨fun _ => hU ℓ hℓ _, fun _ => h_loc_24305 ℓ hℓ _, fun eva_108 => ?_⟩) hκ hη
  · have hsum : ∑ ℓ ∈ S, Real.log ℓ * (n * (tensor_functional_bound_1 C.F.toMonotoneTensorFunctional ℓ G O y - κ) - η) ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ :=
      sum_le_sum fun ℓ hℓ => (mul_le_mul_of_nonneg_left (hb ℓ hℓ) (Real.log_natCast_nonneg ℓ)).trans_eq (mul_comm ..)
    linarith [mul_le_mul_of_nonneg_left hsum (sub_pos.2 hκ.2).le]
  · have hU' : rational_weight_compatibility (fun x => U ℓ fun v => pi_prod_equiv n v (x v)) (U ℓ) := rational_weight_compatibility.finite_blowup_sequence_of_relation _ fun _ => rfl
    rw [C.F.congr hU', valuation_tensor_power]
    exact com_102 ℓ hℓ (hU'.1.exists_residue_specialization.local_factor_congruence eva_108)

private theorem positive_support_estimate : ∑ ℓ ∈ S, Real.log ℓ * tensor_functional_bound_1 C.F.toMonotoneTensorFunctional ℓ G O y ≤ h + j := by
  refine le_sqrt_of_quadratic_bound (L := ∑ ℓ ∈ S, Real.log ℓ) fun κ hκ => ?_
  let η := (Flat.half_support_integral y * Real.log 4 + 1) / κ
  have hη : Flat.half_support_integral y * Real.log 4 < κ * η := by
    rw [mul_div_cancel₀ _ hκ.1.ne']
    exact lt_add_one _
  refine le_of_eventually_nat_mul_le_add (c := Real.log 2 + (1 - κ) * (η * ∑ ℓ ∈ S, Real.log ℓ))
    ((weighted_log_sum_bound_3 C hO h0 hh parameter_pos_1 hj h_loc_3150 hG hne_106 hS hκ hη).mono fun n hn => ?_)
  have hsum : ∑ ℓ ∈ S, Real.log ℓ * (n * (tensor_functional_bound_1 C.F.toMonotoneTensorFunctional ℓ G O y - κ) - η) =
      n * (∑ ℓ ∈ S, Real.log ℓ * tensor_functional_bound_1 C.F.toMonotoneTensorFunctional ℓ G O y - κ * ∑ ℓ ∈ S, Real.log ℓ) -
        η * ∑ ℓ ∈ S, Real.log ℓ := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun ℓ _ => by ring
  rw [hsum] at hn
  linarith

end oriented

theorem weighted_flat_condition.positive_support_estimate (C : ClosedFlatFamily) [Nonempty V] {T : (∀ v, X v) → ℚ} (hT : Integral T)
    (h0 : T ≠ 0) {y : V → double_block_equiv} {ord : V → ℕ} {h_loc_230 h j G : ℝ} (parameter_pos_1 : 0 < h_loc_230) (hj : 0 ≤ j) (hG : Flat.half_support_integral y ≤ G)
    (hne_106 : 0 < G) (exists_linear_derivation_matrix : weighted_flat_condition T y ord h j {F | C.F.val (is_term_eval_section T y) - h_loc_230 ≤ F.val (is_term_eval_section T y)})
    {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) : ∑ ℓ ∈ S, Real.log ℓ * tensor_functional_bound_1 C.F.toMonotoneTensorFunctional ℓ G T y ≤ h + j := by
  obtain ⟨satisfies_polynomial_system_1, Wo, _, _, O, he, hh, h_loc_3150⟩ := exists_linear_derivation_matrix
  have h_loc_6734 : WronskianValuationBounds O y (C.F.val (is_term_eval_section O y) - h_loc_230) (finite_family_weight Wo - j) := fun F hF =>
    h_loc_3150 F (by rwa [C.F.congr he, F.congr he] at hF)
  refine le_of_eq_of_le (sum_congr rfl fun ℓ hℓ => ?_)
    (FiniteIntegral.positive_support_estimate C (he.1.finite_monomial_family_bound hT) (ne_zero_of_weight_compatibility he h0) hh parameter_pos_1 hj h_loc_6734 hG hne_106 hS)
  rw [tensor_functional_bound_congr (hS ℓ hℓ) ((C.F.eval_eq_half_support_integral y).trans_le hG) hne_106 he h0]

end Ari_102.FiniteConfigurations.FiniteIntegral
