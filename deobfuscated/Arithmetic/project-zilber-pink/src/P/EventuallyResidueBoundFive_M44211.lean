module

public import P.ExistsBoundedIntegerKernelGenerators_M94061
public import P.WeightedLinearCombinationBound_M31534

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteIntegral
variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

section tensor_functional_bound_1
variable {P : Type}

def tensor_functional_bound_1 (F : MonotoneTensorFunctional P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  F.val (is_term_eval_section T y) - is_algebraic_of_mem_adjoin_1 F ℓ G T y

variable {F : MonotoneTensorFunctional P} {ℓ : ℕ} {G : ℝ} {y : V → P} (hℓ : ℓ.Prime) (hG : F.g y ≤ G) (hne_106 : 0 < G)
  {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
include hℓ hG hne_106

theorem tensor_functional_bound_congr (h : rational_weight_compatibility S T) (hT : T ≠ 0) : tensor_functional_bound_1 F ℓ G S y = tensor_functional_bound_1 F ℓ G T y := by
  have hS := ne_zero_of_weight_compatibility h hT
  rw [tensor_functional_bound_1, tensor_functional_bound_1, le_antisymm (F.mono _ _ y h.1.exists_residue_specialization hS) (F.mono _ _ y h.2.exists_residue_specialization hT),
    le_antisymm (subspace_divisor_of_le hℓ hG hne_106 h.1 hS) (subspace_divisor_of_le hℓ hG hne_106 h.2 hT)]

theorem tensor_bound_le_product (hS : S ≠ 0) (hT : T ≠ 0) (hint : Integral T) :
    tensor_functional_bound_1 F ℓ G S y ≤ tensor_functional_bound_1 F ℓ G (exists_bounded_integer_kernel_generators S T) y := by
  rw [tensor_functional_bound_1, tensor_functional_bound_1, F.mul S T y hS hT]
  linarith [lift_bound_union_le hℓ hG hne_106 hS hT, quadratic_form_sub_le hℓ hG hne_106 hint hT]

theorem tensor_functional_comparison {ι : Type} [Fintype ι] [DecidableEq ι] {z : ι → WeightedFiniteSets V} {w : WeightedFiniteSets V}
    (hw : rational_weight_compatibility w.exists_ring_model_of_product_independence (family_comparison_of_pointwise fun i => (z i).exists_ring_model_of_product_independence)) (hS : S ≠ 0) (i : ι) :
    tensor_functional_bound_1 F ℓ G (exists_bounded_integer_kernel_generators S (z i).exists_ring_model_of_product_independence) y ≤ tensor_functional_bound_1 F ℓ G (exists_bounded_integer_kernel_generators S w.exists_ring_model_of_product_independence) y := by
  have e : rational_weight_compatibility (family_comparison_of_pointwise fun j => (z j).exists_ring_model_of_product_independence)
      (exists_bounded_integer_kernel_generators (z i).exists_ring_model_of_product_independence (family_comparison_of_pointwise fun j : {j // j ≠ i} => (z j).exists_ring_model_of_product_independence)) :=
    rational_weight_compatibility.finite_blowup_sequence_of_relation (fun _ => Equiv.piSplitAt i _) fun x =>
      Fintype.prod_eq_mul_prod_subtype_ne (fun j => (z j).exists_ring_model_of_product_independence fun v => x v j) i
  have hi := siegel_product_ne_zero hS (z i).model_ne_zero_of_coeff_ne_zero
  have hR := product_form_ne_zero fun j : {j // j ≠ i} => (z j).model_ne_zero_of_coeff_ne_zero
  have E := rational_weight_compatibility_trans (kernel_generator_comparison ⟨tensor_comparison.exists_root_reflection_matrix S, tensor_comparison.exists_root_reflection_matrix S⟩ (rational_weight_compatibility_trans hw e))
    (rational_weight_compatibility_symm (kernel_generators_assoc S (z i).exists_ring_model_of_product_independence _))
  rw [tensor_functional_bound_congr hℓ hG hne_106 E (siegel_product_ne_zero hi hR)]
  exact tensor_bound_le_product hℓ hG hne_106 hi hR (Integral.family_comparison_of_pointwise fun _ => WeightedFiniteSets.finite_monomial_family_bound _)

end tensor_functional_bound_1

theorem section_evaluation_eq_value (F G : Flat) (z : WeightedFiniteSets V) (y : V → double_block_equiv) :
    F.val (is_term_eval_section z.exists_ring_model_of_product_independence y) = G.val (is_term_eval_section z.exists_ring_model_of_product_independence y) := by
  rw [WeightedFiniteSets.exists_ring_model_of_product_independence, F.family_comparison_of_pointwise _ (fun _ => finite_assignment_bound _), G.family_comparison_of_pointwise _ (fun _ => finite_assignment_bound _)]
  refine sum_congr rfl fun i _ => ?_
  rw [F.eval_section_val, G.eval_section_val]
  congr 1
  rcases isEmpty_or_nonempty {v // v ∈ z.S i} with h | h
  · simp only [MonotoneTensorFunctional.g, F.number_field_polynomial_of_local_data _ _ fun u => isEmptyElim u, G.number_field_polynomial_of_local_data _ _ fun u => isEmptyElim u]
  · rw [F.eval_eq_half_support_integral, G.eval_eq_half_support_integral]

private theorem le_of_eventually_nat_mul_le_add {a b c : ℝ} (h : ∀ᶠ n : ℕ in atTop, n * a ≤ n * b + c) :
    a ≤ b := by
  by_contra! hab
  obtain ⟨n, hn, hn'⟩ := (h.and (eventually_gt_atTop ⌈c / (a - b)⌉₊)).exists
  have h1 := (div_lt_iff₀ (sub_pos.2 hab)).1 (Nat.lt_of_ceil_lt hn')
  nlinarith

private theorem le_sqrt_of_quadratic_bound {D L c : ℝ}
    (h : ∀ κ ∈ Set.Ioo (0 : ℝ) 1, (1 - κ) * (D - κ * L) ≤ c) : D ≤ c :=
  le_of_tendsto
    (((by fun_prop : Continuous fun κ : ℝ => (1 - κ) * (D - κ * L)).tendsto' 0 D
      (by simp)).mono_left nhdsWithin_le_nhds)
    (by filter_upwards [Ioo_mem_nhdsGT one_pos] with κ hκ using h κ hκ)

private theorem eventually_residue_bound_five {x : ℝ} (hx : 0 ≤ x) :
    ∃ R : ℕ, 0 < R ∧ x ≤ Real.log R ∧ Real.log R ≤ x + Real.log 2 := by
  have hR := Nat.ceil_pos.2 (Real.exp_pos x)
  have hR' : (0 : ℝ) < _ := Nat.cast_pos.2 hR
  refine ⟨_, hR, (Real.le_log_iff_exp_le hR').2 (Nat.le_ceil _), (Real.log_le_iff_le_exp hR').2 ?_⟩
  rw [Real.exp_add, Real.exp_log two_pos]
  linarith [Nat.ceil_lt_add_one (Real.exp_pos x).le, Real.one_le_exp hx]

section oriented
variable {satisfies_polynomial_system_1 Wo : V → Type} [∀ v, Fintype (satisfies_polynomial_system_1 v)] [∀ v, Fintype (Wo v)]
  {O : (∀ v, satisfies_polynomial_system_1 v × Wo v) → ℚ} {y : V → double_block_equiv} {ord : V → ℕ} {h_loc_230 h j c G : ℝ}

private theorem tensor_weight_compatible (n : ℕ) : rational_weight_compatibility (tensor_power_height_bound n O) (exists_uniform_valuation_bound_of_is_algebraic n O) :=
  rational_weight_compatibility.finite_blowup_sequence_of_relation (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) fun _ => rfl

private theorem valuation_tensor_power (h0 : O ≠ 0) (F : MonotoneTensorFunctional double_block_equiv) (n : ℕ) :
    F.val (is_term_eval_section (tensor_power_height_bound n O) y) = n * F.val (is_term_eval_section O y) := by
  have hp := siegel_pow_ne_zero h0 n
  rw [← F.pow]
  exact le_antisymm (F.mono _ _ y (tensor_weight_compatible n).1.exists_residue_specialization (ne_zero_of_weight_compatibility (tensor_weight_compatible n) hp))
    (F.mono _ _ y (tensor_weight_compatible n).2.exists_residue_specialization hp)

private theorem tensor_power_functional_estimate {F : MonotoneTensorFunctional double_block_equiv} (h0 : O ≠ 0) (parameter_pos_1 : 0 < h_loc_230)
    (h_loc_3150 : WronskianValuationBounds O y (F.val (is_term_eval_section O y) - h_loc_230) c) {n : ℕ} (hn : 1 ≤ n) :
    WronskianValuationBounds (tensor_power_height_bound n O) y (F.val (is_term_eval_section (tensor_power_height_bound n O) y) - h_loc_230) (n * c) := by
  intro G' hG'
  rw [valuation_tensor_power h0, valuation_tensor_power h0] at hG'
  have h2 : F.val (is_term_eval_section O y) - h_loc_230 ≤ G'.val (is_term_eval_section O y) := by
    nlinarith [(Nat.one_le_cast.2 hn : (1 : ℝ) ≤ n)]
  exact differential_order_mono_2 (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) (fun _ => rfl)
    (differential_order_condition.exists_uniform_valuation_bound_of_is_algebraic h0 (h_loc_3150 G' h2) n)

variable (C : ClosedFlatFamily) [Nonempty V] (hO : Integral O) (h0 : O ≠ 0) (hh : rational_family_order_bound O ord h)
  (parameter_pos_1 : 0 < h_loc_230) (hj : 0 ≤ j) (h_loc_3150 : WronskianValuationBounds O y (C.F.val (is_term_eval_section O y) - h_loc_230) (finite_family_weight Wo - j))
  (hG : Flat.half_support_integral y ≤ G) (hne_106 : 0 < G) {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime)
include hO h0 hh parameter_pos_1 hj h_loc_3150 hG hne_106 hS

private theorem weighted_log_sum_bound_3 {κ η : ℝ} (hκ : κ ∈ Set.Ioo (0 : ℝ) 1)
    (hη : Flat.half_support_integral y * Real.log 4 < κ * η) :
    ∀ᶠ n : ℕ in atTop, n * ((1 - κ) * ((∑ ℓ ∈ S, Real.log ℓ * tensor_functional_bound_1 C.F.toMonotoneTensorFunctional ℓ G O y) -
      κ * ∑ ℓ ∈ S, Real.log ℓ)) ≤
      n * (h + j) + (Real.log 2 + (1 - κ) * η * ∑ ℓ ∈ S, Real.log ℓ) := by
  filter_upwards [(eventually_all_finset S).2 fun ℓ hℓ => eventually_integral_polynomial_approximation (F := C.F.toMonotoneTensorFunctional)
    (hS ℓ hℓ) ((C.F.eval_eq_half_support_integral y).le.trans hG) hne_106 hO h0 hκ.1, eventually_ge_atTop 1]
    with n hn hn1
  choose! b U hU using fun ℓ hℓ => hn ℓ hℓ η
  have log_104 : ∀ ℓ, rational_weight_compatibility (fun x : ∀ v, (Fin n → satisfies_polynomial_system_1 v) × (Fin n → Wo v) =>
      U ℓ fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm (x v)) (U ℓ) := fun ℓ =>
    rational_weight_compatibility.finite_blowup_sequence_of_relation (fun _ => (Equiv.arrowProdEquivProdArrow _ _ _).symm) fun _ => rfl
  obtain ⟨R, hR, hR1, h_le_389⟩ := eventually_residue_bound_five (mul_nonneg n.cast_nonneg hj)
  have hc : ∑ v, Real.log (Fintype.card (Fin n → Wo v)) = n * finite_family_weight Wo := by
    simp [finite_family_weight, Fintype.card_fun, Real.log_pow, Finset.mul_sum]
  have key := closed_flat_wronskian_estimate C (T := tensor_power_height_bound n O) (fun x => hO.exists_uniform_valuation_bound_of_is_algebraic n _)
    (ne_zero_of_weight_compatibility (tensor_weight_compatible n) (siegel_pow_ne_zero h0 n)) y (hh.tensor_power_height_bound n) parameter_pos_1 (tensor_power_functional_estimate h0 parameter_pos_1 h_loc_3150 hn1) hR
    (by rw [hc]; linarith) S hS
    (fun ℓ x => U ℓ fun v => (Equiv.arrowProdEquivProdArrow _ _ _).symm (x v)) b
    (fun ℓ hℓ => ⟨fun x => (hU ℓ hℓ).1 _, fun x => (hU ℓ hℓ).2.1 _, fun eva_108 =>
      (C.F.mono _ _ y (log_104 ℓ).1.exists_residue_specialization eva_108).trans
        (((hU ℓ hℓ).2.2.2 ((log_104 ℓ).1.exists_residue_specialization.local_factor_congruence eva_108)).trans_eq (by rw [valuation_tensor_power h0]))⟩) hκ hη
  have hsum : n * (∑ ℓ ∈ S, Real.log ℓ * tensor_functional_bound_1 C.F.toMonotoneTensorFunctional ℓ G O y) -
      n * κ * (∑ ℓ ∈ S, Real.log ℓ) - η * ∑ ℓ ∈ S, Real.log ℓ ≤ ∑ ℓ ∈ S, b ℓ * Real.log ℓ := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_le_sum fun ℓ hℓ => by
      rw [tensor_functional_bound_1]
      nlinarith [mul_le_mul_of_nonneg_left (hU ℓ hℓ).2.2.1 (Real.log_natCast_nonneg ℓ)]
  nlinarith [mul_le_mul_of_nonneg_left hsum (sub_nonneg.2 hκ.2.le)]

private theorem sum_log_tensor_bound : ∑ ℓ ∈ S, Real.log ℓ * tensor_functional_bound_1 C.F.toMonotoneTensorFunctional ℓ G O y ≤ h + j :=
  le_sqrt_of_quadratic_bound (L := ∑ ℓ ∈ S, Real.log ℓ) fun κ hκ => le_of_eventually_nat_mul_le_add <|
    weighted_log_sum_bound_3 C hO h0 hh parameter_pos_1 hj h_loc_3150 hG hne_106 hS hκ (η := (Flat.half_support_integral y * Real.log 4 + 1) / κ)
      (by rw [mul_div_cancel₀ _ hκ.1.ne']; linarith)

end oriented

theorem weighted_flat_condition.positive_support_estimate (C : ClosedFlatFamily) [Nonempty V] {T : (∀ v, X v) → ℚ}
    (hT : Integral T) (h0 : T ≠ 0) {y : V → double_block_equiv} {ord : V → ℕ} {h_loc_230 h j G : ℝ} (parameter_pos_1 : 0 < h_loc_230)
    (hj : 0 ≤ j) (hG : Flat.half_support_integral y ≤ G) (hne_106 : 0 < G)
    (exists_linear_derivation_matrix : weighted_flat_condition T y ord h j {F | C.F.val (is_term_eval_section T y) - h_loc_230 ≤ F.val (is_term_eval_section T y)})
    {S : Finset ℕ} (hS : ∀ ℓ ∈ S, ℓ.Prime) :
    ∑ ℓ ∈ S, Real.log ℓ * tensor_functional_bound_1 C.F.toMonotoneTensorFunctional ℓ G T y ≤ h + j := by
  obtain ⟨satisfies_polynomial_system_1, Wo, _, _, O, h_loc_22810, hh, h_loc_3150⟩ := exists_linear_derivation_matrix
  have h_loc_3051 := ne_zero_of_weight_compatibility h_loc_22810 h0
  have com_102 : ∀ F' : Flat, F'.val (is_term_eval_section O y) = F'.val (is_term_eval_section T y) := fun F' =>
    le_antisymm (F'.mono _ _ y h_loc_22810.1.exists_residue_specialization h_loc_3051) (F'.mono _ _ y h_loc_22810.2.exists_residue_specialization h0)
  rw [← sum_congr rfl fun (ℓ : ℕ) hℓ => congrArg (Real.log ℓ * ·)
    (tensor_functional_bound_congr (hS ℓ hℓ) ((C.F.eval_eq_half_support_integral y).le.trans hG) hne_106 h_loc_22810 h0)]
  exact sum_log_tensor_bound C (h_loc_22810.1.finite_monomial_family_bound hT) h_loc_3051 hh parameter_pos_1 hj
    (fun G' hG' => h_loc_3150 G' (by simpa only [com_102, Set.mem_setOf_eq] using hG')) hG hne_106 hS

end Ari_102.FiniteConfigurations.FiniteIntegral
