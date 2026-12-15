import P.WeightedIrreducibilityBounds_M28496

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.bounded_affine_hypersurface_realization
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : coefficient_family_condition_1 r} {s : Finset (coefficient_family_condition_1 r)} {col I : Finset (Fin r)} {i : Fin r}

theorem pow_le_pow_of_exponent_bound {a b : ℤ} (h : Even (a - b)) : (-1 : ℂ) ^ a = (-1) ^ b := by
  rw [← sub_add_cancel a b, zpow_add₀ (by norm_num), h.neg_one_zpow, one_mul]
theorem power_growth_estimate_of_le_pow (a : ℤ) : (-1 : ℂ) ^ a * (-1) ^ a = 1 := by rw [← mul_zpow]; simp
variable (A col) in
def map_polynomial_family_comp (v u : coefficient_family_condition_1 r) : ℂ := (-1) ^ ∑ i ∈ col, v i * (A *ᵥ u) i
theorem eighth_power_relation_estimate : map_polynomial_family_comp A col v u * map_polynomial_family_comp A col v u = 1 := power_growth_estimate_of_le_pow _
theorem theta_character_add : exists_combined_theta_data A ϖ col (u + v) m = exists_combined_theta_data A ϖ col u m * exists_combined_theta_data A ϖ col v m := by
  simp only [exists_combined_theta_data, Pi.add_apply, add_mul, sum_add_distrib, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
theorem ArithmeticProjectorData.exi_106 (h : ArithmeticProjectorData A I v) : ArithmeticProjectorData A I (-v) := ⟨by simpa [mulVec_neg] using h.1, fun i a => by simp [h.2 i a]⟩
theorem ArithmeticProjectorData.mono {I' : Finset (Fin r)} (h : ArithmeticProjectorData A I v) (l : I ⊆ I') : ArithmeticProjectorData A I' v := ⟨h.1, fun i a => h.2 i fun b => a (l b)⟩
theorem ArithmeticProjectorData.ex (h : ArithmeticProjectorData A I v) : ∃ i ∈ I, 0 < v i * (A *ᵥ v) i := by
  obtain ⟨i, -, p⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => 0) (g := fun i => v i * (A *ᵥ v) i)
    (by rw [sum_const_zero]; exact two_pos.trans_eq h.1.symm)
  exact ⟨i, by_contra fun n => by simp [h.2 i n] at p, p⟩
theorem ArithmeticProjectorData.sum_109 (h : ArithmeticProjectorData A I v) : sum_109 I v = 0 := sum_eq_zero fun i a => h.2 i (mem_compl.1 a)
theorem sum_compl_coordinates_add : sum_109 I (u + v) = sum_109 I u + sum_109 I v := sum_add_distrib
theorem variable_mem_neg_weight (h : ArithmeticProjectorData A I v) : complex_vector_action A ϖ s col v ∈ local_number_field_estimate A ϖ s col I := Submodule.subset_span (.inl ⟨v, h, rfl⟩)
variable (A ϖ s) in
def invariant_form_coordinates (v : coefficient_family_condition_1 r) : InvolutionPreservingRepresentation s := coefficient_bound_of_algebraic_independence fun p => v ⬝ᵥ wt A ϖ p
theorem basis_action_eq_diagonal : invariant_form_coordinates A ϖ s (Pi.single i 1) = diagonal fun p : s => (wt A ϖ p i : ℂ) := by simp [invariant_form_coordinates, coefficient_bound_of_algebraic_independence]
theorem coordinates_mem_of_support (h : ∀ i ∉ I, v i = 0) : invariant_form_coordinates A ϖ s v ∈ local_number_field_estimate A ϖ s col I := by
  rw [show invariant_form_coordinates A ϖ s v = ∑ i, (v i : ℂ) • diagonal fun p : s => (wt A ϖ p i : ℂ) from Matrix.ext fun p q => by
    by_cases e : p = q <;> simp [invariant_form_coordinates, coefficient_bound_of_algebraic_independence, e, dotProduct, Matrix.sum_apply]]
  refine sum_mem fun i _ => ?_
  by_cases a : i ∈ I
  exacts [Submodule.smul_mem _ _ (Submodule.subset_span (.inr ⟨i, a, rfl⟩)), by simp [h i a]]
theorem coordinate_span_le {P : Submodule ℂ (InvolutionPreservingRepresentation s)} (a : ∀ v, ArithmeticProjectorData A I v → complex_vector_action A ϖ s col v ∈ P) (b : ∀ i ∈ I, invariant_form_coordinates A ϖ s (Pi.single i 1) ∈ P) :
    local_number_field_estimate A ϖ s col I ≤ P := Submodule.span_le.2 (by
  rintro _ (⟨v, h, rfl⟩ | ⟨i, h, rfl⟩)
  exacts [a v h, Set.mem_of_eq_of_mem basis_action_eq_diagonal.symm (b i h)])
theorem deriv_coordinate_ratio {d d' : s → ℂ} (h : ∀ p q : s, q.1 = p.1 + v → d p = d' q) :
    diagonal d * complex_vector_action A ϖ s col v = complex_vector_action A ϖ s col v * diagonal d' := Matrix.ext fun p q => by
  simp only [diagonal_mul, mul_diagonal, complex_vector_action, of_apply]
  split_ifs with e
  exacts [h p q e ▸ mul_comm _ _, by simp]
theorem diagonal_commutator_eq_smul {d : s → ℤ} {c : ℤ} (h : ∀ p q : s, q.1 = p.1 + v → d p = d q + c) :
    coefficient_bound_of_algebraic_independence d * complex_vector_action A ϖ s col v - complex_vector_action A ϖ s col v * coefficient_bound_of_algebraic_independence d = (c : ℂ) • complex_vector_action A ϖ s col v := by
  rw [coefficient_bound_of_algebraic_independence, deriv_coordinate_ratio (d' := fun q => d q + c) fun p q e => by rw [h p q e, Int.cast_add], ← mul_sub, diagonal_sub]
  simp [← smul_eq_mul_diagonal]

namespace PositiveCartanMatrix
variable (w : PositiveCartanMatrix A ϖ s col)
include w
theorem homogeneous_eval_ne_zero_and_place (v : coefficient_family_condition_1 r) : v ᵥ* A = A *ᵥ v := by rw [← mulVec_transpose, w.sym]
theorem bounded_polynomial_projection (u v : coefficient_family_condition_1 r) : u ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ u := by rw [dotProduct_mulVec, w.homogeneous_eval_ne_zero_and_place, dotProduct_comm]
theorem weight_add (m v : coefficient_family_condition_1 r) : wt A ϖ (m + v) = wt A ϖ m - A *ᵥ v := by rw [wt, wt, add_vecMul, w.homogeneous_eval_ne_zero_and_place v, sub_sub]
theorem differential_anticommutes_with_action (v : coefficient_family_condition_1 r) (i : Fin r) (c : ℤ) : v ⬝ᵥ A *ᵥ Pi.single i c = c * (A *ᵥ v) i := by rw [w.bounded_polynomial_projection, single_dotProduct]
theorem aeval_option_map_of_fixed (i : Fin r) (c : ℤ) : (A *ᵥ Pi.single i c) i = 2 * c := by simp [w.two]
theorem sq_le_sum_norm_pow_sq (u v : coefficient_family_condition_1 r) : (u + v) ⬝ᵥ A *ᵥ (u + v) = u ⬝ᵥ A *ᵥ u + 2 * (u ⬝ᵥ A *ᵥ v) + v ⬝ᵥ A *ᵥ v := by
  rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, w.bounded_polynomial_projection v u]; ring
theorem projector_data_add_single (a : i ∈ I) {c : ℤ} (h : ∀ i ∉ I, v i = 0) (n : v ⬝ᵥ A *ᵥ v + 2 * (c * (A *ᵥ v) i) + c * (2 * c) = 2) :
    ArithmeticProjectorData A I (v + Pi.single i c) := ⟨by rwa [w.sq_le_sum_norm_pow_sq, w.differential_anticommutes_with_action, w.differential_anticommutes_with_action, w.aeval_option_map_of_fixed], fun j b => by simp [h j b, ne_of_mem_of_not_mem a b]⟩
theorem projector_single_of_mem (a : i ∈ I) : ArithmeticProjectorData A I (Pi.single i 1) := by simpa using w.projector_data_add_single (v := 0) (c := 1) a (by simp) (by simp)
theorem algebraic_independent_of_adjoin_eq_top {P : coefficient_family_condition_1 r → Prop} (z : P 0) (h : ∀ m ∈ s, ∀ i, wt A ϖ m i = 1 → P m → P (m + Pi.single i 1)) : ∀ m ∈ s, P m := by
  classical
  by_contra! n
  obtain ⟨m, a, b⟩ := exists_min_image {m ∈ s | ¬ P m} (fun m => ∑ i, m i) (n.imp fun m => mem_filter.2)
  obtain ⟨a, c⟩ := mem_filter.1 a
  obtain ⟨i, e⟩ := w.exi_145 m a fun e => c (e ▸ z)
  have k := e ▸ w.cusp_norm_bounds m a i
  have := b _ (mem_filter.2 ⟨k, fun q => c (by
    simpa [add_assoc, ← Pi.single_add] using h _ k i (by rw [w.weight_add, Pi.sub_apply, w.aeval_option_map_of_fixed, e]; rfl) q)⟩)
  simp [sum_add_distrib] at this
theorem evaluation_of_pole_order_neg_one (a : m ∈ s) (b : m + v ∈ s) : 2 * (v ⬝ᵥ wt A ϖ m) = v ⬝ᵥ A *ᵥ v := by
  have k := w.algebraic_independent_of_adjoin_eq_top (P := fun m => 2 * (m ⬝ᵥ ϖ) = m ⬝ᵥ A *ᵥ m) (by simp) fun m _ i e q => by
    rw [wt, w.homogeneous_eval_ne_zero_and_place, Pi.sub_apply] at e
    rw [w.sq_le_sum_norm_pow_sq, w.differential_anticommutes_with_action, w.differential_anticommutes_with_action, w.aeval_option_map_of_fixed, add_dotProduct, single_dotProduct]
    omega
  have := k _ b
  rw [w.sq_le_sum_norm_pow_sq, add_dotProduct, w.bounded_polynomial_projection m v] at this
  rw [wt, w.homogeneous_eval_ne_zero_and_place, dotProduct_sub]
  linarith [k _ a]
theorem arithmetic_projector_induction {P : coefficient_family_condition_1 r → Prop} (z : ∀ i ∈ I, ∀ c, c = 1 ∨ c = -1 → P (Pi.single i c)) (h : ∀ i ∈ I, ∀ c, c = 1 ∨ c = -1 →
    ∀ v, ArithmeticProjectorData A I v → c * (A *ᵥ v) i = -1 → P v → P (v + Pi.single i c)) (a : ArithmeticProjectorData A I v) : P v := by
  induction e : ∑ i, (v i).natAbs using Nat.strong_induction_on generalizing v with | _ n ih => ?_
  obtain ⟨i, b, p⟩ := a.ex
  obtain ⟨c, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ : ∃ c : ℤ, (c = 1 ∨ c = -1) ∧ 0 < c * (A *ᵥ v) i ∧ (v i + -c).natAbs < (v i).natAbs := by
    rcases mul_pos_iff.1 p with p | p
    exacts [⟨1, .inl rfl, by omega, by omega⟩, ⟨-1, .inr rfl, by omega, by omega⟩]
  have k : v = v + Pi.single i (-c) + Pi.single i c := by simp [add_assoc, ← Pi.single_add]
  rw [k]
  by_cases q : v + Pi.single i (-c) = 0
  · rw [q, zero_add]; exact z i b c c1
  have := w.pos _ q
  rw [w.sq_le_sum_norm_pow_sq, w.differential_anticommutes_with_action, w.differential_anticommutes_with_action, w.aeval_option_map_of_fixed, a.1] at this
  have t := w.projector_data_add_single (c := -c) b a.2 (by rw [a.1]; rcases c1 with rfl | rfl <;> omega)
  refine h i b c c1 _ t ?_ (ih _ (e ▸ sum_lt_sum (fun j _ => ?_) ⟨i, mem_univ i, by simpa using curve_point_vanishing_of_fiber_hypotheses⟩) t rfl)
  · rw [mulVec_add, Pi.add_apply, w.aeval_option_map_of_fixed]
    rcases c1 with rfl | rfl <;> omega
  · by_cases q : j = i
    exacts [by simpa [q] using curve_point_vanishing_of_fiber_hypotheses.le, by simp [q]]
theorem exists_alg_hom_of_relations (h : ArithmeticProjectorData A I v) : ∀ m ∈ s, v ⬝ᵥ wt A ϖ m ≤ 1 ∧ (v ⬝ᵥ wt A ϖ m = 1 → m + v ∈ s) := by
  have z : ∀ i c, c = 1 ∨ c = -1 → ∀ m ∈ s, c * wt A ϖ m i ≤ 1 ∧ (c * wt A ϖ m i = 1 → m + Pi.single i c ∈ s) := fun i c a m b => by
    have := abs_le.1 (w.norm_sq_mul_pow_le_sum_of_squares m b i)
    exact ⟨by rcases a with rfl | rfl <;> omega, fun e => (by rcases a with rfl | rfl <;> omega : wt A ϖ m i = c) ▸ w.cusp_norm_bounds m b i⟩
  refine w.arithmetic_projector_induction (P := fun v => ∀ m ∈ s, v ⬝ᵥ wt A ϖ m ≤ 1 ∧ (v ⬝ᵥ wt A ϖ m = 1 → m + v ∈ s))
    (fun i _ c a => by simpa only [single_dotProduct] using z i c a) (fun i _ c a v _ e ih m b => ?_) h
  rw [add_dotProduct, single_dotProduct]
  have k := ih m b
  rcases (z i c a m b).1.eq_or_lt with q | q
  · have := ih _ ((z i c a m b).2 q)
    rw [w.weight_add, dotProduct_sub, w.differential_anticommutes_with_action, add_right_comm, add_assoc] at this
    exact ⟨by omega, fun t => this.2 (by omega)⟩
  · exact ⟨by omega, fun t => add_assoc m _ _ ▸ (z i c a _ (k.2 (by omega))).2 (by rw [w.weight_add, Pi.sub_apply, mul_sub]; omega)⟩
theorem up (h : ArithmeticProjectorData A I v) (a : m ∈ s) : (m + v ∈ s ↔ v ⬝ᵥ wt A ϖ m = 1) ∧ -1 ≤ v ⬝ᵥ wt A ϖ m ∧ v ⬝ᵥ wt A ϖ m ≤ 1 :=
  ⟨⟨fun b => by have := w.evaluation_of_pole_order_neg_one a b; rw [h.1] at this; omega, (w.exists_alg_hom_of_relations h m a).2⟩,
    by have := (w.exists_alg_hom_of_relations h.exi_106 m a).1; rw [neg_dotProduct] at this; omega, (w.exists_alg_hom_of_relations h m a).1⟩
theorem theta_data_image : exists_combined_theta_data A ϖ col v (m + u) = exists_combined_theta_data A ϖ col v m * map_polynomial_family_comp A col v u := by
  rw [exists_combined_theta_data, exists_combined_theta_data, map_polynomial_family_comp, ← zpow_add₀ (by norm_num)]
  exact pow_le_pow_of_exponent_bound ⟨-∑ i ∈ col, v i * (A *ᵥ u) i, by simp only [w.weight_add, Pi.sub_apply, mul_sub, sum_sub_distrib]; ring⟩
theorem swap_pairing_sign : map_polynomial_family_comp A col u v = (-1) ^ (u ⬝ᵥ A *ᵥ v) * map_polynomial_family_comp A col v u := by
  rw [map_polynomial_family_comp, map_polynomial_family_comp, ← zpow_add₀ (by norm_num)]
  refine pow_le_pow_of_exponent_bound ((congrArg Even (?_ : _ = ∑ i, ∑ j, u i * (A i j * v j) * ((if i ∈ col then 1 else 0) -
    (1 + if j ∈ col then 1 else 0)))).mpr (even_sum _ fun i _ => even_sum _ fun j _ => ?_))
  · simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_ite, mul_one, mul_zero, mulVec, dotProduct, mul_sum,
      sum_ite_irrel, sum_const_zero, sum_ite_mem, univ_inter]
    congr 2
    exact sum_comm.trans (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [← congrFun₂ w.sym j i, transpose_apply]; ring)
  by_cases e : i = j
  · rw [e, w.two]
    exact ((even_two.mul_right _).mul_left _).mul_right _
  by_cases z : A i j = 0
  · simp [z]
  · refine Even.mul_left ?_ _
    simp only [w.col i j e z]
    by_cases q : j ∈ col <;> simp [q]
theorem vector_action_mul_apply (p q : s) : (complex_vector_action A ϖ s col u * complex_vector_action A ϖ s col v) p q =
    if p.1 + u ∈ s then map_polynomial_family_comp A col v u * complex_vector_action A ϖ s col (u + v) p q else 0 := by
  rw [mul_apply]
  split_ifs with a
  · rw [sum_eq_single ⟨_, a⟩ (fun k _ n => by simp [complex_vector_action, mt Subtype.ext n]) (by simp)]
    simp only [complex_vector_action, of_apply, if_true, add_assoc, w.theta_data_image, theta_character_add]
    split_ifs <;> ring
  · exact sum_eq_zero fun k _ => by simp [complex_vector_action, ne_of_mem_of_not_mem k.2 a]
theorem exists_integral_commutator_expansion (a : ArithmeticProjectorData A I u) (b : ArithmeticProjectorData A I v) (c : -1 ≤ u ⬝ᵥ A *ᵥ v) : complex_vector_action A ϖ s col u * complex_vector_action A ϖ s col v - complex_vector_action A ϖ s col v * complex_vector_action A ϖ s col u =
    (if u ⬝ᵥ A *ᵥ v = -1 then map_polynomial_family_comp A col v u else 0) • complex_vector_action A ϖ s col (u + v) := Matrix.ext fun p q => by
  by_cases e : q.1 = p.1 + (u + v)
  · have := w.evaluation_of_pole_order_neg_one p.2 (e ▸ q.2)
    obtain ⟨a1, a2, a3⟩ := w.up a p.2
    obtain ⟨evr_100, blm_100, def_100⟩ := w.up b p.2
    rw [w.sq_le_sum_norm_pow_sq, a.1, b.1, add_dotProduct] at this
    simp only [Matrix.sub_apply, w.vector_action_mul_apply, a1, evr_100, add_comm v u, w.swap_pairing_sign (u := u) (v := v), Matrix.smul_apply, smul_eq_mul]
    obtain h | h : u ⬝ᵥ A *ᵥ v = -1 ∨ u ⬝ᵥ A *ᵥ v = 0 := by omega
    all_goals simp only [h]; split_ifs <;> first | omega | contradiction | simp
  · simp only [Matrix.sub_apply, w.vector_action_mul_apply, add_comm v u]
    simp [complex_vector_action, e]
theorem IntegralMatrixLift : (complex_vector_action A ϖ s col v)ᵀ = map_polynomial_family_comp A col (-v) v • complex_vector_action A ϖ s col (-v) := Matrix.ext fun p q => by
  simp only [complex_vector_action, transpose_apply, of_apply, Matrix.smul_apply, smul_eq_mul, eq_add_neg_iff_add_eq, eq_comm (a := p.1)]
  split_ifs with e
  · rw [← e, w.theta_data_image, mul_left_comm, eighth_power_relation_estimate, mul_one]
    exact pow_le_pow_of_exponent_bound ⟨_, by simp only [Pi.neg_apply, neg_mul, sum_neg_distrib, sub_neg_eq_add]; rfl⟩
  · simp
theorem action_transpose_projectors (h : ArithmeticProjectorData A I v) : complex_vector_action A ϖ s col v * (complex_vector_action A ϖ s col v)ᵀ = weighted_derivative_sequence {p | v ⬝ᵥ wt A ϖ p.1 = 1} ∧
    (complex_vector_action A ϖ s col v)ᵀ * complex_vector_action A ϖ s col v = weighted_derivative_sequence {p | v ⬝ᵥ wt A ϖ p.1 = -1} ∧ complex_vector_action A ϖ s col v * complex_vector_action A ϖ s col v = 0 := by
  have z : complex_vector_action A ϖ s col 0 = 1 := Matrix.ext fun p q => by simp [complex_vector_action, exists_combined_theta_data, one_apply, eq_comm]
  have k : map_polynomial_family_comp A col v (-v) = map_polynomial_family_comp A col (-v) v := by simp [map_polynomial_family_comp, mulVec_neg]
  refine ⟨Matrix.ext fun p q => ?_, Matrix.ext fun p q => ?_, Matrix.ext fun p q => ?_⟩
  · by_cases e : p = q <;> simp [w.IntegralMatrixLift, w.vector_action_mul_apply, z, (w.up h q.2).1, weighted_derivative_sequence, e, eighth_power_relation_estimate]
  · by_cases e : p = q <;> simp [w.IntegralMatrixLift, w.vector_action_mul_apply, z, (w.up h.exi_106 q.2).1, weighted_derivative_sequence, e, eighth_power_relation_estimate, k, neg_eq_iff_eq_neg]
  · have : q.1 ≠ p.1 + (v + v) := fun e => by
      have := w.evaluation_of_pole_order_neg_one p.2 (e ▸ q.2)
      rw [w.sq_le_sum_norm_pow_sq, h.1, add_dotProduct] at this
      have := (w.up h p.2).2.2
      omega
    rw [w.vector_action_mul_apply]
    simp [complex_vector_action, this]
theorem action_gram_eq_invariant (h : ArithmeticProjectorData A I v) : complex_vector_action A ϖ s col v * (complex_vector_action A ϖ s col v)ᵀ - (complex_vector_action A ϖ s col v)ᵀ * complex_vector_action A ϖ s col v = invariant_form_coordinates A ϖ s v := by
  rw [(w.action_transpose_projectors h).1, (w.action_transpose_projectors h).2.1, weighted_derivative_sequence, weighted_derivative_sequence, diagonal_sub]
  refine congrArg _ (funext fun p => ?_)
  obtain ⟨-, a, b⟩ := w.up h p.2
  simp only [mem_filter, mem_univ, true_and]
  generalize v ⬝ᵥ wt A ϖ p.1 = x at a b
  interval_cases x <;> simp
theorem commutator_eq_pairing_smul : invariant_form_coordinates A ϖ s u * complex_vector_action A ϖ s col v - complex_vector_action A ϖ s col v * invariant_form_coordinates A ϖ s u = ((u ⬝ᵥ A *ᵥ v : ℤ) : ℂ) • complex_vector_action A ϖ s col v :=
  diagonal_commutator_eq_smul fun p q e => by rw [e, w.weight_add, dotProduct_sub, sub_add_cancel]
theorem transpose_action_mem_lattice (h : ArithmeticProjectorData A I v) : (complex_vector_action A ϖ s col v)ᵀ ∈ local_number_field_estimate A ϖ s col I := w.IntegralMatrixLift ▸ Submodule.smul_mem _ _ (variable_mem_neg_weight h.exi_106)
theorem coordinate_action_single_entry (p q : s) : complex_vector_action A ϖ s col (Pi.single i 1) p q = if q.1 = p.1 + Pi.single i 1 then 1 else 0 := by
  refine ite_congr rfl (fun e => ?_) fun _ => rfl
  have := (w.up (w.projector_single_of_mem (mem_univ i)) p.2).1.1 (e ▸ q.2)
  rw [single_dotProduct, one_mul] at this
  rw [exists_combined_theta_data, sum_eq_zero fun j _ => by by_cases q : j = i <;> simp [q, this], zpow_zero]
theorem definable_exists_bounded_degree (i : Fin r) : ∃ m ∈ s, wt A ϖ m i = 1 := by
  classical
  have := (w.con.2 {i | ∃ m ∈ s, wt A ϖ m i ≠ 0} (subset_univ _) ((Function.ne_iff.1 w.z.2).imp fun i h =>
    mem_filter.2 ⟨mem_univ _, 0, w.z.1, by simpa [wt] using h⟩) fun i a j _ z => by
      obtain ⟨m, b, c⟩ := (mem_filter.1 a).2
      refine mem_filter.2 ⟨mem_univ _, by_contra fun n => ?_⟩
      push Not at n
      have := n _ (w.cusp_norm_bounds m b i)
      simp [w.weight_add, n m b, c, ← congrFun₂ w.sym j i, z] at this).ge (mem_univ i)
  obtain ⟨m, a, b⟩ := (mem_filter.1 this).2
  have := abs_le.1 (w.norm_sq_mul_pow_le_sum_of_squares m a i)
  by_cases e : wt A ϖ m i = 1
  exacts [⟨m, a, e⟩, ⟨_, w.cusp_norm_bounds m a i, by rw [w.weight_add, Pi.sub_apply, w.aeval_option_map_of_fixed]; omega⟩]
theorem single_coordinate_action_ne_zero (i : Fin r) : complex_vector_action A ϖ s col (Pi.single i 1) ≠ 0 := fun z => by
  obtain ⟨m, a, e⟩ := w.definable_exists_bounded_degree i
  exact one_ne_zero (((w.coordinate_action_single_entry _ _).trans (if_pos rfl)).symm.trans (congrFun₂ z ⟨m, a⟩ ⟨_, e ▸ w.cusp_norm_bounds m a i⟩))
end PositiveCartanMatrix

end finite_scale_index.bounded_affine_hypersurface_realization
