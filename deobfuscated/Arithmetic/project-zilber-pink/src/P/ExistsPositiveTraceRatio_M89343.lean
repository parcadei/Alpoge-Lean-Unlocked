import P.ArithmeticAction_M90699
import P.PadicComplexValuation_M53575
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.BoundedLieFiltration
open Matrix Set finite_scale_index.growth_subalgebra.coordinate_relation_set
open IsNilpotent (exp)
variable {n : ℕ}
section
variable {K : Type} [Field K] [CharZero K] {A : OrbitChartFamily n K} {g g' ω ω' ε : transform_compatible n K} {h s : complex_coordinate_condition n K} {c d : Fin n → ℤ}
variable (A ε) in
def ThetaOrbitSeparation : Set (transform_compatible n K) := {x | x ∈ filtered_power_submodule A ∧ (1 - ε) * x = 1 - ε}
variable (K d) in
abbrev indexed_series_transform : transform_compatible n K := algebraic_independent_of_adjoin_eq_top K fun a => d a ≠ 0
theorem coordinate_derivative_scalar_product (t : K) (g : transform_compatible n K) : deriv_eval_eq_sum_linear_coeff_mul_deriv (indexed_series_transform K d) (t • g) = t ^ (Finset.univ.filter fun a => d a ≠ 0).card * deriv_eval_eq_sum_linear_coeff_mul_deriv (indexed_series_transform K d) g := by
  rw [← one_mul g, ← smul_mul_assoc, coordinate_derivative_product_rule residual_matrix_idempotent (Or.inl (by rw [mul_smul_comm, mul_one, smul_mul_assoc, residual_matrix_idempotent])), one_mul, deriv_eval_eq_sum_linear_coeff_mul_deriv,
    mul_smul_comm, mul_one, smul_mul_assoc, residual_matrix_idempotent, show t • indexed_series_transform K d + (1 - indexed_series_transform K d) = diagonal fun a => if d a ≠ 0 then t else 1 by
      ext a b; by_cases e : a = b <;> by_cases f : d b = 0 <;> simp [algebraic_independent_of_adjoin_eq_top, e, f], det_diagonal, Finset.prod_ite]
  simp
variable (A) in
def IsTerm {t : K} (t0 : t ≠ 0) : AddSubgroup (Fin n → ℤ) where
  carrier := {c | local_component_lifting t c ∈ filtered_power_submodule A}
  zero_mem' := show local_component_lifting t 0 ∈ filtered_power_submodule A from local_component_zero (n := n) t ▸ one_mem _
  add_mem' := fun {a b} p q => show local_component_lifting t (a + b) ∈ filtered_power_submodule A from local_lifting_add t0 a b ▸ mul_mem p q
  neg_mem' := fun {a} p => by
    obtain ⟨g, q, r⟩ := cocharacter_mul_inv_1 p
    rwa [← left_inv_eq_right_inv (by rw [local_lifting_add t0, neg_add_cancel, local_component_zero] : local_component_lifting t (-a) * local_component_lifting t a = 1) r] at q
variable (σ : GermExpressionBound A ε h d)
include σ
theorem GermExpressionBound.eq : ε * indexed_series_transform K d = indexed_series_transform K d := Matrix.ext_of_mulVec_single fun b => by
  rw [← mulVec_mulVec, indexed_series_transform, algebraic_independent_of_adjoin_eq_top, diagonal_mul_vec_single]
  split_ifs with f
  · rw [one_smul, σ.exi_112 (single_mem_differential_height b) f]
  · rw [zero_smul, mulVec_zero]
theorem GermExpressionBound.complex_linear_map_of_rational (w : ω ∈ ChainMatrixConditions A) : indexed_series_transform K d * ω = indexed_series_transform K d * ω * indexed_series_transform K d :=
  conjugation_matrix_formula fun a b p q => σ.toNondegenerateAdjointRepresentation.mem_weight_bounds_of_dual_basis w σ.exists_continuous_polynomial_divided_difference.1 a b (by rwa [not_not.1 q, sub_zero])
theorem GermExpressionBound.exists_positive_trace_ratio (w : ω ∈ ChainMatrixConditions A) : ω * indexed_series_transform K d = indexed_series_transform K d * ω * indexed_series_transform K d :=
  residual_conjugation_formula fun a b p q => σ.toNondegenerateAdjointRepresentation.mem_weight_bounds_of_dual_basis w σ.exists_continuous_polynomial_divided_difference.1 a b (by rwa [not_not.1 p, zero_sub, mem_singleton_iff, neg_eq_zero])
theorem GermExpressionBound.exists_map_of_cone_preserving (k : g ∈ filtered_power_submodule A) (z : ∀ a b, d a = 0 → d b = 0 → (g - 1) a b = 0) : g ∈ ThetaOrbitSeparation A ε := by
  have e1 : (1 - ε) * (1 - indexed_series_transform K d) = 1 - ε := by rw [mul_sub, mul_one, sub_mul, σ.eq, one_mul, sub_self, sub_zero]
  have e2 : (1 - indexed_series_transform K d) * (1 - ε) = 1 - ε := by rw [sub_mul, one_mul, mul_sub, σ.complex_linear_map_of_rational σ.exists_common_valuation_denominator, ← σ.exists_positive_trace_ratio σ.exists_common_valuation_denominator, σ.eq, mul_one, sub_self, sub_zero]
  have spe_100 : (1 - ε) * (1 - ε) = 1 - ε := by rw [mul_sub, mul_one, sub_mul, σ.idem, one_mul, sub_self, sub_zero]
  have finite_prime_condition_of_max_valuation_diff : (1 - indexed_series_transform K d) * (g - 1) * (1 - indexed_series_transform K d) = 0 := Matrix.ext fun a b => by
    rw [indexed_series_transform, algebraic_independent_of_adjoin_eq_top, ← diagonal_one, diagonal_sub, mul_diagonal, diagonal_mul, diagonal_one]
    by_cases p : d a = 0 <;> by_cases q : d b = 0 <;> simp [p, q, z, -Matrix.sub_apply]
  refine ⟨k, sub_eq_zero.1 ?_⟩
  rw [← mul_sub_one, ← spe_100, mul_assoc, ((chain_matrix_commutes_with_filtered_element k (sub_mem (one_mem _) σ.exists_common_valuation_denominator)).sub_right (.one_right _)).eq]
  calc _ = (1 - ε) * (1 - indexed_series_transform K d) * ((g - 1) * ((1 - indexed_series_transform K d) * (1 - ε))) := by rw [e1, e2]
    _ = (1 - ε) * ((1 - indexed_series_transform K d) * (g - 1) * (1 - indexed_series_transform K d)) * (1 - ε) := by simp only [mul_assoc]
    _ = 0 := by rw [finite_prime_condition_of_max_valuation_diff, mul_zero, zero_mul]
theorem GermExpressionBound.transformed_derivative_ne_zero (w : ω ∈ ChainMatrixConditions A) (z : ω * indexed_series_transform K d ≠ 0) : deriv_eval_eq_sum_linear_coeff_mul_deriv (indexed_series_transform K d) ω ≠ 0 := fun e => by
  obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 e
  have e1 := congrArg (indexed_series_transform K d *ᵥ ·) e
  simp only [mulVec_mulVec, mul_add, mul_sub, ← mul_assoc, residual_matrix_idempotent, mul_one, sub_self, add_zero, mulVec_zero] at e1
  rw [add_mulVec, e1, zero_add, sub_mulVec, one_mulVec, sub_eq_zero] at e
  rw [← σ.exists_positive_trace_ratio w, ← mulVec_mulVec, ← e] at e1
  exact z (by rw [← σ.eq, ← mul_assoc, σ.exists_bounded_conjugate_fields ω w v (by rw [e, mulVec_mulVec, σ.eq]) v0 e1, zero_mul])
theorem GermExpressionBound.formally_smooth_of_char_zero_1 (a : SurjectiveParabolicLieEndomorphism A g) (f : ∀ s, IndependentResidueFamily A h s → g *ᵥ s = s) (p : c ∈ ideal_tuple_condition A d) : g ∈ WeightedIrreducibilityBounds K c {0} := by
  obtain ⟨s, k, e⟩ := σ.integral_and_residue_independent p
  exact mem_irreducibility_bounds_of_basis (by rw [← e, a, f s k])
theorem GermExpressionBound.scalar_of_preserves_annihilator (ex : polynomial_differentiation_condition_1.torus_action_on_weight_vectors) (a1 : SurjectiveParabolicLieEndomorphism A g) (e : g * g' = 1) (a2 : ∀ ω ∈ ChainMatrixConditions A, Commute ω g) (f : ∀ s, IndependentResidueFamily A h s → g *ᵥ s = s) :
    ∃ ω : Fin n → transform_compatible n K, (∀ a, ω a ∈ ChainMatrixConditions A ∧ deriv_eval_eq_sum_linear_coeff_mul_deriv (indexed_series_transform K d) (ω a) ≠ 0 ∧ (d a = 0 → ω a = 1) ∧ g *ᵥ ε *ᵥ Pi.single a 1 = ω a *ᵥ ε *ᵥ Pi.single a 1) ∧
      ∀ i a b, A (Pi.single i 1) a b ≠ 0 → deriv_eval_eq_sum_linear_coeff_mul_deriv (indexed_series_transform K d) (ω a) = deriv_eval_eq_sum_linear_coeff_mul_deriv (indexed_series_transform K d) (ω i) * deriv_eval_eq_sum_linear_coeff_mul_deriv (indexed_series_transform K d) (ω b) := by
  have l := σ.toNondegenerateAdjointRepresentation
  have commuting_span_involution_bound : ∀ ω ∈ ChainMatrixConditions A, ∀ y, g *ᵥ ω *ᵥ y = ω *ᵥ g *ᵥ y := fun ω w y => by rw [mulVec_mulVec, ← (a2 ω w).eq, mulVec_mulVec]
  have eval_product_coeff_relation : ∀ y, ε *ᵥ ε *ᵥ y = ε *ᵥ y := fun y => by rw [mulVec_mulVec, σ.idem]
  have : ∀ a, ∃ ω ∈ ChainMatrixConditions A, deriv_eval_eq_sum_linear_coeff_mul_deriv (indexed_series_transform K d) ω ≠ 0 ∧ (d a = 0 → ω = 1) ∧ ∀ y ∈ DifferentialHeightData A d (· a), g *ᵥ ε *ᵥ y = ω *ᵥ ε *ᵥ y := fun a => by
    by_cases z : d a = 0
    · refine ⟨1, one_mem _, by rw [idempotent_transform_one residual_matrix_idempotent]; exact one_ne_zero, fun _ => rfl, fun y p => ?_⟩
      rw [one_mulVec]
      exact Submodule.span_induction (p := fun v _ => g *ᵥ v = v) (by rintro _ ⟨ω, w, s, k, rfl⟩; rw [commuting_span_involution_bound ω w, f s k]) (mulVec_zero _)
        (fun _ _ _ _ p q => by rw [mulVec_add, p, q]) (fun _ _ _ p => by rw [mulVec_smul, p])
        (σ.weighted_monomial_mem _ (eval_product_coeff_relation y) (by rw [rat_matrix_mul_vec_cast σ.exists_common_valuation_denominator, σ.exists_bounded_local_ideal_expansion.2 (z ▸ fixed_or_fixed_iff_ad_eigenvalue.1 p d σ.exists_continuous_polynomial_divided_difference), mulVec_zero]))
    have r := (σ.coordinate_derivative_of_simple_root ex one_ne_zero z).1
    obtain ⟨ω, w, q⟩ := r _ (mul_vec_mem_differential_height (fun c => σ.formally_smooth_of_char_zero_1 a1 f) (single_mem_differential_height a))
    refine ⟨ω, w, σ.transformed_derivative_ne_zero w fun y => ?_, fun y => (z y).elim, fun y p => ?_⟩
    · have := congrArg (fun B => g' *ᵥ B *ᵥ Pi.single a 1) y
      simp only [← mulVec_mulVec, algebraic_independent_of_adjoin_eq_top, diagonal_mul_vec_single, if_pos z, one_smul, ← q, zero_mulVec, mulVec_zero] at this
      rw [mulVec_mulVec, mul_eq_one_comm.1 e, one_mulVec] at this
      simpa using this
    · obtain ⟨φ, u, v⟩ := r y p
      rw [σ.exi_112 p z, v, commuting_span_involution_bound φ u, q, l.mul_comm_of_special_dimension u w]
  choose ω tez_100 twm_100 analytic_tensor_entry invariant_period_coefficient using this
  refine ⟨ω, fun a => ⟨tez_100 a, twm_100 a, analytic_tensor_entry a, invariant_period_coefficient a _ (single_mem_differential_height a)⟩, fun i a b z => ?_⟩
  by_cases k : d i = 0 ∧ d b = 0
  · rw [analytic_tensor_entry i k.1, analytic_tensor_entry b k.2, analytic_tensor_entry a (by rw [σ.exists_continuous_polynomial_divided_difference.1 i a b z, k.1, k.2, add_zero]), idempotent_transform_one residual_matrix_idempotent, one_mul]
  have mixed_anticommutator_eq_scaled_delta : A (Pi.single i 1) *ᵥ Pi.single b 1 ∈ DifferentialHeightData A d (· a) := mul_vec_mem_of_weight_add (single_mem_differential_height i) (single_mem_differential_height b) fun c p => (p.1 i a b z).symm
  have y2 : ε *ᵥ A (Pi.single i 1) *ᵥ Pi.single b 1 = A (Pi.single i 1) *ᵥ Pi.single b 1 := (not_and_or.1 k).elim
    (fun k => by rw [mulVec_mulVec, ← l.ad_rat_cast σ.exists_common_valuation_denominator, σ.exi_112 (single_mem_differential_height i) k]) fun k => by rw [← rat_matrix_mul_vec_cast σ.exists_common_valuation_denominator, σ.exi_112 (single_mem_differential_height b) k]
  have h_le_4472 : A (ε *ᵥ Pi.single i 1) *ᵥ ε *ᵥ Pi.single b 1 = A (Pi.single i 1) *ᵥ Pi.single b 1 := by
    rw [l.ad_rat_cast σ.exists_common_valuation_denominator, ← mulVec_mulVec, rat_matrix_mul_vec_cast σ.exists_common_valuation_denominator, y2, y2]
  have distinguished_value_2 := a1.exists_integral_commutator_expansion (ε *ᵥ Pi.single i 1) (ε *ᵥ Pi.single b 1)
  rw [invariant_period_coefficient i _ (single_mem_differential_height i), invariant_period_coefficient b _ (single_mem_differential_height b), l.ad_rat_cast (tez_100 i), ← mulVec_mulVec, rat_matrix_mul_vec_cast (tez_100 b), h_le_4472, ← y2, invariant_period_coefficient a _ mixed_anticommutator_eq_scaled_delta, y2, mulVec_mulVec _ (ω i),
    ← sub_eq_zero, ← sub_mulVec] at distinguished_value_2
  have := σ.exists_bounded_conjugate_fields _ (sub_mem (tez_100 a) (mul_mem (tez_100 i) (tez_100 b))) _ y2 (fun y => z (by simpa using congrFun y a)) distinguished_value_2
  rw [sub_mul, sub_eq_zero] at this
  have q : ∀ ω, deriv_eval_eq_sum_linear_coeff_mul_deriv (indexed_series_transform K d) (ω * ε) = deriv_eval_eq_sum_linear_coeff_mul_deriv (indexed_series_transform K d) ω := fun ω => by rw [deriv_eval_eq_sum_linear_coeff_mul_deriv, mul_assoc, mul_assoc, σ.eq, deriv_eval_eq_sum_linear_coeff_mul_deriv, mul_assoc]
  rw [← q, this, q, coordinate_derivative_product_rule residual_matrix_idempotent (Or.inl (σ.complex_linear_map_of_rational (tez_100 i)))]
theorem GermExpressionBound.exists_perm_iff_constant_on_classes (a : SurjectiveParabolicLieEndomorphism A g) (e : g * g' = 1) (z : g *ᵥ h = h) {f : Fin n → Fin n} (p : ∀ a, g a (f a) ≠ 0) (k : IndependentResidueFamily A h s)
    (q : A s = derivation_eq_on_transcendence_basis K c) : A (g *ᵥ s) = derivation_eq_on_transcendence_basis K (c ∘ f) := by
  have r := a s
  rw [q] at r
  obtain ⟨c', q'⟩ := σ.bracket_eq_zero_of_fixed_by_pow _ ⟨local_conjugate_compatible e r, fun b y => by
    have : A h *ᵥ g' *ᵥ b = 0 := by
      rw [← one_mulVec (A h *ᵥ _), ← mul_eq_one_comm.1 e, ← mulVec_mulVec, a.exists_integral_commutator_expansion, z, mulVec_mulVec b, e, one_mulVec, y, mulVec_zero]
    rw [← one_mulVec b, ← e, ← mulVec_mulVec, ← a.exists_integral_commutator_expansion, k.2 _ this, mulVec_zero]⟩
  rw [q'] at r ⊢
  refine congrArg _ (funext fun s => ?_)
  have := exists_uniform_residue_bound r s (f s)
  rw [derivation_eq_on_transcendence_basis, derivation_eq_on_transcendence_basis, mul_diagonal, diagonal_mul, mul_comm] at this
  exact (Int.cast_injective (mul_right_cancel₀ (p s) this)).symm
end
theorem degree_bound_mul_1 {K : Type} [NormedField K] {a b : transform_compatible n K} {c c' : ℝ} (p : recursive_degree_bound_1 c a) (q : recursive_degree_bound_1 c' b) : recursive_degree_bound_1 (n * (c * c')) (a * b) := fun i j => by
  rw [Matrix.mul_apply]
  simpa using norm_sum_le_of_le Finset.univ fun k _ => norm_mul_le_of_le (p i k) (q k j)

variable {p : ℕ} [Fact p.Prime] {A : OrbitChartFamily n ℚ_[p]} {ε : transform_compatible n ℚ_[p]} {h : complex_coordinate_condition n ℚ_[p]} {d : Fin n → ℤ} (σ : GermExpressionBound A ε h d) (ex : polynomial_differentiation_condition_1.torus_action_on_weight_vectors)
include σ ex
theorem GermExpressionBound.tor {ι : Type} {m m' : ι → transform_compatible n ℚ_[p]} (a : ∀ i, SurjectiveParabolicLieEndomorphism A (m i) ∧ m i * m' i = 1 ∧ (∀ ω ∈ ChainMatrixConditions A, Commute ω (m i)) ∧
    ∀ s, IndependentResidueFamily A h s → m i *ᵥ s = s) (b : entries_mem_product_coordinate_model fun i => (1 - ε) * m i) :
    ∃ c : ι → Fin n → ℤ, (∀ i, local_component_lifting (p : ℚ_[p]) (c i) ∈ ThetaOrbitSeparation A ε) ∧ entries_mem_product_coordinate_model fun i => local_component_lifting (p : ℚ_[p]) (-c i + -c i) * m i := by
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have : ∀ a, ∃ η ∈ ideal_tuple_condition A d, η ∈ IsTerm A p0 ∧ ∀ c ∈ ideal_tuple_condition A d, 2 * ∑ b, η b * c b = c a * ∑ b, η b * η b ∧ (∑ b, η b * η b = 0 → c a = 0) :=
    fun a => by
      by_cases z : d a = 0
      · exact ⟨0, zero_mem _, zero_mem _, fun c q => by simp [q.2 a z]⟩
      obtain ⟨η, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ := (σ.coordinate_derivative_of_simple_root ex p0 z).2
      exact ⟨η, bracket_quadratic_form_le, eva_104, fun c q => ⟨definable_exists_finite_coefficient_data c q, fun y => by
        have := (Finset.sum_mul_self_eq_zero_iff _ _).1 y a (Finset.mem_univ a); omega⟩⟩
  choose η h1 h2 h3 using this
  obtain ⟨C, hC⟩ := modular_transition _ η h1 (fun c q a => h3 a c q) (Finset.univ.filter fun a => d a ≠ 0).card
  choose ω tez_100 twm_100 using fun i => σ.scalar_of_preserves_annihilator ex (a i).1 (a i).2.1 (a i).2.2.1 (a i).2.2.2
  choose k hk using fun i => hC (fun a => (deriv_eval_eq_sum_linear_coeff_mul_deriv (indexed_series_transform _ d) (ω i a)).valuation) ⟨fun s a b z => by
    simp only [twm_100 i s a b z, Padic.valuation_mul (tez_100 i s).2.1 (tez_100 i b).2.1], fun a z => by
      simp only [(tez_100 i a).2.2.1 z, idempotent_transform_one residual_matrix_idempotent, Padic.valuation_one]⟩
  have c1 : ∀ i, ∑ a, k i a • η a ∈ ideal_tuple_condition A d := fun i => sum_mem fun a _ => zsmul_mem (h1 a) _
  have c2 : ∀ i, ∑ a, k i a • η a ∈ IsTerm A p0 := fun i => sum_mem fun a _ => zsmul_mem (h2 a) _
  obtain ⟨c, hc⟩ : ∃ c : ι → Fin n → ℤ, ∀ i, ∑ a, k i a • η a = c i := ⟨_, fun _ => rfl⟩
  simp only [hc] at c1 c2 hk
  refine ⟨c, fun i => σ.exists_map_of_cone_preserving (c2 i) fun s t y _ => by simp [local_component_lifting, diagonal_apply, one_apply, (c1 i).2 s y], fun s t => ?_⟩
  have e : ∀ i, (local_component_lifting (p : ℚ_[p]) (-c i + -c i) * m i) s t = (p : ℚ_[p]) ^ (-(2 * c i t)) * m i s t := fun i => by
    rw [local_component_lifting, diagonal_mul]
    by_cases y : c i s - c i t = 0
    · rw [Pi.add_apply, Pi.neg_apply, sub_eq_zero.1 y, two_mul, neg_add]
    · rw [σ.formally_smooth_of_char_zero_1 (a i).1 (a i).2.2.2 (c1 i) s t y, mul_zero, mul_zero]
  have f := fun i => congrFun (tez_100 i t).2.2.2 s
  simp only [e]
  by_cases z : d t = 0
  · convert add_mem (const_mem_product_model (ε s t)) (b s t) using 2 with i
    have := f i
    rw [(tez_100 i t).2.2.1 z, one_mulVec, mulVec_mulVec, ← ((a i).2.2.1 ε σ.exists_common_valuation_denominator).eq, mulVec_single_one, mulVec_single_one] at this
    rw [(c1 i).2 t z, Pi.add_apply]
    beta_reduce
    rw [sub_mul, one_mul, Matrix.sub_apply, show (ε * m i) s t = ε s t from this]
    simp
  have is_compatible_lie_extension := Finset.card_ne_zero_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ t, z⟩ : t ∈ Finset.univ.filter fun a => d a ≠ 0)
  have q : ∀ ω, deriv_eval_eq_sum_linear_coeff_mul_deriv (indexed_series_transform ℚ_[p] d) (ω * indexed_series_transform _ d) = deriv_eval_eq_sum_linear_coeff_mul_deriv (indexed_series_transform _ d) ω := fun ω => by rw [deriv_eval_eq_sum_linear_coeff_mul_deriv, mul_assoc, mul_assoc, residual_matrix_idempotent, deriv_eval_eq_sum_linear_coeff_mul_deriv, mul_assoc]
  convert exists_finite_valuation_cover_2 ((ChainMatrixConditions A).toSubmodule.map (LinearMap.mulRight ℚ_[p] (indexed_series_transform _ d))) (δ := deriv_eval_eq_sum_linear_coeff_mul_deriv (indexed_series_transform _ d)) (Continuous.matrix_det
    (((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).add continuous_const)) is_compatible_lie_extension coordinate_derivative_scalar_product
    (by rintro _ ⟨x, x1, rfl⟩ y; exact (q x).trans_ne (σ.transformed_derivative_ne_zero x1 y)) (g := fun i => (p : ℚ_[p]) ^ (-(2 * c i t)) • (ω i t * indexed_series_transform _ d))
    (fun i => Submodule.smul_mem _ _ ⟨_, (tez_100 i t).1, rfl⟩) ⟨p ^ C, fun i => ?_⟩ s t using 2 with i
  · have := f i
    rw [σ.exi_112 (single_mem_differential_height t) z, mulVec_single_one, mulVec_single_one] at this
    beta_reduce
    rw [Matrix.smul_apply, indexed_series_transform, algebraic_independent_of_adjoin_eq_top, mul_diagonal, if_pos z, mul_one, show m i s t = ω i t s t from this, smul_eq_mul]
  have y := pow_ne_zero (Finset.univ.filter fun a => d a ≠ 0).card (zpow_ne_zero (-(2 * c i t)) p0)
  have := hk i is_compatible_lie_extension t
  show ‖deriv_eval_eq_sum_linear_coeff_mul_deriv _ _‖ ≤ _
  rw [coordinate_derivative_scalar_product, q, Padic.norm_eq_zpow_neg_valuation (mul_ne_zero y (tez_100 i t).2.1), Padic.valuation_mul y (tez_100 i t).2.1, Padic.valuation_pow,
    Padic.valuation_zpow, Padic.valuation_p]
  exact zpow_le_zpow_right₀ (Nat.one_le_cast.2 (Fact.out : p.Prime).pos) (by linarith)
theorem GermExpressionBound.exists_quartic_duplication_matrix (fx : nonvanishing_and_subspace_selection) (G : Subgroup (transform_compatible n ℚ_[p])ˣ) (g1 : ∀ g ∈ G, SurjectiveParabolicLieEndomorphism A g.1 ∧ ∀ ω ∈ ChainMatrixConditions A, Commute ω g.1)
    (g2 : ∀ g : (transform_compatible n ℚ_[p])ˣ, g.1 ∈ ThetaOrbitSeparation A ε → g ∈ G) (lift_compatibility_of_intertwining : entries_mem_product_coordinate_model fun g : G => (1 - ε) * g.1.1) :
    ∃ C : ℝ, ∀ Δ ≤ G, (∃ R, ∀ g ∈ Δ, recursive_degree_bound_1 R g.1) → ∃ x ∈ ThetaOrbitSeparation A ε, ∃ x', x * x' = 1 ∧ ∀ g ∈ Δ, recursive_degree_bound_1 C (x * g.1 * x') := by
  have l := σ.toNondegenerateAdjointRepresentation
  have un : ∀ x ∈ ThetaOrbitSeparation A ε, ∃ g : G, g.1.1 = x := fun x a => let ⟨y, _, e⟩ := cocharacter_mul_inv_1 a.1
    ⟨⟨⟨x, y, e, mul_eq_one_comm.1 e⟩, g2 _ a⟩, rfl⟩
  obtain ⟨P, u, u', m, v, v', fin, bu, bv, c⟩ := l.exi_138 σ.transfer_invariant_valuation_predicate G (fun g a => (g1 g a).1) fun j z s => by
    have k := (nilpotent_of_nonzero_weight σ.exists_continuous_polynomial_divided_difference.1 z).smul s
    obtain ⟨g, e⟩ := un _ ⟨exp_smul_mem_filtration (nilpotent_of_nonzero_weight σ.exists_continuous_polynomial_divided_difference.1 z) s, by
      obtain ⟨c, e, -⟩ := family_count_of_projector_bound k
      have : (1 - ε) * s • A (Pi.single j 1) = 0 := by rw [mul_smul_comm, sub_mul, one_mul, ← l.ad_rat_cast σ.exists_common_valuation_denominator, σ.exi_112 (single_mem_differential_height j) z, sub_self, smul_zero]
      rw [e, mul_add, mul_add, ← mul_assoc, ← mul_assoc, this, mul_one, zero_mul, zero_mul, add_zero, add_zero]⟩
    exact ⟨g.1, g.2, by rw [e, map_smul]⟩
  choose U hU using fun g => un _ (σ.exists_map_of_cone_preserving (Submonoid.subset_closure (l.log_abs_eq_neg_weight_mul_ord (c g).hu.1 (nilpotent_of_negative_weights (c g).hu.2.1))) fun a b y z =>
    (c g).hu.2.1 a b (by simp [y, z]))
  choose V hV using fun g => un _ (σ.exists_map_of_cone_preserving (Submonoid.subset_closure (l.log_abs_eq_neg_weight_mul_ord (c g).wed_100.1 (nilpotent_of_negative_weights (c g).wed_100.2.1))) fun a b y z =>
    (c g).wed_100.2.1 a b (by simp [y, z]))
  have hm : ∀ g : G, SurjectiveParabolicLieEndomorphism A g.1.1 := fun g => (g1 _ g.2).1
  have exists_uniform_adjoint_residual_bound : ∀ g : G, g.1.1 * g⁻¹.1.1 = 1 := fun g => g.1.mul_inv
  have scaled_det_eq_of_mem_span : ∀ a b : G, (a * b).1.1 = a.1.1 * b.1.1 := fun _ _ => rfl
  have exists_support_pairing : ∀ g, ((U g)⁻¹ * ((P g).1 * g * (P g).2) * V g).1.1 *ᵥ h = h := fun g => by
    have e : ((U g)⁻¹ * ((P g).1 * g * (P g).2) * V g).1.1 = m g := by
      rw [scaled_det_eq_of_mem_span, scaled_det_eq_of_mem_span, (c g).eq, hV, ← hU, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 (exists_uniform_adjoint_residual_bound _), one_mul, mul_assoc, mul_eq_one_comm.1 (c g).wed_100.2.2,
        mul_one]
    generalize (U g)⁻¹ * ((P g).1 * g * (P g).2) * V g = w at e
    have : w.1.1 * A h = A h * w.1.1 := by
      rw [e, σ.transfer_invariant_valuation_predicate]; ext a b
      rw [derivation_eq_on_transcendence_basis, mul_diagonal, diagonal_mul]
      by_cases z : d a = d b
      · rw [z, mul_comm]
      · rw [(c g).hm a b z, mul_zero, zero_mul]
    exact sub_eq_zero.1 (l.inj (by rw [map_sub, sub_eq_zero]; exact w.1.isUnit.mul_right_cancel ((hm w h).symm.trans this)))
  have : ∀ f : Fin n → Fin n, ∃ r : G, ∀ w : G, w.1.1 *ᵥ h = h → (∀ a, w.1.1 a (f a) ≠ 0) → ∀ s, IndependentResidueFamily A h s → (r⁻¹ * w).1.1 *ᵥ s = s :=
    fun f => by
      by_cases k : ∃ r : G, r.1.1 *ᵥ h = h ∧ ∀ a, r.1.1 a (f a) ≠ 0
      · obtain ⟨r, r1, r2⟩ := k
        refine ⟨r, fun w a b s k => ?_⟩
        obtain ⟨c, q⟩ := σ.bracket_eq_zero_of_fixed_by_pow s k
        rw [scaled_det_eq_of_mem_span, ← mulVec_mulVec, show w.1.1 *ᵥ s = r.1.1 *ᵥ s from sub_eq_zero.1 (l.inj (by
          rw [map_sub, σ.exists_perm_iff_constant_on_classes (hm w) (exists_uniform_adjoint_residual_bound w) a b k q, σ.exists_perm_iff_constant_on_classes (hm r) (exists_uniform_adjoint_residual_bound r) r1 r2 k q, sub_self])), mulVec_mulVec,
          mul_eq_one_comm.1 (exists_uniform_adjoint_residual_bound r), one_mulVec]
      · exact ⟨1, fun w a b => (k ⟨w, a, b⟩).elim⟩
  choose r hr using this
  have : ∀ (w : G) a, ∃ b, w.1.1 a b ≠ 0 := fun w a => by
    by_contra! z
    have := exists_uniform_residue_bound (exists_uniform_adjoint_residual_bound w) a a
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun b _ => by rw [z, zero_mul], one_apply_eq] at this
    exact zero_ne_one this
  choose f hf using this
  obtain ⟨w, hw⟩ : ∃ w : G → G, ∀ g, (U g)⁻¹ * ((P g).1 * g * (P g).2) * V g = w g := ⟨_, fun _ => rfl⟩
  simp only [hw] at exists_support_pairing
  obtain ⟨t, t1, t2⟩ := σ.tor ex (m := fun g => ((r (f (w g)))⁻¹ * w g).1.1) (fun g => ⟨hm _, exists_uniform_adjoint_residual_bound _, (g1 _ (Subtype.mem _)).2,
    hr _ _ (exists_support_pairing g) (hf _)⟩) fun a b => let ⟨C, e⟩ := lift_compatibility_of_intertwining a b; ⟨C, fun g => e _⟩
  choose T hT using fun g => un _ (t1 g)
  have p0 : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have bi : ∀ {F : G → G}, entries_mem_product_coordinate_model (fun g => (F g).1.1) → entries_mem_product_coordinate_model fun g => (F g)⁻¹.1.1 := fun b => l.matrix_family_of_unit_rescaling (fun _ => hm _) (fun _ => exists_uniform_adjoint_residual_bound _) b
  obtain ⟨a, b, bounded_aeval_int, map_polynomial_family_comp, e⟩ : ∃ a b : G → G, entries_mem_product_coordinate_model (fun g => (a g).1.1) ∧ entries_mem_product_coordinate_model (fun g => (b g).1.1) ∧ ∀ g, g = a g * T g ^ 2 * b g := by
    refine ⟨fun g => (P g).1⁻¹ * U g * r (f (w g)), fun g => (T g)⁻¹ * (T g)⁻¹ * ((r (f (w g)))⁻¹ * w g) * (V g)⁻¹ * (P g).2⁻¹,
      ((bi (.fin (fin.image fun q => q.1.1.1) fun g => ⟨_, ⟨g, rfl⟩, rfl⟩)).mul (funext hU ▸ bu)).mul
        (.fin (finite_range fun f => (r f).1.1) fun g => ⟨_, rfl⟩), entries_mem_product_coordinate_model.mul (entries_mem_product_coordinate_model.mul ?_ (bi (funext hV ▸ bv)))
        (bi (.fin (fin.image fun q => q.2.1.1) fun g => ⟨_, ⟨g, rfl⟩, rfl⟩)), fun g => ?_⟩
    · convert t2 using 2 with g
      rw [← local_lifting_add p0, left_inv_eq_right_inv (by rw [hT, local_lifting_add p0, neg_add_cancel, local_component_zero] : local_component_lifting _ (-t g) * (T g).1.1 = 1) (exists_uniform_adjoint_residual_bound _)]
      rfl
    · beta_reduce
      generalize r (f (w g)) = R
      rw [← hw]; group
  obtain ⟨C1, bracket_quadratic_form_le⟩ := matrix_family_iff_uniform_entry_bound.1 bounded_aeval_int
  obtain ⟨card_common_zeros_le_of_not_dvd, definable_formula_exists_arrays⟩ := matrix_family_iff_uniform_entry_bound.1 (bi bounded_aeval_int)
  obtain ⟨vanishing_of_many_curve_points_2, eva_104⟩ := matrix_family_iff_uniform_entry_bound.1 map_polynomial_family_comp
  obtain ⟨exists_small_kernel_vector_3, definable_exists_finite_coefficient_data⟩ := matrix_family_iff_uniform_entry_bound.1 (bi map_polynomial_family_comp)
  obtain ⟨C, hC⟩ := fx _ n G (max (max C1 card_common_zeros_le_of_not_dvd) (max vanishing_of_many_curve_points_2 exists_small_kernel_vector_3)) fun g k => ⟨_, (a ⟨g, k⟩).2, _, (T ⟨g, k⟩).2, _, (b ⟨g, k⟩).2,
    hT _ ▸ isDiag_diagonal _, congrArg Subtype.val (e ⟨g, k⟩), fun i j => le_max_of_le_left (le_max_of_le_left (bracket_quadratic_form_le _ i j)),
    fun i j => le_max_of_le_left (le_max_of_le_right (definable_formula_exists_arrays _ i j)), fun i j => le_max_of_le_right (le_max_of_le_left (eva_104 _ i j)),
    fun i j => le_max_of_le_right (le_max_of_le_right (definable_exists_finite_coefficient_data _ i j))⟩
  refine ⟨n * (n * (n * (exists_small_kernel_vector_3 * card_common_zeros_le_of_not_dvd) * C) * (n * (C1 * vanishing_of_many_curve_points_2))), fun Δ k R => ?_⟩
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := hC Δ k R
  obtain ⟨y, rfl⟩ : ∃ y : G, z = y⁻¹.1 := ⟨⟨z, map_zeta_ratio_inv_action⟩⁻¹, rfl⟩
  obtain ⟨x, x1, deformed_anticommutator⟩ := (hm (b y)⁻¹).exists_bounded_conjugate_cocharacter (exists_uniform_adjoint_residual_bound _) (mul_mem (t1 y).1 (t1 y).1)
  have e1 : ((b y)⁻¹ * (T y * T y) * b y).1.1 = x := by rw [scaled_det_eq_of_mem_span, scaled_det_eq_of_mem_span, scaled_det_eq_of_mem_span, hT, deformed_anticommutator, mul_assoc, mul_eq_one_comm.1 (exists_uniform_adjoint_residual_bound _), mul_one]
  refine ⟨_, ⟨e1 ▸ x1, ?_⟩, _, exists_uniform_adjoint_residual_bound ((b y)⁻¹ * (T y * T y) * b y), fun g q => ?_⟩
  · have cm := fun g : G => ((g1 _ g.2).2 _ (sub_mem (one_mem _) σ.exists_common_valuation_denominator)).eq
    rw [scaled_det_eq_of_mem_span, scaled_det_eq_of_mem_span, scaled_det_eq_of_mem_span, hT, ← mul_assoc, ← mul_assoc, cm, mul_assoc _ (1 - ε), ← mul_assoc (1 - ε), (t1 y).2, (t1 y).2, mul_assoc, cm,
      ← mul_assoc, mul_eq_one_comm.1 (exists_uniform_adjoint_residual_bound _), one_mul]
  · convert degree_bound_mul_1 (degree_bound_mul_1 (degree_bound_mul_1 (definable_exists_finite_coefficient_data y) (definable_formula_exists_arrays y)) (determinant_product_equations_of_fintype g q)) (degree_bound_mul_1 (bracket_quadratic_form_le y) (eva_104 y)) using 1
    have : ∀ a T b x : G, b⁻¹ * (T * T) * b * x * (b⁻¹ * (T * T) * b)⁻¹ =
        b⁻¹ * a⁻¹ * ((a * T ^ 2 * b)⁻¹⁻¹ * x * (a * T ^ 2 * b)⁻¹) * (a * b) := fun a T b x => by
      simp only [pow_two, _root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
    have := this (a y) (T y) (b y) ⟨g, k q⟩
    rw [← e y] at this
    exact congrArg (fun g : G => g.1.1) this

end finite_scale_index.indexed_polynomial_row.BoundedLieFiltration
