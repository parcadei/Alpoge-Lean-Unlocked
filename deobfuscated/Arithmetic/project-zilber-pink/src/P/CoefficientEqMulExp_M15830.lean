import P.MapPolynomialFamilyComp_M21738

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.B
open Matrix Complex SiegelGeometry

variable {g r : ℕ}

theorem adjoint_separator_skew (x y : power_series_order_ideal g → ℝ) : x ⬝ᵥ J (Fin g) ℝ *ᵥ y = -(y ⬝ᵥ J (Fin g) ℝ *ᵥ x) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, J_transpose, neg_mulVec, neg_dotProduct, dotProduct_comm]

theorem dot_transpose_mul_vec (B : is_projective_tensor_power g r ℝ) (m : Fin r → ℝ) (w : power_series_order_ideal g → ℝ) : m ⬝ᵥ Bᵀ *ᵥ w = B *ᵥ m ⬝ᵥ w := by
  rw [dotProduct_mulVec, vecMul_transpose]

theorem symplectic_quadratic_identity (B V : is_projective_tensor_power g r ℝ) (m : Fin r → ℝ) :
    m ⬝ᵥ bilinear_operation_bound B V *ᵥ m = -2 * (B *ᵥ m ⬝ᵥ J (Fin g) ℝ *ᵥ V *ᵥ m) := by
  rw [bilinear_operation_bound, sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dot_transpose_mul_vec, dot_transpose_mul_vec,
    adjoint_separator_skew (V *ᵥ m)]
  ring

theorem coordinate_map_matrix_action (b : is_projective_tensor_power g r ℚ) (c : IteratedIdealBounds r ℚ) (y : power_series_order_ideal (g + r) → ℚ) :
    indexed_univariate_polynomial (rel_index_bound_and_finite_cover 1 b c *ᵥ y) = indexed_univariate_polynomial y - b *ᵥ local_number_field_estimate y ∧ local_number_field_estimate (rel_index_bound_and_finite_cover 1 b c *ᵥ y) = local_number_field_estimate y ∧ map_polynomial_family_comp (rel_index_bound_and_finite_cover 1 b c *ᵥ y) =
      map_polynomial_family_comp y - bᵀ *ᵥ J (Fin g) ℚ *ᵥ indexed_univariate_polynomial y - c *ᵥ local_number_field_estimate y + (2 : ℚ)⁻¹ • bᵀ *ᵥ J (Fin g) ℚ *ᵥ b *ᵥ local_number_field_estimate y := by
  have e0 : y ∘ spe_100 g r = Sum.elim (indexed_univariate_polynomial y) (Sum.elim (map_polynomial_family_comp y) (-local_number_field_estimate y)) := by
    funext k
    rcases k with i | j | j
    exacts [rfl, rfl, (neg_neg _).symm]
  have e : (rel_index_bound_and_finite_cover 1 b c *ᵥ y) ∘ spe_100 g r = Sum.elim (indexed_univariate_polynomial y - b *ᵥ local_number_field_estimate y) (Sum.elim (map_polynomial_family_comp y - bᵀ *ᵥ J (Fin g) ℚ *ᵥ indexed_univariate_polynomial y -
      c *ᵥ local_number_field_estimate y + (2 : ℚ)⁻¹ • bᵀ *ᵥ J (Fin g) ℚ *ᵥ b *ᵥ local_number_field_estimate y) (-local_number_field_estimate y)) := by
    rw [rel_index_bound_and_finite_cover, eval_sum_elim_eq_algebra_map_mul, reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, e0, Function.comp_assoc,
      Equiv.symm_comp_self, Function.comp_id, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
      fromCols_mulVec_sumElim, fromRows_mulVec, fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr]
    simp only [Matrix.mul_one, one_mulVec, zero_mulVec, zero_add, mulVec_neg, neg_mulVec, sub_mulVec, smul_mulVec,
      ← mulVec_mulVec]
    funext k
    rcases k with i | j | j
    · simp [sub_eq_add_neg]
    · simp only [Sum.elim_inr, Sum.elim_inl, Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; ring
    · simp
  exact ⟨funext fun i => congrFun e (.inl i), funext fun j => neg_eq_iff_eq_neg.2 (congrFun e (.inr (.inr j))),
    funext fun j => congrFun e (.inr (.inl j))⟩

theorem to_real_one : toR (1 : upper_half_plane_relation g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one

theorem symmetric_bilinear_identity (h2 : nondegenerate_matrix_conditions) (h3 : exists_action_period_matrix_bound) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (y : power_series_order_ideal (g + r) → ℚ) (b : is_projective_tensor_power g r ℚ)
    (c : IteratedIdealBounds r ℚ) (hc : c.IsSymm) (hb : ∀ p q : is_projective_tensor_power g r ℝ, (bilinear_operation_bound p q).IsSymm) :
    exists_bounded_rational_witness (upper_half_plane_action (rel_index_bound_and_finite_cover 1 b c) T) (rel_index_bound_and_finite_cover 1 b c *ᵥ y) = exists_bounded_rational_witness T y := by
  obtain ⟨a1, a2, -⟩ := (h3 g r).1 T hT
  have a3 := ((h3 g r).2.1 (local_component_lifting T) hT.2 (elliptic_quotient_parameter T) _ a2).2.2.2.2 1 (one_mem _) b c hc
  rw [a1, ((h2 g).2.2.1 _).1, to_real_one, Matrix.one_mul] at a3
  have ope_100 : ∀ a b c : ℂ, ex a * b * ex c = ex (a + c) * b := fun a b c => by rw [determinant_product_equations_add, mul_right_comm]
  obtain ⟨evr_100, blm_100, def_100, par_102, -⟩ := (h3 g r).2.1 (local_component_lifting T) hT.2 (elliptic_quotient_parameter T + exists_positive_trace_ratio b)
    (is_semisimple_ad_of_commuting T + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (elliptic_quotient_parameter T)))
    (a2.add (IsSymm.map (A := exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (elliptic_quotient_parameter T)) ((hc.map _).add ((hb _ _).smul _)) ofReal))
  obtain ⟨g1, g2, lift_compatibility_of_intertwining⟩ := coordinate_map_matrix_action b c y
  have blo_104 : exists_positive_trace_ratio (J (Fin g) ℚ) = J (Fin g) ℝ := by ext (i | i) (j | j) <;> simp [exists_positive_trace_ratio, J, one_apply, apply_ite]
  have bracket_quadratic_form_le : coordinate_lift_mul_vec (indexed_univariate_polynomial y - b *ᵥ local_number_field_estimate y) = coordinate_lift_mul_vec (indexed_univariate_polynomial y) - exists_positive_trace_ratio b *ᵥ coordinate_lift_mul_vec (local_number_field_estimate y) := by
    rw [← coordinate_lift_mul_vec_eq]; funext i; simp [coordinate_lift_mul_vec]
  have eva_104 : coordinate_lift_mul_vec (map_polynomial_family_comp y - bᵀ *ᵥ J (Fin g) ℚ *ᵥ indexed_univariate_polynomial y - c *ᵥ local_number_field_estimate y + (2 : ℚ)⁻¹ • bᵀ *ᵥ J (Fin g) ℚ *ᵥ b *ᵥ local_number_field_estimate y) =
      coordinate_lift_mul_vec (map_polynomial_family_comp y) - (exists_positive_trace_ratio b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ coordinate_lift_mul_vec (indexed_univariate_polynomial y) - exists_positive_trace_ratio c *ᵥ coordinate_lift_mul_vec (local_number_field_estimate y) +
        (2 : ℝ)⁻¹ • (exists_positive_trace_ratio b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ exists_positive_trace_ratio b *ᵥ coordinate_lift_mul_vec (local_number_field_estimate y) := by
    rw [← blo_104, show (exists_positive_trace_ratio b)ᵀ = exists_positive_trace_ratio bᵀ from rfl]
    simp only [← coordinate_lift_mul_vec_eq]
    funext i; simp only [coordinate_lift_mul_vec, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [a3, theta_coordinate_expansion_1 evr_100, blm_100, def_100, par_102, theta_coordinate_expansion_1 hT, g1, g2, lift_compatibility_of_intertwining, bracket_quadratic_form_le, eva_104, weight_lt_of_boundary_bound, weight_lt_of_boundary_bound, add_mulVec, sub_add_add_cancel, ope_100, ope_100]
  generalize coordinate_lift_mul_vec (indexed_univariate_polynomial y) = x
  generalize coordinate_lift_mul_vec (local_number_field_estimate y) = m
  generalize coordinate_lift_mul_vec (map_polynomial_family_comp y) = β
  refine congrArg (ex · * _) ?_
  have k : -((x - exists_positive_trace_ratio b *ᵥ m) ⬝ᵥ J (Fin g) ℝ *ᵥ (elliptic_quotient_parameter T *ᵥ m + exists_positive_trace_ratio b *ᵥ m)) +
      (m ⬝ᵥ (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (elliptic_quotient_parameter T)) *ᵥ m + m ⬝ᵥ (β - (exists_positive_trace_ratio b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ x - exists_positive_trace_ratio c *ᵥ m +
        (2 : ℝ)⁻¹ • (exists_positive_trace_ratio b)ᵀ *ᵥ J (Fin g) ℝ *ᵥ exists_positive_trace_ratio b *ᵥ m)) = -(x ⬝ᵥ J (Fin g) ℝ *ᵥ elliptic_quotient_parameter T *ᵥ m) + m ⬝ᵥ β := by
    simp only [add_mulVec, smul_mulVec, mulVec_add, dotProduct_add, dotProduct_sub, sub_dotProduct, dotProduct_smul,
      symplectic_quadratic_identity, dot_transpose_mul_vec, smul_eq_mul]
    linarith [adjoint_separator_skew (exists_positive_trace_ratio b *ᵥ m) x, adjoint_separator_skew (exists_positive_trace_ratio b *ᵥ m) (exists_positive_trace_ratio b *ᵥ m)]
  have k' := congrArg ofReal k
  rw [ofReal_add, ofReal_add, ofReal_add, ofReal_neg, ofReal_neg, minor_dot_product m, minor_dot_product m, minor_dot_product m, lift_mul_vec] at k'
  rw [add_mulVec, dotProduct_add, dotProduct_add, dotProduct_add]
  linear_combination (1 / 2 : ℂ) * k'

def matrix_exponent_weight {M : ℕ} (k : is_admissible_complex_matrix g r M) : power_series_order_ideal (g + r) → ℚ := Sum.elim
  (Fin.addCases (fun i => ((k.2 (.inl i) : ℕ) : ℚ) / M) fun _ => 0)
  (Fin.addCases (fun i => ((k.2 (.inr i) : ℕ) : ℚ) / M) fun j => -exi_110 k.1 j)

theorem coefficient_eq_rational_witness {M : ℕ} (T : WittCoordinateLift (g + r)) (k : is_admissible_complex_matrix g r M) : co M T k = exists_bounded_rational_witness T (matrix_exponent_weight k) := by
  rw [co, matrix_exponent_weight]
  congr 3
  funext j
  refine Fin.addCases (fun i => by simp) (fun i => ?_) j
  rcases k with ⟨_ | p, c⟩
  · simp [exi_110]
  · simp only [Fin.addCases_right, exi_110, Option.elim]; split_ifs <;> simp

theorem lifted_weight_vanishes {M : ℕ} (k : is_admissible_complex_matrix g r M) : coordinate_lift_mul_vec (indexed_univariate_polynomial (matrix_exponent_weight k)) = (fun i => ((k.2 i : ℕ) : ℝ) / M) ∧ local_number_field_estimate (matrix_exponent_weight k) = exi_110 k.1 ∧
    siegel_lattice_integrality (coordinate_lift_mul_vec (map_polynomial_family_comp (matrix_exponent_weight k))) = 0 := by
  refine ⟨funext ?_, funext fun j => by simp [local_number_field_estimate, matrix_exponent_weight], funext fun j => by simp [siegel_lattice_integrality, coordinate_lift_mul_vec, map_polynomial_family_comp, matrix_exponent_weight]⟩
  rintro (i | i)
  · show ((matrix_exponent_weight k (.inl (Fin.castAdd r i)) : ℚ) : ℝ) = _; simp [matrix_exponent_weight]
  · show ((matrix_exponent_weight k (.inr (Fin.castAdd r i)) : ℚ) : ℝ) = _; simp [matrix_exponent_weight]

theorem coefficient_eq_mul_exp {M : ℕ} {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (k : is_admissible_complex_matrix g r M) : co M T k =
    exi_113 M (local_component_lifting T) (elliptic_quotient_parameter T *ᵥ coordinate_lift_mul_vec (exi_110 k.1)) k.2 * ex (siegel_lattice_integrality (coordinate_lift_mul_vec (exi_110 k.1)) ⬝ᵥ is_semisimple_ad_of_commuting T *ᵥ siegel_lattice_integrality (coordinate_lift_mul_vec (exi_110 k.1)) / 2) := by
  rw [coefficient_eq_rational_witness, theta_coordinate_expansion_1 hT, (lifted_weight_vanishes k).1, (lifted_weight_vanishes k).2.1, (lifted_weight_vanishes k).2.2, add_zero]; rfl

theorem coefficient_block_formula {M : ℕ} {T : WittCoordinateLift (g + r)} (hT : T.IsSymm) (k : is_admissible_complex_matrix g r M) : co M T k =
    filtered_prime_power_condition (local_component_lifting T) (fun i => ((k.2 i : ℕ) : ℝ) / M) (adjoint_conjugate_bracket_coordinates T *ᵥ siegel_lattice_integrality (coordinate_lift_mul_vec (exi_110 k.1))) *
      ex (siegel_lattice_integrality (coordinate_lift_mul_vec (exi_110 k.1)) ⬝ᵥ T.submatrix (Fin.natAdd g) (Fin.natAdd g) *ᵥ siegel_lattice_integrality (coordinate_lift_mul_vec (exi_110 k.1)) / 2) := by
  rw [coefficient_eq_rational_witness, rational_witness_eq_tsum, tsum_congr (symmetric_lift_formula hT _), tsum_mul_right, (lifted_weight_vanishes k).1, (lifted_weight_vanishes k).2.1,
    (lifted_weight_vanishes k).2.2, add_zero]; rfl

theorem series_at_scaled_residues {M : ℕ} (τ : WittCoordinateLift g) (c : FiniteRelationWitnesses g M) : number_field_evaluation_estimate M τ c = complex_series_value τ fun i => ((c i : ℕ) : ℝ) / M := by
  rw [number_field_evaluation_estimate, number_field_prime_condition_16.theta_translate_eq_exp_mul, complex_transform_cast]
  congr 1
  funext i; simp

theorem fiber_eq_zero_of_ne_zero {M : ℕ} (τ : WittCoordinateLift g) : exi_113 M τ 0 = number_field_evaluation_estimate M τ := funext fun c => by
  rw [exi_113, weight_lt_of_boundary_bound, series_at_scaled_residues, add_zero]; simp [ex_zero_2]

theorem coeff_none_eq_eval {M : ℕ} {T : WittCoordinateLift (g + r)} (hT : T.IsSymm) (c : FiniteRelationWitnesses g M) : co M T (none, c) = number_field_evaluation_estimate M (local_component_lifting T) c := by
  have : siegel_lattice_integrality (coordinate_lift_mul_vec (exi_110 (none : analytic_index_space r))) = 0 := funext fun j => by simp [siegel_lattice_integrality, coordinate_lift_mul_vec, exi_110]
  rw [coefficient_block_formula hT, this, mulVec_zero, zero_dotProduct, zero_div, ex_zero_2, mul_one, series_at_scaled_residues, complex_transform_eq_cast]

section Prod
variable {g₁ r₁ : ℕ}

theorem witness_of_cone_sum_swap {s : WittCoordinateLift (g₁ + r₁)} {T : WittCoordinateLift (g + r)} (hs : s ∈ theta_coordinate_value_pow_four_transform g₁ r₁) (hT : T ∈ theta_coordinate_value_pow_four_transform g r)
    (y : power_series_order_ideal ((g₁ + g) + (r₁ + r)) → ℚ) : exists_bounded_rational_witness (polynomial_sum_bound s T) y =
      exists_bounded_rational_witness s (y ∘ Sum.map (cone_add_add_swap g₁ r₁ g r ∘ .inl) (cone_add_add_swap g₁ r₁ g r ∘ .inl)) *
        exists_bounded_rational_witness T (y ∘ Sum.map (cone_add_add_swap g₁ r₁ g r ∘ .inr) (cone_add_add_swap g₁ r₁ g r ∘ .inr)) := by
  rw [rational_witness_eq_tsum, rational_witness_eq_tsum, rational_witness_eq_tsum, tsum_mul_tsum_of_summable_norm (summable_coordinate_norm hs _) (summable_coordinate_norm hT _),
    ← (Fin.appendEquiv g₁ g).tsum_eq]
  refine tsum_congr fun n => ?_
  have d : ∀ {R : Type} [CommRing R] (u v : Fin ((g₁ + g) + (r₁ + r)) → R), u ⬝ᵥ v =
      (u ∘ cone_add_add_swap g₁ r₁ g r ∘ .inl) ⬝ᵥ (v ∘ cone_add_add_swap g₁ r₁ g r ∘ .inl) +
        (u ∘ cone_add_add_swap g₁ r₁ g r ∘ .inr) ⬝ᵥ (v ∘ cone_add_add_swap g₁ r₁ g r ∘ .inr) := fun u v =>
    ((cone_add_add_swap g₁ r₁ g r).sum_comp fun k => u k * v k).symm.trans (Fintype.sum_sum_type _)
  have u1 : eva_110 y (Fin.appendEquiv g₁ g n) ∘ cone_add_add_swap g₁ r₁ g r ∘ .inl =
      eva_110 (y ∘ Sum.map (cone_add_add_swap g₁ r₁ g r ∘ .inl) (cone_add_add_swap g₁ r₁ g r ∘ .inl)) n.1 := by
    funext j
    refine congrArg (· - _) ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [cone_add_add_swap]
  have mem_subfield_of_algebraic_sequence : eva_110 y (Fin.appendEquiv g₁ g n) ∘ cone_add_add_swap g₁ r₁ g r ∘ .inr =
      eva_110 (y ∘ Sum.map (cone_add_add_swap g₁ r₁ g r ∘ .inr) (cone_add_add_swap g₁ r₁ g r ∘ .inr)) n.2 := by
    funext j
    refine congrArg (· - _) ?_
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [cone_add_add_swap]
  have m : ∀ u : Fin ((g₁ + g) + (r₁ + r)) → ℂ, (polynomial_sum_bound s T *ᵥ u) ∘ cone_add_add_swap g₁ r₁ g r =
      Sum.elim (s *ᵥ (u ∘ cone_add_add_swap g₁ r₁ g r ∘ .inl)) (T *ᵥ (u ∘ cone_add_add_swap g₁ r₁ g r ∘ .inr)) := fun u => by
    rw [polynomial_sum_bound, reindex_apply, submatrix_mulVec_equiv, Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
    rfl
  rw [restricted_theta_term, restricted_theta_term, restricted_theta_term, ← determinant_product_equations_add, d, d (eva_110 _ _), d (coordinate_lift_mul_vec _), ← Function.comp_assoc (polynomial_sum_bound s T *ᵥ _),
    ← Function.comp_assoc (polynomial_sum_bound s T *ᵥ _), m, Sum.elim_comp_inl, Sum.elim_comp_inr, ← u1, ← mem_subfield_of_algebraic_sequence]
  congr 1
  simp only [ofReal_add, ofReal_div, ofReal_ofNat]
  have k : ∀ a b c d e f : ℂ, (a + b) / 2 + (c + d + (e + f) / 2) = a / 2 + (c + e / 2) + (b / 2 + (d + f / 2)) :=
    fun a b c d e f => by ring
  exact k _ _ _ _ _ _

theorem has_lattice_difference_of_proportional : Function.Injective (exi_110 : analytic_index_space r → Fin r → ℚ) := by
  have k : ∀ p q : {p : Fin r × Fin r // p.1 ≤ p.2}, exi_110 (some p) = exi_110 (some q) → ∀ j,
      j = p.1.1 ∨ j = p.1.2 → j = q.1.1 ∨ j = q.1.2 := fun p q h j hj => by
    by_contra hc
    simpa only [exi_110, Option.elim, if_pos hj, if_neg hc, one_ne_zero] using congrFun h j
  rintro (_ | p) (_ | q) h
  · rfl
  · simpa [exi_110] using congrFun h q.1.1
  · simpa [exi_110] using congrFun h p.1.1
  · have h1 := k p q h _ (.inl rfl)
    have h2 := k p q h _ (.inr rfl)
    have h3 := k q p h.symm _ (.inl rfl)
    have h4 := k q p h.symm _ (.inr rfl)
    have h5 := p.2
    have abv_100 := q.2
    simp only [Fin.ext_iff, Fin.le_def] at h1 h2 h3 h4 h5 abv_100
    exact congrArg some (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))

theorem bounded_reduction_comp {R : ℕ} {f : Fin r → Fin R} (hf : StrictMono f) (o : analytic_index_space R) : ∃ o' : analytic_index_space r, exi_110 o' = exi_110 o ∘ f := by
  rcases o with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, rfl⟩
  have hi := fun j k => hf.injective.eq_iff (a := j) (b := k)
  by_cases ha : ∃ i, f i = a <;> by_cases hb : ∃ i, f i = b
  · obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, rfl⟩ := hb
    exact ⟨some ⟨(a, b), hf.le_iff_le.1 h⟩, funext fun j => by simp [exi_110, hi]⟩
  · obtain ⟨a, rfl⟩ := ha
    exact ⟨some ⟨(a, a), le_rfl⟩, funext fun j => by simp [exi_110, hi, not_exists.1 hb j]⟩
  · obtain ⟨b, rfl⟩ := hb
    exact ⟨some ⟨(b, b), le_rfl⟩, funext fun j => by simp [exi_110, hi, not_exists.1 ha j]⟩
  · exact ⟨none, funext fun j => by simp [exi_110, not_exists.1 ha j, not_exists.1 hb j]⟩

theorem exists_reduction_factorization {R r' : ℕ} {f : Fin r → Fin R} (hf : StrictMono f) {f' : Fin r' → Fin R} (hd : ∀ j i, f' j ≠ f i)
    (o' : analytic_index_space r) : ∃ o : analytic_index_space R, exi_110 o ∘ f = exi_110 o' ∧ exi_110 o ∘ f' = exi_110 none := by
  rcases o' with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, rfl, rfl⟩
  · exact ⟨some ⟨(f a, f b), hf.monotone h⟩, funext fun j => by simp [exi_110, hf.injective.eq_iff],
      funext fun j => by simp [exi_110, hd]⟩

end Prod

theorem matrix_submodule_of_continuation (h2 : nondegenerate_matrix_conditions) (hA : holds_for_admissible_forms.analytic_independence_condition) (h1 : block_coordinate_linearity_and_recovery) (h3 : exists_action_period_matrix_bound) : vector_submodule_of_matrix := by
  have hc : ∀ {κ : Type} (m : κ → ℚ), siegel_lattice_integrality (coordinate_lift_mul_vec m) = fun j => (m j : ℂ) := fun m => funext fun j => by simp [siegel_lattice_integrality, coordinate_lift_mul_vec]
  refine fun g r => ⟨fun T hT => ⟨fun x b m => ?_, fun y b c hc => symmetric_bilinear_identity h2 h3 hT y b c hc fun p q =>
    ((h1 g r).1 ℝ 0 0 0 0 0 p q 0 0).2.2.2.1, analytic_matrix_evaluation hA hT, fun M k => ⟨?_, coeff_none_eq_eval hT.1 _⟩⟩, fun g₁ r₁ M => ?_⟩
  · have e : ∀ k, (Sum.elim x (Sum.elim b (-m)) ∘ (spe_100 g r).symm) (spe_100 g r k) = Sum.elim x (Sum.elim b (-m)) k :=
      fun k => by simp
    generalize Sum.elim x (Sum.elim b (-m)) ∘ (spe_100 g r).symm = Y at e ⊢
    rw [theta_coordinate_expansion_1 hT, show indexed_univariate_polynomial Y = x from funext fun i => e (.inl i), show map_polynomial_family_comp Y = b from funext fun j => e (.inr (.inl j)),
      show local_number_field_estimate Y = m from funext fun j => neg_eq_iff_eq_neg.2 (e (.inr (.inr j))), hc, hc]
    rfl
  · rw [coefficient_eq_mul_exp hT, hc]; rfl
  · have s1 : StrictMono (Fin.castAdd r : Fin r₁ → _) := Fin.strictMono_castAdd r
    have s2 : StrictMono (Fin.natAdd r₁ : Fin r → _) := Fin.strictMono_natAdd r₁
    have hd : ∀ (j : Fin r) (i : Fin r₁), Fin.natAdd r₁ j ≠ Fin.castAdd r i := fun j i h => by
      have := congrArg Fin.val h
      have := i.2
      simp only [Fin.val_natAdd, Fin.val_castAdd] at *
      omega
    choose ρ₁ h_le_7006 using bounded_reduction_comp s1
    choose ρ₂ h_ne_zero_1154 using bounded_reduction_comp s2
    refine ⟨fun k => (ρ₁ k.1, k.2 ∘ Sum.map (Fin.castAdd g) (Fin.castAdd g)),
      fun k => (ρ₂ k.1, k.2 ∘ Sum.map (Fin.natAdd g₁) (Fin.natAdd g₁)), fun s hs T hT k => ?_, fun k₁ k₂ h => ?_⟩
    · rw [coefficient_eq_rational_witness, coefficient_eq_rational_witness, coefficient_eq_rational_witness, witness_of_cone_sum_swap hs hT]
      congr 2 <;> funext j <;> rcases j with j | j <;> refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
        simp [matrix_exponent_weight, cone_add_add_swap, h_le_7006, h_ne_zero_1154]
    · obtain ⟨o, def_101, ist_100⟩ : ∃ o : analytic_index_space (r₁ + r), exi_110 o ∘ Fin.castAdd r = exi_110 k₁.1 ∧ exi_110 o ∘ Fin.natAdd r₁ = exi_110 k₂.1 := by
        rcases h with h | h <;> rw [h]
        exacts [(exists_reduction_factorization s2 (fun j i => (hd i j).symm) _).imp fun _ => And.symm, exists_reduction_factorization s1 hd _]
      refine ⟨(o, Sum.elim (Fin.append (k₁.2 ∘ .inl) (k₂.2 ∘ .inl)) (Fin.append (k₁.2 ∘ .inr) (k₂.2 ∘ .inr))),
        Prod.ext (has_lattice_difference_of_proportional ((h_le_7006 o).trans def_101)) (funext ?_), Prod.ext (has_lattice_difference_of_proportional ((h_ne_zero_1154 o).trans ist_100)) (funext ?_)⟩ <;>
        rintro (i | i) <;> simp

end is_admissible_matrix.B
