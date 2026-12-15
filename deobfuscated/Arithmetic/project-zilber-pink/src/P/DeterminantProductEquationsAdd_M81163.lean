import P.ExistsIntermediateFieldDescent_M45589
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry NumberField
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds OrthogonalMatrixSplitting bounded_lift_relation bounded_period_condition witt_coordinate_bound_3 finite_family_number_field_valuation_condition number_field_valuation_condition_167 integral_differential_tensor_lattice valuation_subspace_2 ht DifferentialHeightData matrix_subspace_map_condition preserves_tagged_data TorusCoordinateRealization valuation_pair_condition_2 FiniteVariableFamily witt_lift_valuation_level_condition Gal_100 InvolutionPreservingRepresentation map_mod_principal)
open is_admissible_matrix.complex_span_of_rational_vectors (ArithmeticProjectorData norm_sq_mul_pow_le_sum_of_squares Ext intermediate_field_relation_hypothesis norm_bound_galois_field_condition exists_local_siegel_curve_relations eigenvalue_matrix_condition number_field_condition_1)
open is_admissible_matrix.galois_equivariant_correspondence_growth.G (arithmetic_analytic_parametrization_base_change map_mem_matrix_span map_scalar_extension_mem mem_complex_span_iff_forall_linear_map mem_of_matrix_base_change_mem commutator_mem_extension lie_of_predicate ad_mem_of_mem_derivation_residue mem_normalizer_iff_commutator exists_continuous_polynomial_divided_difference eventually_bounded_family_relation_of_mem_adjoin pp ArithmeticAnalyticParametrization)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def exists_homogenization (x : ℂ) : ℝ := complex_vector_height ![1, x]
section
variable (h0 : integral_differential_tensor_lattice) (k : Equ_100) [NumberField k] {x y : ℂ}
include h0
theorem normalized_height_eq_log_height_div_degree (x : k) : exists_homogenization x = Height.logHeight₁ x / Module.finrank ℚ k :=
  ((h0.1 _ _).1 _ ⟨k, inferInstance, ![1, x], 1, one_ne_zero, Function.ne_iff.2 ⟨0, by simp⟩,
    fun i => by fin_cases i <;> simp, by
      rw [Height.logHeight_swap, Height.logHeight₁_eq_logHeight,
        div_mul_cancel₀ _ (Nat.cast_ne_zero.2 Module.finrank_pos.ne')]⟩).1
theorem homogenization_nonneg (hx : x ∈ k) : 0 ≤ exists_homogenization x :=
  (normalized_height_eq_log_height_div_degree h0 k ⟨x, hx⟩).symm ▸ div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
theorem bounded_algebraic_integer_mul (hx : x ∈ k) (hy : y ∈ k) : exists_homogenization (x * y) ≤ exists_homogenization x + exists_homogenization y := by
  rw [normalized_height_eq_log_height_div_degree h0 k ⟨x, hx⟩, normalized_height_eq_log_height_div_degree h0 k ⟨y, hy⟩, ← add_div]
  rw [show x * y = ((⟨x, hx⟩ * ⟨y, hy⟩ : k) : ℂ) from rfl, normalized_height_eq_log_height_div_degree h0 k]
  exact div_le_div_of_nonneg_right (Height.logHeight₁_mul_le _ _) (Nat.cast_nonneg _)
theorem height_zpow_2 (hx : x ∈ k) (n : ℤ) : exists_homogenization (x ^ n) = n.natAbs * exists_homogenization x := by
  rw [normalized_height_eq_log_height_div_degree h0 k ⟨x, hx⟩, ← mul_div_assoc, ← Height.logHeight₁_zpow, ← normalized_height_eq_log_height_div_degree h0 k]
  exact congrArg exists_homogenization (map_zpow₀ (algebraMap k ℂ) ⟨x, hx⟩ n).symm
theorem scaled_correction_lift (hx : x ∈ k) {n : ℤ} (n0 : n ≠ 0) : exists_homogenization x ≤ exists_homogenization (x ^ n) := by
  rw [height_zpow_2 h0 k hx]
  exact le_mul_of_one_le_left (homogenization_nonneg h0 k hx) (Nat.one_le_cast.2 (Int.natAbs_pos.2 n0))
variable {k} {κ : Type} [Fintype κ]
theorem height_eq_of_complex_coordinates_eq (y : κ → k) : ht y = ∑ i, exists_homogenization (y i) := by simp only [ht, normalized_height_eq_log_height_div_degree h0 k, Finset.sum_div]
theorem coordinate_height_le_2 (y : κ → k) (i : κ) : exists_homogenization (y i) ≤ ht y :=
  height_eq_of_complex_coordinates_eq h0 y ▸ Finset.single_le_sum (f := fun i => exists_homogenization (y i)) (fun j _ => homogenization_nonneg h0 k (y j).2) (Finset.mem_univ i)
end

theorem integral_family_over_fraction_field {a : ℤ} (a0 : a ≠ 0) (b : ℂ) : ∃ S : Finset ℂ, S.card ≤ a.natAbs ∧ ∀ x, x ^ a = b → x ∈ S := by
  have key : ∀ (n : ℕ) (b : ℂ), 0 < n → ∃ S : Finset ℂ, S.card ≤ n ∧ ∀ x, x ^ n = b → x ∈ S := fun n b h =>
    ⟨(Polynomial.nthRoots n b).toFinset, (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots n b),
      fun x e => Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots h).2 e)⟩
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · simpa using key n b (by omega)
  · simpa [inv_eq_iff_eq_inv] using key n b⁻¹ (by omega)
theorem exists_extension_finrank_le (k : Equ_100) [FiniteDimensional ℚ k] {a : ℤ} (a0 : a ≠ 0) {x : ℂ} (h : x ^ a ∈ k) : ∃ K : Equ_100,
    FiniteDimensional ℚ K ∧ k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * a.natAbs ∧ x ∈ K := by
  classical
  obtain ⟨S, c, m⟩ := integral_family_over_fraction_field a0 (x ^ a)
  obtain ⟨K, a, b, d, e⟩ := coordinate_reduction_hom k Unit (fun _ => x) (S.image fun y _ => y) fun σ hσ =>
    Finset.mem_image_of_mem (fun y (_ : Unit) => y) (m _ (by rw [← map_zpow₀, hσ _ h]))
  exact ⟨K, a, b, d.trans (Nat.mul_le_mul_left _ (Finset.card_image_le.trans c)), e ()⟩
theorem determinant_product_equations_add (a b : ℂ) : ex (a + b) = ex a * ex b := by simp [ex, mul_add, exp_add]
theorem ex_zpow (a : ℂ) (n : ℤ) : ex (n * a) = ex a ^ n := by rw [ex, ex, ← exp_int_mul]; congr 1; ring
theorem ex_pow_succ_ne_zero (a : ℂ) : ex a ≠ 0 := exp_ne_zero _
theorem ex_zero_2 : ex 0 = 1 := by simp [ex]
theorem exponential_preimage_exists {x : ℂ} (h : x ≠ 0) : ∃ w, ex w = x :=
  ⟨log x / (2 * Real.pi * I), by rw [ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log h]⟩

def ideal_bounds_of_representation {R : Type} [CommRing R] (f : InvolutionPreservingRepresentation r → R) : IteratedIdealBounds r R := of fun i j =>
  if i = j then 2 * f ⟨(i, i), le_rfl⟩ else f ⟨(min i j, max i j), min_le_max⟩ - f ⟨(i, i), le_rfl⟩ - f ⟨(j, j), le_rfl⟩
theorem representation_matrix_symm {R : Type} [CommRing R] (f : InvolutionPreservingRepresentation r → R) : (ideal_bounds_of_representation f).IsSymm := IsSymm.ext fun i j => by
  by_cases e : i = j
  · rw [e]
  · simp only [ideal_bounds_of_representation, of_apply, if_neg e, if_neg (Ne.symm e), min_comm j, max_comm j]; ring
theorem quadratic_pair_recovers_coefficient {R : Type} [CommRing R] (f : InvolutionPreservingRepresentation r → R) (m : InvolutionPreservingRepresentation r) :
    (fun j => if j = m.1.1 ∨ j = m.1.2 then (1 : R) else 0) ⬝ᵥ ideal_bounds_of_representation f *ᵥ (fun j => if j = m.1.1 ∨ j = m.1.2 then 1 else 0) =
      2 * f m := by
  obtain ⟨⟨i, j⟩, h⟩ := m
  rcases eq_or_ne i j with rfl | weighted_polynomial_degree
  · have e : (fun k => if k = i ∨ k = i then (1 : R) else 0) = Pi.single i 1 := by ext k; simp [Pi.single_apply]
    simp only [e, single_dotProduct, mulVec_single_one, col_apply, one_mul]
    simp [ideal_bounds_of_representation]
  have e : (fun k => if k = i ∨ k = j then (1 : R) else 0) = Pi.single i 1 + Pi.single j 1 := by
    ext k
    by_cases a : k = i
    · subst a; simp [weighted_polynomial_degree]
    · by_cases b : k = j
      · subst b; simp [a]
      · simp [a, b]
  simp only [e, mulVec_add, add_dotProduct, single_dotProduct, mulVec_single_one, col_apply, Pi.add_apply]
  simp [ideal_bounds_of_representation, weighted_polynomial_degree, weighted_polynomial_degree.symm, min_eq_left h, max_eq_right h, min_eq_right h, max_eq_left h]
  ring
def centralizer_commute_image (S : WittCoordinateLift r) (o : analytic_index_space r) : ℂ := (fun j => (exi_110 o j : ℂ)) ⬝ᵥ S *ᵥ fun j => (exi_110 o j : ℂ)
theorem centralizer_coordinate_smul (c : ℂ) (S : WittCoordinateLift r) (o : analytic_index_space r) : centralizer_commute_image (c • S) o = c * centralizer_commute_image S o := by simp [centralizer_commute_image, smul_mulVec]
theorem centralizer_image_none (S : WittCoordinateLift r) : centralizer_commute_image S none = 0 := by simp [centralizer_commute_image, exi_110, dotProduct]
theorem some_coordinate_eq_double (f : InvolutionPreservingRepresentation r → ℂ) (m : InvolutionPreservingRepresentation r) : centralizer_commute_image (ideal_bounds_of_representation f) (some m) = 2 * f m := by
  rw [← quadratic_pair_recovers_coefficient]; simp only [centralizer_commute_image, exi_110, Option.elim, apply_ite (Rat.cast : ℚ → ℂ), Rat.cast_one, Rat.cast_zero]

section
variable (E : Ext)
include E
theorem co_add_idempotent_glue (M : ℕ) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) {S : WittCoordinateLift r} (hS : S.IsSymm) (k : is_admissible_complex_matrix g r M) :
    co M (T + idempotent_glue_mul g S) k = co M T k * ex (centralizer_commute_image S k.1 / 2) := by
  obtain ⟨m, e1, e2, spe_100, -⟩ := shift E hT hS
  rw [(((E.b.2.1 g r).1 _ m).2.2.2 M k).1, (((E.b.2.1 g r).1 _ hT).2.2.2 M k).1, e1, e2, spe_100, mul_assoc, ← determinant_product_equations_add,
    ← add_div, add_mulVec, dotProduct_add]
  rfl
theorem first_factor_comparison {𝔲 𝔳 : Sub r} (h : 𝔲 ≤ 𝔳) : bounded_doubled_coordinates g 𝔲 ≤ bounded_doubled_coordinates g 𝔳 := fun _ x =>
  ((exists_generated_affine_relation E).1 x).elim fun S s => (exists_generated_affine_relation E).2 ⟨S, h s.1, s.2⟩
theorem doubled_coordinates_index_bound {𝔳 : Sub r} (h : OrthogonalMatrixSplitting 𝔳) : lie_index_condition id (bounded_doubled_coordinates g 𝔳) ∧ ∀ N, finite_index_span_condition 𝔳 N → finite_index_span_condition (bounded_doubled_coordinates g 𝔳).toSubmodule N := by
  have t : IndicatorDecomposition (⊥ : Lie 0) (⊥ : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power 0 r ℚ)) 𝔳 := ⟨fun _ _ => Subsingleton.elim _ _, h,
    fun _ _ _ _ => Subsingleton.elim _ _, fun v _ w _ => by rw [Subsingleton.elim v w, bilinear_operation_bound, sub_self]; exact zero_mem _⟩
  have i : Function.Injective (Fin.elim0 : Fin 0 → Fin g) := fun a => a.elim0
  have e : bounded_doubled_coordinates g 𝔳 = lie_pushforward (ih r Fin.elim0) (mk false ⊥ ⊥ 𝔳) := LieSubalgebra.ext _ _ fun A => by
    simp [exists_generated_affine_relation E, mem_lie_pushforward_iff (inj_of_index_embedding i), mem_zero_block_iff E t, embed_block_matrix, up_zero]
  rw [e]
  exact ⟨lie_index_condition_of_disjoint E t i fun _ b => b.elim0, fun N s => finite_index_span_lie_pushforward (inj_of_index_embedding i) (finite_index_span_of_submodule_condition E ⟨t, bot_le, bot_le, s⟩)⟩
theorem witt_splitting_of_transform {𝔲 𝔳 : Sub r} (hu : OrthogonalMatrixSplitting 𝔲) {T T₁ : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (le : bounded_doubled_coordinates g 𝔳 ≤ witt_lie_lift 𝔲 T)
    (h : T₁ ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔳) T) : witt_lie_lift (𝔲 ⊔ 𝔳) T₁ ≤ witt_lie_lift 𝔲 T := by
  refine sup_le (((E.scaled_det_eq_of_mem_span.2.2.2.2.1 g r).2.2 T₁ h.1).2.1 _ ?_) fun x y => ?_
  · simpa using add_mem (mem_complexification_mono le h.2) (((E.scaled_det_eq_of_mem_span.2.2.2.2.1 g r).2.2 T hT).2.2.2.2.2 𝔲 hu).1.2.2
  · obtain ⟨_, s0, rfl⟩ := (exists_generated_affine_relation E).1 y
    obtain ⟨S, s, S', s', rfl⟩ := Submodule.mem_sup.1 s0
    simpa [witt_lie_lift, block_matrix_add _ _ _ _ _ _ _ _ E.scaled_det_eq_of_mem_span.1] using add_mem ((le_sup_right : bounded_doubled_coordinates g 𝔲 ≤ witt_lie_lift 𝔲 T) ((exists_generated_affine_relation E).2 ⟨S, s, rfl⟩) :
      _ ∈ witt_lie_lift 𝔲 T) (le ((exists_generated_affine_relation E).2 ⟨S', s', rfl⟩))
theorem exists_transform_lift_2 {𝔳 : Sub r} (h : OrthogonalMatrixSplitting 𝔳) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) {A : upper_half_plane_relation (g + r) ℂ}
    (x : transfer_invariant_valuation_predicate T - A ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (bounded_doubled_coordinates g 𝔳)) : ∃ X ∈ theta_coordinate_value_pow_four_transform g r, transfer_invariant_valuation_predicate X = A := by
  obtain ⟨S, s, e⟩ := (exists_block_representation_1 E).1 (neg_mem x)
  obtain ⟨X, a, b⟩ := specialize_of_kernel_inclusion E hT (symmetric_of_mem_extended_subspace h s)
  exact ⟨X, a, by rw [b, ← e]; abel⟩
theorem period_lift_comparison (card_budget_le : analytic_continuation_condition_4) {𝔲 𝔳 : Sub r} (hu : OrthogonalMatrixSplitting 𝔲) (wed_100 : OrthogonalMatrixSplitting 𝔳) {N : ℕ} (s : finite_index_span_condition 𝔳 N) {T T' T₁ T₁' : WittCoordinateLift (g + r)}
    (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (hT' : T' ∈ theta_coordinate_value_pow_four_transform g r) (le : bounded_doubled_coordinates g 𝔳 ≤ witt_lie_lift 𝔲 T') (h : T₁ ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔳) T)
    (h' : T₁' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔳) T') {Y : ℝ} (nb : bounded_lift_relation (𝔲 ⊔ 𝔳) Y T₁ T₁') : bounded_lift_relation 𝔲 (N + Y) T T' := by
  obtain ⟨𝔞, N₀, hN, ad, sz, fib⟩ := nb
  obtain ⟨nil, sp⟩ := doubled_coordinates_index_bound E (g := g) wed_100
  have gb : ∀ {X X' : WittCoordinateLift (g + r)}, X ∈ theta_coordinate_value_pow_four_transform g r → X' ∈ theta_coordinate_value_pow_four_transform g r →
      polynomial_sum_bound X X' ∈ theta_coordinate_value_pow_four_transform _ _ ∧ transfer_invariant_valuation_predicate (polynomial_sum_bound X X') = sum_root_multiplicity_eq_degree (transfer_invariant_valuation_predicate X) (transfer_invariant_valuation_predicate X') := fun x y =>
    ⟨((card_budget_le _ r _ r).1 _ _).1.2 ⟨x, y⟩, ((card_budget_le _ r _ r).1 _ _).2.2 (((card_budget_le _ r _ r).1 _ _).1.2 ⟨x, y⟩)⟩
  obtain ⟨𝔮, par, z, cartier_operator_of_perfect_field⟩ := polynomial_expression_reindex Function.injective_id nil nil ad.2.1 (homogeneous_bound_prod_pow sz (Nat.le_add_left N₀ N))
    (sp _ (finite_index_span_condition_mono s (Nat.le_add_right N N₀))) (sp _ (finite_index_span_condition_mono s (Nat.le_add_right N N₀)))
  simp only [index_lift_id, upi_100] at cartier_operator_of_perfect_field
  refine ⟨𝔮, N + N₀, by push_cast; linarith, ⟨(gb hT hT').1, par, (gb hT hT').2 ▸ (cartier_operator_of_perfect_field _ _).2
    ⟨_, _, (gb h.1 h'.1).2 ▸ ad.2.2, by simpa using neg_mem h.2, by simpa using neg_mem h'.2⟩⟩, z,
    fun U ⟨mU, hU⟩ W mem_sup_multiples_iff add_lt_of_lt_1 => ⟨mem_sup_multiples_iff, ?_⟩⟩
  obtain ⟨A', A, hA, n', n⟩ := (cartier_operator_of_perfect_field _ _).1 ((gb mU mem_sup_multiples_iff).2 ▸ add_lt_of_lt_1.2.2)
  obtain ⟨X', x', rfl⟩ := exists_transform_lift_2 E wed_100 mU n'
  obtain ⟨X, x, rfl⟩ := exists_transform_lift_2 E wed_100 mem_sup_multiples_iff n
  have := (fib X' ⟨x', by
    convert sub_mem (mem_complexification_mono (first_factor_comparison E le_sup_left) hU) (mem_complexification_mono (first_factor_comparison E le_sup_right) (add_mem n' h.2)) using 1
    abel⟩ X x ⟨(gb x' x).1, ad.2.1, (gb x' x).2 ▸ hA⟩).2
  convert add_mem (mem_complexification_mono (witt_splitting_of_transform E hu hT' le h') this) (mem_complexification_mono le (add_mem n h'.2)) using 1
  abel
theorem period_bound_add {𝔲 𝔳 : Sub r} (hu : OrthogonalMatrixSplitting 𝔲) (le : 𝔳 ≤ 𝔲) {N B : ℕ} (s : finite_index_span_condition 𝔳 N) {T T₁ : WittCoordinateLift (g + r)}
    (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (h : T₁ ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔳) T) (i : bounded_period_condition 𝔲 B T₁) : bounded_period_condition 𝔲 (N + B) T := by
  obtain ⟨𝔫, exists_spanning_field_generators, sub, exists_bezout_on_zero_locus, sz⟩ := i
  have wed_100 : OrthogonalMatrixSplitting 𝔳 := fun S x => hu S (le x)
  obtain ⟨nil, sp⟩ := doubled_coordinates_index_bound E (g := g) wed_100
  obtain ⟨𝔮, par, z, cartier_operator_of_perfect_field⟩ := exists_local_analytic_test Function.injective_id nil exists_spanning_field_generators.2.1 (homogeneous_bound_prod_pow sz (Nat.le_add_left B N))
    (sp _ (finite_index_span_condition_mono s (Nat.le_add_right N B)))
  simp only [index_lift_id, upi_100] at cartier_operator_of_perfect_field
  have exists_square_decomposition_of_quartic : bounded_doubled_coordinates g 𝔳 ≤ witt_lie_lift 𝔲 T := (first_factor_comparison E le).trans le_sup_right
  have ad : ∀ {𝔩 : Lie (g + r)} {X}, is_admissible_matrix.lie_subspace_compatible 𝔩 X → ∀ a ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩, transfer_invariant_valuation_predicate X * a - a * transfer_invariant_valuation_predicate X ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩 := fun x a y =>
    image_complex_span_mem (LinearMap.mulLeft ℂ _ - LinearMap.mulRight ℂ _) _ x.2.2 y
  refine ⟨𝔮, ⟨hT, par, fun A x => ?_⟩, fun X x => ⟨x.1, ?_⟩, fun x => exists_bezout_on_zero_locus fun X y => ⟨y.1, ?_⟩, z⟩
  · obtain ⟨a, y, n⟩ := (cartier_operator_of_perfect_field _).1 (base_change_mem_complex_lie x)
    refine (cartier_operator_of_perfect_field _).2 ⟨_, ad exists_spanning_field_generators a y, ?_⟩
    have b := commutator_mem_extension (commutator_mem_of_pushforward Function.injective_id nil exists_spanning_field_generators.2.1) a ((mem_pushforward_iff_exists_lift (inj_of_index_embedding Function.injective_id)).2
      ⟨a, y, by rw [index_lift_id, upi_100]⟩) _ h.2
    convert add_mem (ad (((E.scaled_det_eq_of_mem_span.2.2.2.2.1 g r).2.2 T hT).2.2.2.2.2 𝔳 wed_100).2.1 _ n) b using 1
    noncomm_ring
  · obtain ⟨a, y, n⟩ := (cartier_operator_of_perfect_field _).1 x.2
    obtain ⟨X₁, x₁, e⟩ := exists_transform_lift_2 E wed_100 x.1 (A := transfer_invariant_valuation_predicate T₁ + a) (by convert sub_mem n h.2 using 1; abel)
    have := (sub ⟨x₁, by simpa [e] using y⟩).2
    rw [e, add_sub_cancel_left, ← sup_eq_left.2 le] at this
    simpa using add_mem (mem_complexification_mono (witt_splitting_of_transform E hu hT exists_square_decomposition_of_quartic h) this) (mem_complexification_mono exists_square_decomposition_of_quartic n)
  · have := (x ⟨y.1, (cartier_operator_of_perfect_field _).2 ⟨_, y.2, by simpa using h.2⟩⟩).2
    simpa using sub_mem this (mem_complexification_mono (first_factor_comparison E le) h.2)
theorem period_sequence_compatibility {𝔲 : Sub r} {Γ : Subgroup (GermExpressionBound (g + r))} (hΓ : ∀ γ ∈ Γ, laurent_series_compatible γ) {T T' T₁ T₁' : WittCoordinateLift (g + r)}
    (hT' : T' ∈ theta_coordinate_value_pow_four_transform g r) (h : T₁ ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T) (h' : T₁' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T')
    (o : T₁' ∈ mem_of_iterate_smul_relation Γ (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T₁)) : T' ∈ mem_of_iterate_smul_relation Γ (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) T) := by
  obtain ⟨γ, hγ, X, x, rfl⟩ := o
  obtain ⟨-, a, -, b⟩ := E.scaled_det_eq_of_mem_span.2.2.2.2.2.1 g r _ ((E.scaled_det_eq_of_mem_span.2.1 g r).2.2.1 γ (hΓ γ hγ)).1
  have : T' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g 𝔲) (arithmeticAction_1 γ.1 X) := ⟨hT', by simpa using neg_mem h'.2⟩
  rw [(E.fr.hL2 _).1, ← ((b _ _ (a 𝔲)).2.2 X x.1).2.2.1] at this
  obtain ⟨X', x', rfl⟩ := this
  exact ⟨γ, hγ, X', ⟨x'.1, by simpa using add_mem (add_mem x'.2 x.2) h.2⟩, ((E.fr.hL2 _).1 _ _).symm⟩
end
end is_admissible_matrix.PointedDifferentialAlgebra
