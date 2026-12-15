import P.DeterminantProductEquationsAdd_M81163
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry NumberField
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds OrthogonalMatrixSplitting bounded_lift_relation bounded_period_condition witt_coordinate_bound_3 finite_family_number_field_valuation_condition number_field_valuation_condition_167 integral_differential_tensor_lattice valuation_subspace_2 ht DifferentialHeightData matrix_subspace_map_condition preserves_tagged_data TorusCoordinateRealization valuation_pair_condition_2 FiniteVariableFamily witt_lift_valuation_level_condition Gal_100 InvolutionPreservingRepresentation map_mod_principal)
open is_admissible_matrix.complex_span_of_rational_vectors (ArithmeticProjectorData norm_sq_mul_pow_le_sum_of_squares Ext intermediate_field_relation_hypothesis norm_bound_galois_field_condition exists_local_siegel_curve_relations eigenvalue_matrix_condition number_field_condition_1)
open is_admissible_matrix.galois_equivariant_correspondence_growth.G (arithmetic_analytic_parametrization_base_change map_mem_matrix_span map_scalar_extension_mem mem_complex_span_iff_forall_linear_map mem_of_matrix_base_change_mem commutator_mem_extension lie_of_predicate ad_mem_of_mem_derivation_residue mem_normalizer_iff_commutator exists_continuous_polynomial_divided_difference eventually_bounded_family_relation_of_mem_adjoin pp ArithmeticAnalyticParametrization)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def period_witness_condition (M : ℕ) (T : WittCoordinateLift (g + r)) (O : ValuationSubring ℂ) (c : analytic_index_space r → FiniteRelationWitnesses g M) : Prop :=
  ∀ o c', O.valuation (co M T (o, c')) ≤ O.valuation (co M T (o, c o))
def is_integrally_closed_mv_polynomial_fin {M : ℕ} (c : analytic_index_space r → FiniteRelationWitnesses g M) (m : InvolutionPreservingRepresentation r) : is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M := ((some m, c (some m)), (none, c none))
def has_prescribed_valuation_exponents (M : ℕ) (T : WittCoordinateLift (g + r)) (k : Equ_100) (c : analytic_index_space r → FiniteRelationWitnesses g M) (a : InvolutionPreservingRepresentation r → ℤ) (O : ValuationSubring ℂ) : Prop :=
  O.valuation (M : ℂ) = 1 ∧ witt_lift_valuation_level_condition M T O ∧ period_witness_condition M T O c ∧ a ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧ π ≠ 0 ∧
    ∀ m, O.valuation (definable_coordinate_bounds (co M T) (is_integrally_closed_mv_polynomial_fin c m)) = O.valuation (π : ℂ) ^ a m
def transfer_of_algebraic_independent_images (a : InvolutionPreservingRepresentation r → ℤ) : IteratedIdealBounds r ℚ := (ideal_bounds_of_representation a).map Int.cast

theorem eq_one_of_zpow_eq_one {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {x : Γ} {a : ℤ} (a0 : a ≠ 0) (h : x ^ a = 1) : x = 1 := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg a
  · exact (pow_eq_one_iff_of_nonneg zero_le (by omega)).1 ((zpow_natCast x n).symm.trans h)
  · exact (pow_eq_one_iff_of_nonneg (n := n) zero_le (by omega)).1 (inv_eq_one.1 (by rwa [_root_.zpow_neg, zpow_natCast] at h))
theorem prod_zpow_eq_zpow_sum {Γ ι : Type} [CommGroupWithZero Γ] {x : Γ} (h : x ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, x ^ f i = x ^ ∑ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ h]
theorem valuation_coordinate_identity {M : ℕ} {T : WittCoordinateLift (g + r)} {O : ValuationSubring ℂ} {c : analytic_index_space r → FiniteRelationWitnesses g M} (b : period_witness_condition M T O c) {a : InvolutionPreservingRepresentation r → ℤ}
    {γ : O.ValueGroup} (h_ne_zero_397 : γ ≠ 0) (h : ∀ m, O.valuation (definable_coordinate_bounds (co M T) (is_integrally_closed_mv_polynomial_fin c m)) = γ ^ a m) {𝔲 : Sub r} {κ : IteratedIdealBounds r ℚ}
    (hκ : κ ∈ 𝔲) (e : ∀ m, map_mod_principal κ m = a m) : ¬ Gal_100 M 𝔲 T O := by
  rintro ⟨χ, c', h1, h2, h3⟩
  have v : ∀ o, O.valuation (co M T (o, c' o)) = O.valuation (co M T (o, c o)) := fun o => le_antisymm (b _ _) (h2 _ _)
  have z : ∑ m, a m * χ m = 0 := by
    have := h1 κ hκ
    simp only [e, mul_comm (χ _ : ℚ)] at this
    exact_mod_cast this
  refine h3 ?_
  rw [map_prod, ← zpow_zero γ, ← z, ← prod_zpow_eq_zpow_sum h_ne_zero_397]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [map_zpow₀, map_div₀, v, v, ← map_div₀, _root_.zpow_mul, ← h]
  rfl
theorem exists_valuation_uniformizer (k : Equ_100) [NumberField k] {O : ValuationSubring ℂ} {p : ℕ} (p0 : p ≠ 0) (h : O.valuation (p : ℂ) < 1) :
    ∃ π : k, O.valuation (π : ℂ) < 1 ∧ π ≠ 0 ∧ ∀ x : k, x ≠ 0 → ∃ a : ℤ, O.valuation (x : ℂ) = O.valuation (π : ℂ) ^ a := by
  obtain ⟨π, a, b, -, c⟩ := weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.eventually_norm_sub_fderiv_le_second_variable (O.comap (algebraMap k ℂ)) (Nat.cast_ne_zero.2 p0)
    ((weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.valuation_comap_lt_one_iff_map_lt_one _ O _).2 (by rwa [map_natCast]))
  have key : ∀ x ∈ O.comap (algebraMap k ℂ), x ≠ 0 → ∃ n : ℕ,
      O.valuation (algebraMap k ℂ x) = O.valuation (algebraMap k ℂ π) ^ n := fun x m x0 => (c x m x0).imp fun n e => by
    rw [← map_pow] at e
    rw [← map_pow, ← map_pow]
    exact le_antisymm ((weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.residue_finrank_bound_of_degree _ O _ _).1 e.le) ((weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.residue_finrank_bound_of_degree _ O _ _).1 e.ge)
  refine ⟨π, (weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.valuation_comap_lt_one_iff_map_lt_one _ O _).1 b, a, fun x x0 => ((O.comap (algebraMap k ℂ)).mem_or_inv_mem x).elim (fun m => ?_)
    fun m => ?_⟩
  · obtain ⟨n, e⟩ := key x m x0
    exact ⟨n, e.trans (zpow_natCast _ n).symm⟩
  · obtain ⟨n, e⟩ := key _ m (inv_ne_zero x0)
    rw [map_inv₀, map_inv₀, inv_eq_iff_eq_inv] at e
    exact ⟨-n, e.trans (by rw [_root_.zpow_neg, zpow_natCast]; rfl)⟩
theorem half_transfer_recovers_coordinates (a : InvolutionPreservingRepresentation r → ℤ) (m : InvolutionPreservingRepresentation r) : map_mod_principal ((2 : ℚ)⁻¹ • transfer_of_algebraic_independent_images a) m = a m := by
  have : transfer_of_algebraic_independent_images a = ideal_bounds_of_representation fun m => (a m : ℚ) := by ext i j; simp [transfer_of_algebraic_independent_images, ideal_bounds_of_representation, apply_ite (Int.cast : ℤ → ℚ)]
  rw [map_mod_principal, smul_mulVec, dotProduct_smul, this, quadratic_pair_recovers_coefficient, smul_eq_mul]
  ring
theorem orthogonal_splitting_span_singleton (a : InvolutionPreservingRepresentation r → ℤ) : OrthogonalMatrixSplitting (Submodule.span ℚ {transfer_of_algebraic_independent_images a}) := fun S h => by
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h
  exact ((representation_matrix_symm a).map _).smul c
theorem singleton_span_index_bound {a : InvolutionPreservingRepresentation r → ℤ} {n : ℕ} (h : ∀ m, |a m| ≤ n) : finite_index_span_condition (Submodule.span ℚ {transfer_of_algebraic_independent_images a}) (3 * n) :=
  Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_span_singleton_self _, ideal_bounds_of_representation a, fun i j => by
    have x := abs_le.1 (h ⟨(i, i), le_rfl⟩)
    have y := abs_le.1 (h ⟨(j, j), le_rfl⟩)
    have z := abs_le.1 (h ⟨(min i j, max i j), min_le_max⟩)
    simp only [ideal_bounds_of_representation, of_apply, abs_le]
    split_ifs <;> omega, rfl⟩)
theorem exists_bounded_polynomial_lift_2 {𝔩 : Lie (g + r)} {N : ℕ} (h : finite_index_span_condition 𝔩.toSubmodule N) : PolynomialExpressionBound 𝔩 N := ⟨1, galois_equivariant_correspondence_growth.G.laurent_series_compatible_one, le_trans h
  (Submodule.span_mono fun _ x => ⟨x.1, x.2.imp fun _ y => ⟨y.1, y.2.trans (by simp [exists_derivation_over_algebraic_extension])⟩⟩)⟩
theorem coefficient_rescaling_exists (E : Ext) (M : ℕ) (a : InvolutionPreservingRepresentation r → ℤ) {X : WittCoordinateLift (g + r)} (hX : X ∈ theta_coordinate_value_pow_four_transform g r) {η : ℂ} (h : η ≠ 0) :
    ∃ X₁ ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g (Submodule.span ℚ {transfer_of_algebraic_independent_images a})) X, (∀ i, co M X₁ i = co M X i * η ^ (i.1.elim 0 a : ℤ)) ∧
      ∀ i, definable_coordinate_bounds (co M X₁) i = definable_coordinate_bounds (co M X) i * η ^ ((i.1.1.elim 0 a : ℤ) - i.2.1.elim 0 a) := by
  obtain ⟨w, rfl⟩ := exponential_preimage_exists h
  have e : arithmetic_analytic_parametrization_base_change ℂ (transfer_of_algebraic_independent_images a) = ideal_bounds_of_representation fun m => (a m : ℂ) := by ext i j; simp [transfer_of_algebraic_independent_images, ideal_bounds_of_representation, apply_ite (Rat.cast : ℚ → ℂ)]
  have c : ∀ i, co M (X + idempotent_glue_mul g (w • arithmetic_analytic_parametrization_base_change ℂ (transfer_of_algebraic_independent_images a))) i = co M X i * ex w ^ (i.1.elim 0 a : ℤ) := fun ⟨o, c⟩ => by
    rw [e, co_add_idempotent_glue E M hX ((representation_matrix_symm _).smul w), centralizer_coordinate_smul, ← ex_zpow]
    congr 2
    cases o
    · simp [centralizer_image_none]
    · rw [some_coordinate_eq_double]; simp; ring
  refine ⟨_, ?_, c, fun i => by rw [definable_coordinate_bounds, definable_coordinate_bounds, c, c, zpow_sub₀ h, div_mul_div_comm]⟩
  rw [(((E.scaled_det_eq_of_mem_span.2.2.2.2.1 g r).2.2 X hX).2.2.2.2.2 _ (orthogonal_splitting_span_singleton a)).2.2.2]
  exact ⟨_, Submodule.smul_mem _ w (map_mem_matrix_span (Submodule.mem_span_singleton_self _)), rfl⟩

theorem torus_specialization_valuation_estimate (E : Ext) (h0 : integral_differential_tensor_lattice) (wt : FiniteVariableFamily) {M n q : ℕ} {A W : ℝ} (exists_preimage_of_mem_degree_zero : 0 < A) (eventually_zero_of_wronskian_eq_zero : 0 ≤ W)
    (hq : Fintype.card (is_admissible_complex_matrix g r M) ^ 2 ≤ q) {T T' : WittCoordinateLift (g + r)} {k : Equ_100} [NumberField k] {y y'} (hT : TorusCoordinateRealization M T k y)
    (hT' : TorusCoordinateRealization M T' k y') (c : analytic_index_space r → FiniteRelationWitnesses g M) {a : InvolutionPreservingRepresentation r → ℤ} (ha : ∀ m, |a m| ≤ n)
    (H : ∀ T₁ ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g (Submodule.span ℚ {transfer_of_algebraic_independent_images a})) T, ∀ T₁' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g (Submodule.span ℚ {transfer_of_algebraic_independent_images a})) T',
      ∀ (K : Equ_100) [NumberField K] z z', TorusCoordinateRealization M T₁ K z → TorusCoordinateRealization M T₁' K z' →
      DifferentialHeightData K (fun O => matrix_subspace_map_condition (definable_coordinate_bounds (co M T₁)) (definable_coordinate_bounds (co M T₁')) O ∧ witt_lift_valuation_level_condition M T₁' O ∧ ¬ Gal_100 M ⊥ T₁' O) (ht z / A + W)) :
    DifferentialHeightData k (fun O => matrix_subspace_map_condition (definable_coordinate_bounds (co M T)) (definable_coordinate_bounds (co M T')) O ∧ has_prescribed_valuation_exponents M T' k c a O)
      (n * (n * n * ((1 + q * (2 * n)) * (ht y / A + W)))) := by
  have frame_residual := ht_nonneg_of_number_field y
  refine differential_height_of_local (by positivity) ?_
  rintro O₁ ⟨-, -, -, -, a0, π₁, -, h_loc_21154, v₁⟩
  obtain ⟨m₁, a1⟩ := Function.ne_iff.1 a0
  have ana_103 : ∀ m, (a m).natAbs ≤ n := fun m => by have := abs_le.1 (ha m); omega
  have z0 : definable_coordinate_bounds (co M T') (is_integrally_closed_mv_polynomial_fin c m₁) ≠ 0 := fun e => by
    have := v₁ m₁
    rw [e, map_zero] at this
    exact zpow_ne_zero _ ((map_ne_zero _).2 fun x => h_loc_21154 (Subtype.ext x)) this.symm
  obtain ⟨η, eta_pos, hη⟩ : ∃ η : ℂ, η ≠ 0 ∧ η ^ a m₁ = (definable_coordinate_bounds (co M T') (is_integrally_closed_mv_polynomial_fin c m₁))⁻¹ := by
    obtain ⟨w, e⟩ := exponential_preimage_exists (inv_ne_zero z0)
    exact ⟨ex (w / a m₁), ex_pow_succ_ne_zero _, by rw [← ex_zpow, mul_div_cancel₀ _ (Int.cast_ne_zero.2 a1), e]⟩
  obtain ⟨T₁', w', c', r'⟩ := coefficient_rescaling_exists E M a hT'.1 eta_pos
  obtain ⟨S, cS, power_series_ideal_1⟩ := integral_family_over_fraction_field a1 (definable_coordinate_bounds (co M T) (is_integrally_closed_mv_polynomial_fin c m₁))⁻¹
  have projector_data_fst : ∀ (σ : ℂ ≃+* ℂ) x, (definable_coordinate_bounds (co M T') = fun i => σ (definable_coordinate_bounds (co M T) i)) → σ x = η →
      x ^ a m₁ = (definable_coordinate_bounds (co M T) (is_integrally_closed_mv_polynomial_fin c m₁))⁻¹ := fun σ x e h => σ.injective (by rw [map_zpow₀, h, hη, e, map_inv₀])
  refine differential_height_data_mono (differential_height_of_finite_cover wt S (fun x O => has_prescribed_valuation_exponents M T' k c a O ∧ ∃ σ, preserves_tagged_data O σ ∧
    (definable_coordinate_bounds (co M T') = fun i => σ (definable_coordinate_bounds (co M T) i)) ∧ σ x = η) (fun x _ => differential_height_of_local (by positivity) ?_)
    fun O _ ⟨⟨σ, i, e⟩, b⟩ => ⟨σ.symm η, power_series_ideal_1 _ (projector_data_fst σ _ e (σ.apply_symm_apply η)), b, σ, i, e, σ.apply_symm_apply η⟩)
    (fun _ => id) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (cS.trans (ana_103 m₁))) (by positivity))
  rintro O₂ ⟨-, σ₂, -, e₂, x₂⟩
  have hx := projector_data_fst σ₂ x e₂ x₂
  have mk : ∀ i, definable_coordinate_bounds (co M T) i ∈ k := fun i => hT.2.2 i ▸ (y i).2
  have mk' : ∀ i, definable_coordinate_bounds (co M T') i ∈ k := fun i => hT'.2.2 i ▸ (y' i).2
  obtain ⟨K₁, _, l₁, d₁, n₁⟩ := exists_extension_finrank_le k a1 (hη ▸ inv_mem (mk' _))
  obtain ⟨K, _, l₂, d₂, n₂⟩ := exists_extension_finrank_le K₁ a1 (hx ▸ l₁ (inv_mem (mk _)))
  have := exists_extension_matrix_data K
  have le := l₁.trans l₂
  obtain ⟨T₁, w, -, r₁⟩ := coefficient_rescaling_exists E M a hT.1 (η := x) fun e => eta_pos (by rw [← x₂, e, map_zero])
  have tez_100 := H T₁ w T₁' w' K (fun i => ⟨_, mul_mem (le (mk i)) (zpow_mem n₂ _)⟩)
    (fun i => ⟨_, mul_mem (le (mk' i)) (zpow_mem (l₂ n₁) _)⟩) ⟨w.1, le hT.2.1, fun i => (r₁ i).symm⟩
    ⟨w'.1, le hT.2.1, fun i => (r' i).symm⟩
  refine differential_height_data_mono (((wt k).2.2.2 K _ _ (n * n) le).2 (d₂.trans ((Nat.mul_le_mul (d₁.trans
    (Nat.mul_le_mul_left _ (ana_103 m₁))) (ana_103 m₁)).trans_eq (by ring))) tez_100) ?_ ?_
  · rintro O ⟨⟨-, g_of_lefschetz_and_symmetric_operators, b, -, π, -, -, v⟩, σ, i, e, h⟩
    have one : O.valuation (π : ℂ) * O.valuation η = 1 := eq_one_of_zpow_eq_one a1 (by
      rw [mul_zpow, ← v, ← map_zpow₀, hη, ← map_mul, mul_inv_cancel₀ z0, map_one])
    refine ⟨⟨σ, i, funext fun j => by rw [r', r₁, map_mul, map_zpow₀, h, e]⟩, fun s => by simpa [c'] using g_of_lefschetz_and_symmetric_operators s,
      valuation_coordinate_identity (c := c) (a := 0) (fun o s => ?_) one_ne_zero (fun m => ?_) (zero_mem _) fun m => by simp [map_mod_principal]⟩
    · rw [c', c', map_mul, map_mul]
      exact mul_le_mul_left (b o s) _
    · rw [r', map_mul, map_zpow₀, v]
      simp [is_integrally_closed_mv_polynomial_fin, ← mul_zpow, one]
  · have hx' : exists_homogenization x ≤ ht y := (scaled_correction_lift h0 K n₂ a1).trans (by
      rw [hx, ← _root_.zpow_neg_one, height_zpow_2 h0 k (mk _), ← hT.2.2]; simpa using coordinate_height_le_2 h0 y _)
    have norm_bound_operator_action : ∀ o : analytic_index_space r, (o.elim 0 a : ℤ).natAbs ≤ n := by rintro (_ | m); exacts [Nat.zero_le n, ana_103 m]
    have s : ∑ i : is_admissible_complex_matrix g r M × is_admissible_complex_matrix g r M, exists_homogenization (definable_coordinate_bounds (co M T) i * x ^ ((i.1.1.elim 0 a : ℤ) - i.2.1.elim 0 a)) ≤
        ∑ i, (exists_homogenization (y i) + 2 * n * ht y) := Finset.sum_le_sum fun i _ => (bounded_algebraic_integer_mul h0 K (le (mk i)) (zpow_mem n₂ _)).trans (by
      rw [height_zpow_2 h0 K n₂, hT.2.2]
      refine add_le_add_right (mul_le_mul ?_ hx' (homogenization_nonneg h0 K n₂) (by positivity)) _
      exact_mod_cast (Int.natAbs_sub_le _ _).trans ((add_le_add (norm_bound_operator_action _) (norm_bound_operator_action _)).trans_eq (two_mul n).symm))
    rw [Finset.sum_add_distrib, ← height_eq_of_complex_coordinates_eq h0, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ← sq, nsmul_eq_mul] at s
    rw [height_eq_of_complex_coordinates_eq h0, Nat.cast_mul, mul_add (1 + _), ← mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right (s.trans ?_) exists_preimage_of_mem_degree_zero.le)
      (le_mul_of_one_le_left eventually_zero_of_wronskian_eq_zero (le_add_of_nonneg_right (by positivity)))) (by positivity)
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hq) (show 0 ≤ 2 * n * ht y by positivity)
    linarith

theorem auxiliary_height_inequality_1 {h h' A Z W q n t : ℝ} (h0 : 0 ≤ h) (exists_preimage_of_mem_degree_zero : 0 < A) (rational_matrix_subspace_power_bounds : 1 ≤ Z) (q0 : 0 ≤ q) (n0 : 0 < n)
    (hn : 3 * q ^ 2 * A ≤ n) (e : h' ≤ q * h) (ht : t ≤ Z * (h / (3 * A * Z) + W)) :
    h / (3 * A * Z) + W + (q * (h' / n) + t) ≤ h / A + (W + Z * W) := by
  have a : h / (3 * A * Z) ≤ h / (3 * A) := div_le_div_of_nonneg_left h0 (by positivity) (by nlinarith)
  have b : Z * (h / (3 * A * Z) + W) = h / (3 * A) + Z * W := by field_simp
  have c : q * (h' / n) ≤ h / (3 * A) := by
    rw [← mul_div_assoc, div_le_div_iff₀ n0 (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hn h0, mul_le_mul_of_nonneg_left e (mul_nonneg q0 exists_preimage_of_mem_degree_zero.le)]
  have d : h / A = 3 * (h / (3 * A)) := by field_simp
  linarith

set_option maxHeartbeats 400000 in
theorem valuation_of_tensor_lattice (E : Ext) (h0 : integral_differential_tensor_lattice) : galois_equivariant_correspondence_growth.number_field_valuation_condition_160 := by
  intro lw wt exists_integral_lift_of_integer _ combine_algebra_blocks _ _ _ card_budget_le _ rc g
  refine supported_mono_of_le (polynomial_backward_orbit_and (lw g) (rc g)) fun M M0 ⟨l, rc⟩ r => ?_
  obtain ⟨cc, rc⟩ := rc r
  obtain ⟨_, _, g_of_lefschetz_and_symmetric_operators, -⟩ := l.2.1 g (.inl rfl)
  replace combine_algebra_blocks := combine_algebra_blocks g r M _ _ g_of_lefschetz_and_symmetric_operators
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (is_admissible_complex_matrix g r M) ^ 2 ≤ q := ⟨_, le_rfl⟩
  have graded_generator_bound := (((IntegralFieldRealization.const 3).mul ((IntegralFieldRealization.const q).pow 2)).mul IntegralFieldRealization.analytic_at_matrix_of).add IntegralFieldRealization.exists_rescaled_parameter_bounds
  have h_lt_1165 := (((IntegralFieldRealization.const (Fintype.card (analytic_index_space r → FiniteRelationWitnesses g M))).mul (((IntegralFieldRealization.exists_rescaled_parameter_bounds.mul graded_generator_bound).add IntegralFieldRealization.tendsto_of_flat_valuation_transfer).pow (Fintype.card (InvolutionPreservingRepresentation r)))).mul
    (graded_generator_bound.mul ((graded_generator_bound.mul graded_generator_bound).mul (IntegralFieldRealization.tendsto_of_flat_valuation_transfer.add ((IntegralFieldRealization.const q).mul (IntegralFieldRealization.exists_rescaled_parameter_bounds.mul graded_generator_bound)))))).add IntegralFieldRealization.tendsto_of_flat_valuation_transfer
  have ad_mul_vec_decomposition := (((IntegralFieldRealization.const 3).mul IntegralFieldRealization.analytic_at_matrix_of).mul h_lt_1165).pow cc
  obtain ⟨c, hc⟩ := ((ad_mul_vec_decomposition.add (h_lt_1165.mul ad_mul_vec_decomposition)).add (IntegralFieldRealization.const M)).add ((IntegralFieldRealization.const 3).mul graded_generator_bound)
  refine ⟨c, fun A A2 => ?_⟩
  have hc := (hc A A2).2
  simp only [Nat.cast_ofNat] at hc
  have q0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  obtain ⟨n, n0, n1, power_growth_estimate_of_le_pow⟩ : ∃ n : ℕ, 0 < n ∧ 3 * (q : ℝ) ^ 2 * A ≤ n ∧ (n : ℝ) ≤ 3 * (q : ℝ) ^ 2 * A + 2 :=
    ⟨⌈3 * (q : ℝ) ^ 2 * A⌉₊ + 1, Nat.succ_pos _, by push_cast; linarith [Nat.le_ceil (3 * (q : ℝ) ^ 2 * A)],
      by push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 3 * (q : ℝ) ^ 2 * A by positivity)]⟩
  generalize 3 * (q : ℝ) ^ 2 * A + 2 = F at hc power_growth_estimate_of_le_pow
  have fixed_subfield : 0 ≤ F := (Nat.cast_nonneg n).trans power_growth_estimate_of_le_pow
  obtain ⟨Z, int_109⟩ : ∃ Z : ℝ, Fintype.card (analytic_index_space r → FiniteRelationWitnesses g M) * (2 * F + 1) ^ Fintype.card (InvolutionPreservingRepresentation r) *
    (F * (F * F * (1 + q * (2 * F)))) + 1 = Z := ⟨_, rfl⟩
  rw [int_109] at hc
  have rational_matrix_subspace_power_bounds : 1 ≤ Z := int_109 ▸ le_add_of_nonneg_left (by positivity)
  have root_pairing_trichotomy_2 : 2 ≤ 3 * A * Z := by nlinarith
  obtain ⟨B, rc⟩ := rc _ root_pairing_trichotomy_2
  have eventually_zero_of_wronskian_eq_zero : 0 ≤ (3 * A * Z) ^ cc := by positivity
  generalize (3 * A * Z) ^ cc = W at hc rc eventually_zero_of_wronskian_eq_zero
  have finite_weighted_values : 0 ≤ Z * W := by positivity
  have h_lt_644 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine ⟨3 * n + B, fun 𝔲 T T' k _ y y' hu hT hT' => ?_⟩
  have frame_residual := ht_nonneg_of_number_field y
  have key : ∀ Q : ValuationSubring ℂ → Prop, DifferentialHeightData k (fun O => matrix_subspace_map_condition (definable_coordinate_bounds (co M T)) (definable_coordinate_bounds (co M T')) O ∧
      (witt_lift_valuation_level_condition M T' O ∧ ¬ Gal_100 M ⊥ T' O) ∧ Q O) (ht y / (3 * A * Z) + W) →
      (∀ c (a : InvolutionPreservingRepresentation r → ℤ) O, (∀ m, |a m| ≤ n) → has_prescribed_valuation_exponents M T' k c a O → Q O → bounded_doubled_coordinates g (Submodule.span ℚ {transfer_of_algebraic_independent_images a}) ≤ witt_lie_lift 𝔲 T' →
        ∀ T₁ ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g (Submodule.span ℚ {transfer_of_algebraic_independent_images a})) T, ∀ T₁' ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (bounded_doubled_coordinates g (Submodule.span ℚ {transfer_of_algebraic_independent_images a})) T',
        ∀ (K : Equ_100) [NumberField K] z z', TorusCoordinateRealization M T₁ K z → TorusCoordinateRealization M T₁' K z' → DifferentialHeightData K (fun O => matrix_subspace_map_condition (definable_coordinate_bounds (co M T₁))
          (definable_coordinate_bounds (co M T₁')) O ∧ witt_lift_valuation_level_condition M T₁' O ∧ ¬ Gal_100 M ⊥ T₁' O) (ht z / (3 * A * Z) + W)) →
      DifferentialHeightData k (fun O => matrix_subspace_map_condition (definable_coordinate_bounds (co M T)) (definable_coordinate_bounds (co M T')) O ∧ witt_lift_valuation_level_condition M T' O ∧ Q O) (ht y / A + A ^ c) := by
    classical
    intro Q tez_100 H
    refine differential_height_of_local (by positivity) fun _ ⟨⟨σ, _, e⟩, _⟩ => ?_
    have hy := conjugate_coordinate_estimate h0 σ hT.2.2 (fun i => (hT'.2.2 i).trans (congrFun e i)) hq
    have twm_100 := differential_height_of_finite_cover (Q := fun O => ∃ i, y' i ≠ 0 ∧ ∃ π : k, O.valuation (π : ℂ) < 1 ∧
      O.valuation (y' i : ℂ) ≤ O.valuation (π : ℂ) ^ n) (t := ht y' / n) wt (Finset.univ.filter fun i => y' i ≠ 0) _
      (fun i hi => differential_height_data_mono ((wt k).2.2.1 (y' i) n (Finset.mem_filter.1 hi).2 n0) (fun _ => id)
        (div_le_div_of_nonneg_right (normalized_height_eq_log_height_div_degree h0 k (y' i) ▸ coordinate_height_le_2 h0 y' i) (Nat.cast_nonneg n)))
      fun O _ ⟨i, a, b⟩ => ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, a⟩, b⟩
    have analytic_tensor_entry := differential_height_of_finite_cover (Q := fun O => ∃ c, ∃ a : InvolutionPreservingRepresentation r → ℤ, (∀ m, |a m| ≤ n) ∧ matrix_subspace_map_condition (definable_coordinate_bounds (co M T)) (definable_coordinate_bounds (co M T')) O ∧ has_prescribed_valuation_exponents M T' k c a O ∧ Q O)
      (t := n * (n * n * ((1 + q * (2 * n)) * (ht y / (3 * A * Z) + W)))) wt
      (Finset.univ ×ˢ Fintype.piFinset fun _ : InvolutionPreservingRepresentation r => Finset.Icc (-(n : ℤ)) n)
      (fun p O => matrix_subspace_map_condition (definable_coordinate_bounds (co M T)) (definable_coordinate_bounds (co M T')) O ∧ has_prescribed_valuation_exponents M T' k p.1 p.2 O ∧ Q O)
      (fun p hp => differential_height_of_local (by positivity) fun O ⟨_, b, d⟩ => by
        have ha : ∀ m, |p.2 m| ≤ n := fun m =>
          abs_le.2 (Finset.mem_Icc.1 (Fintype.mem_piFinset.1 (Finset.mem_product.1 hp).2 m))
        refine differential_height_data_mono (torus_specialization_valuation_estimate E h0 wt (by linarith) eventually_zero_of_wronskian_eq_zero hq hT hT' p.1 ha (H _ _ O ha b d fun x hx => ?_))
          (fun _ x => ⟨x.1, x.2.1⟩) le_rfl
        obtain ⟨evr_100, blm_100, def_100, -, π, par_102, auxiliary_height_bound, polynomial_matrix_data_1⟩ := b
        obtain ⟨_, s, rfl⟩ := (exists_generated_affine_relation E).1 hx
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 s
        have := (is_admissible_matrix.subobject_of_weighted_submodule T').smul_mem (t * 2) (exists_integral_lift_of_integer g M l r T' k y' O π p.1 _ p.2 hT' evr_100 blm_100 par_102 auxiliary_height_bound
          (((representation_matrix_symm p.2).map _).smul _) def_100 fun o => ⟨half_transfer_recovers_coordinates p.2 o, polynomial_matrix_data_1 o⟩)
        rw [smul_bounded_aeval _ _ _ _ _ E.scaled_det_eq_of_mem_span.1, smul_smul] at this
        exact le_sup_left (b := bounded_doubled_coordinates g 𝔲) (by simpa [transfer_of_algebraic_independent_images] using this))
      fun O _ ⟨c, a, ha, b⟩ => ⟨(c, a), Finset.mem_product.2 ⟨Finset.mem_univ _,
        Fintype.mem_piFinset.2 fun m => Finset.mem_Icc.2 (abs_le.1 (ha m))⟩, b⟩
    refine differential_height_data_mono (differential_height_add wt M0 (differential_height_of_cover wt tez_100 (differential_height_of_cover wt (differential_height_data_mono twm_100 (fun _ => id) (mul_le_mul_of_nonneg_right
      (Nat.cast_le.2 ((Finset.card_le_univ _).trans (by rwa [Fintype.card_prod, ← sq])))
      (div_nonneg (ht_nonneg_of_number_field y') (Nat.cast_nonneg n)))) analytic_tensor_entry fun _ _ => id) ?_)) (fun _ => id)
      ((add_le_add_left (auxiliary_height_inequality_1 frame_residual (by linarith) rational_matrix_subspace_power_bounds q0 (Nat.cast_pos.2 n0) n1 hy ?_) _).trans (by linarith))
    · rintro O ⟨p, hp, vp⟩ ⟨⟨mv, adjoin_image_eq_top_of_base_change, hQ⟩, h_loc_22997⟩
      refine or_iff_not_imp_left.2 fun mul_le_small_rpow => or_iff_not_imp_left.2 fun arithmetic_lie_lift => ?_
      obtain ⟨π, h_loc_14093, h_loc_21154, sum_109⟩ := exists_valuation_uniformizer k hp.ne_zero vp
      have v0 : O.valuation (π : ℂ) ≠ 0 := (map_ne_zero _).2 fun x => h_loc_21154 (Subtype.ext x)
      have eval_eq_zero_of_aeval_eq_zero_of_indep : ∀ o, ∃ s, co M T' (o, s) ≠ 0 ∧ ∀ s', O.valuation (co M T' (o, s')) ≤ O.valuation (co M T' (o, s)) :=
        fun o => by
          obtain ⟨s₀, h₀⟩ := (combine_algebra_blocks.off T' hT'.1).2 o
          have : Nonempty (FiniteRelationWitnesses g M) := ⟨s₀⟩
          obtain ⟨s, h⟩ := Finite.exists_max fun s => O.valuation (co M T' (o, s))
          exact ⟨s, fun z => h₀ (by simpa [z] using h s₀), h⟩
      choose s s0 hs using eval_eq_zero_of_aeval_eq_zero_of_indep
      have ne : ∀ o o', y' ((o, s o), (o', s o')) ≠ 0 := fun o o' z =>
        div_ne_zero (s0 o) (s0 o') ((hT'.2.2 ((o, s o), (o', s o'))).symm.trans (congrArg Subtype.val z))
      choose a ha using fun m => sum_109 (y' (is_integrally_closed_mv_polynomial_fin s m)) (ne _ _)
      have ha' := ha
      simp only [hT'.2.2] at ha'
      refine ⟨s, a, fun m => abs_le.2 ⟨le_of_not_gt fun x => arithmetic_lie_lift ⟨_, ne none (some m), π, h_loc_14093, ?_⟩,
        le_of_not_gt fun x => arithmetic_lie_lift ⟨_, ne (some m) none, π, h_loc_14093, ?_⟩⟩, mv, ⟨h_loc_22997, adjoin_image_eq_top_of_base_change, hs, fun z => mul_le_small_rpow ⟨mv, ⟨adjoin_image_eq_top_of_base_change,
          valuation_coordinate_identity hs v0 ha' (zero_mem _) fun m => by simp [map_mod_principal, z]⟩, hQ⟩, π, h_loc_14093, h_loc_21154, ha'⟩, hQ⟩
      · rw [hT'.2.2, definable_coordinate_bounds, ← inv_div, map_inv₀, ← zpow_natCast]
        exact (congrArg (·⁻¹) (ha' m)).le.trans ((_root_.zpow_neg _ _).ge.trans
          (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) h_loc_14093.le (by omega)))
      · rw [← zpow_natCast]
        exact (ha m).le.trans (zpow_le_zpow_right_of_le_one₀ (zero_lt_iff.2 v0) h_loc_14093.le x.le)
    · have t0 : 0 ≤ ht y / (3 * A * Z) + W := by positivity
      generalize ht y / (3 * A * Z) + W = t at t0
      rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Int.card_Icc, Finset.card_univ, Finset.card_univ,
        show ((n : ℤ) + 1 - -n).toNat = 2 * n + 1 by omega, ← int_109]
      push_cast
      calc _ ≤ Fintype.card (analytic_index_space r → FiniteRelationWitnesses g M) * (2 * F + 1) ^ Fintype.card (InvolutionPreservingRepresentation r) *
            (F * (F * F * ((1 + q * (2 * F)) * t))) := by gcongr
        _ ≤ _ := by linarith
  obtain ⟨r1, r2⟩ := rc 𝔲 T T' k y y' hu hT hT'
  refine ⟨or_iff_not_imp_right.2 fun nb => differential_height_data_mono (key (fun _ => True) (differential_height_data_mono (r1.resolve_right fun x => nb
      (bounded_lift_relation_mono x (by linarith))) (fun _ x => ⟨x.1, x.2.1⟩) le_rfl) fun c a O ha _ _ le T₁ w T₁' w' K _ z z' p p' => ?_)
      (fun _ x => ⟨x.1, x.2, trivial⟩) le_rfl, or_iff_not_imp_right.2 fun integral_matrix_hypotheses_of_growth => key _ (r2.resolve_right fun x => integral_matrix_hypotheses_of_growth
      (bounded_period_mono x (Nat.le_add_left _ _))) fun c a O ha b hQ le T₁ w T₁' w' K _ z z' p p' => ?_⟩
  · exact (rc _ T₁ T₁' K z z' (orthogonal_splitting_sup hu (orthogonal_splitting_span_singleton a)) p p').1.resolve_right fun x => nb (bounded_lift_relation_mono
      (period_lift_comparison E card_budget_le hu (orthogonal_splitting_span_singleton a) (singleton_span_index_bound ha) hT.1 hT'.1 le w w' x) (by push_cast; linarith))
  have hk : transfer_of_algebraic_independent_images a ∈ 𝔲 := by_contra fun local_test_mul_left => integral_matrix_hypotheses_of_growth ⟨_, (((E.scaled_det_eq_of_mem_span.2.2.2.2.1 g r).2.2 T' hT'.1).2.2.2.2.2 _ (orthogonal_splitting_span_singleton a)).2.1,
    fun X x => ⟨x.1, mem_complexification_mono le x.2⟩, fun sub => by
      obtain ⟨X, x, e⟩ := specialize_of_kernel_inclusion E hT'.1 (S := arithmetic_analytic_parametrization_base_change ℂ (transfer_of_algebraic_independent_images a)) (((representation_matrix_symm a).map _).map _)
      obtain ⟨S, s, e'⟩ := (exists_block_representation_1 E).1 (sub ⟨x, (exists_block_representation_1 E).2 ⟨_, map_mem_matrix_span (Submodule.mem_span_singleton_self _),
        by rw [e, add_sub_cancel_left]⟩⟩).2
      rw [e, add_sub_cancel_left, parameters_eq_of_evaluation_eq _ _ _ _ _ _ _ _ E.scaled_det_eq_of_mem_span.1] at e'
      exact local_test_mul_left (mem_of_matrix_base_change_mem (e'.2.2.2 ▸ s)),
    exists_bounded_polynomial_lift_2 ((doubled_coordinates_index_bound E (orthogonal_splitting_span_singleton a)).2 _ (finite_index_span_condition_mono (singleton_span_index_bound ha) (Nat.le_add_right _ _)))⟩
  have exists_square_decomposition_of_quartic := (Submodule.span_singleton_le_iff_mem _ _).2 hk
  obtain ⟨-, -, def_100, -, π, -, auxiliary_height_bound, polynomial_matrix_data_1⟩ := b
  have no := hQ.resolve_right (valuation_coordinate_identity def_100 ((map_ne_zero _).2 fun x => auxiliary_height_bound (Subtype.ext x)) polynomial_matrix_data_1 (𝔲.smul_mem _ hk) (half_transfer_recovers_coordinates a))
  exact differential_height_data_mono ((rc 𝔲 T₁ T₁' K z z' hu p p').2.resolve_right fun x => integral_matrix_hypotheses_of_growth (period_bound_add E hu exists_square_decomposition_of_quartic (singleton_span_index_bound ha) hT'.1 w' x))
    (fun _ x => ⟨x.1, x.2, .inl fun o => no (period_sequence_compatibility E (fun γ h => ((combine_algebra_blocks.mem γ).1 h).1) hT'.1
      ⟨w.1, mem_complexification_mono (first_factor_comparison E exists_square_decomposition_of_quartic) w.2⟩ ⟨w'.1, mem_complexification_mono (first_factor_comparison E exists_square_decomposition_of_quartic) w'.2⟩ o)⟩) le_rfl
end is_admissible_matrix.PointedDifferentialAlgebra
