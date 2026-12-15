import P.ExistsFiniteFiberOffExceptionalSet_M30047
import P.BracketQuadraticFormLe_M43661
import P.ExistsUniformTraceBound_M21989
import P.EvalSumElimEqAlgebraMapMul_M24192

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.card_common_zeros_le_of_not_dvd
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.S ArithmeticMatrix.L ArithmeticMatrix.ProjectionMatrix PeriodDomainRepresentation is_admissible_matrix.LT.ComplexMatrices
open fib_100.BoundedMatrixComparison (bound_succ_of_transfer paired_vector_add smul_paired_vector map_transfer_eq_transfer_map pair_eq_pair_iff_1 coordinate_pair_zero block_mul_vec_pair)
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation)
open is_admissible_matrix (bounded_aeval_of_common_denominator algebraic_descent_of_valuation_tests rational_block_condition sum_root_multiplicity_eq_degree polynomial_sum_bound)
open is_admissible_matrix.small_range_lie_subspace_laws (pair_map_add block_matrix_sub smul_block_matrix place_specialization_sum_iff block_eigenvector_condition_iff paired_data_injective)
open Sum (inl inr)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem mem_add_subgroup_of_eq {M S : Type} [SetLike S M] {s : S} {x y : M} (h : x = y) (m : y ∈ s) : x ∈ s := h ▸ m
theorem exists_matrix_kernel_witness {ι : Type} [Fintype ι] {U : Submodule ℚ (ι → ℚ)} {y : ι → ℂ} :
    y ∈ is_admissible_matrix.rational_span ℂ (U : Set (ι → ℚ)) ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, φ ∘ y ∈ U := by
  let ε := Fintype.equivFin ι
  have k : ∀ {R : Type} (x : ι → R), (x ∘ ε.symm) ∘ ε = x := fun x => funext fun i => congrArg x (ε.symm_apply_apply i)
  have := mem_rat_span_iff_forall_linear (U := U.comap (LinearMap.funLeft ℚ ℚ ε)) (y := y ∘ ε.symm)
  refine ⟨fun h φ => mem_add_subgroup_of_eq (k (φ ∘ y)).symm (this.1 ?_ φ), fun h => mem_add_subgroup_of_eq (k y).symm ?_⟩
  · refine (Submodule.span_le (p := (Submodule.span ℂ _).comap (LinearMap.funLeft ℂ ℂ ε.symm))).2 ?_ h
    rintro _ ⟨x, u, rfl⟩
    exact Submodule.subset_span ⟨x ∘ ε.symm, (mem_add_subgroup_of_eq (s := U) (k x) u :), rfl⟩
  · refine (Submodule.span_le (p := (Submodule.span ℂ _).comap (LinearMap.funLeft ℂ ℂ ε))).2 ?_
      (this.2 fun φ => (mem_add_subgroup_of_eq (k (φ ∘ y)) (h φ) :))
    rintro _ ⟨x, u, rfl⟩
    exact Submodule.subset_span ⟨x ∘ ε, u, rfl⟩

variable {n g r : ℕ} {D : ApproximateRootTranslations n} {μ₀ μ ν : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} (e : TaggedMatrixPreservation D μ₀ r B 𝔲)
  {P : Matrix (Fin B.LieDirectSumDecomposition.n) (Fin n) ℚ} {E₂ : IsHypersurfacePresentation} {e₂ : Fin B.E.n ⊕ Fin B.E.n ≃ Fin E₂.n}
def derivation_order_submodule : (Fin n ⊕ Fin n → ℚ) →ₗ[ℚ] upper_half_plane_relation ((g + g) + (r + r)) ℚ where
  toFun x := sum_root_multiplicity_eq_degree (e.ρ (x ∘ inl)) (e.ρ (x ∘ inr))
  map_add' x y := by rw [pair_map_add, ← map_add, ← map_add]; rfl
  map_smul' c x := by rw [smul_block_matrix, ← map_smul, ← map_smul]; rfl
variable (P e₂) in
def paired_coordinate_map_1 : (Fin n ⊕ Fin n → ℚ) →ₗ[ℚ] complex_coordinate_condition E₂.n ℚ where
  toFun x := bound_succ_of_transfer e₂ (H e P *ᵥ x ∘ inl) (H e P *ᵥ x ∘ inr)
  map_add' x y := by rw [paired_vector_add, ← mulVec_add, ← mulVec_add]; rfl
  map_smul' c x := by rw [smul_paired_vector, ← mulVec_smul, ← mulVec_smul]; rfl
variable (D) in
abbrev blm_100 (x y : Fin n ⊕ Fin n → ℚ) : Fin n ⊕ Fin n → ℚ :=
  Sum.elim (ad D.L ℚ (x ∘ inl) *ᵥ y ∘ inl) (ad D.L ℚ (x ∘ inr) *ᵥ y ∘ inr)
theorem bracket_pair_eq_ad (x y : Fin n ⊕ Fin n → ℚ) : derivation_order_submodule e (blm_100 D x y) = ⁅derivation_order_submodule e x, derivation_order_submodule e y⁆ :=
  (congrArg₂ sum_root_multiplicity_eq_degree ((e.exists_integral_commutator_expansion _).2.2 _) ((e.exists_integral_commutator_expansion _).2.2 _)).trans (by rw [← block_matrix_sub, ← block_sum_mul, ← block_sum_mul]; rfl)

variable (a : EmbeddingWeightHypotheses)
include a
theorem exists_block_representation : ∃ φ : ℂ →ₗ[ℚ] ℚ, ∀ μ ∈ prime_quotient_substitution_relations D μ₀, e.α *ᵥ (φ ∘ μ) = 0 ∧ ∃ v S, e.ρ (φ ∘ μ) = bounded_aeval_of_common_denominator (-1) 0 v S := by
  obtain ⟨ψ, h⟩ := Module.Projective.exists_dual_eq_one ℚ (show (-1 : ℝ) ≠ 0 by simp)
  let φ : ℂ →ₗ[ℚ] ℚ := ψ ∘ₗ imLm.restrictScalars ℚ
  refine ⟨φ ∘ₗ LinearMap.mulLeft ℚ (2 * I), fun μ m => show e.α *ᵥ (φ ∘ ((2 * I) • μ)) = 0 ∧ ∃ v S, e.ρ (φ ∘ ((2 * I) • μ)) = _ from ?_⟩
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := (e.pt μ _).1 ⟨m, rfl⟩
  constructor
  · rw [← map_sum_mul_of_mem_subfield, mulVec_smul, mul_smul, show I • minpoly_eq_of_monic_irreducible ℂ e.α *ᵥ μ = _ from shifted_commutator_sandwich_eq_zero.symm]
    exact funext fun i => by simp [φ, block_mem_lie_algebra_iff]
  · rw [← linear_functional_matrix_extension, map_smul, show (2 * I) • complex_of_rooted_direction_system e.ρ μ = _ from mul_106.symm, (a.l.analytic_matrix_condition_20 g r _ k.1).2.2.1, map_projective_data]
    refine ⟨_, _, congrFun₂ (congrArg₂ bounded_aeval_of_common_denominator ?_ (Matrix.ext fun i j => by simp [φ, is_admissible_matrix.exists_nonzero_twisted_power_sum])) _ _⟩
    simpa [φ, neg_eq_iff_eq_neg] using h
theorem weighted_monomial_mem {w d x y z : complex_coordinate_condition n ℚ} {c : ℚ} (twm_100 : e.α *ᵥ w = 0) (analytic_tensor_entry : ∃ v S, e.ρ w = bounded_aeval_of_common_denominator (-1) 0 v S) (q : ∃ v S, e.ρ d = bounded_aeval_of_common_denominator c 0 v S)
    (hx : x = d + c • w) (hy : y = x + (-1 : ℚ) • ad D.L ℚ w *ᵥ x) (hz : z = y + (-2⁻¹ : ℚ) • ad D.L ℚ w *ᵥ y) :
    e.ρ z = 0 ∧ e.α *ᵥ z = e.α *ᵥ d := by
  obtain ⟨v₀, S₀, analytic_tensor_entry⟩ := analytic_tensor_entry
  obtain ⟨v, S, q⟩ := q
  have M := (a.l.scalar_field_condition g r).1 ℚ
  have st : ∀ (t : ℚ) x v S, e.ρ x = bounded_aeval_of_common_denominator 0 0 v S →
      e.ρ (x + t • ad D.L ℚ w *ᵥ x) = bounded_aeval_of_common_denominator 0 0 (v + t • v) (S + t • (is_admissible_matrix.bilinear_operation_bound v₀ v + (2 : ℚ) • S)) := fun t x v S q => by
    rw [map_add, map_smul, (e.exists_integral_commutator_expansion w).2.2, q, analytic_tensor_entry, (M _ _ 0 _ _ _ _ _ _).2.2.2.2 (by simp [SiegelGeometry.PlaceSpecialization]) (by simp [SiegelGeometry.PlaceSpecialization]),
      (M _ _ _ _ _ _ _ _ _).1]; simp
  have := st (-2⁻¹) y _ _ (hy ▸ st (-1) x (v + c • v₀) (S + c • S₀) (by
    rw [hx, map_add, map_smul, q, analytic_tensor_entry, (M _ _ _ _ _ _ _ _ _).1]; simp))
  refine ⟨hz ▸ this.trans (.trans ?_ ((M 0 0 (-1) 0 0 0 0 0 0).1.symm.trans (by simp))), by
    simp only [hz, hy, hx, mulVec_add e.α, mulVec_smul e.α, map_adjoint_mul_vec, twm_100, ad_zero_2, zero_mulVec, smul_zero, add_zero]⟩
  simp only [neg_smul, one_smul, add_neg_cancel, smul_zero, neg_zero, add_zero, mul_zero, show is_admissible_matrix.bilinear_operation_bound v₀ 0 = 0 by simp [is_admissible_matrix.bilinear_operation_bound], zero_add,
    inv_smul_smul₀ (two_ne_zero' ℚ)]
omit e in
theorem exists_rational_projection_correction (auxiliary_polynomial_substitution_1 : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting 𝔲) {T : WittCoordinateLift (g + r)} (h : T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r) {A} (u : A ∈ is_admissible_matrix.bounded_doubled_coordinates g 𝔲) :
    ∃ Z ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲) T, ∃ φ : ℂ →ₗ[ℚ] ℚ, (is_admissible_matrix.transfer_invariant_valuation_predicate Z - is_admissible_matrix.transfer_invariant_valuation_predicate T).map φ = A := by
  have M := a.l.scalar_field_condition g r
  obtain ⟨S, s, rfl⟩ := (M.2.2.1 𝔲 A).1 u
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates, -⟩ := (a.l.continuous_group_condition g r).2.1 _ h.2 (is_admissible_matrix.elliptic_quotient_parameter T) (is_admissible_matrix.is_semisimple_ad_of_commuting T + minpoly_eq_of_monic_irreducible ℂ S)
    (((a.l.continuous_group_condition g r).1 T h).2.1.add ((auxiliary_polynomial_substitution_1 S s).map _))
  generalize is_admissible_matrix.field_range_le_of_ratios_generate _ _ _ = Z at map_zeta_ratio_inv_action determinant_product_equations_of_fintype unit_equation_ratio_height_le four_tuple_coordinates
  replace determinant_product_equations_of_fintype : is_admissible_matrix.local_component_lifting Z = is_admissible_matrix.local_component_lifting T := determinant_product_equations_of_fintype
  have k : ∀ φ : ℂ →ₗ[ℚ] ℚ, (is_admissible_matrix.transfer_invariant_valuation_predicate Z - is_admissible_matrix.transfer_invariant_valuation_predicate T).map φ = bounded_aeval_of_common_denominator 0 0 0 (φ (2 * I) • S) := fun φ => by
    rw [(a.l.analytic_matrix_condition_20 g r _ map_zeta_ratio_inv_action).2.2.1, (a.l.analytic_matrix_condition_20 g r _ h).2.2.1, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates, sub_eq_add_neg (bounded_aeval_of_common_denominator _ _ _ _), ← neg_one_smul ℂ (bounded_aeval_of_common_denominator _ _ _ _),
      (M.1 ℂ _ _ _ _ _ _ _ _ _).1, map_projective_data, ← map_smul_rat_matrix]
    simp only [neg_mul, one_mul, neg_smul, one_smul, add_neg_cancel, map_zero, Matrix.map_zero _ φ.map_zero]
    congr 2
    module
  obtain ⟨φ, f⟩ := Module.Projective.exists_dual_eq_one ℚ (show (2 * I : ℂ) ≠ 0 by simp)
  exact ⟨Z, ⟨map_zeta_ratio_inv_action, is_admissible_matrix.small_range_lie_subspace_laws.mem_cell_iff_scaled_bounds.2 fun φ => (M.2.2.1 𝔲 _).2 ⟨_, 𝔲.smul_mem _ s, k φ⟩⟩, φ, by rw [k, f, one_smul]⟩
omit e in
theorem abs_val_form_le {T T' Z Z' : WittCoordinateLift (g + r)} (h : polynomial_sum_bound T T' ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform _ _) (h' : polynomial_sum_bound Z Z' ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform _ _) (φ : ℂ →ₗ[ℚ] ℚ) :
    (is_admissible_matrix.transfer_invariant_valuation_predicate (polynomial_sum_bound Z Z') - is_admissible_matrix.transfer_invariant_valuation_predicate (polynomial_sum_bound T T')).map φ = sum_root_multiplicity_eq_degree ((is_admissible_matrix.transfer_invariant_valuation_predicate Z - is_admissible_matrix.transfer_invariant_valuation_predicate T).map φ) ((is_admissible_matrix.transfer_invariant_valuation_predicate Z' - is_admissible_matrix.transfer_invariant_valuation_predicate T').map φ) := by
  rw [transform_bound_of_continuation a.l.analytic_matrix_condition_20 _ _ h, transform_bound_of_continuation a.l.analytic_matrix_condition_20 _ _ h', block_matrix_sub, map_block_matrix _ φ.map_zero]

variable (p : ∀ x, B.ρ (P *ᵥ x) = algebraic_descent_of_valuation_tests (e.ρ x))
include p
theorem flat_bound_of_surjective_tests {x y t w : complex_coordinate_condition n ℚ} {c : ℚ} (twm_100 : e.α *ᵥ w = 0 ∧ ∃ v S, e.ρ w = bounded_aeval_of_common_denominator (-1) 0 v S) (h : e.ρ x = e.ρ t)
    (k : H e P *ᵥ y = H e P *ᵥ t) (l : ∀ j, e.ρ (x - y) *ᵥ is_admissible_matrix.low ℚ g j = c • is_admissible_matrix.low ℚ g j) {x₁ x₂ x₃} (h₁ : x₁ = x - y + -c • w)
    (h₂ : x₂ = x₁ + (-1 : ℚ) • ad D.L ℚ w *ᵥ x₁) (h₃ : x₃ = x₂ + (-2⁻¹ : ℚ) • ad D.L ℚ w *ᵥ x₂) : t = x - x₃ := by
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := (exists_common_kernel_vector e (R := ℚ) (x := y - t)).1 ((mulVec_sub _ _ _).trans (sub_eq_zero.2 k))
  rw [rat_matrix_base_change_self, mulVec_sub, sub_eq_zero] at shifted_commutator_sandwich_eq_zero mul_106
  obtain ⟨b, v, S, -, -, q⟩ := ((a.l.scalar_field_condition g r).2.1 ℚ _ (-c)).1 ⟨(e.exists_integral_commutator_expansion (x - y)).1.1, by simpa only [neg_neg] using l⟩
  obtain rfl : b = 0 := (recover_common_denominator_parameter a (-c) b v S).symm.trans (by rw [← q, ← p, mulVec_sub, shifted_commutator_sandwich_eq_zero, map_sub, p, p, h, sub_self])
  obtain ⟨s1, s2⟩ := weighted_monomial_mem e a twm_100.1 twm_100.2 ⟨v, S, q⟩ h₁ h₂ h₃
  exact sub_eq_zero.1 (e.inj.2.1 _ (by rw [map_sub, map_sub, s1, h, sub_zero, sub_self])
    (by rw [mulVec_sub, mulVec_sub, s2, mulVec_sub, mul_106, sub_sub_cancel, sub_self]))
variable (q : fib_100.analytic_polynomial_principle (E := E₂) e₂)
include q
theorem paired_coordinate_map_bracket (x y : Fin n ⊕ Fin n → ℚ) : paired_coordinate_map_1 e P e₂ (blm_100 D x y) = ad E₂.L ℚ (paired_coordinate_map_1 e P e₂ x) *ᵥ paired_coordinate_map_1 e P e₂ y :=
  have h : ∀ x y, H e P *ᵥ ad D.L ℚ x *ᵥ y = ad B.E.L ℚ (H e P *ᵥ x) *ᵥ H e P *ᵥ y := fun x y => by
    rw [mulVec_mulVec, projection_intertwines_ad_1 e a p, mulVec_mulVec]
  (congrArg₂ (bound_succ_of_transfer e₂) (h _ _) (h _ _)).trans ((congrArg (· *ᵥ _) (q.1 ℚ _ _)).trans (block_mul_vec_pair _ _ (_, _))).symm
theorem exists_rescaled_parameter_bounds {𝔥} {G : RootCorootAxioms E₂.n} (m : μ ∈ prime_quotient_substitution_relations D μ₀) (m' : ν ∈ prime_quotient_substitution_relations D μ₀) : LieFactorIsomorphism B B e₂ 𝔥 G (e.σ μ) (e.σ ν) ↔ (∀ A ∈ 𝔥, rational_block_condition A) ∧
    E₂.Sub G ∧ ∀ φ : ℂ →ₗ[ℚ] ℚ, derivation_order_submodule e (φ ∘ Sum.elim μ ν) ∈ 𝔥 ∧ paired_coordinate_map_1 e P e₂ (φ ∘ Sum.elim μ ν) ∈ G := by
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := factorization_mul_vec_eq e a p m
  obtain ⟨l, l1, exists_square_decomposition_of_quartic⟩ := factorization_mul_vec_eq e a p m'
  have b := ((a.l.analytic_continuity_1 g r g r).1 _ _).1.2 ⟨k.1, l.1⟩
  have h1 : is_admissible_matrix.transfer_invariant_valuation_predicate (polynomial_sum_bound (e.σ μ).1 (e.σ ν).1) ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔥 ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, derivation_order_submodule e (φ ∘ Sum.elim μ ν) ∈ 𝔥 := by
    rw [transform_bound_of_continuation a.l.analytic_matrix_condition_20 _ _ b, shifted_commutator_sandwich_eq_zero, l1, ← smul_block_matrix, Submodule.smul_mem_iff _ (by simp)]
    exact is_admissible_matrix.small_range_lie_subspace_laws.mem_cell_iff_scaled_bounds.trans (forall_congr' fun φ => by rw [map_block_matrix _ φ.map_zero, linear_functional_matrix_extension, linear_functional_matrix_extension]; rfl)
  have h2 : fib_100.thi_100 e₂ (B.image_kernel_factorizations (e.σ μ)) (B.image_kernel_factorizations (e.σ ν)) ∈ derivation_residue_set G ↔ ∀ φ : ℂ →ₗ[ℚ] ℚ, paired_coordinate_map_1 e P e₂ (φ ∘ Sum.elim μ ν) ∈ G := by
    rw [← LT.A.root_coordinate_mem, show block_mem_lie_algebra_iff (fib_100.thi_100 e₂ _ _) = bound_succ_of_transfer e₂ (block_mem_lie_algebra_iff _) (block_mem_lie_algebra_iff _) from map_transfer_eq_transfer_map _ _ ofReal, mul_106, exists_square_decomposition_of_quartic, ← smul_paired_vector,
      Submodule.smul_mem_iff _ I_ne_zero, mem_cell_iff_scaled_bounds]
    exact forall_congr' fun φ => by rw [show φ ∘ bound_succ_of_transfer e₂ _ _ = bound_succ_of_transfer e₂ (φ ∘ _) (φ ∘ _) from map_transfer_eq_transfer_map _ _ φ, map_sum_mul_of_mem_subfield, map_sum_mul_of_mem_subfield]; rfl
  have x : ∀ z ∈ B.X r, B.image_kernel_factorizations z ∈ B.E.X := fun z k => (B.prod_map_permuted_ratio.2.1 _ _).2 ⟨B.real_bound_of_theta_relations.2.2.2.2.1.mapsTo k.1.2, k.2⟩
  exact ⟨fun h => ⟨h.1.2.1, h.2.2.1, fun φ => ⟨h1.1 h.1.2.2 φ, h2.1 h.2.2.2 φ⟩⟩, fun h => ⟨⟨b, h.1, h1.2 fun φ => (h.2.2 φ).1⟩,
    (q.2.1 _ _).2 ⟨x _ k, x _ l⟩, h.2.1, h2.2 fun φ => (h.2.2 φ).2⟩⟩

theorem tendsto_of_flat_valuation_transfer {G} (m : μ ∈ prime_quotient_substitution_relations D μ₀) (t : FiniteComparisonData D G) (ne : (exi_113 D μ₀ μ G).Nonempty) :
    ∃ 𝔥 G₂, IsSaturated_1 𝔲 𝔥 ∧ {z | LieFactorIsomorphism B B e₂ 𝔥 G₂ (e.σ μ) z} = e.σ '' exi_113 D μ₀ μ G := by
  obtain ⟨𝔭, p1, p2⟩ := (a.l.module_condition_1 (g + g) (r + r)).2.1
  have M := (a.l.analytic_continuity_1 g r g r).1
  let 𝔨 : SiegelGeometry.Lie ((g + g) + (r + r)) := { G.map (derivation_order_submodule e) with
    lie_mem' := by
      rintro _ _ ⟨x, u, rfl⟩ ⟨y, v, rfl⟩
      exact ⟨_, t.1 x u y v, bracket_pair_eq_ad e x y⟩ }
  have pa : ∀ A ∈ 𝔨 ⊓ 𝔭, rational_block_condition A := fun A u => (p1 A).1 u.2
  have pp : ∀ ν ∈ prime_quotient_substitution_relations D μ₀, ∀ φ : ℂ →ₗ[ℚ] ℚ, derivation_order_submodule e (φ ∘ Sum.elim μ ν) ∈ 𝔭 := fun ν m' φ => by
    have k := (factorization_mul_vec_eq e a p m).1
    have l := (factorization_mul_vec_eq e a p m').1
    exact (((exists_rescaled_parameter_bounds e a p q (G := ⊤) m m').1 ⟨(p2 _ ((M _ _).1.2 ⟨k.1, l.1⟩)).1, (q.2.1 _ _).2
      ⟨(B.prod_map_permuted_ratio.2.1 _ _).2 ⟨B.real_bound_of_theta_relations.2.2.2.2.1.mapsTo k.1.2, k.2⟩, (B.prod_map_permuted_ratio.2.1 _ _).2 ⟨B.real_bound_of_theta_relations.2.2.2.2.1.mapsTo l.1.2, l.2⟩⟩,
      fun _ _ _ _ => trivial, mem_derivation_residue_set_top⟩).2.2 φ).1
  refine ⟨𝔨 ⊓ 𝔭, (G ⊓ 𝔭.toSubmodule.comap (derivation_order_submodule e)).map (paired_coordinate_map_1 e P e₂), fun T T' h Z u Z' u' => ?_, Set.ext fun z => ⟨fun h => ?_, ?_⟩⟩
  · have b := (M _ _).1.2 ⟨u.1, u'.1⟩
    refine ⟨b, pa, (Submodule.sub_mem_iff_left _ h.2.2).1 (is_admissible_matrix.small_range_lie_subspace_laws.mem_cell_iff_scaled_bounds.2 fun φ =>
      ⟨?_, is_admissible_matrix.small_range_lie_subspace_laws.mem_cell_iff_scaled_bounds.1 (sub_mem (p2 _ b).1.2.2 (p2 _ h.1).1.2.2) φ⟩)⟩
    obtain ⟨s, c, d⟩ := (e.auxiliary_polynomial_substitution_1.2 _).1 (is_admissible_matrix.small_range_lie_subspace_laws.mem_cell_iff_scaled_bounds.1 u.2 φ)
    obtain ⟨s', c', d'⟩ := (e.auxiliary_polynomial_substitution_1.2 _).1 (is_admissible_matrix.small_range_lie_subspace_laws.mem_cell_iff_scaled_bounds.1 u'.2 φ)
    refine ⟨_, add_mem (t.2 s c).1 (t.2 s' c').2, ?_⟩
    rw [abs_val_form_le a h.1 b, d, d']
    exact congrArg₂ sum_root_multiplicity_eq_degree (congrArg _ (add_zero s)) (congrArg _ (zero_add s'))
  · have s : ∀ x ∈ (⊤ : RootCorootAxioms n), ∀ y ∈ (⊤ : RootCorootAxioms n), ad D.L ℚ x *ᵥ y ∈ (⊤ : RootCorootAxioms n) := fun _ _ _ _ => trivial
    have m' : μ ∈ exists_uniform_specialization_bounds D μ₀ ⊤ := ⟨m, mem_cell_iff_scaled_bounds.2 fun _ => trivial⟩
    have o := small_range_of_specialization e a p s m'
    obtain ⟨ν, ⟨v, -⟩, rfl⟩ := lift e a p s m' (z := z) ⟨⟨((M _ _).1.1 h.1.1).2, o.1.2.1, is_admissible_matrix.small_range_lie_subspace_laws.mem_cell_iff_scaled_bounds.2 fun φ => by
      obtain ⟨x, -, k⟩ := (is_admissible_matrix.small_range_lie_subspace_laws.mem_cell_iff_scaled_bounds.1 h.1.2.2 φ).1
      rw [transform_bound_of_continuation a.l.analytic_matrix_condition_20 _ _ h.1.1, map_block_matrix _ φ.map_zero] at k
      exact (mem_root_system_image_iff e s).2 ⟨_, trivial, (paired_data_injective k).2⟩⟩, ((q.2.1 _ _).1 h.2.1).2, o.2.2.1, mem_real_span_of_rational_duals.2 fun φ => by
      obtain ⟨x, -, k⟩ := mem_real_span_of_rational_duals.1 h.2.2.2 φ
      exact (root_system_element_snd e p).ge ⟨_, trivial, ((pair_eq_pair_iff_1 ..).1 (k.trans (map_transfer_eq_transfer_map _ _ φ))).2⟩⟩
    refine ⟨ν, ⟨v, exists_matrix_kernel_witness.2 fun φ => ?_⟩, rfl⟩
    obtain ⟨⟨⟨x, x1, deformed_anticommutator⟩, cubic_parameter_bound⟩, y, ⟨mixed_anticommutator_eq_scaled_delta, h_le_4472⟩, y2⟩ := ((exists_rescaled_parameter_bounds e a p q m v).1 h).2.2 φ
    obtain ⟨ψ, k⟩ := exists_block_representation e a
    obtain ⟨μ₁, b, c⟩ := ne
    have w := exists_matrix_kernel_witness.1 c ψ
    obtain ⟨-, d, l⟩ := (p1 (derivation_order_submodule e (x - y))).1 (by rw [map_sub, deformed_anticommutator]; exact sub_mem cubic_parameter_bound h_le_4472)
    have g1 := add_mem (sub_mem x1 mixed_anticommutator_eq_scaled_delta) (G.smul_mem (-d) w)
    have g2 := add_mem g1 (G.smul_mem (-1) (t.1 _ w _ g1))
    refine mem_add_subgroup_of_eq (funext fun i => ?_) (sub_mem x1 (add_mem g2 (G.smul_mem (-2⁻¹) (t.1 _ w _ g2))))
    rcases i with i | i
    · exact congrFun (flat_bound_of_surjective_tests e a p (k μ m) (paired_data_injective deformed_anticommutator).1 ((pair_eq_pair_iff_1 ..).1 y2).1 ((block_eigenvector_condition_iff d).1 l).1 rfl rfl rfl) i
    · exact congrFun (flat_bound_of_surjective_tests e a p (k μ₁ b) (paired_data_injective deformed_anticommutator).2 ((pair_eq_pair_iff_1 ..).1 y2).2 ((block_eigenvector_condition_iff d).1 l).2 rfl rfl rfl) i
  · rintro ⟨ν, ⟨v, c⟩, rfl⟩
    refine (exists_rescaled_parameter_bounds e a p q m v).2 ⟨pa, ?_, fun φ => ⟨⟨⟨_, exists_matrix_kernel_witness.1 c φ, rfl⟩, pp ν v φ⟩, _, ⟨exists_matrix_kernel_witness.1 c φ, pp ν v φ⟩, rfl⟩⟩
    rintro _ ⟨x, u, rfl⟩ _ ⟨y, u', rfl⟩
    exact ⟨_, ⟨t.1 x u.1 y u'.1, (mem_add_subgroup_of_eq (bracket_pair_eq_ad e x y) (𝔭.lie_mem u.2 u'.2) :)⟩, paired_coordinate_map_bracket e a p q x y⟩

theorem adjoin_generator_comparison {𝔥} {G₂ : RootCorootAxioms E₂.n} (s : IsSaturated_1 𝔲 𝔥) (m : μ ∈ prime_quotient_substitution_relations D μ₀) (m' : ν ∈ prime_quotient_substitution_relations D μ₀) (h : LieFactorIsomorphism B B e₂ 𝔥 G₂ (e.σ μ) (e.σ ν)) :
    ∃ G, FiniteComparisonData D G ∧ exi_113 D μ₀ μ G = {μ' ∈ prime_quotient_substitution_relations D μ₀ | LieFactorIsomorphism B B e₂ 𝔥 G₂ (e.σ μ) (e.σ μ')} := by
  refine ⟨𝔥.toSubmodule.comap (derivation_order_submodule e) ⊓ G₂.comap (paired_coordinate_map_1 e P e₂), ⟨fun x u y v => ⟨(mem_add_subgroup_of_eq (bracket_pair_eq_ad e x y) (𝔥.lie_mem u.1 v.1) :),
    (mem_add_subgroup_of_eq (paired_coordinate_map_bracket e a p q x y) (h.2.2.1 _ u.2 _ v.2) :)⟩, fun y b => ?_⟩, Set.ext fun μ' => and_congr_right fun c =>
      exists_matrix_kernel_witness.trans ((exists_rescaled_parameter_bounds e a p q m c).trans ⟨fun k => k.2.2, fun k => ⟨h.1.2.1, h.2.2.1, k⟩⟩).symm⟩
  have c := (e.auxiliary_polynomial_substitution_1.2 _).2 ⟨y, b, rfl⟩
  obtain ⟨S, -, z⟩ := ((a.l.scalar_field_condition g r).2.2.1 𝔲 _).1 c
  have h0 : H e P *ᵥ y = 0 := (exists_common_kernel_vector e (R := ℚ)).2 ⟨B.real_bound_of_theta_relations.1 (by rw [rat_matrix_base_change_self, p, z, recover_common_denominator_parameter a, map_zero]), mul_vec_eq_zero_of_mem_succ_1 e (k := 1) (D.low b)⟩
  have k := (factorization_mul_vec_eq e a p m).1.1
  have l := (factorization_mul_vec_eq e a p m').1.1
  have o : ∀ T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r, T ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲) T := fun T u => ⟨u, by rw [sub_self]; exact zero_mem _⟩
  obtain ⟨Z, map_zeta_ratio_inv_action, φ, determinant_product_equations_of_fintype⟩ := exists_rational_projection_correction a e.auxiliary_polynomial_substitution_1.1 k c
  obtain ⟨Z', h_loc_22897, φ', h_arg_452⟩ := exists_rational_projection_correction a e.auxiliary_polynomial_substitution_1.1 l c
  have s1 := s _ _ h.1 _ map_zeta_ratio_inv_action _ (o _ l)
  have s2 := s _ _ h.1 _ (o _ k) _ h_loc_22897
  have t1 := is_admissible_matrix.small_range_lie_subspace_laws.mem_cell_iff_scaled_bounds.1 (sub_mem s1.2.2 h.1.2.2) φ
  have t2 := is_admissible_matrix.small_range_lie_subspace_laws.mem_cell_iff_scaled_bounds.1 (sub_mem s2.2.2 h.1.2.2) φ'
  rw [abs_val_form_le a h.1.1 s1.1, determinant_product_equations_of_fintype, sub_self, Matrix.map_zero _ φ.map_zero, ← e.ρ.map_zero] at t1
  rw [abs_val_form_le a h.1.1 s2.1, h_arg_452, sub_self, Matrix.map_zero _ φ'.map_zero, ← e.ρ.map_zero] at t2
  exact ⟨⟨t1, (mem_add_subgroup_of_eq ((congrArg₂ (bound_succ_of_transfer e₂) h0 (mulVec_zero (H e P))).trans coordinate_pair_zero) G₂.zero_mem :)⟩,
    t2, (mem_add_subgroup_of_eq ((congrArg₂ (bound_succ_of_transfer e₂) (mulVec_zero (H e P)) h0).trans coordinate_pair_zero) G₂.zero_mem :)⟩

omit e p q in
theorem projective_matrix_submodule_criterion : lie_factor_locus_realization := fun _ _ _ _ _ _ _ _ e _ m _ _ q =>
  let ⟨_, p⟩ := exists_rational_representation_matrix e a
  ⟨fun _ => tendsto_of_flat_valuation_transfer e a p q m, fun _ _ s _ => adjoin_generator_comparison e a p q s m⟩

end ArithmeticMatrix.card_common_zeros_le_of_not_dvd
