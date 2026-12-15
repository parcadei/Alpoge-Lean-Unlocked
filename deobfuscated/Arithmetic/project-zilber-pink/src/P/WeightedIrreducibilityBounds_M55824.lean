import P.MapProductLeDegreeFiltration_M64675
import P.PolynomialExpressionBoundMapOfMonomial_M98433
import P.PowerSeriesEvaluationCondition_M24435
import P.StageBoundMono_M44305
import P.EventuallyAndOfFieldExtensions_M02356

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.ProjectiveVarieties_1.N
open Matrix Complex finite_scale_index finite_scale_index.L ArithmeticMatrix.S AddSubgroup Kronecker
open SiegelGeometry (power_series_order_ideal PlaceSpecialization upper_half_plane_relation complex_of_rooted_direction_system exists_derivation_over_algebraic_extension GermExpressionBound)
open is_admissible_matrix (bounded_aeval_of_common_denominator bilinear_operation_bound eval_sum_elim_eq_algebra_map_mul spe_100 is_projective_tensor_power IteratedIdealBounds local_component_lifting exists_nonzero_twisted_power_sum laurent_series_compatible map_matrix_projector_formulas)
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E Le)
open PolynomialMethods (HeightAxioms)
open PolynomialMethods.B (residue_subgroup rational_matrix_bound)

class ConvexCoordinateChart (Ω : ℕ) (a : Type) [Fintype a] : Prop where
  le : Fintype.card a ≤ Ω
def PolynomialExpressionBound {a b : Type} (ν Ω : ℕ) (A : Matrix a b ℚ) : Prop := ∀ x y, HeightAxioms (E ν Ω) (A x y)
def BranchedFiberData (ν Ω : ℕ) (P : ℕ → Prop) : Prop := ∀ M, 0 < M → (E ν Ω).factorial ∣ M → P M
variable {Ω ν ν' : ℕ} [definable_vector_combination : Fact (ContainsSpecialLinear_1 Ω)]
section
variable {a b c d : Type} {P Q : ℕ → Prop}
theorem BranchedFiberData.mono (h : BranchedFiberData ν Ω P) (l : ν ≤ ν' := by omega) : BranchedFiberData ν' Ω P := fun M o e =>
  h M o ((Nat.factorial_dvd_factorial (PolynomialMatrix_4.exp_bound_mono l Ω)).trans e)
theorem BranchedFiberData.ex (h : BranchedFiberData ν Ω P) : ∃ M, 0 < M ∧ M ≤ E (ν + 1) Ω ∧ P M :=
  ⟨_, Nat.factorial_pos _, PolynomialMatrix_4.con_101 definable_vector_combination.1 (Le.norm_group_error_le (.measure_singleton_eq_zero le_rfl)), h _ (Nat.factorial_pos _) dvd_rfl⟩
theorem branched_fiber_and (h : BranchedFiberData ν Ω P) (h' : BranchedFiberData ν Ω Q) : BranchedFiberData ν Ω fun M => P M ∧ Q M := fun M o e => ⟨h M o e, h' M o e⟩
theorem base_change_mono (h : BranchedFiberData ν Ω P) (i : ∀ M, 0 < M → P M → Q M) : BranchedFiberData ν Ω Q := fun M o e => i M o (h M o e)
theorem branched_fiber_forall {P : a → ℕ → Prop} (h : ∀ i, BranchedFiberData ν Ω (P i)) : BranchedFiberData ν Ω fun M => ∀ i, P i M := fun M o e i => h i M o e
theorem effective_bound_of_prime_power_window : 2 ≤ E ν Ω := le_trans (by norm_num) (definable_vector_combination.1.E ν)
namespace PolynomialExpressionBound
variable {A A' : Matrix a b ℚ} {q : ℚ}
theorem rational_matrix_bound_base (h : PolynomialExpressionBound ν Ω A) : rational_matrix_bound 0 (E ν Ω) A := fun x y => .measure_singleton_eq_zero (h x y) le_rfl
theorem mono (h : PolynomialExpressionBound ν Ω A) (l : ν ≤ ν' := by omega) : PolynomialExpressionBound ν' Ω A := fun x y => PolynomialMethods.B.log_height_monomials_le_1 (h x y) (PolynomialMatrix_4.exp_bound_mono l Ω)
theorem trdeg_of_independent_coordinate_polynomials (h : PolynomialExpressionBound ν Ω A) : PolynomialExpressionBound ν Ω Aᵀ := fun x y => h y x
theorem exi_106 (h : PolynomialExpressionBound ν Ω A) : PolynomialExpressionBound ν Ω (-A) := fun x y => (h.rational_matrix_bound_base x y).exi_106.differential_elimination_bound (definable_vector_combination.1.E ν)
theorem exists_bounded_local_ideal_expansion : PolynomialExpressionBound ν Ω (0 : Matrix a b ℚ) := fun _ _ => ⟨by simp, one_le_two.trans effective_bound_of_prime_power_window⟩
theorem tendsto_of_flat_valuation_transfer [DecidableEq a] : PolynomialExpressionBound ν Ω (1 : Matrix a a ℚ) := fun x y => (rational_matrix_bound.tendsto_of_flat_valuation_transfer (j := 0) x y).differential_elimination_bound (definable_vector_combination.1.E ν)
theorem add (h : PolynomialExpressionBound ν Ω A) (h' : PolynomialExpressionBound ν Ω A') : PolynomialExpressionBound (ν + 1) Ω (A + A') := fun x y => (h.rational_matrix_bound_base.add h'.rational_matrix_bound_base x y).con_101 definable_vector_combination.1
theorem fg_adjoin_and_is_transcendence_basis (h : PolynomialExpressionBound ν Ω A) (h' : PolynomialExpressionBound ν Ω A') : PolynomialExpressionBound (ν + 1) Ω (A - A') := fun x y => (h.rational_matrix_bound_base.fg_adjoin_and_is_transcendence_basis h'.rational_matrix_bound_base x y).con_101 definable_vector_combination.1
theorem smul (h : HeightAxioms (E ν Ω) q) (h' : PolynomialExpressionBound ν Ω A) : PolynomialExpressionBound (ν + 1) Ω (q • A) := fun x y => (rational_matrix_bound.smul (.measure_singleton_eq_zero h le_rfl) h'.rational_matrix_bound_base x y).con_101 definable_vector_combination.1
theorem exists_bounded_integer_kernel_generators {C : Matrix c d ℚ} (h : PolynomialExpressionBound ν Ω A) (h' : PolynomialExpressionBound ν Ω C) : PolynomialExpressionBound (ν + 1) Ω (A ⊗ₖ C) := fun x y =>
  ((h.rational_matrix_bound_base x.1 y.1).mul (h'.rational_matrix_bound_base x.2 y.2)).con_101 definable_vector_combination.1
theorem eval_sum_elim_eq_algebra_map_mul {B : Matrix a d ℚ} {C : Matrix c b ℚ} {Y : Matrix c d ℚ} (h : PolynomialExpressionBound ν Ω A) (h' : PolynomialExpressionBound ν Ω B) (k : PolynomialExpressionBound ν Ω C) (k' : PolynomialExpressionBound ν Ω Y) :
    PolynomialExpressionBound ν Ω (fromBlocks A B C Y) := by
  rintro (i | i) (j | j)
  exacts [h i j, h' i j, k i j, k' i j]
theorem exists_complementary_rank_minor {C : Matrix c b ℚ} (h : PolynomialExpressionBound ν Ω A) (k : PolynomialExpressionBound ν Ω C) : PolynomialExpressionBound ν Ω (fromRows A C) := by
  rintro (i | i)
  exacts [h i, k i]
theorem polynomial_expression_bound_neg_j {g : ℕ} : PolynomialExpressionBound ν Ω (-J (Fin g) ℚ) := exi_106 (eval_sum_elim_eq_algebra_map_mul exists_bounded_local_ideal_expansion tendsto_of_flat_valuation_transfer.exi_106 tendsto_of_flat_valuation_transfer exists_bounded_local_ideal_expansion)
variable [Fintype b] [ConvexCoordinateChart Ω b]
theorem homogeneous_gradient_estimate [DecidableEq b] (h : ∀ k i, HeightAxioms (E ν Ω) ((A *ᵥ Pi.single k 1) i)) : PolynomialExpressionBound ν Ω A := fun i k => by
  have := h k i
  rwa [mulVec_single_one] at this
theorem mul {C : Matrix b c ℚ} (h : PolynomialExpressionBound ν Ω A) (h' : PolynomialExpressionBound ν Ω C) : PolynomialExpressionBound (ν + 1) Ω (A * C) := fun x y =>
  (rational_matrix_bound.mul (definable_vector_combination.1.E ν) (PolynomialMatrix_4.exists_alg_hom_of_relations ν ConvexCoordinateChart.le) h.rational_matrix_bound_base h'.rational_matrix_bound_base x y).con_101 definable_vector_combination.1
theorem pol_100 {f : b → Matrix a c ℚ} (h : ∀ i, PolynomialExpressionBound ν Ω (f i)) : PolynomialExpressionBound (ν + 1) Ω (∑ i, f i) := fun x y =>
  (rational_matrix_bound.pol_100 (definable_vector_combination.1.E ν) (PolynomialMatrix_4.exists_alg_hom_of_relations ν ConvexCoordinateChart.le) (fun i => (h i).rational_matrix_bound_base) x y).con_101 definable_vector_combination.1
theorem fraction_field_evaluation {C : Matrix b b ℚ} (h : PolynomialExpressionBound ν Ω C) : HeightAxioms (E (ν + 1) Ω) C.trace :=
  (residue_subgroup.pol_100 (definable_vector_combination.1.E ν) (.measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations ν ConvexCoordinateChart.le)) fun i => h.rational_matrix_bound_base i i).con_101 definable_vector_combination.1
theorem exi_104 [DecidableEq b] {C : Matrix b b ℚ} (h : PolynomialExpressionBound ν Ω C) : PolynomialExpressionBound (ν + 1) Ω C⁻¹ := fun x y =>
  (PolynomialMethods.B.FieldMatrixSubspaces.rational_matrix_bound_inv (definable_vector_combination.1.E ν) (PolynomialMatrix_4.exists_alg_hom_of_relations ν ConvexCoordinateChart.le) h.rational_matrix_bound_base x y).con_101 definable_vector_combination.1
theorem exists_column_submatrix_factorization [Fintype a] [ConvexCoordinateChart Ω a] (h : PolynomialExpressionBound ν Ω A) : ∃ C : Matrix b a ℚ, A * C * A = A ∧ PolynomialExpressionBound (ν + 1) Ω C :=
  PolynomialMethods.B.FieldMatrixSubspaces.polynomial_expression_bound_map_of_monomials a b _ A (definable_vector_combination.1.E ν) (PolynomialMatrix_4.exists_alg_hom_of_relations ν ConvexCoordinateChart.le) (PolynomialMatrix_4.exists_alg_hom_of_relations ν ConvexCoordinateChart.le) h
end PolynomialExpressionBound
variable [Fintype a] [Fintype b] [Fintype c] [Fintype d]
theorem generated_algebra_transport {f : Matrix a b ℚ → Matrix c d ℚ} (l : IsLinearMap ℚ f) {N : ℕ} (hN : 0 < N) (n : N ≤ E ν Ω)
    (s : ∀ X, (∀ ν, PolynomialExpressionBound ν Ω X) → PolynomialExpressionBound ν Ω (f X)) : BranchedFiberData (ν + 1) Ω fun M => ∀ X, GeneratedFunctionAlgebra M X → GeneratedFunctionAlgebra N (f X) := by
  classical
  refine base_change_mono (branched_fiber_forall (P := fun (p : (a × b) × c × d) M => (M : ℚ) * f (single p.1.1 p.1.2 1) p.2.1 p.2.2 ∈ zmultiples (N : ℚ)) fun p M _ o => ?_)
    fun M _ h X x i j => ?_
  · have u := (s (single p.1.1 p.1.2 1) (fun ν x y => (residue_subgroup.computable_ite (j := 0) _ residue_subgroup.tendsto_of_flat_valuation_transfer).differential_elimination_bound (definable_vector_combination.1.E ν)) p.2.1 p.2.2).2
    generalize f (single p.1.1 p.1.2 1) p.2.1 p.2.2 = t at u
    obtain ⟨k, rfl⟩ := (Nat.dvd_factorial (Nat.mul_pos t.den_pos hN) (PolynomialMatrix_4.con_101 definable_vector_combination.1 (.mul (.measure_singleton_eq_zero u) (.measure_singleton_eq_zero n)))).trans o
    exact ⟨k * t.num, by simp only [zsmul_eq_mul]; push_cast; rw [← Rat.mul_den_eq_num]; ring⟩
  · rw [show f X = ∑ p, ∑ p', X p p' • f (single p p' 1) by
      conv_lhs => rw [matrix_eq_sum_single X, ← l.mk'_apply, map_sum]
      refine Finset.sum_congr rfl fun p _ => (map_sum _ _ _).trans (Finset.sum_congr rfl fun p' _ => ?_)
      rw [l.mk'_apply, ← l.map_smul, smul_single, smul_eq_mul, mul_one]]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    refine sum_mem fun p _ => sum_mem fun p' _ => ?_
    obtain ⟨k, e⟩ := x p p'
    rw [← e, smul_mul_assoc]
    exact zsmul_mem (h ((p, p'), i, j)) k
variable [DecidableEq a] [DecidableEq b] [ConvexCoordinateChart Ω a]
theorem symplectic_generated_algebra_condition {K e : Matrix a a ℚ} (extend_matrix_subspace : PolynomialExpressionBound ν Ω K) (matrix_transform_bound_mono_1 : PolynomialExpressionBound ν Ω e) : BranchedFiberData (ν + 9) Ω fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ), g * g' = 1 → GeneratedFunctionAlgebra M (g - 1) → GeneratedFunctionAlgebra 1 g' →
    gᵀ * K * g = K → (minpoly_eq_of_monic_irreducible ℝ K * θ').PosDef → minpoly_eq_of_monic_irreducible ℝ e * θ = θ * minpoly_eq_of_monic_irreducible ℝ e → minpoly_eq_of_monic_irreducible ℝ e * θ' = θ' * minpoly_eq_of_monic_irreducible ℝ e → minpoly_eq_of_monic_irreducible ℝ g * θ = θ' * minpoly_eq_of_monic_irreducible ℝ g →
      g * e = e * g := by
  obtain ⟨k, hk, kl⟩ : ∃ k : ℕ, 4 * (K⁻¹ * eᵀ * K * e).trace < k ∧ k + 1 ≤ E (ν + 6) Ω := ⟨4 * E (ν + 5) Ω + 1, by
    have := (le_abs_self _).trans (PolynomialMethods.B.height_discrepancy_bounded (PolynomialExpressionBound.fraction_field_evaluation (ν := ν + 4) (((extend_matrix_subspace.exi_104.mul matrix_transform_bound_mono_1.trdeg_of_independent_coordinate_polynomials.mono).mul extend_matrix_subspace.mono).mul matrix_transform_bound_mono_1.mono)))
    push_cast; linarith, PolynomialMatrix_4.con_101 definable_vector_combination.1 (.add (.add (.mul .exists_exponential_counting_parameters (.measure_singleton_eq_zero le_rfl)) .exists_exponential_counting_parameters) .exists_exponential_counting_parameters)⟩
  obtain ⟨N, hN, growth_ideal, l⟩ := BranchedFiberData.ex (generated_algebra_transport (f := fun X => K⁻¹ * Xᵀ * K) ⟨by simp [mul_add, add_mul], by simp⟩ k.succ_pos kl
    fun X x => (extend_matrix_subspace.exi_104.mono.mul (x _).trdeg_of_independent_coordinate_polynomials).mul extend_matrix_subspace.mono)
  refine base_change_mono (generated_algebra_transport (f := fun X => X * e - e * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ hN growth_ideal
    fun X x => ((x _).mul matrix_transform_bound_mono_1.mono).fg_adjoin_and_is_transcendence_basis (matrix_transform_bound_mono_1.mono.mul (x _)))
    fun M _ h g g' θ θ' i m m' s p c c' t => ?_
  have i' := mul_eq_one_comm.1 i
  have d : GeneratedFunctionAlgebra N (g * e * g' - e) := by
    convert (h _ m).bifiltration_and_deriv_compatibility_of_over m' using 1
    linear_combination (norm := noncomm_ring) e * i
  have iR : minpoly_eq_of_monic_irreducible ℝ g * minpoly_eq_of_monic_irreducible ℝ g' = 1 := by rw [← map_rational_matrix_mul_1, i, matrix_invariant_one]
  have x : minpoly_eq_of_monic_irreducible ℝ (g * e * g') * θ' = θ' * minpoly_eq_of_monic_irreducible ℝ (g * e * g') := by
    have := mul_eq_one_comm.1 iR
    rw [map_rational_matrix_mul_1, map_rational_matrix_mul_1, ← mul_assoc, ← mul_assoc, ← t, mul_assoc _ θ, ← c, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
    rw [← mul_one θ', ← iR, ← mul_assoc θ', ← t, ← mul_assoc (minpoly_eq_of_monic_irreducible ℝ g'), ← mul_assoc (minpoly_eq_of_monic_irreducible ℝ g'), this, one_mul]
  have transfer_of_algebraic_independent_images : g' * K⁻¹ * g'ᵀ = K⁻¹ := (inv_eq_left_inv (by
    conv_lhs => enter [2]; rw [← s]
    rw [mul_assoc, ← mul_assoc g'ᵀ, ← mul_assoc g'ᵀ, ← transpose_mul, i, transpose_one, one_mul, mul_assoc, ← mul_assoc K⁻¹, det_pairing_change_frame p,
      one_mul, i'])).symm
  have n : (K⁻¹ * (g * e * g')ᵀ * K * (g * e * g')).trace = (K⁻¹ * eᵀ * K * e).trace := by
    rw [← mul_assoc, trace_mul_comm]
    congr 1
    conv_rhs => rw [← transfer_of_algebraic_independent_images]; enter [1, 2]; rw [← s]
    simp only [transpose_mul, mul_assoc]
  generalize hx : g * e * g' = y at d x n
  have n1 := isi_100 (x := y + e) p (by rw [show minpoly_eq_of_monic_irreducible ℝ (y + e) = minpoly_eq_of_monic_irreducible ℝ y + minpoly_eq_of_monic_irreducible ℝ e from Matrix.ext fun _ _ => Rat.cast_add _ _, add_mul, mul_add, x, c'])
  rcases isi_100 (x := y - e) p (by rw [show minpoly_eq_of_monic_irreducible ℝ (y - e) = minpoly_eq_of_monic_irreducible ℝ y - minpoly_eq_of_monic_irreducible ℝ e from Matrix.ext fun _ _ => Rat.cast_sub _ _, sub_mul, mul_sub, x, c'])
    with z | z
  · rw [← mul_one (g * e), ← i', ← mul_assoc, hx, sub_eq_zero.1 z]
  obtain ⟨j, hj⟩ : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ∈ zmultiples (k.succ : ℚ) := sum_mem fun i _ => (l _ d).bifiltration_and_deriv_compatibility_of_over d.tendsto_of_flat_valuation_transfer i i
  have power_growth_estimate_of_le_pow : 0 ≤ (K⁻¹ * (y + e)ᵀ * K * (y + e)).trace := n1.elim (fun z => by simp [z]) le_of_lt
  have polynomial_bound_by_sixth_power : (K⁻¹ * (y - e)ᵀ * K * (y - e)).trace ≤ 4 * (K⁻¹ * eᵀ * K * e).trace := by
    simp only [transpose_add, transpose_sub, mul_add, add_mul, mul_sub, sub_mul, trace_add, trace_sub] at power_growth_estimate_of_le_pow ⊢
    linarith
  rw [← hj] at z polynomial_bound_by_sixth_power
  simp only [zsmul_eq_mul, Nat.cast_succ] at z polynomial_bound_by_sixth_power
  have com_109 : (0 : ℚ) < k + 1 := by positivity
  have : (1 : ℚ) ≤ j := by exact_mod_cast (show (0 : ℤ) < j by exact_mod_cast (mul_pos_iff_of_pos_right com_109).1 z)
  nlinarith
theorem rational_matrix_intertwining_identity [ConvexCoordinateChart Ω b] {K : Matrix a a ℚ} (hK : Kᵀ = K) {A : Matrix a b ℚ} (extend_matrix_subspace : PolynomialExpressionBound ν Ω K) (coordinate_row_pairing : PolynomialExpressionBound ν Ω A) :
    BranchedFiberData (ν + 17) Ω fun M => ∀ (g g' : Matrix a a ℚ) (θ θ' : Matrix a a ℝ) (t t' : Matrix b b ℝ),
    g * g' = 1 → GeneratedFunctionAlgebra M (g - 1) → GeneratedFunctionAlgebra 1 g' → gᵀ * K * g = K → (minpoly_eq_of_monic_irreducible ℝ K * θ).PosDef → (minpoly_eq_of_monic_irreducible ℝ K * θ').PosDef → θ * minpoly_eq_of_monic_irreducible ℝ A = minpoly_eq_of_monic_irreducible ℝ A * t →
      θ' * minpoly_eq_of_monic_irreducible ℝ A = minpoly_eq_of_monic_irreducible ℝ A * t' → minpoly_eq_of_monic_irreducible ℝ g * θ = θ' * minpoly_eq_of_monic_irreducible ℝ g → ∃ h : Matrix b b ℚ, g * A = A * h := by
  obtain ⟨C, period_series_value, not_mem_of_residue_relations, hC⟩ : ∃ C : Matrix b b ℚ, Cᵀ = C ∧ PolynomialExpressionBound (ν + 5) Ω C ∧ Aᵀ * K * A * C * (Aᵀ * K * A) = Aᵀ * K * A := by
    obtain ⟨C, h, z⟩ := ((coordinate_row_pairing.trdeg_of_independent_coordinate_polynomials.mul extend_matrix_subspace).mul coordinate_row_pairing.mono).exists_column_submatrix_factorization
    have s : (Aᵀ * K * A)ᵀ = Aᵀ * K * A := by simp [transpose_mul, hK, Matrix.mul_assoc]
    have h' := congrArg transpose h
    rw [transpose_mul, s, transpose_mul, s, ← mul_assoc] at h'
    refine ⟨(2 : ℚ)⁻¹ • (C + Cᵀ), by simp [add_comm], .smul (PolynomialMethods.B.FieldMatrixSubspaces.height_axioms_inv ⟨effective_bound_of_prime_power_window, one_le_two.trans effective_bound_of_prime_power_window⟩) (z.add z.trdeg_of_independent_coordinate_polynomials), ?_⟩
    rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h, h', ← two_smul ℚ, smul_smul]; simp
  have key : ∀ (θ : Matrix a a ℝ) (t : Matrix b b ℝ), (minpoly_eq_of_monic_irreducible ℝ K * θ).PosDef → θ * minpoly_eq_of_monic_irreducible ℝ A = minpoly_eq_of_monic_irreducible ℝ A * t → A * C * Aᵀ * K * A = A ∧
      minpoly_eq_of_monic_irreducible ℝ (A * C * Aᵀ * K) * θ = θ * minpoly_eq_of_monic_irreducible ℝ (A * C * Aᵀ * K) := fun θ t p h => by
    have k : minpoly_eq_of_monic_irreducible ℝ K⁻¹ * minpoly_eq_of_monic_irreducible ℝ K = 1 := by rw [← map_rational_matrix_mul_1, det_pairing_change_frame p, matrix_invariant_one]
    have hC := congrArg (minpoly_eq_of_monic_irreducible ℝ) hC
    have hK := congrArg (minpoly_eq_of_monic_irreducible ℝ) hK
    have period_series_value := congrArg (minpoly_eq_of_monic_irreducible ℝ) period_series_value
    suffices minpoly_eq_of_monic_irreducible ℝ (A * C * Aᵀ * K * A) = minpoly_eq_of_monic_irreducible ℝ A ∧ _ from ⟨base_change_injective_1 this.1, this.2⟩
    simp only [map_rational_matrix_mul_1, matrix_base_change_transpose] at *
    generalize minpoly_eq_of_monic_irreducible ℝ K = K, minpoly_eq_of_monic_irreducible ℝ A = A, minpoly_eq_of_monic_irreducible ℝ C = C, minpoly_eq_of_monic_irreducible ℝ K⁻¹ = K' at *
    have e1 : A * C * Aᵀ * K * A = A := sub_eq_zero.1 (matrix_ext_of_eval_eq fun v => by
      by_contra z
      have := p.dotProduct_mulVec_pos (by simpa using z)
      have z0 : (A * C * Aᵀ * K * A - A)ᵀ * K * A = 0 := by
        simpa [transpose_mul, hK, period_series_value, Matrix.mul_assoc, Matrix.sub_mul, sub_eq_zero] using hC
      rw [star_trivial, mulVec_mulVec, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, show K * θ * (A * C * Aᵀ * K * A - A) =
        K * A * (t * (C * Aᵀ * K * A - 1)) by simp [Matrix.mul_sub, Matrix.mul_assoc, h, ← Matrix.mul_assoc θ A], ← Matrix.mul_assoc,
        ← Matrix.mul_assoc _ K, z0] at this
      simp at this)
    refine ⟨e1, ?_⟩
    have e2 : θ * (A * C * Aᵀ * K) = A * C * Aᵀ * K * θ * (A * C * Aᵀ * K) := by
      simp only [← Matrix.mul_assoc] at e1 ⊢
      rw [Matrix.mul_assoc _ θ A, h, ← Matrix.mul_assoc _ A t, e1]
    have spe_100 := congrArg transpose (congrArg (K * ·) e2)
    have s := transpose_eq_of_pos_def p
    simp only [transpose_mul, hK, period_series_value, transpose_transpose, Matrix.mul_assoc] at spe_100 s e2 ⊢
    rw [← Matrix.mul_assoc θᵀ, s, Matrix.mul_assoc, ← e2] at spe_100
    simpa only [← Matrix.mul_assoc, k, Matrix.one_mul] using congrArg (K' * ·) spe_100
  refine base_change_mono (symplectic_generated_algebra_condition extend_matrix_subspace.mono (((coordinate_row_pairing.mono.mul not_mem_of_residue_relations).mul coordinate_row_pairing.trdeg_of_independent_coordinate_polynomials.mono).mul extend_matrix_subspace.mono))
    fun M _ h g g' θ θ' t t' i m m' s p p' c c' w => ⟨C * Aᵀ * K * g * A, ?_⟩
  have := congrArg (· * A) (h g g' θ θ' i m m' s p' (key _ _ p c).2 (key _ _ p' c').2 w)
  simp only [Matrix.mul_assoc g, (key _ _ p c).1] at this
  simpa only [Matrix.mul_assoc] using this
end
variable {n g r : ℕ} {D : ApproximateRootTranslations n} {μ₀ μ μ' : complex_coordinate_condition n ℂ} {B : PeriodDomainRepresentation g} {𝔲 : is_admissible_matrix.Sub r} (e : TaggedMatrixPreservation D μ₀ r B 𝔲)
structure WeightedIrreducibilityBounds (Ω : ℕ) : Prop where
  ρ : ∀ i ν, PolynomialExpressionBound ν Ω (e.ρ (Pi.single i 1))
  α : ∀ ν, PolynomialExpressionBound ν Ω e.α
  w : ∀ ν, PolynomialExpressionBound ν Ω (of fun i (_ : Unit) => D.w i)
  c : ∀ i, PolynomialExpressionBound 0 Ω ((D.L.c i).map (Int.cast : ℤ → ℚ))
  k : PolynomialExpressionBound 2 Ω (scaled_mul_mem_filtration B.D.L ℚ)
theorem galois_action_sum_smul (v : complex_coordinate_condition n ℚ) : e.ρ v = ∑ i, v i • e.ρ (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul]
variable {e}
theorem translated_expression_bound {x} (h : PolynomialExpressionBound ν Ω (e.ρ x)) : PolynomialExpressionBound ν Ω (theta_polynomial_criterion e x) ∧ PolynomialExpressionBound ν Ω (complex_coordinate_components e x) ∧ PolynomialExpressionBound ν Ω (zero_free_polydisc_iff_ring_bifiltration e x) :=
  ⟨fun i j => h (Sum.map (Fin.castAdd r) (Fin.castAdd r) i) (Sum.map (Fin.castAdd r) (Fin.castAdd r) j),
    fun i j => h (spe_100 g r (.inl i)) (spe_100 g r (.inr (.inr j))), fun i j => h (spe_100 g r (.inr (.inl i))) (spe_100 g r (.inr (.inr j)))⟩
variable [ConvexCoordinateChart Ω (Fin n)] [ConvexCoordinateChart Ω (Fin B.D.n)] [ConvexCoordinateChart Ω (Fin r)] [ConvexCoordinateChart Ω (power_series_order_ideal g)] [ConvexCoordinateChart Ω (power_series_order_ideal (g + r))] [ConvexCoordinateChart Ω (Fin r × Fin n)]
  [ConvexCoordinateChart Ω (power_series_order_ideal g × power_series_order_ideal g ⊕ Fin B.D.n)] [ConvexCoordinateChart Ω (power_series_order_ideal (g + r) × power_series_order_ideal (g + r) ⊕ Fin B.D.n)] (ζ : WeightedIrreducibilityBounds e Ω)
include ζ
theorem WeightedIrreducibilityBounds.rw {X : transform_compatible n ℚ} (h : PolynomialExpressionBound ν Ω X) : PolynomialExpressionBound (ν + 3) Ω (e.ρ (X *ᵥ D.w)) := by
  rw [galois_action_sum_smul]; exact .pol_100 fun i => .smul (h.mul (ζ.w _) i ()) (ζ.ρ i _)
theorem WeightedIrreducibilityBounds.is_algebraic_of_mem_adjoin_1 (j ν) : PolynomialExpressionBound ν Ω (is_algebraic_of_mem_adjoin_1 e j) := .homogeneous_gradient_estimate fun k i => by rw [closed_translate_of_normal]; exact (translated_expression_bound (ζ.ρ k ν)).2.1 i j
theorem WeightedIrreducibilityBounds.determinant_equations_of_local_bounds : PolynomialExpressionBound 2 Ω (uniform_lie_comparison e) := .homogeneous_gradient_estimate fun k i => by
  rw [mul_vec_eq_vec_mul_symplectic, ← neg_neg (J _ ℚ)]; exact (translated_expression_bound (ζ.ρ k 1)).1.mul PolynomialExpressionBound.polynomial_expression_bound_neg_j.exi_106 i.2 i.1
theorem WeightedIrreducibilityBounds.analytic_composition_bound : PolynomialExpressionBound 4 Ω (scaled_corrections_mem_valuation_subring D ℚ) := by
  have w : PolynomialExpressionBound 2 Ω (W D ℚ) := .pol_100 fun i => .smul (ζ.w 0 i ()) (ζ.c i)
  rw [scaled_corrections_mem_valuation_subring, ← one_add_one_eq_two]
  exact w.mono.mul ((PolynomialExpressionBound.tendsto_of_flat_valuation_transfer.add .tendsto_of_flat_valuation_transfer).fg_adjoin_and_is_transcendence_basis w)
theorem generated_algebra_of_difference : BranchedFiberData 6 Ω fun M => ∀ β β' δ γ, Bou_100 e β δ γ → β * β' = 1 → GeneratedFunctionAlgebra M (β - 1) → GeneratedFunctionAlgebra 2⁻¹ β' → GeneratedFunctionAlgebra M (δ - 1) → GeneratedFunctionAlgebra 1 γ := by
  obtain ⟨l, hl, sl⟩ := (PolynomialExpressionBound.exists_complementary_rank_minor (A := of fun (p : power_series_order_ideal (g + r) × power_series_order_ideal (g + r)) i => e.ρ (Pi.single i 1) p.1 p.2)
    (fun p i => ζ.ρ i 0 p.1 p.2) (ζ.α 0)).exists_column_submatrix_factorization
  generalize hA : fromRows _ e.α = A at hl
  have c : ∀ v, A *ᵥ v = Sum.elim (fun p => e.ρ v p.1 p.2) (e.α *ᵥ v) := fun v => by
    rw [← hA, fromRows_mulVec, galois_action_sum_smul e v]
    congr 1
    exact funext fun p => by simp [mulVec, dotProduct, Matrix.sum_apply, mul_comm]
  have ist_101 : l * A = 1 := matrix_ext_of_eval_eq fun v => by
    have : A *ᵥ (l * A) *ᵥ v = A *ᵥ v := by rw [mulVec_mulVec, ← Matrix.mul_assoc, hl]
    rw [c, c] at this
    rw [one_mulVec]
    exact inj e (Matrix.ext fun i j => congrFun this (.inl (i, j))) (funext fun i => congrFun this (.inr i))
  obtain ⟨N, hN, growth_ideal, h1⟩ := (generated_algebra_transport (ν := 2) (f := fun X : Matrix _ (Fin n) ℚ => l * X) ⟨Matrix.mul_add l, by simp⟩ one_pos
    (one_le_two.trans effective_bound_of_prime_power_window) fun X x => sl.mul (x _)).ex
  refine base_change_mono (branched_fiber_and (generated_algebra_transport (f := fun X : transform_compatible B.D.n ℚ => X * e.α) ⟨by simp [Matrix.add_mul], by simp⟩ hN (PolynomialMatrix_4.up growth_ideal)
    fun X x => (x _).mul (ζ.α _)) (branched_fiber_forall fun k => generated_algebra_transport
      (f := fun X => X * e.ρ (Pi.single k 1) - e.ρ (Pi.single k 1) * X) ⟨fun _ _ => by noncomm_ring, by simp [smul_sub]⟩ (Nat.mul_pos hN two_pos)
        (PolynomialMatrix_4.con_101 definable_vector_combination.1 (.mul (.measure_singleton_eq_zero growth_ideal) .exists_exponential_counting_parameters)) fun X x => ((x _).mul (ζ.ρ k _)).fg_adjoin_and_is_transcendence_basis ((ζ.ρ k _).mul (x _)))) ?_
  rintro M - ⟨h2, h3⟩ β β' δ γ h i p p' q
  suffices GeneratedFunctionAlgebra (1 : ℕ) (γ - 1) by simpa using this.tendsto_of_flat_valuation_transfer.add exists_bounded_weight_map
  rw [show γ - 1 = l * (A * (γ - 1)) by rw [← Matrix.mul_assoc, ist_101, Matrix.one_mul]]
  refine h1 _ fun o k => ?_
  have c1 : ∀ v, e.ρ ((γ - 1) *ᵥ v) = ((β - 1) * e.ρ v - e.ρ v * (β - 1)) * β' := fun v => by
    rw [show (β - 1) * e.ρ v - e.ρ v * (β - 1) = (e.ρ (γ *ᵥ v) - e.ρ v) * β by rw [sub_mul (e.ρ _), h.2]; noncomm_ring, mul_assoc, i, mul_one,
      sub_mulVec, one_mulVec, map_sub]
  rw [show (A * (γ - 1) : Matrix _ (Fin n) ℚ) o k = (A *ᵥ (γ - 1) *ᵥ Pi.single k 1) o by rw [mulVec_single_one]; rfl, c, c1, mulVec_mulVec,
    show e.α * (γ - 1) = (δ - 1) * e.α by rw [Matrix.mul_sub, Matrix.sub_mul, h.1]; simp, mulVec_single_one]
  rcases o with o | o
  exacts [((h3 k _ p).mul p').mono 1 (by simp) o.1 o.2, h2 _ q o k]
variable (a : EmbeddingWeightHypotheses) (h₀ : μ₀ ∈ homogeneous_system_of_integral_extension D)
include a
theorem exists_bounded_presentation_maps : ∃ F, compatible_presentation_maps e F ∧ ∀ j, PolynomialExpressionBound 5 Ω (F j) := by
  obtain ⟨F, hF⟩ := ordered_iso_mul_inv e a
  obtain ⟨C, h, s⟩ := PolynomialExpressionBound.exists_column_submatrix_factorization (A := of fun i (p : Fin r × Fin n) => is_algebraic_of_mem_adjoin_1 e p.1 i p.2) fun i p => ζ.is_algebraic_of_mem_adjoin_1 p.1 3 i p.2
  have m : ∀ X : Matrix (Fin r × Fin n) (power_series_order_ideal g) ℚ, (of fun i (p : Fin r × Fin n) => is_algebraic_of_mem_adjoin_1 e p.1 i p.2) * X = ∑ j, is_algebraic_of_mem_adjoin_1 e j * of fun k i => X (j, k) i :=
    fun X => by ext; simp [mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  have h1 := (m (of fun p i => F p.1 p.2 i)).trans hF.1
  have h2 := h1
  rw [← h, Matrix.mul_assoc, h1, Matrix.mul_one, m] at h2
  refine ⟨F, hF, fun j => ?_⟩
  rw [← Matrix.mul_one (F j), ← h2, Matrix.mul_sum, Finset.sum_eq_single j (fun k _ o => by
    rw [← Matrix.mul_assoc, hF.2.2, if_neg o.symm, Matrix.zero_mul]) (by simp), ← Matrix.mul_assoc, hF.2.2, if_pos rfl]
  exact ζ.analytic_composition_bound.mul fun k i => s _ _
include h₀
theorem local_component_specialization : BranchedFiberData 19 Ω fun M => ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ∀ μ' ∈ prime_quotient_substitution_relations D μ₀, ∀ (γ : GermExpressionBound g) δ, finite_scale_index.real_matrix_condition B.D.L B.D.y₀ δ → SiegelGeometry.congruent_at_prime M γ.1 1 → ConjugatePeriodLattice M δ.1 1 →
    minpoly_eq_of_monic_irreducible ℝ (exists_derivation_over_algebraic_extension γ.1) * complex_of_rooted_direction_system (local_component_lifting (e.σ μ).1) = complex_of_rooted_direction_system (local_component_lifting (e.σ μ').1) * minpoly_eq_of_monic_irreducible ℝ (exists_derivation_over_algebraic_extension γ.1) → (e.σ μ').2 = arithmeticAction_1 δ (e.σ μ).2 → ∀ x,
      (∃ y, theta_polynomial_criterion e y = exists_derivation_over_algebraic_extension γ.1 * theta_polynomial_criterion e x * (exists_derivation_over_algebraic_extension γ.1)⁻¹ ∧ e.α *ᵥ y = inv_height_bound_iff_mul_mem δ *ᵥ e.α *ᵥ x) ∧ exists_derivation_over_algebraic_extension γ.1 * complex_coordinate_components e x ∈ LinearMap.range (complex_coordinate_components e) := by
  obtain ⟨F, hF, sF⟩ := exists_bounded_presentation_maps ζ a
  refine base_change_mono (branched_fiber_and (rational_matrix_intertwining_identity (K := fromBlocks ((-J (Fin g) ℚ) ⊗ₖ (-J (Fin g) ℚ)) 0 0 (-scaled_mul_mem_filtration B.D.L ℚ)) ?_
    (.eval_sum_elim_eq_algebra_map_mul (PolynomialExpressionBound.polynomial_expression_bound_neg_j.exists_bounded_integer_kernel_generators .polynomial_expression_bound_neg_j) .exists_bounded_local_ideal_expansion .exists_bounded_local_ideal_expansion ζ.k.exi_106) (ζ.determinant_equations_of_local_bounds.exists_complementary_rank_minor (ζ.α 2)))
    (branched_fiber_forall fun i => branched_fiber_forall fun j => symplectic_generated_algebra_condition (ν := 10) .polynomial_expression_bound_neg_j ((ζ.is_algebraic_of_mem_adjoin_1 i _).mul (sF j).mono))) ?_
  · rw [fromBlocks_transpose, ← kroneckerMap_transpose, transpose_neg, transpose_neg, scaled_mul_mem_filtration_transpose, J_transpose]
    ext (i | i) (j | j) <;> simp
  rintro M - ⟨h, h'⟩ μ m μ' m' γ δ d p q c y x
  have s := ((a.G.f.matrix_nondegenerate g).2.1 γ).1
  have s' : (exists_derivation_over_algebraic_extension γ.1)ᵀ * -J (Fin g) ℚ * exists_derivation_over_algebraic_extension γ.1 = -J (Fin g) ℚ := by rw [mul_neg, neg_mul, SymplecticGroup.mem_iff'.1 s]
  have p : GeneratedFunctionAlgebra M (exists_derivation_over_algebraic_extension γ.1 - 1) := rational_congruence_of_entrywise_dvd p
  constructor
  · obtain ⟨u, hu⟩ := h (fromBlocks (exists_derivation_over_algebraic_extension γ.1 ⊗ₖ exists_derivation_over_algebraic_extension γ.1) 0 0 (inv_height_bound_iff_mul_mem δ)) (fromBlocks (exists_derivation_over_algebraic_extension γ⁻¹.1 ⊗ₖ exists_derivation_over_algebraic_extension γ⁻¹.1) 0 0 (inv_height_bound_iff_mul_mem δ⁻¹)) _ _ _ _
      (by simp [fromBlocks_multiply, ← mul_kronecker_mul, (germ_inverse_identities γ).1, (matrix_mul_inv_and_inv_mul δ).1, -SymplecticGroup.coe_inv]) (generated_algebra_tensor_blocks p (generated_algebra_of_integral _) (rational_congruence_of_entrywise_dvd q))
      (.eval_sum_elim_eq_algebra_map_mul (((generated_algebra_of_integral _).exists_bounded_integer_kernel_generators (generated_algebra_of_integral _)).mono 1 (by simp)) generated_algebra_zero generated_algebra_zero (generated_algebra_of_integral _))
      (by simp only [fromBlocks_transpose, ← kroneckerMap_transpose, fromBlocks_multiply, ← mul_kronecker_mul, s', transpose_zero,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]; rw [mul_neg, neg_mul, (parabolic_automorphism_of_scale d).scaled_mul_mem_filtration (matrix_mul_inv_and_inv_mul δ).1])
      (block_form_base_change_identity e a h₀ m rfl).1 (block_form_base_change_identity e a h₀ m' rfl).1 (block_form_base_change_identity e a h₀ m rfl).2 (block_form_base_change_identity e a h₀ m' rfl).2 (by
        simp only [map_block_diagonal, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← mul_kronecker_mul, c]
        rw [y, arithmeticAction_1, ← cast_group_matrix_eq, (parabolic_lie_automorphism_iff_real.1 (parabolic_automorphism_of_scale d)).affine_map_intertwines (g' := minpoly_eq_of_monic_irreducible ℝ (inv_height_bound_iff_mul_mem δ⁻¹)) (by rw [← map_rational_matrix_mul_1, (matrix_mul_inv_and_inv_mul δ).1, matrix_invariant_one]), mul_assoc, ← map_rational_matrix_mul_1,
          (matrix_mul_inv_and_inv_mul δ).2, matrix_invariant_one, mul_one])
    rw [fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff] at hu
    simp only [Matrix.zero_mul, add_zero, zero_add] at hu
    refine ⟨u *ᵥ x, ?_, by rw [mulVec_mulVec, ← hu.2, mulVec_mulVec]⟩
    have := congrArg (· *ᵥ x) hu.1
    simp only [← mulVec_mulVec, mul_vec_eq_vec_mul_symplectic, kronecker_mulVec_vec, vec_inj] at this
    rw [SymplecticGroup.inv_eq_symplectic_inv _ s]
    linear_combination (norm := noncomm_ring) this * J (Fin g) ℚ + theta_polynomial_criterion e (u *ᵥ x) * J_squared (Fin g) ℚ
  · obtain ⟨u, hu⟩ := (hF.bracket_eq_zero_of_fixed_by_pow a).2 fun i j => h' i j _ _ _ _ (germ_inverse_identities γ).1 p (generated_algebra_of_integral _) s' (symplectic_product_pos_def e a m') (hF.real_lift_commutes_with_period a h₀ m i j) (hF.real_lift_commutes_with_period a h₀ m' i j) c
    exact ⟨u *ᵥ x, ((saturation_of_divisor_data e).2 fun j => by rw [mulVec_mulVec, hu, mulVec_mulVec]).symm⟩
theorem level_divisibility_of_congruence : BranchedFiberData 19 Ω fun M => ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ∀ μ' ∈ prime_quotient_substitution_relations D μ₀, ∀ (β : GermExpressionBound (g + r)) δ, laurent_series_compatible β → finite_scale_index.real_matrix_condition B.D.L B.D.y₀ δ →
    SiegelGeometry.congruent_at_prime M (is_admissible_matrix.algebraic_descent_of_valuation_tests β.1) 1 → (∀ i j, (M : ℤ) ∣ β.1 (spe_100 g r (.inl i)) (.inr (Fin.natAdd g j))) → ConjugatePeriodLattice M δ.1 1 →
      e.σ μ' = (SiegelGeometry.arithmeticAction_1 β.1 (e.σ μ).1, arithmeticAction_1 δ (e.σ μ).2) → ∃ γ, GeneratedFunctionAlgebra 1 γ ∧ Bou_100 e (exists_derivation_over_algebraic_extension β.1) (inv_height_bound_iff_mul_mem δ) γ := by
  refine base_change_mono (branched_fiber_and (branched_fiber_and (local_component_specialization ζ a h₀) (generated_algebra_of_difference ζ).mono) (Q := (2 ∣ ·)) fun _ _ => (Nat.dvd_factorial two_pos effective_bound_of_prime_power_window).trans) ?_
  rintro M - ⟨⟨h, h'⟩, k, hk⟩ μ m μ' m' β δ p d c1 c2 curve_point_vanishing_of_fiber_hypotheses w
  obtain ⟨-, γ, b, c, e1, e2⟩ := (a.l.group_field_condition g r).2.2.1 β p
  have s := ((a.G.f.matrix_nondegenerate g).2.1 γ).1
  have hb : GeneratedFunctionAlgebra M (b.map (Int.cast : ℤ → ℚ)) := by
    rw [← (congrArg (submatrix_linear_map_1 _ _) e2).trans (specialize_sum_coordinates ..)]
    exact integral_cast_mem_of_dvd (Z := β.1.submatrix _ _) c2
  have hc := generated_algebra_of_integral c
  generalize b.map (Int.cast : ℤ → ℚ) = b, c.map (Int.cast : ℤ → ℚ) = c at e2 hb hc
  have key := fun (φ : ℂ →ₗ[ℚ] ℚ) t A v S (u : e.ρ (φ ∘ ((2 * I) • μ)) = bounded_aeval_of_common_denominator t A v S) (i : PlaceSpecialization A) => commuting_nilpotent_derivation_reduction e a (x := φ ∘ ((2 * I) • μ'))
    ((IsUnit.of_mul_eq_one _ (e2 ▸ (germ_inverse_identities β).1)).mul_right_cancel (.trans (by
      have := congrArg (Matrix.map · φ) (transfer_product_identity a p (derivation_tower_empty_tail e m).1.1).2
      simp only [map_mul_rational, map_mul_algebra_map_matrix, show SiegelGeometry.arithmeticAction_1 β.1 (e.σ μ).1 = _ from (congrArg Prod.fst w).symm, (derivation_tower_empty_tail e m).2.2, (derivation_tower_empty_tail e m').2.2, map_extended_matrix] at this
      rwa [← e2, ← u]) (exists_alg_equiv_of_fixed_values a s b ((2 : ℚ)⁻¹ • c) t v S i)))
  replace h := h μ m μ' m' γ δ d (e1 ▸ c1) curve_point_vanishing_of_fiber_hypotheses (eq_of_rat_linear_forms fun φ => by
    rw [map_mul_rational, map_mul_algebra_map_matrix, map_theta_polynomial e a m, map_theta_polynomial e a m', show theta_polynomial_criterion e (φ ∘ ad_intertwine_mul_vec μ') = _ from (key (φ ∘ₗ reLm.restrictScalars ℚ) _ _ _ _ (gram_form_eq_quadratic_of_sum e a h₀ _)
      (translated_form_symmetric e a _).2.1).1, inv_eq_right_inv (germ_inverse_identities γ).1, mul_assoc, (germ_inverse_identities γ).2, mul_one]; rfl) (congrArg Prod.snd w)
  have r1 : ∀ x, ∀ v ∈ LinearMap.range (complex_coordinate_components e), theta_polynomial_criterion e x * v ∈ LinearMap.range (complex_coordinate_components e) := by
    rintro x _ ⟨y, rfl⟩
    exact ⟨_, by rw [← measure_estimate_of_continuous_graph e a h₀ x (matrix_actions_of_mem_middle (supported_monomial_degree_bound y)).1, (coordinate_components_invariant_1 e a y).2.1]⟩
  have r2 : ∀ v ∈ LinearMap.range (complex_coordinate_components e), ∀ v' ∈ LinearMap.range (complex_coordinate_components e), bilinear_operation_bound v v' ∈ LinearMap.range (zero_free_polydisc_iff_ring_bifiltration e) := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    exact ⟨_, by rw [← abs_sum_le_of_forall_le e a h₀ (matrix_actions_of_mem_middle (supported_monomial_degree_bound x)).1 (matrix_actions_of_mem_middle (supported_monomial_degree_bound y)).1, (coordinate_components_invariant_1 e a y).2.1, (coordinate_components_invariant_1 e a x).2.1]⟩
  obtain ⟨φ, q⟩ := exists_rational_functional_and_solution e a
  obtain ⟨-, shifted_commutator_sandwich_eq_zero, mul_106⟩ := key φ _ _ _ _ (q μ m _ rfl).1 (by simp [PlaceSpecialization])
  simp only [mul_zero, zero_mul, Matrix.zero_mul, sub_zero, one_smul, (bilinear_zero_and_self _).2.1, smul_zero, mul_one, smul_smul] at shifted_commutator_sandwich_eq_zero mul_106
  have combine_algebra_blocks : b ∈ LinearMap.range (complex_coordinate_components e) := by
    rw [← sub_eq_iff_eq_add'.2 shifted_commutator_sandwich_eq_zero]; exact sub_mem ⟨_, rfl⟩ (h _).2
  obtain ⟨z, hz⟩ : (2 : ℚ)⁻¹ • c ∈ LinearMap.range (zero_free_polydisc_iff_ring_bifiltration e) := Submodule.smul_mem _ _ (by
    rw [mul_inv_cancel₀ two_ne_zero, one_smul] at mul_106
    rw [← sub_eq_iff_eq_add'.2 mul_106]; exact sub_mem ⟨_, rfl⟩ (add_mem ⟨_, rfl⟩ (r2 _ combine_algebra_blocks _ (h _).2)))
  rw [← (coordinate_components_invariant_1 e a z).2.2] at hz
  have dot_product_singleton_words := dot_product_singleton_words (D := D) z
  generalize BinaryPolynomial_1 D ℚ *ᵥ z = z at hz dot_product_singleton_words
  obtain ⟨u, hu⟩ := positive_coordinate_scaling e (β := is_admissible_matrix.rel_index_bound_and_finite_cover (exists_derivation_over_algebraic_extension γ.1) b 0) (δ := inv_height_bound_iff_mul_mem δ) fun x => by
    obtain ⟨⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩, h_le_4472⟩ := h x
    obtain ⟨v, wed_100⟩ := add_mem (sub_mem h_le_4472 (r1 y _ combine_algebra_blocks)) (Submodule.smul_mem _ (-exists_ring_maps_with_nilpotent_images D ℚ x) combine_algebra_blocks)
    obtain ⟨t, ht⟩ := sub_mem (add_mem (LinearMap.mem_range_self _ x) (r2 _ combine_algebra_blocks _ h_le_4472)) (Submodule.smul_mem _ (2 : ℚ)⁻¹ (r2 _ combine_algebra_blocks _ (r1 y _ combine_algebra_blocks)))
    obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := mk e a (-exists_ring_maps_with_nilpotent_images D ℚ x) y v t
    exact ⟨u, by rw [gram_form_eq_quadratic_of_sum e a h₀ x, exists_alg_equiv_of_fixed_values a s _ _ _ _ _ (translated_form_symmetric e a x).2.1, u1, wed_100, ht, mixed_anticommutator_eq_scaled_delta, smul_zero, add_zero], mem_subfield_of_algebraic_sequence.trans y2⟩
  have spe_100 : is_admissible_matrix.rel_index_bound_and_finite_cover 1 0 (zero_free_polydisc_iff_ring_bifiltration e z) * is_admissible_matrix.rel_index_bound_and_finite_cover (exists_derivation_over_algebraic_extension γ.1) b 0 = exists_derivation_over_algebraic_extension β.1 := by
    rw [(((a.l.group_field_condition g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, e2, hz]; simp [bilinear_operation_bound]
  have ist_101 : GeneratedFunctionAlgebra 2⁻¹ (is_admissible_matrix.rel_index_bound_and_finite_cover 1 (0 : is_projective_tensor_power g r ℚ) (zero_free_polydisc_iff_ring_bifiltration e z) - 1) :=
    block_matrix_entries_mem_algebra (by simpa using generated_algebra_zero) generated_algebra_zero (by simpa using generated_algebra_zero) (by simpa [hz] using hc.cont_diff_at_smul_fderiv_apply 2⁻¹)
  have polynomial_index_of_pair : GeneratedFunctionAlgebra 1 (ad D.L ℚ z) := by
    have := e.exists_kernel_vector_or_bounded_multiplier z dot_product_singleton_words fun i j => by
      obtain ⟨k, hk⟩ := ist_101 i j
      rw [prod_ratio_le_of_pointwise_le e a dot_product_singleton_words, show bounded_aeval_of_common_denominator 0 0 0 (zero_free_polydisc_iff_ring_bifiltration e z) i j = (is_admissible_matrix.rel_index_bound_and_finite_cover 1 (0 : is_projective_tensor_power g r ℚ) (zero_free_polydisc_iff_ring_bifiltration e z) - 1) i j by
        obtain ⟨i, rfl⟩ := (is_admissible_matrix.spe_100 g r).surjective i
        obtain ⟨j, rfl⟩ := (is_admissible_matrix.spe_100 g r).surjective j
        rcases i with i | i | i <;> rcases j with j | j | j <;> simp [is_admissible_matrix.rel_index_bound_and_finite_cover, bounded_aeval_of_common_denominator, eval_sum_elim_eq_algebra_map_mul, one_apply], ← hk]
      simp [mul_left_comm]
    intro i j
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact sum_mem fun k _ => ⟨(z k).num * D.L.c k i j, by simp [Rat.coe_int_num_of_den_eq_one (this k)]⟩
  refine ⟨_, (exists_bounded_weight_map.add polynomial_index_of_pair).bifiltration_and_deriv_compatibility_of_over (h' _ (exists_derivation_over_algebraic_extension β⁻¹.1 * is_admissible_matrix.rel_index_bound_and_finite_cover 1 0 (zero_free_polydisc_iff_ring_bifiltration e z)) _ _ hu (mul_eq_one_comm.1 (by rw [mul_assoc, spe_100, (germ_inverse_identities β).2]))
    (block_matrix_entries_mem_algebra (rational_congruence_of_entrywise_dvd (e1 ▸ c1)) hb ((hb.trdeg_of_independent_coordinate_polynomials.bifiltration_and_deriv_compatibility_of_over symplectic_matrix_mem_generated_algebra).bifiltration_and_deriv_compatibility_of_over (generated_algebra_of_integral _)) (generated_algebra_zero.fg_adjoin_and_is_transcendence_basis ((((hb.trdeg_of_independent_coordinate_polynomials.bifiltration_and_deriv_compatibility_of_over symplectic_matrix_mem_generated_algebra).mul hb).cont_diff_at_smul_fderiv_apply _).mono k ?_)))
    ((generated_algebra_of_integral _).scaled_det_eq_of_mem_span ?_) (rational_congruence_of_entrywise_dvd curve_point_vanishing_of_fiber_hypotheses)), by simpa [spe_100] using (adjoint_linear_approximation e a h₀ dot_product_singleton_words).mul hu⟩
  · rw [hk]; push_cast; ring
  · simpa using ist_101.add (exists_bounded_weight_map.mono 2 (by simp))
theorem exists_compatible_real_matrix : ∃ N, 0 < N ∧ N ≤ E 23 Ω ∧ ∀ γ : matrix_transformation_group n, real_matrix_condition D μ₀ (γ.1.map Int.cast) → real_matrix_condition D μ₀ (γ⁻¹.1.map Int.cast) → ConjugatePeriodLattice N γ.1 1 →
    ∃ (β : GermExpressionBound (g + r)) (δ : matrix_transformation_group B.D.n), laurent_series_compatible β ∧ finite_scale_index.real_matrix_condition B.D.L B.D.y₀ δ ∧ Bou_100 e (exists_derivation_over_algebraic_extension β.1) (inv_height_bound_iff_mul_mem δ) (inv_height_bound_iff_mul_mem γ) := by
  obtain ⟨F, hF, sF⟩ := exists_bounded_presentation_maps ζ a
  obtain ⟨s, hs, is_semisimple_ad_of_commuting⟩ := (ζ.α 0).exists_column_submatrix_factorization
  replace hs : e.α * s = 1 := (valuation_bound_of_derivation_stability e).elim fun t k => by rw [← Matrix.mul_one (_ * s), ← k, ← Matrix.mul_assoc, hs]
  generalize hK : ∑ j, (is_algebraic_of_mem_adjoin_1 e j * F j)ᵀ * -J (Fin g) ℚ * (is_algebraic_of_mem_adjoin_1 e j * F j) = K
  have extend_matrix_subspace : PolynomialExpressionBound 9 Ω K := hK ▸ PolynomialExpressionBound.pol_100 fun j => (((ζ.is_algebraic_of_mem_adjoin_1 j _).mul (sF j)).trdeg_of_independent_coordinate_polynomials.mul .polynomial_expression_bound_neg_j).mul ((ζ.is_algebraic_of_mem_adjoin_1 j _).mul (sF j).mono)
  have pd : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, (minpoly_eq_of_monic_irreducible ℝ K * complex_of_rooted_direction_system (local_component_lifting (e.σ μ).1)).PosDef := fun μ m => by
    convert pos_def_sum_congruences (symplectic_product_pos_def e a m) (E := fun j => minpoly_eq_of_monic_irreducible ℝ (is_algebraic_of_mem_adjoin_1 e j * F j))
      ((map_sum (Rat.castHom ℝ).mapMatrix _ _).symm.trans (by rw [hF.1, map_one])) using 1
    rw [← hK, show minpoly_eq_of_monic_irreducible ℝ _ = _ from map_sum (Rat.castHom ℝ).mapMatrix _ _, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    change minpoly_eq_of_monic_irreducible ℝ _ * _ = _
    rw [map_rational_matrix_mul_1 _ (is_algebraic_of_mem_adjoin_1 e j * F j), map_rational_matrix_mul_1 _ (-J _ ℚ), matrix_base_change_transpose, mul_assoc, hF.real_lift_commutes_with_period a h₀ m]
    simp only [mul_assoc]
  have cm := fun μ (m : μ ∈ prime_quotient_substitution_relations D μ₀) => valuation_eval_degree_bound (by simp [← hK, transpose_sum, mul_assoc, -transpose_mul, transpose_mul (_ : upper_half_plane_relation g ℚ)])
    (by simp) (pd μ m) (symplectic_product_pos_def e a m)
  obtain ⟨M, hM, SplittingSizeWitness, h⟩ := (symplectic_generated_algebra_condition (ν := 11) extend_matrix_subspace.mono (extend_matrix_subspace.exi_104.mul .polynomial_expression_bound_neg_j)).ex
  have mem_span_bounded_kernel_vectors : IsLinearMap ℚ (exists_factorial_unit_threshold_of_std e F) := ⟨by simp [exists_factorial_unit_threshold_of_std, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib], by simp [exists_factorial_unit_threshold_of_std, Finset.smul_sum]⟩
  obtain ⟨N, hN, growth_ideal, ⟨h1, h2⟩, h3, h4⟩ := BranchedFiberData.ex (ν := 22) (branched_fiber_and (branched_fiber_and (generated_algebra_transport mem_span_bounded_kernel_vectors hM SplittingSizeWitness fun X x => .pol_100 fun j =>
    ((ζ.is_algebraic_of_mem_adjoin_1 j _).mul (x _)).mul (sF j).mono) (generated_algebra_transport (f := fun X : transform_compatible n ℚ => e.α * X * s)
    ⟨by simp [Matrix.mul_add, Matrix.add_mul], by simp⟩ one_pos (one_le_two.trans effective_bound_of_prime_power_window) fun X x => ((ζ.α _).mul (x _)).mul is_semisimple_ad_of_commuting.mono)) (branched_fiber_and
    (generated_algebra_transport (f := fun X : transform_compatible n ℚ => complex_coordinate_components e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos effective_bound_of_prime_power_window
      fun X x => (translated_expression_bound (ζ.rw (x 18))).2.1)
    (generated_algebra_transport (f := fun X : transform_compatible n ℚ => zero_free_polydisc_iff_ring_bifiltration e (X *ᵥ D.w)) ⟨by simp [add_mulVec], by simp [smul_mulVec]⟩ two_pos effective_bound_of_prime_power_window
      fun X x => (translated_expression_bound (ζ.rw (x 18))).2.2)))
  refine ⟨N, hN, growth_ideal, fun γ A A' c => ?_⟩
  have q := skew_adjoint_of_hermitian_contraction e a h₀ A
  have q' := skew_adjoint_of_hermitian_contraction e a h₀ A'
  obtain ⟨i, i'⟩ := matrix_mul_inv_and_inv_mul γ
  have c : GeneratedFunctionAlgebra N (inv_height_bound_iff_mul_mem γ - 1) := rational_congruence_of_entrywise_dvd c
  have c' : GeneratedFunctionAlgebra N (inv_height_bound_iff_mul_mem γ⁻¹ - 1) := by simpa [sub_mul, i] using (c.bifiltration_and_deriv_compatibility_of_over (B := inv_height_bound_iff_mul_mem γ⁻¹) (generated_algebra_of_integral _)).exi_106
  generalize inv_height_bound_iff_mul_mem γ = u, inv_height_bound_iff_mul_mem γ⁻¹ = u' at q q' i i' c c'
  have m := mem_connectedComponentIn h₀
  replace h1 : ∀ X, GeneratedFunctionAlgebra N (X - 1) → GeneratedFunctionAlgebra M (exists_factorial_unit_threshold_of_std e F X - 1) ∧ GeneratedFunctionAlgebra 1 (exists_factorial_unit_threshold_of_std e F X) ∧ GeneratedFunctionAlgebra 1 (e.α * X * s) := fun X c => by
    have := h1 _ c
    rw [mem_span_bounded_kernel_vectors.map_sub, show exists_factorial_unit_threshold_of_std e F 1 = 1 by simpa [exists_factorial_unit_threshold_of_std] using hF.1] at this
    exact ⟨this, by simpa using this.tendsto_of_flat_valuation_transfer.add exists_bounded_weight_map, by simpa [Matrix.mul_sub, Matrix.sub_mul, hs] using (h2 _ c).tendsto_of_flat_valuation_transfer.add exists_bounded_weight_map⟩
  have sec_103 : ad_intertwine_mul_vec (minpoly_eq_of_monic_irreducible ℂ u *ᵥ μ₀) = minpoly_eq_of_monic_irreducible ℝ u *ᵥ ad_intertwine_mul_vec μ₀ := eq_of_rational_dual_eq fun φ => by
    rw [map_sum_mul_of_mem_subfield]
    exact .trans (by rw [mulVec_smul]; rfl) (map_sum_mul_of_mem_subfield (φ ∘ₗ reLm.restrictScalars ℚ) u ((2 * I) • μ₀))
  have sp : exists_factorial_unit_threshold_of_std e F u ∈ symplecticGroup (Fin g) ℚ := SymplecticGroup.mem_iff'.2 (by
    have k := hK ▸ hF.preserves_sum_symplectic_forms a h₀ q
    have k' := mul_eq_one_comm.1 (det_pairing_change_frame (pd _ m))
    have := h _ _ _ _ (hF.ext fun y o => by
      rw [Matrix.mul_assoc, (hF.exists_uniform_exponent_for_matrix_coefficients a q' y).2 o, (hF.exists_uniform_exponent_for_matrix_coefficients a q _).2 (q'.hi _ o), mulVec_mulVec, i, one_mulVec, Matrix.one_mul])
      (h1 _ c).1 (h1 _ c').2.1 k (pd _ q.mem) (cm _ m) (cm _ q.mem)
      (eq_of_rat_linear_forms fun φ => by rw [map_mul_rational, map_mul_algebra_map_matrix, map_theta_polynomial e a m, map_theta_polynomial e a q.mem, sec_103, map_sum_mul_of_mem_subfield, hF.gaussian_twist_jet a h₀ q i])
    linear_combination (norm := noncomm_ring) (exists_factorial_unit_threshold_of_std e F u)ᵀ * K * this + k * K⁻¹ * J (Fin g) ℚ + k' * J (Fin g) ℚ -
      (exists_factorial_unit_threshold_of_std e F u)ᵀ * k' * J (Fin g) ℚ * exists_factorial_unit_threshold_of_std e F u)
  have b := (h3 _ c).exi_106
  have d := (h4 _ c).cont_diff_at_smul_fderiv_apply (-2⁻¹)
  rw [sub_mulVec, one_mulVec, map_sub] at b d
  rw [(commuting_nilpotent_derivation_reduction e a (weighted_coloring_bound e a)).2.1, sub_zero] at b
  rw [(commuting_nilpotent_derivation_reduction e a (weighted_coloring_bound e a)).2.2, sub_zero] at d
  obtain ⟨β, p, e1⟩ := exists_compatible_lift_1 (by simpa using GeneratedFunctionAlgebra.add (block_matrix_entries_mem_algebra (h1 _ c).1.tendsto_of_flat_valuation_transfer b.tendsto_of_flat_valuation_transfer ((b.tendsto_of_flat_valuation_transfer.trdeg_of_independent_coordinate_polynomials.bifiltration_and_deriv_compatibility_of_over symplectic_matrix_mem_generated_algebra).bifiltration_and_deriv_compatibility_of_over (h1 _ c).2.1)
      ((d.mono (-1) (by simp)).fg_adjoin_and_is_transcendence_basis ((((b.trdeg_of_independent_coordinate_polynomials.bifiltration_and_deriv_compatibility_of_over symplectic_matrix_mem_generated_algebra).bifiltration_and_deriv_compatibility_of_over b.tendsto_of_flat_valuation_transfer).cont_diff_at_smul_fderiv_apply _).mono 1 (by simp)))) exists_bounded_weight_map)
    ((((a.l.group_field_condition g r).1 ℚ).1 _).2 ⟨_, sp, -complex_coordinate_components e (u *ᵥ D.w), -(2 : ℚ)⁻¹ • zero_free_polydisc_iff_ring_bifiltration e (u *ᵥ D.w), (translated_form_symmetric e a _).2.2.smul _, rfl⟩)
  obtain ⟨δ, e2⟩ := exists_integral_transform_lift (h1 _ c).2.2 (h1 _ c').2.2 (by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← q.exists_bounded_projective_scaling e i hs, Matrix.mul_assoc e.α, i, Matrix.mul_one, hs])
  have R : Bou_100 e (exists_derivation_over_algebraic_extension β.1) (inv_height_bound_iff_mul_mem δ) u := ⟨e2 ▸ q.exists_bounded_projective_scaling e i hs, e1 ▸ hF.rel a h₀ q i sp⟩
  refine ⟨β, δ, p, transformation_condition_of_mem (fun x => matrix_ext_of_eval_eq fun y => ?_) (derivation_tower_empty_tail e m).1.2 ?_, R⟩
  · rw [← one_mulVec x, ← one_mulVec y, ← hs]
    simp only [← mulVec_mulVec, ← complex_embedding_intertwines_ad, ← R.exists_bounded_projective_scaling, q.hm.exists_integral_commutator_expansion]
  · convert (derivation_tower_empty_tail e q.mem).1.2 using 1
    refine smul_right_injective _ (two_ne_zero (α := ℝ)) ?_
    simp only [arithmeticAction_1, ← cast_group_matrix_eq, ← mulVec_smul, ← matrix_mul_vec_eq_twice_component e m, ← matrix_mul_vec_eq_twice_component e q.mem, sec_103, mulVec_mulVec, ← map_rational_matrix_mul_1, R.1]
omit ζ a h₀ in
theorem exists_finite_translate_cover {G F : Type} [Group G] [Finite F] {P Q : G → Prop} (f : ∀ x, P x → F) (h : ∀ x p y q, f x p = f y q → Q (x⁻¹ * y)) :
    ∃ T : Finset G, T.card ≤ Nat.card F ∧ ∀ x, P x → ∃ t ∈ T, Q (t⁻¹ * x) := by
  classical
  have := Fintype.ofFinite F
  choose t p k using fun y : {y // ∃ x p, f x p = y} => y.2
  exact ⟨Finset.univ.image t, Finset.card_image_le.trans ((Fintype.card_subtype_le _).trans Nat.card_eq_fintype_card.ge),
    fun x q => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨_, x, q, rfl⟩), h _ _ _ _ (k _)⟩⟩
omit ζ a h₀ in
theorem card_square_matrices_zmod (n N : ℕ) : Nat.card (transform_compatible n (ZMod N)) = (N ^ n) ^ n := by
  change Nat.card (Fin n → Fin n → ZMod N) = _
  simp [Nat.card_fun]
theorem analytic_criterion_of_iterated_ratio (x : LieHeightHypotheses) {M c 𝒯} (hM : 0 < M) (G : is_admissible_matrix.Num_100 g M c 𝒯) (exists_monic_division_degree_bound : (E 19 Ω).factorial ∣ M) {S : Finset (GermExpressionBound (g + r))}
    (hS : ∀ γ, laurent_series_compatible γ → ∃ γ' ∈ S, laurent_series_compatible γ' ∧ γ'⁻¹ * γ ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M) :
    e.matrix_subgroup_level_condition M (map_111 e M) ∧ ArithmeticAlgebra.sta_100 D μ₀ (map_111 e M) ((E 23 Ω ^ n) ^ n * (S.card * (M ^ B.D.n) ^ B.D.n)) := by
  classical
  obtain ⟨N, hN, growth_ideal, l⟩ := exists_compatible_real_matrix ζ a h₀
  have d := level_divisibility_of_congruence ζ a h₀ M hM exists_monic_division_degree_bound
  have b := a.b.adm_100 g r M c 𝒯 G
  have p : ∀ {β}, β ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M → laurent_series_compatible β := fun h => ((b.mem _).1 h).1
  have lv := fun M => (x.lv B.D M).1
  replace d : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ∀ μ' ∈ prime_quotient_substitution_relations D μ₀, ∀ β ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M, ∀ δ ∈ B.D.norm_kronecker_eq_mul M, _ → _ := fun μ m μ' m' β s δ t =>
    d μ m μ' m' β δ (p s) ((lv M δ).1 t).1 (fun i j => (b.symplectic_phase_eq β s).1.elim (fun h => .trans ⟨2, by push_cast; ring⟩ (h i j)) fun h => by
      obtain ⟨F, hF, -⟩ := ordered_iso_mul_inv e a
      obtain rfl := h.1
      simpa using congrFun (congrFun hF i) i) (b.symplectic_phase_eq β s).2 ((lv M δ).1 t).2
  have c1 : ∀ μ ∈ prime_quotient_substitution_relations D μ₀, ∀ μ' ∈ prime_quotient_substitution_relations D μ₀, e.σ μ' ∈ PeriodDomainRepresentation.mem_of_iterate_smul_relation M {e.σ μ} ↔ ∃ γ ∈ map_111 e M, μ' = minpoly_eq_of_monic_irreducible ℂ (inv_height_bound_iff_mul_mem γ) *ᵥ μ := fun μ m μ' m' => by
    constructor
    · rintro ⟨β, s, δ, t, _, rfl, w⟩
      obtain ⟨u, i, R⟩ := d μ m μ' m' β s δ t w
      obtain ⟨u', i', R'⟩ := d μ' m' μ m _ (inv_mem s) _ (inv_mem t) (Prod.ext (by
        have q := fun β s => ((a.l.group_field_condition g r).2.2.1 β (p s)).1
        simp only [w, (a.G.f.matrix_nondegenerate _).1]
        rw [← ((a.l.analytic_matrix_condition_20 g r _ (derivation_tower_empty_tail e m).1.1).2.2.2 _ (q _ s)).2.2 _ (q _ (inv_mem s)), (germ_inverse_identities β).2, ((a.G.f.matrix_nondegenerate _).2.2.1 _).1])
        (by simp only [w, arithmeticAction_1]; rw [mulVec_mulVec, (lift_mul_inv_and_inv_mul δ).2, one_mulVec]))
      have := R.mul R'
      rw [(germ_inverse_identities β).1, (matrix_mul_inv_and_inv_mul δ).1] at this
      obtain ⟨γ, rfl⟩ := exists_integral_transform_lift i i' this.tendsto_of_flat_valuation_transfer
      have v := R.eventually_analytic_orbit_relation a (p s) ((lv M δ).1 t).1 m
      exact ⟨γ, ⟨β, s, δ, t, R⟩, specialization_injective_on_relations e m' v.1 (w.trans v.2)⟩
    · rintro ⟨γ, ⟨β, s, δ, t, R⟩, rfl⟩
      exact ⟨β, s, δ, t, _, rfl, (R.eventually_analytic_orbit_relation a (p s) ((lv M δ).1 t).1 m).2.symm⟩
  refine (fun reindex_sigma_of_admissible : ArithmeticAlgebra.sta_100 D μ₀ (map_111 e M) _ => ⟨⟨⟨reindex_sigma_of_admissible.1, reindex_sigma_of_admissible.2.elim fun T h => ⟨T, T.finite_toSet, h.2⟩⟩, fun γ h => h,
    fun μ m μ' m' => ⟨(c1 μ m μ' m').trans (exists_congr fun γ => and_congr_right fun _ => ?_), ?_, ?_⟩⟩, reindex_sigma_of_admissible⟩)
    ⟨fun γ ⟨β, s, δ, t, R⟩ => R.algebraic_adjoin_of_dimension_gap a (p s) ((lv M δ).1 t).1 (p (inv_mem s)) ((lv M _).1 (inv_mem t)).1, ?_⟩
  · have := NeZero.of_pos hN
    have := NeZero.of_pos hM
    obtain ⟨T, f, h⟩ := exists_finite_translate_cover (Q := fun γ => ∃ (β : GermExpressionBound (g + r)) (δ : matrix_transformation_group B.D.n), laurent_series_compatible β ∧ finite_scale_index.real_matrix_condition B.D.L B.D.y₀ δ ∧
      Bou_100 e (exists_derivation_over_algebraic_extension β.1) (inv_height_bound_iff_mul_mem δ) (inv_height_bound_iff_mul_mem γ)) (fun γ _ => exists_congruent_lift_of_small_coordinates (ZMod N) γ) fun γ i γ' i' h => l _ (real_condition_inv_mul i i') (by simpa using real_condition_inv_mul i' i) (germ_bound_of_coordinate_lifts h)
    choose β δ p1 p2 projection_eq_of_bracket_eq_zero using fun (γ : matrix_transformation_group n) (h : ∃ (β : GermExpressionBound (g + r)) (δ : matrix_transformation_group B.D.n), laurent_series_compatible β ∧ finite_scale_index.real_matrix_condition B.D.L B.D.y₀ δ ∧
      Bou_100 e (exists_derivation_over_algebraic_extension β.1) (inv_height_bound_iff_mul_mem δ) (inv_height_bound_iff_mul_mem γ)) => h
    choose t t1 _ t2 using hS
    have o := fun γ h => (lv 1 _).2 ⟨p2 γ h, fun _ _ => one_dvd _⟩
    obtain ⟨T', f', h'⟩ := exists_finite_translate_cover (Q := (· ∈ map_111 e M)) (fun γ h => ((⟨_, t1 _ (p1 γ h)⟩ : S), exists_congruent_lift_of_small_coordinates (ZMod M) (δ γ h))) fun γ i γ' i' h =>
      ⟨(β γ i)⁻¹ * β γ' i', by
        have := mul_mem (inv_mem (t2 _ (p1 γ i))) (t2 _ (p1 γ' i'))
        rwa [show t _ (p1 γ i) = t _ (p1 γ' i') from congrArg (·.1.1) h, _root_.mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this,
      _, (lv M _).2 ⟨((lv 1 _).1 (mul_mem (inv_mem (o γ i)) (o γ' i'))).1, germ_bound_of_coordinate_lifts (congrArg Prod.snd h)⟩, by
        rw [germ_map_mul_1, show inv_height_bound_iff_mul_mem _ = _ from lift_mul_eq_lift_add _ _, show inv_height_bound_iff_mul_mem _ = _ from lift_mul_eq_lift_add _ _]
        exact ((projection_eq_of_bracket_eq_zero γ i).exi_104 (germ_inverse_identities _).2 (matrix_mul_inv_and_inv_mul _).2 (matrix_mul_inv_and_inv_mul _).1).mul (projection_eq_of_bracket_eq_zero γ' i')⟩
    rw [Nat.card_prod, card_square_matrices_zmod, Nat.card_eq_finsetCard] at f'
    refine ⟨T.image₂ (· * ·) T', (Finset.card_image₂_le _ _ _).trans (Nat.mul_le_mul (f.trans ((card_square_matrices_zmod _ _).trans_le (by gcongr))) f'),
      fun γ i => ?_⟩
    obtain ⟨u, m, k⟩ := h γ i
    obtain ⟨v, m', k'⟩ := h' _ k
    exact ⟨_, Finset.mem_image₂_of_mem m m', by rwa [_root_.mul_inv_rev, mul_assoc]⟩
  · rw [cast_group_matrix_eq]
    refine ⟨fun h => ⟨0, zero_mem _, by rwa [ad_zero_2, add_zero, mul_one]⟩, fun ⟨s, o, h⟩ => ?_⟩
    rwa [show s = 0 from (Submodule.span_le (p := ⊥)).2 (by rintro _ ⟨_, rfl, rfl⟩; exact funext fun _ => Rat.cast_zero) o,
      ad_zero_2, add_zero, mul_one] at h
  · rintro ⟨β, s, δ, t, z, w, k⟩
    obtain ⟨v, o, m1, rfl⟩ := (exists_translated_relation e a m).1 w
    obtain ⟨γ, i, h⟩ := (c1 _ m1 _ m').1 ⟨β, s, δ, t, _, rfl, k⟩
    exact ⟨γ, i, v, o, by rwa [← mulVec_mulVec, adjoint_shift_eq_add e a m h₀ (exists_germ_power_bound o), ← cast_group_matrix_eq]⟩
  · rintro ⟨γ, i, v, o, h⟩
    rw [← mulVec_mulVec, adjoint_shift_eq_add e a m h₀ (exists_germ_power_bound o), ← cast_group_matrix_eq] at h
    obtain ⟨β, s, δ, t, R⟩ := inv_mem i
    have m1 := (R.eventually_analytic_orbit_relation a (p s) ((lv M δ).1 t).1 m').1
    rw [h, mulVec_mulVec, ← map_rational_matrix_mul_1, (matrix_mul_inv_and_inv_mul γ).2, matrix_invariant_one, one_mulVec] at m1
    obtain ⟨β, s, δ, t, _, rfl, k⟩ := (c1 _ m1 _ m').2 ⟨γ, i, h⟩
    exact ⟨β, s, δ, t, _, (exists_translated_relation e a m).2 ⟨v, o, m1, rfl⟩, k⟩
end ArithmeticMatrix.ProjectiveVarieties_1.N
namespace ArithmeticAlgebra.ModularPolynomial
open Matrix finite_scale_index ArithmeticMatrix ArithmeticMatrix.ProjectiveVarieties_1 ArithmeticMatrix.ProjectiveVarieties_1.N
open PolynomialMethods (GradedFractionGenerators IteratedIdealBounds)
open SiegelGeometry (power_series_order_ideal)
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E Le)
def analytic_parameter_condition_3 : Prop := ∀ g r M, 0 < M → 2 ∣ M → ∃ G : Finset (SiegelGeometry.GermExpressionBound (g + r)),
  G.card ≤ (Fintype.card (SiegelGeometry.FiniteRelationWitnesses g M)).factorial * (4 * M) ^ Fintype.card (is_admissible_matrix.is_admissible_complex_matrix g r M) ∧
    ∀ γ, is_admissible_matrix.laurent_series_compatible γ → ∃ γ' ∈ G, is_admissible_matrix.laurent_series_compatible γ' ∧ γ'⁻¹ * γ ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M
theorem polynomial_bound_of_iterated_ideal (arithmetic_valuation_condition_holds : PolynomialMethods.K.arithmetic_valuation_condition) {a b : Type} {A : Matrix a b ℚ} {R : ℕ} (h : IteratedIdealBounds R A) (ν : ℕ) : N.PolynomialExpressionBound ν (E 1 R) A := fun i j => by
  obtain ⟨P, p0, p1, p2, projection_eq_of_bracket_eq_zero⟩ := h i j
  have := (arithmetic_valuation_condition_holds R (A i j) ⟨P, p0, p1, p2, by
    rw [show ((A i j : ℚ) : ℂ) = (Rat.castHom ℂ).toIntAlgHom (A i j) from rfl, Polynomial.aeval_algHom_apply, projection_eq_of_bracket_eq_zero, map_zero]⟩).2.2.2.2.2.2 _ rfl
  exact PolynomialMethods.B.log_height_monomials_le_1 ⟨by have := this.2; rw [Int.abs_eq_natAbs] at this; exact_mod_cast this, this.1⟩ (PolynomialMatrix_4.exists_alg_hom_of_relations ν (PolynomialMatrix_4.le_expansion 1 R))
theorem integrality_of_factorial_dvd (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (arithmetic_valuation_condition_holds : PolynomialMethods.K.arithmetic_valuation_condition) (go : is_admissible_matrix.arithmetic_level_condition 9) (cos : analytic_parameter_condition_3) : affine_embedding_principle fun _ D μ₀ _ _ _ _ e => ∀ R, matrix_transform_bound e R → ∀ M, 0 < M →
    (E 20 R).factorial ∣ M → e.matrix_subgroup_level_condition M (map_111 e M) ∧ sta_100 D μ₀ (map_111 e M) (E 25 (R + M)) := by
  rintro n D μ₀ h₀ g r B 𝔲 e R ⟨⟨nR, nat_matrix_to_real, h_loc_24325, -⟩, directional_data_of_sequence, ⟨⟨b, ⟨h_arg_14474, h_loc_2775⟩, -⟩, -⟩, sα, h_loc_11158, -⟩ M hM exists_monic_division_degree_bound
  replace b : ContainsSpecialLinear_1 R := b
  have := Fact.mk (b.E 1)
  have g1 : g ≤ R := le_self_add.trans directional_data_of_sequence
  have r1 : r ≤ R := le_add_self.trans directional_data_of_sequence
  have cd : ∀ (a : Type) [Fintype a], Fintype.card a ≤ (R + R) * (R + R) + R → ConvexCoordinateChart (E 1 R) a := fun a _ h =>
    ⟨h.trans (PolynomialMatrix_4.valuation_comparison_of_relations b (.add (.mul (.add (.measure_singleton_eq_zero le_rfl) (.measure_singleton_eq_zero le_rfl)) (.add (.measure_singleton_eq_zero le_rfl) (.measure_singleton_eq_zero le_rfl))) (.measure_singleton_eq_zero le_rfl)))⟩
  have maximal_valuation_difference : R + R ≤ (R + R) * (R + R) := Nat.le_mul_self _
  have := cd (Fin n) (by rw [Fintype.card_fin]; omega)
  have := cd (Fin B.D.n) (by rw [Fintype.card_fin]; omega)
  have := cd (Fin r) (by rw [Fintype.card_fin]; omega)
  have := cd (power_series_order_ideal g) (by rw [Fintype.card_sum, Fintype.card_fin]; omega)
  have := cd (power_series_order_ideal (g + r)) (by rw [Fintype.card_sum, Fintype.card_fin]; omega)
  have := cd (Fin r × Fin n) (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact le_add_right (Nat.mul_le_mul (by omega) (by omega)))
  have := cd (power_series_order_ideal g × power_series_order_ideal g ⊕ Fin B.D.n) (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; gcongr)
  have := cd (power_series_order_ideal (g + r) × power_series_order_ideal (g + r) ⊕ Fin B.D.n) (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; exact Nat.add_le_add (Nat.mul_le_mul (by omega) (by omega)) h_arg_14474)
  have sum_imaginary_smul_eq : ∀ {m} {L : IntegralLieBracket m}, (∀ i j k, |L.c i j k| ≤ R) → ∀ i, N.PolynomialExpressionBound 0 (E 1 R) ((L.c i).map (Int.cast : ℤ → ℚ)) := fun h i j k =>
    PolynomialMethods.B.log_height_monomials_le_1 (PolynomialMethods.B.height_le_of_embedding_bounds (h i j k) (lt_of_lt_of_le (by norm_num) b)) (PolynomialMatrix_4.le_expansion 1 R)
  rw [← PolynomialMatrix_4.exp_iterate_add 19 1] at exists_monic_division_degree_bound
  obtain ⟨c, 𝒯, G⟩ := go g M ⟨hM, (Nat.factorial_dvd_factorial (PolynomialMatrix_4.up (PolynomialMatrix_4.bound_mono_right 9 (PolynomialMatrix_4.valuation_comparison_of_relations b (.add (.measure_singleton_eq_zero g1) .exists_exponential_counting_parameters))))).trans exists_monic_division_degree_bound⟩
  obtain ⟨S, cS, hS⟩ := cos g r M hM ((Nat.dvd_factorial two_pos effective_bound_of_prime_power_window).trans exists_monic_division_degree_bound)
  obtain ⟨h, i, T, eq_zero_of_forall_lie_eq_zero, hT⟩ := analytic_criterion_of_iterated_ratio (e := e) ⟨fun i => polynomial_bound_of_iterated_ideal arithmetic_valuation_condition_holds (h_loc_11158 i), polynomial_bound_of_iterated_ideal arithmetic_valuation_condition_holds sα, fun ν i _ => PolynomialMethods.B.log_height_monomials_le_1 (h_loc_24325 i) (PolynomialMatrix_4.exists_alg_hom_of_relations ν (PolynomialMatrix_4.le_expansion 1 R)),
    sum_imaginary_smul_eq nat_matrix_to_real, fun i j => by
      convert ((sum_imaginary_smul_eq h_loc_2775 i).mul (sum_imaginary_smul_eq h_loc_2775 j)).fraction_field_evaluation using 1
      simp [scaled_mul_mem_filtration, trace, mul_apply]⟩ a h₀ x hM G exists_monic_division_degree_bound hS
  refine ⟨h, i, T, eq_zero_of_forall_lie_eq_zero.trans ?_, hT⟩
  have k : Fintype.card (is_admissible_matrix.is_admissible_complex_matrix g r M) ≤ (r * r + 1) * M ^ (g + g) := by
    rw [Fintype.card_prod, Fintype.card_option, Fintype.card_fun]
    simp only [Fintype.card_sum, Fintype.card_fin]
    gcongr
    exact (Fintype.card_subtype_le _).trans (by simp)
  replace cS := cS.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) k))
  rw [Fintype.card_fun, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at cS
  have u : ∀ {y j}, y ≤ R → Le j (E 24 (R + M)) y := fun h => .measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ (le_add_right h))
  have m : ∀ {j}, Le j (E 24 (R + M)) M := .measure_singleton_eq_zero (PolynomialMatrix_4.exists_alg_hom_of_relations _ le_add_self)
  rw [PolynomialMatrix_4.exp_iterate_add]
  exact PolynomialMatrix_4.con_101 (b.mono le_self_add) (.mul (.pow (.pow (.measure_singleton_eq_zero (PolynomialMatrix_4.bound_mono_right _ le_self_add)) (u nR)) (u nR)) (.mul (.hei_100 cS
    (.mul (.norm_group_error_le (.pow m (.add (u g1) (u g1)))) (.pow (.mul .exists_exponential_counting_parameters m) (.mul (.add (.mul (u r1) (u r1)) .exists_exponential_counting_parameters) (.pow m (.add (u g1) (u g1)))))))
    (.pow (.pow m (u h_arg_14474)) (u h_arg_14474))))
theorem number_field_bound_of_graded_generators (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (arithmetic_valuation_condition_holds : PolynomialMethods.K.arithmetic_valuation_condition) (go : is_admissible_matrix.arithmetic_level_condition 9) (cos : analytic_parameter_condition_3) (F : ℕ → ℕ) (f : GradedFractionGenerators F) : exists_level_subgroup_with_monomial_index F :=
  fun n D μ₀ h₀ g r B 𝔲 e R s M hM exists_monic_division_degree_bound =>
  have b := s.2.2.1.1.1
  let ⟨h, i, T, c, t⟩ := integrality_of_factorial_dvd a x arithmetic_valuation_condition_holds go cos n D μ₀ h₀ g r B 𝔲 e R s M hM ((Nat.factorial_dvd_factorial (special_linear_of_iterate (m := 0) f b le_rfl)).trans exists_monic_division_degree_bound)
  ⟨_, h, i, T, c.trans (special_linear_of_iterate (m := 0) f (le_add_right b) le_rfl), t⟩
end ArithmeticAlgebra.ModularPolynomial
