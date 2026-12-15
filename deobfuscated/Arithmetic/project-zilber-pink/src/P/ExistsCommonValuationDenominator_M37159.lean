import P.EquivariantDomainMap_M94474
import P.ExistsAlgEquivOfFixedValues_M51786
import P.LinearFactorPowDvdOfWeightGap_M69060

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring.DominatesAckermann
open Matrix Complex Filter Topology finite_scale_index.L
open integral_matrix_polynomial_bound (ValuativeRankOneBounds Frame)

theorem factorial_mem_prime_of_log_norm_bound {F : Type} [Field F] {n : ℕ} {p : transform_compatible n F} (h : p * p = p) :
    ∃ (A : Matrix (Fin p.rank) (Fin n) F) (B : Matrix (Fin n) (Fin p.rank) F), A * B = 1 ∧ B * A = p := by
  let V := LinearMap.range p.mulVecLin
  let b : Module.Basis (Fin p.rank) F V := Module.finBasis F V
  refine ⟨LinearMap.toMatrix (Pi.basisFun F _) b p.mulVecLin.rangeRestrict,
    LinearMap.toMatrix b (Pi.basisFun F _) V.subtype, ?_, ?_⟩
  · rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id b]
    congr 1
    refine LinearMap.ext fun ⟨_, x, rfl⟩ => Subtype.ext ?_
    show p *ᵥ p *ᵥ x = p *ᵥ x
    rw [mulVec_mulVec, h]
  · rw [← LinearMap.toMatrix_comp]; ext i j; simp
theorem torsion_orbit_uniform_bound {F : Type} [Field F] {n : ℕ} {p : transform_compatible n F} (h : p * p = p) : p.trace = p.rank := by
  obtain ⟨A, B, a, b⟩ := factorial_mem_prime_of_log_norm_bound h
  exact (congrArg trace b).symm.trans (by rw [trace_mul_comm, a]; simp)
variable {D : IsHypersurfacePresentation}
theorem ad_kernel_stable (x : complex_coordinate_condition D.n ℂ) : (ad D.L ℂ x)ᵀ * scaled_mul_mem_filtration D.L ℂ = -(scaled_mul_mem_filtration D.L ℂ * ad D.L ℂ x) := exists_endomorphism_of_transcendence_basis fun u v => by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ad_skew_adjoint, neg_mulVec, dotProduct_neg, mulVec_mulVec]
theorem separable_extension_valuation_aux (x : complex_coordinate_condition D.n ℂ) : (ad D.L ℂ x).trace = 0 := by
  have u := (killing_det_ne_zero (R := ℂ) D.mem).isUnit
  have := congrArg (fun M => trace (M * (scaled_mul_mem_filtration D.L ℂ)⁻¹)) (ad_kernel_stable x)
  simp only [mul_nonsing_inv_cancel_right _ _ u, trace_transpose, neg_mul, trace_neg] at this
  rw [trace_mul_comm, nonsing_inv_mul_cancel_left _ _ u] at this
  linear_combination this / 2
theorem base_rank_eq_trace (D : IsHypersurfacePresentation) : (D.exi_101 D.y₀).rank = mollify_support_and_fderiv D.L D.y₀ ∧ (D.pm D.y₀).trace = (D.exi_101 D.y₀).rank := by
  have t := torsion_orbit_uniform_bound (holds_after_finite_extension.NaturalScalarFamilyCondition.annihilator_idempotent (D := D) D.mem)
  have z : (D.complex_structure_intertwine D.y₀).trace = 0 := separable_extension_valuation_aux _
  have c := D.mem.1
  have q : -ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀ = ad D.L ℝ D.y₀ := by rw [neg_mul, neg_mul, ← pow_three', c, neg_neg]
  have r : (-ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀).rank = (ad D.L ℝ D.y₀).rank :=
    (rank_mul_le_right _ _).antisymm ((congrArg rank q).ge.trans (rank_mul_le_left _ _))
  have s := torsion_orbit_uniform_bound (p := -ad D.L ℝ D.y₀ * ad D.L ℝ D.y₀) (by rw [← mul_assoc, mul_neg, q])
  have s' : (D.complex_structure_intertwine D.y₀ ^ 2).trace = -((ad D.L ℝ D.y₀).rank : ℂ) := by
    rw [r, neg_mul, trace_neg, neg_eq_iff_eq_neg] at s
    rw [IsHypersurfacePresentation.complex_structure_intertwine, holds_after_finite_extension.NaturalScalarFamilyCondition.ad_of_real, ← map_pow, sq, ← ofReal_natCast, ← ofReal_neg, ← s]
    simp [trace, Matrix.mul_apply]
  have p : (D.exi_101 D.y₀).trace = 2⁻¹ * ((ad D.L ℝ D.y₀).rank : ℂ) := by
    rw [IsHypersurfacePresentation.exi_101, trace_neg, trace_smul, trace_add, trace_smul, z, s']; simp
  refine ⟨?_, by rw [← t, p, IsHypersurfacePresentation.pm, trace_smul, trace_sub, trace_smul, z, s']; simp⟩
  have : ((ad D.L ℝ D.y₀).rank : ℂ) = (2 * (D.exi_101 D.y₀).rank : ℕ) := by push_cast; rw [← t, p]; ring
  rw [mollify_support_and_fderiv, Nat.cast_injective this]; omega
theorem exists_common_valuation_denominator {e : transform_compatible D.n ℝ} (contract_wedge : analytic_matrix_data.admissible_transform D e) (v : complex_coordinate_condition D.n ℂ) (h : ad D.L ℂ v * D.complex_structure_intertwine D.y₀ = 0) : e.map ofReal *ᵥ v = 0 := by
  have c := ad_cube_eq_neg D.mem
  refine analytic_matrix_data.MatrixNorms.eval_eq_zero_of_mapped_theta_vanishing contract_wedge analytic_matrix_data.MatrixNorms.base_point_mem_1 one_ne_zero (W := {v | ad D.L ℂ v * ad D.L ℂ (block_mem_lie_algebra_iff D.y₀) = 0}) (fun Z w m => ?_) (fun w m => ?_) v h
  · have m : ad D.L ℂ w * ad D.L ℂ (block_mem_lie_algebra_iff D.y₀) = 0 := m
    have k : ad D.L ℂ (block_mem_lie_algebra_iff D.y₀) *ᵥ (block_mem_lie_algebra_iff Z + ad D.L ℂ (block_mem_lie_algebra_iff D.y₀) *ᵥ ad D.L ℂ (block_mem_lie_algebra_iff D.y₀) *ᵥ block_mem_lie_algebra_iff Z) = 0 := by
      rw [mulVec_add, holds_after_finite_extension.NaturalScalarFamilyCondition.mem_of_coordinate_extension D.mem, add_neg_cancel]
    have e : ad D.L ℂ (block_mem_lie_algebra_iff Z) *ᵥ w = ad D.L ℂ (block_mem_lie_algebra_iff Z + ad D.L ℂ (block_mem_lie_algebra_iff D.y₀) *ᵥ ad D.L ℂ (block_mem_lie_algebra_iff D.y₀) *ᵥ block_mem_lie_algebra_iff Z) *ᵥ w := by
      rw [ad_add_3, add_mulVec, ad_mul_vec_eq_neg_swap (_ *ᵥ _) w, mulVec_mulVec, m]; simp
    replace k := congrArg (ad D.L ℂ) k
    rw [ad_mul_vec_eq_commutator, ad_zero_2, sub_eq_zero] at k
    show _ * _ = 0
    rw [e, ad_mul_vec_eq_commutator, sub_mul, mul_assoc, m, mul_assoc, ← k, ← mul_assoc, m]; simp
  · have m : ad D.L ℂ w * ad D.L ℂ (block_mem_lie_algebra_iff D.y₀) = 0 := m
    have m' : ad D.L ℂ (block_mem_lie_algebra_iff D.y₀) * ad D.L ℂ w = 0 := by
      have := congrArg (·ᵀ * scaled_mul_mem_filtration D.L ℂ) m
      simp only [transpose_mul, mul_assoc, ad_kernel_stable, mul_neg, transpose_zero, zero_mul] at this
      rw [← mul_assoc, ad_kernel_stable, neg_mul, neg_neg, mul_assoc] at this
      exact ((isUnit_iff_isUnit_det _).2 (killing_det_ne_zero (R := ℂ) D.mem).isUnit).mul_right_eq_zero.1 this
    have : ad D.L ℂ (block_mem_lie_algebra_iff D.y₀) *ᵥ w = 0 := eq_zero_of_ad_eq_zero D.mem (by rw [ad_mul_vec_eq_commutator, m, m', sub_zero])
    simp [this]

theorem exists_quartic_duplication_matrix (s0 : dot_product_vanishing_of_local_star) (sq : analytic_differential_condition_21) {N : ℕ} {A : Matrix (Fin N) (Fin D.n) ℂ} {B : Matrix (Fin D.n) (Fin N) ℂ} (norm_bound_operator_action : A * B = 1)
    (l : ∀ x, B * A * ad D.L ℂ x = ad D.L ℂ ((B * A) *ᵥ x) ∧ ad D.L ℂ x * (B * A) = ad D.L ℂ ((B * A) *ᵥ x))
    (kl : (B * A)ᵀ * scaled_mul_mem_filtration D.L ℂ = scaled_mul_mem_filtration D.L ℂ * (B * A)) (dot_product_ad_eq : ∀ x, is_admissible_complex_vector D x ↔ (B * A) *ᵥ x = 0)
    (id : ∀ v, ad D.L ℂ v * D.complex_structure_intertwine D.y₀ = 0 → (B * A) *ᵥ v = 0) (specialize_coefficients : (B * A) *ᵥ block_mem_lie_algebra_iff D.y₀ = block_mem_lie_algebra_iff D.y₀) :
    ∃ (s : ValuativeRankOneBounds) (l : ℕ) (H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis s.N l), ∃ ν 𝒬 E₀, HomogeneousMonomialCircuit s H ν 𝒬 ∧ ProductCoordinateModel D s E₀ := by
  let c : Fin N → transform_compatible N ℂ := fun i => A * ad D.L ℂ (B *ᵥ Pi.single i 1) * B
  have ae : A * (B * A) = A := by rw [← Matrix.mul_assoc, norm_bound_operator_action, Matrix.one_mul]
  have antilinear_part_eq : B * A * B = B := by rw [Matrix.mul_assoc, norm_bound_operator_action, Matrix.mul_one]
  have hc : ∀ x, matrix_relation_combine c x = A * ad D.L ℂ (B *ᵥ x) * B := fun x => by
    have : B *ᵥ x = ∑ i, x i • B *ᵥ Pi.single i 1 := by
      ext j; simp [mulVec, dotProduct, mul_comm, Finset.sum_apply]
    rw [this, ad_sum_1, Matrix.mul_sum, Matrix.sum_mul]; simp only [ad_smul_of_comm_ring, Matrix.mul_smul, Matrix.smul_mul]; rfl
  have shifted_commutator_sandwich_eq_zero : ∀ x, A * ad D.L ℂ x * B * A = A * ad D.L ℂ x := fun x => by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, (l x).2, ← (l x).1, ← Matrix.mul_assoc, ae]
  have mul_106 : ∀ x, matrix_relation_combine c (A *ᵥ x) = A * ad D.L ℂ x * B := fun x => by rw [hc, mulVec_mulVec, ← (l x).1, ← Matrix.mul_assoc, ae]
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ x (M : transform_compatible D.n ℂ), A * ad D.L ℂ x * B * (A * M * B) = A * (ad D.L ℂ x * M) * B := fun x M => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, shifted_commutator_sandwich_eq_zero, Matrix.mul_assoc A]
  have en : ∀ i k j, c i k j = (A *ᵥ ad D.L ℂ (B *ᵥ Pi.single i 1) *ᵥ B *ᵥ Pi.single j 1) k := fun i k j => by
    rw [mulVec_mulVec, mulVec_mulVec, mulVec_single_one]; rfl
  have padic_series_coeff : ad D.L ℂ (-I • block_mem_lie_algebra_iff D.y₀) = -I • D.complex_structure_intertwine D.y₀ := ad_smul_of_comm_ring _ _
  have eventually_one_le_weighted_norm_sq : matrix_relation_combine c (A *ᵥ (-I • block_mem_lie_algebra_iff D.y₀)) ^ 3 = matrix_relation_combine c (A *ᵥ (-I • block_mem_lie_algebra_iff D.y₀)) := by
    rw [mul_106, pow_three, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, ← pow_three, padic_series_coeff, smul_pow, IsHypersurfacePresentation.complex_structure_intertwine, ad_cube_eq_neg D.mem]
    congr 2; rw [smul_neg, ← neg_smul]; congr 1; rw [pow_three]; linear_combination I * I_mul_I
  obtain ⟨r, H, ν, g, st, is_unit_det_of_mem_group, admissible_polynomial_family_estimate, g_of_lefschetz_and_symmetric_operators⟩ := s0 N c (A *ᵥ (-I • block_mem_lie_algebra_iff D.y₀))
    ⟨fun i j k => by rw [en, en, ad_mul_vec_eq_neg_swap, mulVec_neg]; rfl, fun i j => by
      rw [show ∑ k, c i k j • c k = matrix_relation_combine c _ from Finset.sum_congr rfl fun k _ => congrArg (· • c k) (en i k j), mul_106, ad_mul_vec_eq_commutator,
        ad_mul_vec_eq_inclusion_mul_ad_mul_projection, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, Matrix.mul_sub, Matrix.sub_mul]⟩
    (fun d => by
      obtain ⟨x, x0, hx⟩ := exists_mulVec_eq_zero_iff.2 d
      have e : (of fun i j => (c i * c j).trace) = Bᵀ * scaled_mul_mem_filtration D.L ℂ * B := by
        ext i j
        rw [of_apply, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, (l _).2, mulVec_mulVec, antilinear_part_eq, ← dot_killing_mul_vec_eq_trace_2,
          mulVec_mulVec, mulVec_single_one, mulVec_single_one, Matrix.mul_assoc]; rfl
      have := congrArg (Aᵀ *ᵥ ·) hx
      simp only [e, mulVec_mulVec, mulVec_zero] at this
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, kl, Matrix.mul_assoc, antilinear_part_eq, ← mulVec_mulVec] at this
      have := congrArg (A *ᵥ ·) (eq_zero_of_mulVec_eq_zero (killing_det_ne_zero D.mem) this)
      exact x0 (by simpa [norm_bound_operator_action] using this)) eventually_one_le_weighted_norm_sq
    (fun z hz => by
      rw [mul_106, hc, ad_mul_vec_eq_inclusion_mul_ad_mul_projection] at hz
      have := congrArg (B * · * A) hz
      simp only [Matrix.mul_zero, Matrix.zero_mul] at this
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, (l _).1, mulVec_mulVec, antilinear_part_eq, Matrix.mul_assoc, Matrix.mul_assoc,
        (l _).2, mulVec_smul, specialize_coefficients, padic_series_coeff, Matrix.mul_smul, smul_eq_zero_iff_right (neg_ne_zero.2 I_ne_zero)] at this
      have := congrArg (A *ᵥ ·) (id _ this)
      simpa [norm_bound_operator_action, antilinear_part_eq, ae] using this)
  obtain ⟨𝒬, exists_uniform_adjoint_residual_bound⟩ := sq N r H st
  have d3 : ∀ i, -(H.wt i ⬝ᵥ ν) = -1 ∨ -(H.wt i ⬝ᵥ ν) = 0 ∨ -(H.wt i ⬝ᵥ ν) = 1 := fun i => by
    have := congrArg (g * ·) eventually_one_le_weighted_norm_sq
    simp only [pow_three] at this
    rw [← mul_assoc, g_of_lefschetz_and_symmetric_operators, mul_assoc, ← mul_assoc g, g_of_lefschetz_and_symmetric_operators, mul_assoc, g_of_lefschetz_and_symmetric_operators, ← mul_assoc, ← mul_assoc, is_unit_det_of_mem_group.mul_left_inj,
      diagonal_mul_diagonal, diagonal_mul_diagonal] at this
    have := congrFun (diagonal_injective this) i
    generalize -(H.wt i ⬝ᵥ ν) = d at this ⊢
    have e : (d + 1) * d * (d - 1) = 0 := by
      have : d * d * d = d := by exact_mod_cast this
      linear_combination this
    simp only [mul_eq_zero] at e; omega
  let w : Fin N → Fin 3 := fun i => ⟨(1 - H.wt i ⬝ᵥ ν).toNat, by have := d3 i; omega⟩
  have hw : ∀ i, ((w i : ℕ) : ℤ) = 1 - H.wt i ⬝ᵥ ν := fun i => Int.toNat_of_nonneg (by have := d3 i; omega)
  let s : ValuativeRankOneBounds := ⟨N, H.L, w, fun a b c h => by
    have := congrArg (· ⬝ᵥ ν) (H.transfer_invariant_valuation_predicate a b c h)
    simp only [add_dotProduct] at this
    have := hw a; have := hw b; have := hw c; omega, _, (Fintype.equivFin _).symm⟩
  have gi : g * A * (B * g⁻¹) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, norm_bound_operator_action, Matrix.one_mul, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 is_unit_det_of_mem_group)]
  have compatible_lift_of_unit_eval : B * g⁻¹ * (g * A) = B * A := by
    rw [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 is_unit_det_of_mem_group)]
  have transfer_invariant_valuation_predicate : g * A * (-I • D.complex_structure_intertwine D.y₀) = (diagonal fun a => ((w a : ℕ) : ℂ) - 1) * (g * A) := by
    rw [Matrix.mul_assoc, ← padic_series_coeff, ← shifted_commutator_sandwich_eq_zero, ← mul_106, ← Matrix.mul_assoc, g_of_lefschetz_and_symmetric_operators, Matrix.mul_assoc]
    congr 2; funext a
    have := congrArg (Int.cast : ℤ → ℂ) (hw a)
    push_cast at this ⊢
    rw [this]; ring
  have g1 : ∀ a, (g * A) a ᵥ* D.complex_structure_intertwine D.y₀ = (I * (((w a : ℕ) : ℂ) - 1)) • (g * A) a := fun a => funext fun k => by
    have := congrFun (congrFun transfer_invariant_valuation_predicate a) k
    rw [Matrix.mul_smul, diagonal_mul] at this
    have e : -I * ((g * A) a ᵥ* D.complex_structure_intertwine D.y₀) k = _ := this
    rw [Pi.smul_apply, smul_eq_mul]
    linear_combination I * e + ((g * A) a ᵥ* D.complex_structure_intertwine D.y₀) k * I_mul_I
  have g2 : ∀ a, (g * A) a ᵥ* D.exi_101 D.y₀ = (if w a = 2 then (1 : ℂ) else 0) • (g * A) a ∧
      (g * A) a ᵥ* D.pm D.y₀ = (if w a = 0 then (1 : ℂ) else 0) • (g * A) a := fun a => by
    simp only [IsHypersurfacePresentation.exi_101, IsHypersurfacePresentation.pm, Matrix.vecMul_neg, vecMul_smul, vecMul_add, vecMul_sub, pow_two, ← vecMul_vecMul, g1, smul_vecMul, smul_smul,
      ← add_smul, ← sub_smul, ← neg_smul]
    generalize w a = t
    constructor <;> congr 1 <;> fin_cases t <;> simp <;> norm_num
  have complex_linear_part_basis : B * A * D.complex_structure_intertwine D.y₀ = D.complex_structure_intertwine D.y₀ := by rw [IsHypersurfacePresentation.complex_structure_intertwine, (l _).1, specialize_coefficients]
  have m1 : (Fintype.card {a // w a = 0}) = (D.exi_101 D.y₀).rank := by
    have e : g * A * D.pm D.y₀ = (diagonal fun a => if w a = 0 then (1 : ℂ) else 0) * (g * A) := by
      ext a k; rw [diagonal_mul]; exact congrFun (g2 a).2 k
    have := congrArg (fun M => trace (B * g⁻¹ * M)) e
    rw [← Matrix.mul_assoc, compatible_lift_of_unit_eval, trace_mul_comm (B * g⁻¹), Matrix.mul_assoc (diagonal _), gi, Matrix.mul_one, IsHypersurfacePresentation.pm, mul_smul_comm,
      mul_sub, mul_smul_comm, pow_two, ← mul_assoc, complex_linear_part_basis, ← pow_two, ← IsHypersurfacePresentation.pm, (base_rank_eq_trace D).2, trace_diagonal, Finset.sum_boole] at this
    rw [Fintype.card_subtype]; exact_mod_cast this.symm
  refine ⟨s, r, H, ν, 𝒬, g * A, ⟨⟨rfl, st, hw⟩, exists_uniform_adjoint_residual_bound⟩, m1.trans (base_rank_eq_trace D).1, ⟨?_, fun x => ?_, fun x => ?_, ?_, fun a => ⟨fun h => ?_, fun h => ?_⟩⟩, transfer_invariant_valuation_predicate⟩
  · exact (rank_le_height _).antisymm (by simpa [gi] using rank_mul_le_left (g * A) (B * g⁻¹))
  · show g * A * _ = ad H.L ℂ ((g * A) *ᵥ x) * (g * A)
    rw [Matrix.mul_assoc, ← shifted_commutator_sandwich_eq_zero, ← mul_106, ← Matrix.mul_assoc, admissible_polynomial_family_estimate, mulVec_mulVec, Matrix.mul_assoc]
  · refine .trans ⟨fun h => ?_, fun h => ?_⟩ (dot_product_ad_eq x).symm
    · have h : (g * A) *ᵥ x = 0 := h
      rw [← compatible_lift_of_unit_eval, ← mulVec_mulVec, h, mulVec_zero]
    · show (g * A) *ᵥ x = 0
      rw [← ae, ← Matrix.mul_assoc, ← mulVec_mulVec, h, mulVec_zero]
  · have e : B * g⁻¹ * (g * A * D.exi_101 D.y₀) = D.exi_101 D.y₀ := by
      rw [← Matrix.mul_assoc, compatible_lift_of_unit_eval, IsHypersurfacePresentation.exi_101, mul_neg, mul_smul_comm, mul_add, mul_smul_comm, pow_two, ← mul_assoc, complex_linear_part_basis]
    exact ((rank_mul_le_right _ _).antisymm ((congrArg rank e).ge.trans (rank_mul_le_right _ _))).trans m1.symm
  · exact (g2 a).1.trans (by rw [ite_eq_right h, zero_smul])
  · exact (g2 a).2.trans (by rw [ite_eq_left h, one_smul])

theorem exists_weighted_intertwiner (s0 : dot_product_vanishing_of_local_star) (sq : analytic_differential_condition_21) : coefficient_data_finite_prime_condition := fun D => by
  obtain ⟨e, contract_wedge⟩ := analytic_matrix_data.MatrixNorms.ex D
  have E := analytic_matrix_data.MatrixNorms.real_matrix_estimate_1 D e contract_wedge
  have eval_product_coeff_relation : e.map ofReal * e.map ofReal = e.map ofReal := by
    have := congrArg ofRealHom.mapMatrix E.1
    rwa [map_mul] at this
  obtain ⟨A, B, norm_bound_operator_action, bounded_aeval_int⟩ := factorial_mem_prime_of_log_norm_bound eval_product_coeff_relation
  refine exists_quartic_duplication_matrix s0 sq norm_bound_operator_action (by rw [bounded_aeval_int]; exact E.2.1) (by rw [bounded_aeval_int]; exact (analytic_matrix_data.MatrixNorms.block_matrix_complexity_bound contract_wedge).scaled_mul_mem_filtration) (fun x => ?_) (by rw [bounded_aeval_int]; exact exists_common_valuation_denominator contract_wedge)
    (by rw [bounded_aeval_int]; exact analytic_matrix_data.MatrixNorms.map_mul_vec_fixed contract_wedge analytic_matrix_data.MatrixNorms.base_point_mem_1)
  rw [bounded_aeval_int]
  refine ⟨fun h => analytic_matrix_data.MatrixNorms.eval_eq_zero_of_mapped_theta_vanishing contract_wedge analytic_matrix_data.MatrixNorms.base_point_mem_1 (neg_ne_zero.2 I_ne_zero) analytic_matrix_data.MatrixNorms.ad_preserves_vector_locus
    (fun w m => m.self_of_nhdsWithin analytic_matrix_data.MatrixNorms.base_point_mem_1) x (eventually_mem_nhdsWithin.mono fun z m => by
      simp [show ad D.L ℂ (block_mem_lie_algebra_iff z) *ᵥ x = 0 from h z m]), fun h y hy => ?_⟩
  rw [IsHypersurfacePresentation.complex_structure_intertwine, ← analytic_matrix_data.MatrixNorms.map_mul_vec_fixed contract_wedge hy, ← (E.2.1 _).2, ← mulVec_mulVec, h, mulVec_zero]

end finite_scale_index.valuation_matrix_subring.DominatesAckermann
