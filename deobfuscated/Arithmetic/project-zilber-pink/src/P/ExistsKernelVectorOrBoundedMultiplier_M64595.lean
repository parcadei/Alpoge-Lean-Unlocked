import P.ValuationExtensionCondition_M48103
import P.TrdegOfIndependentCoordinatePolynomial_M65852
import P.CoordinateEqZeroOfSingleMemSpan_M10160
import P.AlgebraicAdjoinOfDimensionGap_M23200

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.MatrixOrder_1
open Matrix finite_scale_index finite_scale_index.L finite_scale_index.fib_100 finite_scale_index.lie_matrix_subgroup finite_scale_index.lie_matrix_subgroup.Ab finite_scale_index.fib_100.InvariantSubmodule
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data Isr_100)
open SiegelGeometry.weighted_degree_sequence_condition.G (normalized_inverse_mono normalized_inverse_data_mul_2 normalized_inverse_sub normalized_inverse_transpose exists_pow_bound trace_transpose_mul_pos_1 block_diagonal_adjoint)
open scoped MatrixOrder
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {n : ℕ} {D : IsHypersurfacePresentation}

theorem row_100 (κ : Type) [Fintype κ] : ∃ c : ℕ, ∀ (S : Set (κ → ℤ)) (X : ℝ), 2 ≤ X → (∀ s ∈ S, ∀ k, |(s k : ℝ)| ≤ X) →
    (∀ x : κ → ℚ, (∀ s ∈ S, (fun k => (s k : ℚ)) ⬝ᵥ x = 0) → x = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ X ^ c ∧ ∀ (l : ℤ) (w : κ → ℤ), (∀ s ∈ S, l ∣ s ⬝ᵥ w) → ∀ k, l ∣ m * w k := by
  classical
  obtain ⟨c, hc⟩ := exists_pow_bound (Fintype.card κ).factorial (Fintype.card κ)
  refine ⟨c, fun S X hX b h => ?_⟩
  obtain ⟨f, f1, -, map_ring_bifiltration_exp_mul_exp⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S)
  have t : Submodule.span ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S) = ⊤ := by_contra fun q => by
    obtain ⟨φ, base_change_morphism, h_loc_3617⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 q)
    have e : ∀ y, y ⬝ᵥ (fun i => φ fun j => if i = j then 1 else 0) = φ y := fun y => (φ.pi_apply_eq_sum_univ y).symm
    exact base_change_morphism (LinearMap.ext fun y => by
      rw [← e, h _ fun s m => (e _).trans (h_loc_3617 (Submodule.subset_span ⟨s, m, rfl⟩)), dotProduct_zero]; rfl)
  let e := Fintype.equivFinOfCardEq (show Fintype.card κ = Module.finrank ℚ (Submodule.span ℚ ((fun (s : κ → ℤ) k => (s k : ℚ)) '' S)) by
    rw [t, finrank_top, Module.finrank_fintype_fun_eq_card])
  choose s m q using f1
  let A : Matrix κ κ ℤ := of fun i => s (e i)
  have d : A.det ≠ 0 := fun z => ((isUnit_iff_isUnit_det _).1 ((linearIndependent_rows_iff_isUnit (A := A.map (Int.cast : ℤ → ℚ))).1 (by
    convert map_ring_bifiltration_exp_mul_exp.comp e e.injective using 1
    exact funext fun i => q (e i)))).ne_zero ((Int.cast_det A).symm.trans (by rw [z, Int.cast_zero]))
  refine ⟨A.det.natAbs, Int.natAbs_pos.2 d, ?_, fun l w k i => ?_⟩
  · have := det_le (A := A.map (Int.cast : ℤ → ℝ)) (abv := AbsoluteValue.abs) fun i j => b _ (m (e i)) j
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_det]
    exact (this.trans_eq (nsmul_eq_mul _ _)).trans (hc X hX)
  · have : A.det * w i = (A.adjugate *ᵥ (A *ᵥ w)) i := by rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]; rfl
    exact (show l ∣ A.det * w i from this ▸ Finset.dvd_sum fun j _ => (k _ (m (e j))).mul_left _).trans
      (mul_dvd_mul_right (Int.dvd_natAbs.2 dvd_rfl) _)
theorem trace_mul_eq_dot_product {R : Type} [CommRing R] (x s : transform_compatible n R) :
    (x * s).trace = (fun k : Fin n × Fin n => s k.2 k.1) ⬝ᵥ fun k => x k.1 k.2 := by
  simp [trace, mul_apply, dotProduct, Fintype.sum_prod_type, mul_comm]
theorem commute_of_fixed_weight {R : Type} [CommRing R] (u x : transform_compatible n R) (a b : Fin n) :
    (u * (single a b 1 * x - x * single a b 1)).trace = (x * u - u * x) b a := by
  rw [mul_sub, trace_sub, ← mul_assoc, trace_mul_cycle, ← mul_assoc, ← trace_sub, ← sub_mul, trace_mul_single]
  simp
theorem coordinate_map_mul_vec (a b : transform_compatible n ℤ) : pairing_condition_of_abs_det_le (a * b) = pairing_condition_of_abs_det_le a * pairing_condition_of_abs_det_le b := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem exists_kernel_vector_or_bounded_multiplier (W K : transform_compatible n ℤ) : ∃ c : ℕ, ∀ (τ : Type) (x : τ → transform_compatible n ℤ) (B : ℝ), 2 ≤ B → (∀ i, has_normalized_inverse_data B (x i)) →
    (∀ u : transform_compatible n ℚ, (∀ i, Commute (pairing_condition_of_abs_det_le (x i)) u) → (∀ z, (∀ i, Commute (pairing_condition_of_abs_det_le (x i)) z) → (u * (pairing_condition_of_abs_det_le W * zᵀ * pairing_condition_of_abs_det_le K)).trace = 0) → u = 0) →
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ B ^ c ∧ ∀ (l : ℕ) (w : transform_compatible n ℤ), (∀ z, (∀ i, Commute (pairing_condition_of_abs_det_le (x i)) (pairing_condition_of_abs_det_le z)) → (w * (W * zᵀ * K)).trace = 0) →
      (∀ i, Isr_100 l (x i * w - w * x i)) → ∀ a b, (l : ℤ) ∣ m * w a b := by
  obtain ⟨c, hc⟩ := row_100 (Fin n × Fin n)
  obtain ⟨c₁, H⟩ := MatrixSubmoduleGeometry.Z.map_zeta_ratio_inv_action (Fin n)
  obtain ⟨a, ha⟩ := exists_pow_bound (2 * Fintype.card (Fin n)) 1
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : Fin n × Fin n => max ‖W p.1 p.2‖ ‖K p.1 p.2‖
  obtain ⟨k, hk⟩ := exists_pow_bound (Fintype.card (Fin n) * Fintype.card (Fin n) * C * C) ((a + 2) * c₁)
  refine ⟨(k + a + 1) * c, fun τ x B hB hx nd => ?_⟩
  have evr_100 := one_le_two.trans hB
  let S : Set (transform_compatible n ℤ) := {s | ∃ i a b, s = single a b 1 * x i - x i * single a b 1}
  have s1 : ∀ s ∈ S, has_normalized_inverse_data (B ^ a) s := by
    rintro _ ⟨i, a, b, rfl⟩
    have : has_normalized_inverse_data 1 (single a b (1 : ℤ)) := fun i j => by rw [single_apply]; split_ifs <;> simp
    exact normalized_inverse_mono (normalized_inverse_sub (normalized_inverse_data_mul_2 this (hx i)) (normalized_inverse_data_mul_2 (hx i) this)) (le_trans (le_of_eq (by ring)) (ha B hB))
  have s2 : ∀ u : transform_compatible n ℚ, (∀ s ∈ S, (u * pairing_condition_of_abs_det_le s).trace = 0) ↔ ∀ i, Commute (pairing_condition_of_abs_det_le (x i)) u := fun u => by
    have e : ∀ i a b, (u * pairing_condition_of_abs_det_le (single a b 1 * x i - x i * single a b 1)).trace = (pairing_condition_of_abs_det_le (x i) * u - u * pairing_condition_of_abs_det_le (x i)) b a := fun i a b => by
      rw [← commute_of_fixed_weight, pairing_condition_of_abs_det_le, Matrix.map_sub _ Int.cast_sub, ← pairing_condition_of_abs_det_le, ← pairing_condition_of_abs_det_le, coordinate_map_mul_vec, coordinate_map_mul_vec, show pairing_condition_of_abs_det_le (single a b 1) = single a b 1 from
        Matrix.ext fun i j => by simp [single_apply]]
    exact ⟨fun h i => sub_eq_zero.1 (Matrix.ext fun b a => (e i a b).symm.trans (h _ ⟨i, a, b, rfl⟩)), by
      rintro h _ ⟨i, a, b, rfl⟩
      rw [e, (h i).eq, sub_self, Matrix.zero_apply]⟩
  have cont_diff_at_smul_fderiv_apply := (H (Submodule.span ℚ (pairing_condition_of_abs_det_le '' S)) (B ^ a) (by positivity) (Submodule.span_mono (Set.forall_mem_image.2 fun z hz =>
    ⟨Submodule.subset_span ⟨z, hz, rfl⟩, z, rfl, s1 z hz⟩))).1
  obtain ⟨m, m0, m1, dot_product_singleton_words⟩ := hc ((fun s k => s k.2 k.1) '' (S ∪ {s | ∃ z, (∀ i, Commute (pairing_condition_of_abs_det_le (x i)) (pairing_condition_of_abs_det_le z)) ∧ has_normalized_inverse_data ((B ^ a + 2) ^ c₁) z ∧
      s = W * zᵀ * K})) (B ^ (k + a + 1)) (hB.trans (le_self_pow₀ evr_100 (by omega))) (by
    rintro _ ⟨s, h | ⟨z, -, h, rfl⟩, rfl⟩ p
    · exact (s1 s h _ _).trans (pow_le_pow_right₀ evr_100 (by omega))
    · exact (normalized_inverse_data_mul_2 (normalized_inverse_data_mul_2 (fun i j => (le_max_left _ _).trans (hC (i, j))) (normalized_inverse_transpose (normalized_inverse_mono h (MatrixSubmoduleGeometry.Z.up hB (by positivity) le_rfl _))))
        (fun i j => (le_max_right _ _).trans (hC (i, j))) _ _).trans ((le_trans (le_of_eq (by ring)) (hk B hB)).trans
          (pow_le_pow_right₀ evr_100 (by omega)))) fun u h => by
    have h : ∀ s ∈ _, (of (Function.curry u) * pairing_condition_of_abs_det_le s).trace = 0 := fun s m => (trace_mul_eq_dot_product _ _).trans (h _ ⟨s, m, rfl⟩)
    refine funext fun p => congrFun₂ (nd _ ((s2 _).1 fun s m => h s (.inl m)) fun z hz => ?_) p.1 p.2
    have e : ∀ z : transform_compatible n ℚ, (of (Function.curry u) * (pairing_condition_of_abs_det_le W * zᵀ * pairing_condition_of_abs_det_le K)).trace = ((pairing_condition_of_abs_det_le K * of (Function.curry u) * pairing_condition_of_abs_det_le W)ᵀ * z).trace :=
      fun z => by rw [← trace_transpose (_ * z), transpose_mul, transpose_transpose, trace_mul_comm zᵀ, ← mul_assoc, trace_mul_cycle, mul_assoc,
        mul_assoc, mul_assoc]
    refine (e z).trans (MatrixSubmoduleGeometry.Z.trace_mul_eq_zero_of_mem_span ?_ (cont_diff_at_smul_fderiv_apply fun y hy => MatrixSubmoduleGeometry.Z.trace_mul_eq_zero_of_mem_span (Set.forall_mem_image.2 ((s2 z).2 hz)) hy))
    rintro _ ⟨v, z, rfl, b⟩
    refine (e _).symm.trans (Eq.trans ?_ (h _ (.inr ⟨z, (s2 _).1 fun s m => v _ (Submodule.subset_span ⟨s, m, rfl⟩), b, rfl⟩)))
    rw [coordinate_map_mul_vec, coordinate_map_mul_vec]; rfl
  refine ⟨m, m0, m1.trans_eq (pow_mul _ _ _).symm, fun l w o d a b => dot_product_singleton_words l (fun k => w k.1 k.2) ?_ (a, b)⟩
  rintro _ ⟨s, ⟨i, a, b, rfl⟩ | ⟨z, h, -, rfl⟩, rfl⟩ <;> rw [← trace_mul_eq_dot_product]
  · exact commute_of_fixed_weight w (x i) a b ▸ d i b a
  · exact o z h ▸ dvd_zero _

section
variable {R : Type} [CommRing R]
variable (D) in
def adjoint_rationality_of_fixed_field (S v : transform_compatible D.n R) : transform_compatible D.n R := ∑ i, ∑ j, S i j • ⁅ad D.L R (Pi.single i 1), ⁅ad D.L R (Pi.single j 1), v⁆⁆
theorem double_adjoint_eq_sum_brackets (P Q v : transform_compatible D.n R) : adjoint_rationality_of_fixed_field D (P * Qᵀ) v = ∑ k, ⁅ad D.L R (Pᵀ k), ⁅ad D.L R (Qᵀ k), v⁆⁆ := by
  have e : ∀ a : complex_coordinate_condition D.n R, ad D.L R a = ∑ i, a i • ad D.L R (Pi.single i 1) := fun a => by
    conv_lhs => rw [pi_eq_sum_univ' a, ad_sum_1]
    simp only [ad_smul_of_comm_ring]
  simp only [adjoint_rationality_of_fixed_field, e (Pᵀ _), e (Qᵀ _), sum_lie, lie_sum, smul_lie, lie_smul, mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul,
    transpose_apply]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_comm.trans ?_
  simp only [mul_comm]
theorem adjoint_smul_apply (c : R) (S v : transform_compatible D.n R) : adjoint_rationality_of_fixed_field D (c • S) v = c • adjoint_rationality_of_fixed_field D S v := by
  simp only [adjoint_rationality_of_fixed_field, Finset.smul_sum, Matrix.smul_apply, smul_eq_mul, mul_smul]
theorem map_adjoint_coordinates {S : Type} [CommRing S] (f : R →+* S) (P v : transform_compatible D.n R) : (adjoint_rationality_of_fixed_field D P v).map f = adjoint_rationality_of_fixed_field D (P.map f) (v.map f) := by
  have e : ∀ (R : Type) [CommRing R] i, ad D.L R (Pi.single i 1) = (D.L.c i).map Int.cast := fun R _ i => by
    rw [ad_eq_structure_matrix, matrix_to_derivation_polynomial, Fintype.linearCombination_apply_single, one_smul]
  ext a b
  simp [adjoint_rationality_of_fixed_field, Ring.lie_def, e, Matrix.sum_apply, mul_apply]
theorem transpose_lift_intertwines_kronecker (g P : transform_compatible n R) (k : Fin n) : (g * P)ᵀ k = g *ᵥ Pᵀ k := rfl
theorem adjoint_transform_equivariant {g g' K : transform_compatible D.n R} (h : SurjectiveParabolicLieEndomorphism D.L g) (e : g * g' = 1) (k : K * scaled_mul_mem_filtration D.L R = 1) (P v : transform_compatible D.n R) :
    adjoint_rationality_of_fixed_field D (g * P * g' * K) (g * v * g') = g * adjoint_rationality_of_fixed_field D (P * K) v * g' := by
  have e' := mul_eq_one_comm.1 e
  have a : g' * K = K * gᵀ := by
    rw [← one_mul (g' * K), ← k, ← h.scaled_mul_mem_filtration e, ← mul_one (K * gᵀ), ← mul_eq_one_comm.1 k]
    simp only [mul_assoc, ← mul_assoc g g', e, one_mul]
  have b : ∀ A B : transform_compatible D.n R, ⁅g * A * g', g * B * g'⁆ = g * ⁅A, B⁆ * g' := fun A B => by
    simp only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, ← mul_assoc g' g, e', one_mul]
  rw [mul_assoc _ g', a, ← mul_assoc, mul_assoc g P, ← mul_one g, double_adjoint_eq_sum_brackets, mul_one, ← mul_one (P * K), ← transpose_one, double_adjoint_eq_sum_brackets,
    transpose_one, mul_one, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by
    rw [transpose_lift_intertwines_kronecker, h.adjoint_matrix_eq e, ← b, ← b, ← h.adjoint_matrix_eq e ((1 : transform_compatible D.n R) i), ← transpose_one, ← transpose_lift_intertwines_kronecker, mul_one]
end
theorem triple_iterate_le_of_ack_bound : (scaled_mul_mem_filtration D.L ℚ)⁻¹ * scaled_mul_mem_filtration D.L ℚ = 1 := nonsing_inv_mul _ (killing_det_ne_zero D.mem).isUnit

theorem valuation_of_polynomial_analyticity (m0 : integer_exponent_data) (com_109 : K) (polynomial_analyticity_of_continuity : polynomial_analyticity_condition_1) : number_field_valuation_condition_12 := by
  rintro D C s v w h ⟨V, N, p, q, t, hp, e⟩ σ u m
  obtain ⟨u', wf, -⟩ := (m0 D (graded_matrix_ring C) σ s s u m).1
  obtain ⟨p', hp', c⟩ := ((com_109 D u u' wf V V (polynomial_analyticity_of_continuity D C σ s u V m t)).2.2.2.2 le_rfl).2 N p N hp ⟨hp.1, fun a => ⟨_, hp.2 a⟩⟩
  have : pairing_condition_of_abs_det_le p' = pairing_condition_of_abs_det_le p := mulVec_injective (funext fun x => sub_eq_zero.1 (inf_coordinate_kernel_le_bot hp ⟨sub_mem ((sub_mul_vec_mem_coordinate_space.1 hp').2 x).1
    ((sub_mul_vec_mem_coordinate_space.1 hp).2 x).1, by
      have := sub_mem ((sub_mul_vec_mem_coordinate_space.1 hp).2 x).2 ((sub_mul_vec_mem_coordinate_space.1 hp').2 x).2
      rwa [sub_mulVec, sub_mulVec, sub_sub_sub_cancel_left] at this⟩))
  have c := (lattice_congruence_iff_reduction_eq wf.c wf.c).1 c
  have k := adjoint_transform_equivariant wf.h wf.i (K := map_mod_principal (scaled_mul_mem_filtration D.L ℚ)⁻¹) (by rw [filtration_map_mod_principal, ← map_mod_principal_mul, triple_iterate_le_of_ack_bound, map_rat_matrix_one]) (map_mod_principal (pairing_condition_of_abs_det_le p)) (map_mod_principal (pairing_condition_of_abs_det_le v))
  rw [c, this, (lattice_congruence_iff_reduction_eq wf.c wf.c).1 (h σ u m), mul_assoc _ _ (rational_matrix_bound_base u'), mul_assoc _ _ (rational_matrix_bound_base u'), wf.i, mul_one, mul_one, ← map_mod_principal_mul,
    ← show map_mod_principal _ = adjoint_rationality_of_fixed_field D (map_mod_principal _) (map_mod_principal _) from map_adjoint_coordinates (algebraMap ℚ period_map_absolute_value_bound) _ _] at k
  rw [lattice_congruence_iff_reduction_eq wf.c wf.c, show pairing_condition_of_abs_det_le w = q • adjoint_rationality_of_fixed_field D _ _ from e, map_smul, mul_smul_comm, smul_mul_assoc]
  conv_rhs => rw [k, mul_assoc, wf.symm.i, mul_one]

theorem bracket_pairing_skew_adjoint {K A A' : transform_compatible n ℝ} (k : IsUnit K.det) (h : Aᵀ * K = -(K * A')) (u v : transform_compatible n ℝ) :
    block_diagonal_adjoint K⁻¹ K ⁅A', u⁆ v = -block_diagonal_adjoint K⁻¹ K u ⁅A, v⁆ := by
  have h' : K⁻¹ * Aᵀ = -(A' * K⁻¹) := by
    rw [← mul_nonsing_inv_cancel_right K Aᵀ k, h, neg_mul, mul_neg, mul_assoc K, nonsing_inv_mul_cancel_left _ _ k]
  have := trace_mul_comm A' (u * K⁻¹ * vᵀ * K)
  rw [← sub_eq_zero, ← trace_sub] at this
  rw [eq_neg_iff_add_eq_zero, SiegelGeometry.weighted_degree_sequence_condition.G.block_diagonal_adjoint_apply_1, SiegelGeometry.weighted_degree_sequence_condition.G.block_diagonal_adjoint_apply_1, ← trace_add, ← this, Ring.lie_def, Ring.lie_def, transpose_sub,
    transpose_mul, transpose_mul]
  congr 1
  linear_combination (norm := noncomm_ring) u * K⁻¹ * vᵀ * h - u * h' * vᵀ * K
section
variable {V : RootCorootAxioms D.n} {y y' : complex_coordinate_condition D.n ℝ} {N : ℕ} {p : transform_compatible D.n ℤ} (hp : D.HomogeneousMetricData V N p) {v z : transform_compatible D.n ℝ}
include hp
theorem ske_100 (h : ∀ a ∈ derivation_residue_set V, DomainScaleBound a a z = 0) : block_diagonal_adjoint (scaled_mul_mem_filtration D.L ℝ)⁻¹ (scaled_mul_mem_filtration D.L ℝ) (adjoint_rationality_of_fixed_field D (etale_solution_span_pow p * (scaled_mul_mem_filtration D.L ℝ)⁻¹) v) z = 0 := by
  rw [← mul_one (etale_solution_span_pow p * _), ← transpose_one, double_adjoint_eq_sum_brackets, map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun k _ => by
    rw [bracket_pairing_skew_adjoint det_is_unit_1 (transpose_ad_mul_eq_neg_mul_ad _), transpose_lift_intertwines_kronecker, show ⁅_, z⁆ = 0 from h _ (analytic_composition_bound hp _), map_zero, neg_zero]
theorem localized_indicator_weight_sub_eq (o : D.lie_subspace_compatible V y) (h : adjoint_rationality_of_fixed_field D (etale_solution_span_pow p * (scaled_mul_mem_filtration D.L ℝ)⁻¹) v = 0) : ∀ a ∈ derivation_residue_set V, DomainScaleBound a a v = 0 := by
  have M := local_approximation_bound.matrix_pos_def_of_mem o.1
  have k := (local_approximation_bound.mem_homogeneous_system o.1).1
  have mu := M.det_pos.ne'.isUnit
  obtain ⟨B, eB⟩ : ∃ B : transform_compatible D.n ℝ, B * Bᵀ = (D.exists_exponential_summability y)⁻¹ := ⟨CFC.sqrt _, (congrArg _ (CFC.sqrt_nonneg _).posSemidef.1).trans
    (CFC.sqrt_mul_sqrt_self _ M.inv.posSemidef.nonneg)⟩
  have c0 : Commute (ad D.L ℝ y) (etale_solution_span_pow p) := sub_eq_zero.1 ((domain_scale_zero_iff_ad_stable hp o y).2 o.2.2)
  have c1 : affine_map_intertwines D.L y * etale_solution_span_pow p = etale_solution_span_pow p * affine_map_intertwines D.L y := (Commute.one_left _).add_left ((c0.pow_left 2).smul_left (2 : ℝ))
  have e : etale_solution_span_pow p * B * (etale_solution_span_pow p * B)ᵀ = (N : ℝ) • (etale_solution_span_pow p * (D.exists_exponential_summability y)⁻¹) := by
    rw [transpose_mul, mul_assoc, ← mul_assoc B, eB, ← mul_nonsing_inv_cancel_right _ (etale_solution_span_pow p)ᵀ mu, show (etale_solution_span_pow p)ᵀ * _ = _ * etale_solution_span_pow p from transpose_mul_form_eq_form_mul hp o,
      mul_assoc (D.exists_exponential_summability y), nonsing_inv_mul_cancel_left _ _ mu, ← mul_assoc, show etale_solution_span_pow p * etale_solution_span_pow p = _ • etale_solution_span_pow p from exists_coordinate_slice_degree_lt_three hp o, smul_mul_assoc]
  have s := double_adjoint_eq_sum_brackets (affine_map_intertwines D.L y * (etale_solution_span_pow p * B)) (etale_solution_span_pow p * B) v
  rw [mul_assoc, e, affine_map_inv_formula o.1, mul_smul_comm, mul_neg, mul_neg, ← mul_assoc, ← mul_assoc, c1, mul_assoc _ _ (affine_map_intertwines D.L y), intertwiner_mul_self k, mul_one,
    smul_neg, ← neg_smul, adjoint_smul_apply, h, smul_zero] at s
  have s := congrArg (block_diagonal_adjoint (D.exists_exponential_summability y)⁻¹ (D.exists_exponential_summability y) · v) s
  have j : ∀ b, (ad D.L ℝ b)ᵀ * D.exists_exponential_summability y = -(D.exists_exponential_summability y * ad D.L ℝ (affine_map_intertwines D.L y *ᵥ b)) := fun b => by
    rw [(parabolic_lie_automorphism_affine k).adjoint_matrix_eq (intertwiner_mul_self k), show D.exists_exponential_summability y = -(scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L y) from rfl, mul_neg, ← mul_assoc, transpose_ad_mul_eq_neg_mul_ad]
    simp only [neg_mul, mul_assoc, ← mul_assoc (affine_map_intertwines D.L y) (affine_map_intertwines D.L y), intertwiner_mul_self k, one_mul]
  simp only [map_zero, LinearMap.zero_apply, map_sum, LinearMap.sum_apply, transpose_lift_intertwines_kronecker (affine_map_intertwines D.L y), bracket_pairing_skew_adjoint mu (j _), Finset.sum_neg_distrib,
    zero_eq_neg] at s
  have t : ∀ i, ⁅ad D.L ℝ ((etale_solution_span_pow p * B)ᵀ i), v⁆ = 0 := fun i => by_contra fun q => (trace_transpose_mul_pos_1 M.inv M q).ne'
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => (eq_or_ne ⁅ad D.L ℝ ((etale_solution_span_pow p * B)ᵀ i), v⁆ 0).elim
      (fun z => by rw [z]; simp) fun z => (trace_transpose_mul_pos_1 M.inv M z).le).1 s i (Finset.mem_univ i))
  intro a m
  have : ((N : ℝ) * N) • a = ∑ i, ((etale_solution_span_pow p * B)ᵀ *ᵥ (D.exists_exponential_summability y *ᵥ a)) i • (etale_solution_span_pow p * B)ᵀ i := by
    rw [mul_smul, ← projection_eq_of_bracket_eq_zero hp o m, ← smul_mulVec, show SiegelGeometry.real_matrix_of_int p = etale_solution_span_pow p from rfl, ← nonsing_inv_mul_cancel_right _ (etale_solution_span_pow p) mu, ← smul_mul_assoc,
      ← e, nonsing_inv_mul_cancel_right _ _ mu, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_eq_sum]
    simp only [op_smul_eq_smul]
  have := congrArg (fun b => ⁅ad D.L ℝ b, v⁆) this
  simp only [ad_sum_1, ad_smul_of_comm_ring, sum_lie, smul_lie, t, smul_zero, Finset.sum_const_zero] at this
  exact (smul_eq_zero.1 this).resolve_left (mul_self_ne_zero.2 (ad_sq_sub_two_i_smul_ad_eq_zero hp).ne')
theorem residue_inf_le (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) {A : RootCorootAxioms D.n} (o : D.lie_subspace_compatible A y) (o' : D.lie_subspace_compatible A y') (t : D.ultrafilter_bounded V y) (le : V ≤ A)
    (h : derivation_residue_set A ⊓ D.pp y ≤ derivation_residue_set V) : derivation_residue_set A ⊓ D.pp y' ≤ derivation_residue_set V := by
  have k := (local_approximation_bound.mem_homogeneous_system o.1).1
  have le' := derivation_residue_set_le_iff.2 le
  have id : V ≤ V ⊓ transcendental_div_of_algebraic_independent D A V := t.2 _ (fun u a w b => ⟨t.1.2.1 u a.1 w b.1, bounded_integral_flat_relation.mem_centralizer_bot_iff.2 fun x c => by
      rw [exists_section_derivative_matrix]
      exact add_mem (t.1.2.1 _ (bounded_integral_flat_relation.mem_centralizer_bot_iff.1 a.2 x c) w b.1) (t.1.2.1 u a.1 _ (bounded_integral_flat_relation.mem_centralizer_bot_iff.1 b.2 x c))⟩) (by
    rintro _ ⟨a, c, rfl⟩
    refine derivation_residue_inf.ge ⟨a, mem_real_span_of_rational_duals.2 fun φ => bounded_integral_flat_relation.mem_centralizer_bot_iff.2 fun x m => ?_⟩
    have dot_product_singleton_words := local_approximation_bound.ad_mul_vec_mem_2 o (o.2.2 x m)
    have z : ad D.L ℝ y *ᵥ (cartier_operator_of_perfect_field x + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x) = 0 := by
      rw [mulVec_add, ad_sq_eq_neg (x := ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x) o.1 ⟨_, rfl⟩, add_neg_cancel]
    rw [← linear_map_comp_rat_mul_vec, ← ad_rat_cast_2, ← add_sub_cancel_right (cartier_operator_of_perfect_field x) (ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x), ad_sub_1, sub_mulVec]
    refine mem_real_span_of_rational_duals.1 (sub_mem (h ⟨lie_sub_of_sub o.2.1 _ (add_mem (rational_cast_mem_real_span m) dot_product_singleton_words) _ (le' a), _, (exists_section_derivative_matrix _ (cartier_operator_of_perfect_field x + ad D.L ℝ y *ᵥ ad D.L ℝ y *ᵥ cartier_operator_of_perfect_field x) c).trans ?_⟩)
      (lie_sub_of_sub t.1.2.1 _ (h ⟨dot_product_singleton_words, _, rfl⟩) _ a)) φ
    rw [z, ad_zero_2, zero_mulVec, zero_add]; rfl)
  obtain ⟨a, a1, a2⟩ := (count_le_succ_height_mul_pi D A y' o').2.2.1
  have integral_field_realization_norm_of_coords : ∀ b ∈ derivation_residue_set V, ad D.L ℝ y' *ᵥ b ∈ derivation_residue_set V := fun b m => by
    have := mem_centralizer_iff_ad_mul_vec_eq_zero.1 a2 b (le' m)
    rw [ad_mul_vec_eq_neg_swap, neg_eq_zero, ad_sub_1, sub_mulVec, sub_eq_zero] at this
    exact this ▸ ad_mem_of_rational_generators (fun x c w d => rational_cast_mem_real_span (bounded_integral_flat_relation.mem_centralizer_bot_iff.1 (id d).2 x c)) a a1 b m
  rintro b ⟨m, q⟩
  obtain ⟨w, hw⟩ : ∃ w, w = ad D.L ℝ y' *ᵥ ((N : ℝ) • ad D.L ℝ y' *ᵥ b - etale_solution_span_pow p *ᵥ ad D.L ℝ y' *ᵥ b) := ⟨_, rfl⟩
  have tez_100 : w ∈ derivation_residue_set A := hw ▸ local_approximation_bound.ad_mul_vec_mem_2 o' (sub_mem (Submodule.smul_mem _ _ (local_approximation_bound.ad_mul_vec_mem_2 o' m)) (le' (analytic_composition_bound hp _)))
  have twm_100 : ad D.L ℝ y *ᵥ w = 0 := faithful_killing_representation t.1 (h ⟨local_approximation_bound.ad_mul_vec_mem_2 o tez_100, _, rfl⟩) fun z c => by
    rw [ad_skew_adjoint, hw, ad_skew_adjoint, sub_dotProduct, smul_dotProduct, show (etale_solution_span_pow p *ᵥ _) ⬝ᵥ _ = _ from ana_101 hp _ (integral_field_realization_norm_of_coords _ (local_approximation_bound.ad_mul_vec_mem_2 t.1 c)),
      smul_eq_mul, sub_self, neg_zero, neg_zero]
  have analytic_tensor_entry : w = 0 := by_contra fun z => by
    have u := (local_approximation_bound.matrix_pos_def_of_mem o.1).dotProduct_mulVec_pos z
    have u' := (local_approximation_bound.matrix_pos_def_of_mem o'.1).dotProduct_mulVec_pos z
    rw [star_trivial, local_approximation_bound.bilinear_form_eq_trace, affine_map_intertwines, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, one_mulVec] at u u'
    rw [twm_100, mulVec_zero, smul_zero, add_zero] at u
    rw [ad_sq_eq_neg o'.1 ⟨_, hw.symm⟩, mulVec_add, mulVec_smul, mulVec_neg, dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul] at u'
    linarith
  rw [analytic_tensor_entry, mulVec_sub, mulVec_smul, ad_sq_eq_neg o'.1 q, eq_comm, sub_eq_zero] at hw
  exact neg_mem_iff.1 (((derivation_residue_set V).smul_mem_iff (ad_sq_sub_two_i_smul_ad_eq_zero hp).ne').1 (hw ▸ integral_field_realization_norm_of_coords _ (analytic_composition_bound hp _)))
end

theorem map_rational_matrix_mul (φ : ℝ →ₗ[ℚ] ℚ) (A : transform_compatible n ℚ) (z : transform_compatible n ℝ) : (exists_positive_trace_ratio A * z).map φ = A * z.map φ :=
  Matrix.ext fun i j => congrFun (linear_map_comp_rat_mul_vec φ A (zᵀ j)) i
theorem map_mul_rational_matrix_1 (φ : ℝ →ₗ[ℚ] ℚ) (A : transform_compatible n ℚ) (z : transform_compatible n ℝ) : (z * exists_positive_trace_ratio A).map φ = z.map φ * A := transpose_injective (by
  rw [← transpose_map, transpose_mul, transpose_mul]
  exact map_rational_matrix_mul φ Aᵀ zᵀ)
theorem representation_cast_eq (A : transform_compatible n ℤ) : exists_positive_trace_ratio (pairing_condition_of_abs_det_le A) = etale_solution_span_pow A := Matrix.ext fun _ _ => Rat.cast_intCast _
variable {τ : Type} {x : τ → transform_compatible D.n ℤ} {y a : complex_coordinate_condition D.n ℝ} {z : transform_compatible D.n ℝ}
theorem commute_map_rational_linear (h : ∀ i, Commute (etale_solution_span_pow (x i)) z) (φ : ℝ →ₗ[ℚ] ℚ) (i : τ) : Commute (pairing_condition_of_abs_det_le (x i)) (z.map φ) := by
  rw [Commute, SemiconjBy, ← map_rational_matrix_mul, ← map_mul_rational_matrix_1, representation_cast_eq, (h i).eq]
theorem commutes_of_sequence_commutes {u : transform_compatible D.n ℚ} (h : ∀ i, Commute (pairing_condition_of_abs_det_le (x i)) u) (i : τ) : Commute (etale_solution_span_pow (x i)) (exists_positive_trace_ratio u) := by
  rw [Commute, SemiconjBy, ← representation_cast_eq, ← matrix_transform_mul_1, ← matrix_transform_mul_1, (h i).eq]
theorem commute_of_mem_real_span (h : ∀ i, Commute (etale_solution_span_pow (x i)) z) : ∀ u ∈ real_span_of_lattice (Set.range x), u * z = z * u := fun u m => sub_eq_zero.1
  (map_span_mem_of_generators (LinearMap.mulRight ℝ z - LinearMap.mulLeft ℝ z) ⊥ (by rintro _ ⟨i, rfl⟩; exact sub_eq_zero.2 (h i).eq) u m)
theorem commute_conjugate {g g' : transform_compatible D.n ℝ} (e : g' * g = 1) (s : ∀ i, g * etale_solution_span_pow (x i) * g' ∈ real_span_of_lattice (Set.range x)) (h : ∀ i, Commute (etale_solution_span_pow (x i)) z) (i : τ) :
    Commute (etale_solution_span_pow (x i)) (g' * z * g) := by
  have := congrArg (g' * · * g) (commute_of_mem_real_span h _ (s i))
  simpa only [Commute, SemiconjBy, mul_assoc, ← mul_assoc g' g, e, one_mul, mul_one] using this
variable (x) in
def auxiliary_quartic_bounds : Submodule ℝ (complex_coordinate_condition D.n ℝ) where
  carrier := {a | ∀ z, (∀ i, Commute (etale_solution_span_pow (x i)) z) → ⁅ad D.L ℝ a, z⁆ = 0}
  zero_mem' z _ := by rw [ad_zero_2, zero_lie]
  add_mem' u v z h := by rw [ad_add_3, add_lie, u z h, v z h, add_zero]
  smul_mem' c _ u z h := by rw [ad_smul_of_comm_ring, smul_lie, u z h, smul_zero]
variable (x) in
def directional_valuation_bounds : RootCorootAxioms D.n := ((auxiliary_quartic_bounds x).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℝ).compLeft _)
theorem mem_derivation_residue_iff : a ∈ derivation_residue_set (directional_valuation_bounds x) ↔ a ∈ auxiliary_quartic_bounds x := ⟨fun h => mul_vec_mem_of_generators.2 (fun _ h => h) h, fun h => mem_real_span_of_rational_duals.2 fun φ z c =>
  Matrix.ext fun i j => (Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun ψ => by
    have e : ad D.L ℚ (φ ∘ a) = (ad D.L ℝ a).map φ := Matrix.ext fun i j => by
      simp [ad, Matrix.sum_apply, mul_comm (a _), ← zsmul_eq_mul, mul_comm (φ _)]
    have := congrArg (·.map φ) (sub_eq_zero.1 (h _ (commutes_of_sequence_commutes (commute_map_rational_linear c ψ))))
    simp only [map_rational_matrix_mul, map_mul_rational_matrix_1, ← e] at this
    change (ad D.L ℝ (cartier_operator_of_perfect_field (φ ∘ a)) * z - z * ad D.L ℝ (cartier_operator_of_perfect_field (φ ∘ a))).map ψ i j = 0
    rw [Matrix.map_sub _ ψ.map_sub, ad_rat_cast_2, map_rational_matrix_mul, map_mul_rational_matrix_1, this, sub_self, Matrix.zero_apply]⟩
theorem ad_mem_quartic_bounds (s : ∀ z, (∀ i, Commute (etale_solution_span_pow (x i)) z) → ∀ i, Commute (etale_solution_span_pow (x i)) ⁅ad D.L ℝ y, z⁆) (h : a ∈ auxiliary_quartic_bounds x) : ad D.L ℝ y *ᵥ a ∈ auxiliary_quartic_bounds x :=
  fun z c => by rw [ad_mul_vec_eq_commutator, ← Ring.lie_def, lie_lie, h z c, h _ (s z c), lie_zero, sub_self]
theorem lie_compatible_of_range (m : y ∈ D.X) (st : Stab (DomainScaleBound y y) (Set.range x)) : D.lie_subspace_compatible (directional_valuation_bounds x) y :=
  ⟨m, fun u h w k => show cartier_operator_of_perfect_field _ ∈ auxiliary_quartic_bounds x from real_ad_rat u w ▸ ad_mem_quartic_bounds (fun z c i => (show ⁅ad D.L ℝ (cartier_operator_of_perfect_field u), z⁆ = 0 from h z c) ▸ Commute.zero_right _) k,
    fun u h => mem_derivation_residue_iff.2 (ad_mem_quartic_bounds (fun z c i => by
      have e := commute_of_mem_real_span c _ (st _ (mem_generated_submodule ⟨i, rfl⟩))
      have f := (c i).eq
      rw [domain_scale_eq_ad_sub] at e
      rw [Commute, SemiconjBy, Ring.lie_def]
      linear_combination (norm := noncomm_ring) -e + ad D.L ℝ y * f - f * ad D.L ℝ y) h)⟩

theorem prime_bound_of_trace_nondegeneracy (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) : finite_place_condition_10 := fun D => by
  obtain ⟨c, hc⟩ := exists_kernel_vector_or_bounded_multiplier (scaled_mul_mem_filtration D.L ℤ).adjugate (scaled_mul_mem_filtration D.L ℤ)
  refine ⟨c, fun U y N v n x B o _ hB hx st => ?_⟩
  have h := lie_compatible_of_range o.1 st
  obtain ⟨V, h1, h2, h3⟩ : ∃ V, D.Sub V ∧ derivation_residue_set (directional_valuation_bounds x) ⊓ D.pp y ≤ derivation_residue_set V ∧ ∀ U', D.Sub U' → derivation_residue_set (directional_valuation_bounds x) ⊓ D.pp y ≤ derivation_residue_set U' → V ≤ U' :=
    ⟨sInf {U' | D.Sub U' ∧ derivation_residue_set (directional_valuation_bounds x) ⊓ D.pp y ≤ derivation_residue_set U'}, sub_closed_under_infimum fun _ => And.left, fun x a => mem_residue_set_sinf.2 fun _ b => b.2 a,
      fun U' a b => sInf_le ⟨a, b⟩⟩
  have h4 := h3 _ h.2.1 inf_le_left
  have t : D.ultrafilter_bounded V y := ⟨⟨h.1, h1, fun x a => h2 ⟨h.2.2 x (h4 a), _, rfl⟩⟩, fun U' a b => h3 U' a ((le_inf h2 inf_le_right).trans b)⟩
  have h5 : ∀ a ∈ derivation_residue_set V, a ∈ auxiliary_quartic_bounds x := fun a m => mem_derivation_residue_iff.1 (derivation_residue_set_le_iff.2 h4 m)
  refine ⟨V, t, fun a m => ⟨h5 a, fun k => h2 ⟨mem_derivation_residue_iff.2 k, m⟩⟩, or_iff_not_imp_left.2 fun nz => ?_⟩
  obtain ⟨N', d⟩ := (count_le_succ_height_mul_pi D V y t.1).1
  obtain ⟨p, hp⟩ := exists_homogeneous_metric_data_1 d
  have δ0 : ((scaled_mul_mem_filtration D.L ℤ).det : ℝ) ≠ 0 := (Int.cast_det _).trans_ne (killing_det_ne_zero (R := ℝ) D.mem)
  have hlo_145 : ∀ u z : transform_compatible D.n ℝ, (u * (etale_solution_span_pow (scaled_mul_mem_filtration D.L ℤ).adjugate * zᵀ * etale_solution_span_pow (scaled_mul_mem_filtration D.L ℤ))).trace =
      (scaled_mul_mem_filtration D.L ℤ).det * block_diagonal_adjoint (scaled_mul_mem_filtration D.L ℝ)⁻¹ (scaled_mul_mem_filtration D.L ℝ) u z := fun u z => by
    rw [← mul_nonsing_inv_cancel_right _ (etale_solution_span_pow (scaled_mul_mem_filtration D.L ℤ).adjugate) det_is_unit_1, show etale_solution_span_pow _ * scaled_mul_mem_filtration D.L ℝ = _ from (homogeneous_eval_mul _ (scaled_mul_mem_filtration D.L ℤ)).symm,
      adjugate_mul, show etale_solution_span_pow (_ • 1) = _ • etale_solution_span_pow 1 from map_zsmul (Int.castRingHom ℝ).mapMatrix _ _, solution_span_one, SiegelGeometry.weighted_degree_sequence_condition.G.block_diagonal_adjoint_apply_1]
    simp only [smul_mul_assoc, mul_smul_comm, trace_smul, one_mul, mul_assoc]
    exact zsmul_eq_mul _ _
  have assemble_modular_levels : exists_positive_trace_ratio (adjoint_rationality_of_fixed_field D (pairing_condition_of_abs_det_le p * (scaled_mul_mem_filtration D.L ℚ)⁻¹) (pairing_condition_of_abs_det_le v)) = adjoint_rationality_of_fixed_field D (etale_solution_span_pow p * (scaled_mul_mem_filtration D.L ℝ)⁻¹) (etale_solution_span_pow v) := by
    rw [inv_eq_left_inv (show exists_positive_trace_ratio (scaled_mul_mem_filtration D.L ℚ)⁻¹ * scaled_mul_mem_filtration D.L ℝ = 1 by
      rw [show scaled_mul_mem_filtration D.L ℝ = exists_positive_trace_ratio (scaled_mul_mem_filtration D.L ℚ) from (representation_cast_eq (scaled_mul_mem_filtration D.L ℤ)).symm, ← matrix_transform_mul_1, triple_iterate_le_of_ack_bound, trace_ratio_one]), ← representation_cast_eq, ← representation_cast_eq, ← matrix_transform_mul_1]
    exact map_adjoint_coordinates (Rat.castHom ℝ) _ _
  obtain ⟨m, m0, m1, dot_product_singleton_words⟩ := hc _ x B hB hx fun u a b => by_contra fun z => by
    have k := intertwiner_mul_self (local_approximation_bound.mem_homogeneous_system o.1).1
    have f := gram_form_eq_quadratic_of_sum (δ := 1) ((nonsing_inv_mul _ det_is_unit_1).trans (one_smul _ _).symm) o.1 (exists_positive_trace_ratio u) (exists_positive_trace_ratio u)
    have q := commute_conjugate k (fun i => sandwich_mem_real_span o.1 st (mem_generated_submodule ⟨i, rfl⟩)) (commutes_of_sequence_commutes a)
    refine mul_ne_zero δ0 (f.trans_ne (mul_pos one_pos (trace_transpose_mul_pos_1 (local_approximation_bound.matrix_pos_def_of_mem o.1).inv (local_approximation_bound.matrix_pos_def_of_mem o.1) fun e =>
      z (Matrix.ext fun i j => Rat.cast_eq_zero.1 (congrFun₂ e i j)))).ne') ((hlo_145 _ _).symm.trans
        ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun ψ => Eq.trans ?_ (b _ (commute_map_rational_linear q ψ))))
    rw [← transpose_map, ← map_rational_matrix_mul, ← map_mul_rational_matrix_1, ← map_rational_matrix_mul, representation_cast_eq, representation_cast_eq]
    exact map_sum ψ _ _
  generalize hC : adjoint_rationality_of_fixed_field D (pairing_condition_of_abs_det_le p * (scaled_mul_mem_filtration D.L ℚ)⁻¹) (pairing_condition_of_abs_det_le v) = C at assemble_modular_levels
  obtain ⟨r, w, e⟩ := coordinate_neighborhood.exists_primitive_residue_multiple fun k : _ × _ => C k.1 k.2
  generalize hs : ∑ b : _ × _, C b.1 b.2 * r b = s at e
  have s0 : s ≠ 0 := fun z => nz (localized_indicator_weight_sub_eq hp t.1 (assemble_modular_levels.symm.trans (Matrix.ext fun i j => Rat.cast_eq_zero.2 (by rw [e (i, j), z, zero_mul]))))
  have weighted_idempotent_presentation : pairing_condition_of_abs_det_le (of (Function.curry w)) = s⁻¹ • C := Matrix.ext fun i j => (eq_inv_mul_iff_mul_eq₀ s0).2 (e (i, j)).symm
  have pr : ∑ b, w b * r b = 1 := Int.cast_injective (α := ℚ) (mul_left_cancel₀ s0 (by
    rw [Int.cast_one, mul_one, Int.cast_sum, Finset.mul_sum]
    exact (Finset.sum_congr rfl fun b _ => by rw [e b, Int.cast_mul, mul_assoc]).trans hs))
  refine ⟨_, m, ⟨V, N', p, s⁻¹, t, hp, weighted_idempotent_presentation.trans (congrArg _ hC.symm)⟩, m0, m1, fun l _ k => Int.natCast_dvd_natCast.1 ?_⟩
  rw [← mul_one (m : ℤ), ← pr, Finset.mul_sum]
  refine Finset.dvd_sum fun b _ => ((dot_product_singleton_words l _ (fun z q => Int.cast_injective (α := ℝ) ?_) (fun i => relative_derivation_commutator (k i)) b.1 b.2).mul_right _).trans
    (mul_assoc _ _ _).dvd
  rw [← trace_real_matrix_of_int, show SiegelGeometry.real_matrix_of_int _ = _ from homogeneous_eval_mul _ _, homogeneous_eval_mul, homogeneous_eval_mul, show etale_solution_span_pow zᵀ = (etale_solution_span_pow z)ᵀ from rfl, hlo_145, ← representation_cast_eq (of _), weighted_idempotent_presentation,
    show exists_positive_trace_ratio (s⁻¹ • C) = ((s⁻¹ : ℚ) : ℝ) • exists_positive_trace_ratio C from Matrix.ext fun i j => Rat.cast_mul _ _, map_smul, LinearMap.smul_apply, assemble_modular_levels,
    ske_100 hp fun a m => h5 a m _ (representation_cast_eq z ▸ commutes_of_sequence_commutes q), smul_zero, mul_zero, Int.cast_zero]

theorem finite_condition_of_arithmetic_action (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) : finite_matrix_extension := fun D y γ m => by
  have g := (((lv D 3).1 γ).1 m).1
  have tt : ∀ V, D.ultrafilter_bounded V y → D.ultrafilter_bounded (V.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (arithmeticAction_1 γ y) := fun V t =>
    local_approximation_bound.action_matrix_mul_vec γ ▸ (lie_compatible_arithmetic_action D D _ V y ((lv D 1).2 γ g) t.1).2.2.2.2 t
  have eq : ∀ V : RootCorootAxioms D.n, V.map (inv_height_bound_iff_mul_mem γ).mulVecLin ≤ V → V.map (inv_height_bound_iff_mul_mem γ).mulVecLin = V := fun V h => Submodule.eq_of_le_of_finrank_eq h
    (Submodule.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one _ (lift_mul_inv_and_inv_mul γ).1)) V).finrank_eq.symm
  refine ⟨fun n x V t st h s => eq V ?_, ?_⟩
  · have o := lie_compatible_of_range t.1.1 st
    have le : V ≤ directional_valuation_bounds x := t.2 _ o.2.1 fun a k => mem_derivation_residue_iff.2 ((h a k.2).1 k.1)
    have e := eq (directional_valuation_bounds x) (by
      rintro _ ⟨a, k, rfl⟩ z c
      have := congrArg (exists_congruent_lift_of_small_coordinates ℝ γ * · * exists_congruent_lift_of_small_coordinates ℝ γ⁻¹) (show ⁅ad D.L ℝ (cartier_operator_of_perfect_field a), exists_congruent_lift_of_small_coordinates ℝ γ⁻¹ * z * exists_congruent_lift_of_small_coordinates ℝ γ⁆ = 0 from k _ (commute_conjugate (lift_mul_inv_and_inv_mul γ).2 (fun i => by
        have := s i
        rwa [homogeneous_eval_mul, homogeneous_eval_mul] at this) c))
      change ⁅ad D.L ℝ (cartier_operator_of_perfect_field (inv_height_bound_iff_mul_mem γ *ᵥ a)), z⁆ = 0
      rw [coordinate_neighborhood.real_cast_action, show arithmeticAction_1 γ (cartier_operator_of_perfect_field a) = exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ cartier_operator_of_perfect_field a from rfl, SurjectiveParabolicLieEndomorphism.adjoint_matrix_eq (mul_ad_eq_ad_mul g) (lift_mul_inv_and_inv_mul γ).1]
      simpa only [Ring.lie_def, mul_sub, sub_mul, mul_assoc, ← mul_assoc (exists_congruent_lift_of_small_coordinates ℝ γ) (exists_congruent_lift_of_small_coordinates ℝ γ⁻¹), (lift_mul_inv_and_inv_mul γ).1, one_mul, mul_one, mul_zero,
        zero_mul] using this)
    obtain ⟨N, d⟩ := (count_le_succ_height_mul_pi D V y t.1).1
    obtain ⟨p, hp⟩ := exists_homogeneous_metric_data_1 d
    exact (tt V t).2 V t.1.2.1 ((inf_le_inf_right _ (derivation_residue_set_le_iff.2 ((Submodule.map_mono le).trans e.le))).trans
      (residue_inf_le hp count_le_succ_height_mul_pi o (e ▸ (local_approximation_bound.trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action g o).1) t le fun a k => (h a k.2).2 (mem_derivation_residue_iff.1 k.1)))
  · rintro v w ⟨V, N, p, q, t, hp, e⟩
    refine ⟨_, N, _, q, tt V t, homogeneous_metric_conjugate g hp, show pairing_condition_of_abs_det_le _ = q • adjoint_rationality_of_fixed_field D (pairing_condition_of_abs_det_le _ * _) (pairing_condition_of_abs_det_le _) from ?_⟩
    simp only [coordinate_map_mul_vec]
    rw [adjoint_transform_equivariant (mul_ad_eq_ad_mul g) (lift_mul_inv_and_inv_mul γ).1 triple_iterate_le_of_ack_bound, show pairing_condition_of_abs_det_le w = q • adjoint_rationality_of_fixed_field D _ _ from e, mul_smul_comm, smul_mul_assoc]
end ArithmeticMatrix.MatrixOrder_1
