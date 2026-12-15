import P.InvariantSiegelFamily_M34855
import P.ProjectionEqOfBracketEqZero_M34072
import P.MemGeneratedSubmodule_M89282
import P.SymplecticPhaseEq_M50216

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.lie_matrix_subgroup.Ab
open Matrix finite_scale_index.L finite_scale_index.IsHypersurfacePresentation finite_scale_index.fib_100.InvariantSubmodule Filter
open finite_scale_index.local_approximation_bound (int_mul_vec_cast_rat)
open SiegelGeometry (real_matrix_of_int)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data Isr_100)
open SiegelGeometry.weighted_degree_sequence_condition.G (normalized_inverse_mono normalized_inverse_data_mul_2 normalized_inverse_add normalized_inverse_neg normalized_inverse_transpose normalized_inverse_cast_iff exists_pow_bound abs_trace_le_card_mul_1 transpose_eq_of_positive_semidefinite trace_transpose_mul_pos_1 trace_pairing_symmetric block_diagonal_adjoint exists_trace_commutator_bound relative_derivation_mul_left
  relative_derivation_mul_right)
variable {n : ℕ} {D : IsHypersurfacePresentation}

section
variable {X R : Type} [NormedField R] (w : X → ℝ → Prop) (m : X → ℝ)
def tra_130 (A : X → transform_compatible n R) : Prop := ∃ c : ℕ, ∀ x B, 2 ≤ B → w x B → has_normalized_inverse_data (B ^ c * |m x|) (A x)
variable {w m} {A A' : X → transform_compatible n R}
theorem tra_130.reindex_bounded_family (K : ℝ) (c : ℕ) (h : ∀ x B, 2 ≤ B → w x B → has_normalized_inverse_data (K * B ^ c * |m x|) (A x)) : tra_130 w m A :=
  (exists_pow_bound K c).imp fun _ k x B b p => normalized_inverse_mono (h x B b p) (mul_le_mul_of_nonneg_right (k B b) (abs_nonneg _))
theorem tra_130.ev : tra_130 w m A → ∀ᶠ c : ℕ in atTop, ∀ x B, 2 ≤ B → w x B → has_normalized_inverse_data (B ^ c * |m x|) (A x) := fun ⟨c, h⟩ =>
  (eventually_ge_atTop c).mono fun _ l x B b p => normalized_inverse_mono (h x B b p)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two.trans b) l) (abs_nonneg _))
theorem tra_130.matrix_evaluations_eq_on_domain : tra_130 w 1 A → tra_130 w m A' → tra_130 w m fun x => A x * A' x := fun ⟨c, h⟩ ⟨c', h'⟩ =>
  .reindex_bounded_family (Fintype.card (Fin n)) (c + c') fun x B b p => normalized_inverse_mono (normalized_inverse_data_mul_2 (h x B b p) (h' x B b p))
    (le_of_eq (by rw [Pi.one_apply, abs_one]; ring))
theorem tra_130.r : tra_130 w m A → tra_130 w 1 A' → tra_130 w m fun x => A x * A' x := fun ⟨c, h⟩ ⟨c', h'⟩ =>
  .reindex_bounded_family (Fintype.card (Fin n)) (c + c') fun x B b p => normalized_inverse_mono (normalized_inverse_data_mul_2 (h x B b p) (h' x B b p))
    (le_of_eq (by rw [Pi.one_apply, abs_one]; ring))
theorem tra_130.add (h : tra_130 w m A) (k : tra_130 w m A') : tra_130 w m fun x => A x + A' x := (h.ev.and k.ev).exists.elim fun c e =>
  .reindex_bounded_family 2 c fun x B b p => normalized_inverse_mono (normalized_inverse_add (e.1 x B b p) (e.2 x B b p)) (le_of_eq (by ring))
theorem tra_130.exi_106 (h : tra_130 w m A) : tra_130 w m fun x => -A x := h.imp fun _ e x B b p => normalized_inverse_neg (e x B b p)
theorem tra_130.trdeg_of_independent_coordinate_polynomials (h : tra_130 w m A) : tra_130 w m fun x => (A x)ᵀ := h.imp fun _ e x B b p => normalized_inverse_transpose (e x B b p)
theorem tra_130.fg_adjoin_and_is_transcendence_basis (h : tra_130 w m A) (k : tra_130 w m A') : tra_130 w m fun x => A x - A' x := by
  simpa only [sub_eq_add_neg] using h.add k.exi_106
theorem tra_130.smul (r : R) : tra_130 w m A → tra_130 w m fun x => r • A x := fun ⟨c, h⟩ => .reindex_bounded_family ‖r‖ c fun x B b p i j =>
  (norm_mul_le r _).trans ((mul_le_mul_of_nonneg_left (h x B b p i j) (norm_nonneg r)).trans_eq (mul_assoc _ _ _).symm)
theorem tra_130.const (C : transform_compatible n R) : tra_130 w 1 fun _ => C := (Finite.exists_le fun p : Fin n × Fin n => ‖C p.1 p.2‖).elim fun K h =>
  .reindex_bounded_family K 0 fun _ _ _ _ i j => (h (i, j)).trans_eq (by simp)
theorem tra_130.exists_complex_lattice_realization (h : ∀ x B, w x B → has_normalized_inverse_data B (A x)) : tra_130 w 1 A := ⟨1, fun x B _ p => normalized_inverse_mono (h x B p) (by simp)⟩
theorem tra_130.wt (h : ∀ x B, w x B → has_normalized_inverse_data (m x) (A x)) : tra_130 w m A :=
  ⟨0, fun x B _ p => normalized_inverse_mono (h x B p) (by rw [pow_zero, one_mul]; exact le_abs_self _)⟩
theorem tra_130.exists_spanning_families_of_power_bound {v : X → complex_coordinate_condition D.n R} (K : ℝ) (h : ∀ x B, 2 ≤ B → w x B → ‖v x‖ ≤ K * B) : tra_130 w 1 fun x => ad D.L R (v x) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n × Fin D.n => ‖(D.L.c p.1 p.2.1 p.2.2 : R)‖
  refine .reindex_bounded_family (D.n * (K * C)) 1 fun x B b p i j => ?_
  rw [ad, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (K * B * C) fun l _ => (norm_mul_le (v x l) _).trans
    (mul_le_mul ((norm_le_pi_norm _ l).trans (h x B b p)) (hC (l, i, j)) (norm_nonneg _)
      ((norm_nonneg _).trans (h x B b p)))).trans_eq ?_)
  rw [Finset.card_fin, nsmul_eq_mul, Pi.one_apply, abs_one]
  ring
end

theorem homogeneous_eval_mul (a b : transform_compatible n ℤ) : etale_solution_span_pow (a * b) = etale_solution_span_pow a * etale_solution_span_pow b := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem etale_solution_span_sub (a b : transform_compatible n ℤ) : etale_solution_span_pow (a - b) = etale_solution_span_pow a - etale_solution_span_pow b := Matrix.ext fun _ _ => Int.cast_sub _ _
theorem solution_span_one : etale_solution_span_pow (1 : transform_compatible n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem mem_generated_submodule {Λ : Set (transform_compatible n ℤ)} {y : transform_compatible n ℤ} (h : y ∈ Λ) : etale_solution_span_pow y ∈ real_span_of_lattice Λ := Submodule.subset_span ⟨y, h, rfl⟩
theorem map_span_mem_of_generators {W : Type} [AddCommGroup W] [Module ℝ W] {Λ : Set (transform_compatible n ℤ)} (f : transform_compatible n ℝ →ₗ[ℝ] W) (U : Submodule ℝ W)
    (h : ∀ y ∈ Λ, f (etale_solution_span_pow y) ∈ U) : ∀ y ∈ real_span_of_lattice Λ, f y ∈ U := fun _ hy =>
  (Submodule.span_le (p := U.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
theorem lattice_span_mul_mem {Λ : Set (transform_compatible n ℤ)} {P Q : transform_compatible n ℤ} (h : ∀ y ∈ Λ, P * y * Q ∈ Λ) : ∀ y ∈ real_span_of_lattice Λ, etale_solution_span_pow P * y * etale_solution_span_pow Q ∈ real_span_of_lattice Λ :=
  map_span_mem_of_generators (LinearMap.mulRight ℝ (etale_solution_span_pow Q) ∘ₗ LinearMap.mulLeft ℝ (etale_solution_span_pow P)) _ fun y hy => by
    have := mem_generated_submodule (h y hy)
    rwa [homogeneous_eval_mul, homogeneous_eval_mul] at this
theorem lattice_eq_real_span {ι : Type} (x : ι → transform_compatible n ℤ) : real_span_of_lattice (Set.range x) = Submodule.span ℝ (Set.range fun i => etale_solution_span_pow (x i)) := by
  rw [real_span_of_lattice, ← Set.range_comp]; rfl
theorem domain_scale_eq_ad_sub (a b : complex_coordinate_condition D.n ℝ) (z : transform_compatible D.n ℝ) : DomainScaleBound a b z = ad D.L ℝ a * z - z * ad D.L ℝ b := rfl
theorem domain_scale_sub_add (a b a' b' : complex_coordinate_condition D.n ℝ) (z : transform_compatible D.n ℝ) : DomainScaleBound (a - a') (b - b') z + DomainScaleBound a' b' z = DomainScaleBound a b z := by
  simp only [domain_scale_eq_ad_sub, ad_sub_1]; noncomm_ring

variable {U : RootCorootAxioms D.n} {y : complex_coordinate_condition D.n ℝ} {N : ℕ} {v : transform_compatible D.n ℤ} {γ : matrix_transformation_group D.n}
theorem det_is_unit_1 : IsUnit (scaled_mul_mem_filtration D.L ℝ).det := (killing_det_ne_zero D.mem).isUnit
theorem affine_map_inv_formula (h : y ∈ D.X) : (D.exists_exponential_summability y)⁻¹ = -(affine_map_intertwines D.L y * (scaled_mul_mem_filtration D.L ℝ)⁻¹) := inv_eq_right_inv (by
  change -(scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L y) * _ = 1
  rw [neg_mul_neg, mul_assoc, ← mul_assoc (affine_map_intertwines D.L y), intertwiner_mul_self (local_approximation_bound.mem_homogeneous_system h).1, one_mul, mul_nonsing_inv _ det_is_unit_1])
theorem exists_coordinate_slice_degree_lt_three (p : D.HomogeneousMetricData U N v) (o : D.lie_subspace_compatible U y) : real_matrix_of_int v * real_matrix_of_int v = (N : ℝ) • real_matrix_of_int v := Matrix.ext_of_mulVec_single fun i => by
  rw [← mulVec_mulVec, projection_eq_of_bracket_eq_zero p o (analytic_composition_bound p _), smul_mulVec]
theorem domain_scale_zero_iff_ad_stable (p : D.HomogeneousMetricData U N v) (o : D.lie_subspace_compatible U y) (x : complex_coordinate_condition D.n ℝ) :
    DomainScaleBound x x (etale_solution_span_pow v) = 0 ↔ ∀ a ∈ U, ad D.L ℝ x *ᵥ cartier_operator_of_perfect_field a ∈ derivation_residue_set U := by
  rw [domain_scale_eq_ad_sub, sub_eq_zero]
  change _ * real_matrix_of_int v = real_matrix_of_int v * _ ↔ _
  refine ⟨fun e a m => ((derivation_residue_set U).smul_mem_iff (ad_sq_sub_two_i_smul_ad_eq_zero p).ne').1 ?_, fun h => ((isUnit_iff_isUnit_det _).2 det_is_unit_1).mul_left_cancel
    (exists_endomorphism_of_transcendence_basis fun u w => mul_left_cancel₀ (ad_sq_sub_two_i_smul_ad_eq_zero p).ne' ?_)⟩
  · rw [← mulVec_smul, ← projection_eq_of_bracket_eq_zero p o (rational_cast_mem_real_span m), mulVec_mulVec, e, ← mulVec_mulVec]
    exact analytic_composition_bound p _
  · have s := fun w => ad_mem_of_mem_derivation_residue h _ (analytic_composition_bound p w)
    simp only [← mulVec_mulVec]
    rw [← ana_101 p u (s w), ← ana_101 p u (analytic_composition_bound p _), scaled_pairing_comm _ (real_matrix_of_int v *ᵥ ad D.L ℝ x *ᵥ w), ana_101 p _ (analytic_composition_bound p u), ad_skew_adjoint x w, mul_neg,
      ← ana_101 p w (s u), ← ad_skew_adjoint, scaled_pairing_comm]
theorem homogeneous_metric_conjugate (h : real_matrix_condition D.L D.y₀ γ) (p : D.HomogeneousMetricData U N v) : D.HomogeneousMetricData (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) N (γ.1 * v * γ⁻¹.1) := by
  refine ⟨p.1, fun a => ?_⟩
  obtain ⟨hb, o⟩ := p.2 (γ⁻¹.1 *ᵥ a)
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  generalize v *ᵥ γ⁻¹.1 *ᵥ a = b at hb o ⊢
  refine ⟨⟨_, hb, (int_mul_vec_cast_rat _ _).symm⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have e : (N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (γ.1 *ᵥ b) = exists_congruent_lift_of_small_coordinates ℚ γ *ᵥ ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (γ⁻¹.1 *ᵥ a) - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) := by
    rw [mulVec_sub, mulVec_smul, int_mul_vec_cast_rat, int_mul_vec_cast_rat, mulVec_mulVec, (lift_mul_inv_and_inv_mul γ).1, one_mulVec]
  rw [e, ← o u hu, ← vecMul_transpose, ← dotProduct_mulVec]
  change _ ⬝ᵥ _ *ᵥ _ *ᵥ exists_congruent_lift_of_small_coordinates ℚ γ *ᵥ u = _
  rw [mulVec_mulVec, mulVec_mulVec, transpose_mul_form_mul_eq_1 h]

theorem proj_comp_smul_add (lv : F.CanonicalHeights_1) : modular_matrix_condition_3 := fun D => by
  have a : tra_130 (fun (y : complex_coordinate_condition D.n ℝ) B => ‖y‖ ≤ B) 1 fun y => ad D.L ℝ y := .exists_spanning_families_of_power_bound 1 fun _ _ _ h => by rwa [one_mul]
  have t : tra_130 (fun (y : complex_coordinate_condition D.n ℝ) B => ‖y‖ ≤ B) 1 fun y => affine_map_intertwines D.L y := by
    simp only [affine_map_intertwines, pow_two]
    exact (tra_130.const 1).add ((a.matrix_evaluations_eq_on_domain a).smul 2)
  obtain ⟨c, h, h'⟩ := (((tra_130.const (scaled_mul_mem_filtration D.L ℝ)).matrix_evaluations_eq_on_domain t).exi_106.ev.and (t.matrix_evaluations_eq_on_domain (.const (scaled_mul_mem_filtration D.L ℝ)⁻¹)).exi_106.ev).exists
  obtain ⟨k, hk⟩ := exists_pow_bound (Fintype.card (Fin D.n)) (c * 2)
  refine ⟨k, fun U y N v o p => ⟨fun B b q => ?_, domain_scale_zero_iff_ad_stable p o, fun γ m => homogeneous_metric_conjugate (((lv D 3).1 γ).1 m).1 p⟩⟩
  refine normalized_inverse_mono (normalized_inverse_cast_iff.1 ((exists_trace_commutator_bound (local_approximation_bound.matrix_pos_def_of_mem o.1) (ad_sq_sub_two_i_smul_ad_eq_zero p) (transpose_mul_form_eq_form_mul p o) (exists_coordinate_slice_degree_lt_three p o)).2 _ (h y B b q)
    (by rw [affine_map_inv_formula o.1]; exact h' y B b q))) (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hk B b) (ad_sq_sub_two_i_smul_ad_eq_zero p).le))
  rw [Pi.one_apply, abs_one]
  ring

theorem relative_derivation_commutator {l : ℕ} {a b : transform_compatible n ℤ} (h : Commute (H.pow_100 l a) (H.pow_100 l b)) : Isr_100 l (a * b - b * a) := fun i j =>
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 (congrFun₂ (show (Int.castRingHom (ZMod l)).mapMatrix (a * b - b * a) = 0 by
    rw [map_sub, map_mul, map_mul]; exact sub_eq_zero.2 h) i j)
theorem gram_form_eq_quadratic_of_sum {W : transform_compatible D.n ℝ} {δ : ℝ} (e : W * scaled_mul_mem_filtration D.L ℝ = δ • 1) (h : y ∈ D.X) (u w : transform_compatible D.n ℝ) :
    block_diagonal_adjoint W (scaled_mul_mem_filtration D.L ℝ) u (affine_map_intertwines D.L y * w * affine_map_intertwines D.L y) = δ * (u * (D.exists_exponential_summability y)⁻¹ * wᵀ * D.exists_exponential_summability y).trace := by
  have s1 : (affine_map_intertwines D.L y)ᵀ * scaled_mul_mem_filtration D.L ℝ = -D.exists_exponential_summability y := by
    rw [← auxiliary_polynomial_substitution_1 h]
    change _ = -(-(scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L y))ᵀ
    rw [transpose_neg, neg_neg, transpose_mul, scaled_mul_mem_filtration_transpose]
  have s2 : W * (affine_map_intertwines D.L y)ᵀ = -(δ • (D.exists_exponential_summability y)⁻¹) := by
    rw [← mul_nonsing_inv_cancel_right _ (affine_map_intertwines D.L y)ᵀ det_is_unit_1, s1, affine_map_inv_formula h, smul_neg, neg_neg]
    change _ * (-(-(scaled_mul_mem_filtration D.L ℝ * affine_map_intertwines D.L y)) * _) = _
    rw [neg_neg, ← mul_assoc, ← mul_assoc, e, smul_mul_assoc, one_mul, smul_mul_assoc]
  rw [SiegelGeometry.weighted_degree_sequence_condition.G.block_diagonal_adjoint_apply_1, show u * W * (affine_map_intertwines D.L y * w * affine_map_intertwines D.L y)ᵀ * scaled_mul_mem_filtration D.L ℝ =
    u * (W * (affine_map_intertwines D.L y)ᵀ) * wᵀ * ((affine_map_intertwines D.L y)ᵀ * scaled_mul_mem_filtration D.L ℝ) by simp only [transpose_mul, mul_assoc], s1, s2]
  simp only [mul_neg, neg_mul, neg_neg, mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
theorem sandwich_mem_real_span {Λ : Set (transform_compatible D.n ℤ)} (h : y ∈ D.X) (st : Stab (DomainScaleBound y y) Λ) {z : transform_compatible D.n ℝ} (m : z ∈ real_span_of_lattice Λ) :
    affine_map_intertwines D.L y * z * affine_map_intertwines D.L y ∈ real_span_of_lattice Λ := by
  have k := (local_approximation_bound.mem_homogeneous_system h).1
  have a := st _ (st _ m)
  refine ((real_span_of_lattice Λ).smul_mem_iff (show ((3 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
  rw [Nat.cast_smul_eq_nsmul]
  convert add_mem (nsmul_mem m 3) (nsmul_mem (add_mem (st _ (st _ a)) (nsmul_mem a 4)) 2) using 1
  simp only [domain_scale_eq_ad_sub, affine_map_intertwines, two_smul ℝ]
  generalize ad D.L ℝ y = A at k
  linear_combination (norm := noncomm_ring) 8 * k * z * A + 8 * A * z * k - 2 * A * k * z - 2 * z * A * k

theorem absolute_value_polynomial_bound_1 : finite_variable_polynomial_degree_condition := fun D => by
  let W := (scaled_mul_mem_filtration D.L ℤ).det • (scaled_mul_mem_filtration D.L ℤ).adjugate
  obtain ⟨e, he⟩ := (((tra_130.exists_complex_lattice_realization (w := fun (p : transform_compatible D.n ℝ × transform_compatible D.n ℝ) B => has_normalized_inverse_data B p.1 ∧ has_normalized_inverse_data B p.2) fun _ _ => And.left).matrix_evaluations_eq_on_domain
    (.const (etale_solution_span_pow W))).matrix_evaluations_eq_on_domain (tra_130.exists_complex_lattice_realization fun _ _ => And.right).trdeg_of_independent_coordinate_polynomials).matrix_evaluations_eq_on_domain (.const (scaled_mul_mem_filtration D.L ℝ))
  obtain ⟨c, hc⟩ := exists_pow_bound ((D.n * D.n : ℕ) * ((D.n * D.n).factorial * ((D.n : ℝ) + 1) ^ (D.n * D.n))) (2 + e * (D.n * D.n))
  have δ0 : 0 < ((scaled_mul_mem_filtration D.L ℤ).det : ℝ) ^ 2 := sq_pos_iff.2 ((Int.cast_det _).trans_ne (killing_det_ne_zero (R := ℝ) D.mem))
  have hlo_145 : etale_solution_span_pow W * scaled_mul_mem_filtration D.L ℝ = ((scaled_mul_mem_filtration D.L ℤ).det : ℝ) ^ 2 • 1 := (homogeneous_eval_mul W (scaled_mul_mem_filtration D.L ℤ)).symm.trans (by
    rw [smul_mul_assoc, adjugate_mul, sq, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, ← solution_span_one]
    exact (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _).trans (congrArg _ (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _)))
  have eval_eq_zero_of_aeval_eq_zero_of_indep : ∀ a b, ((a * W * bᵀ * scaled_mul_mem_filtration D.L ℤ).trace : ℤ) = block_diagonal_adjoint (etale_solution_span_pow W) (scaled_mul_mem_filtration D.L ℝ) (etale_solution_span_pow a) (etale_solution_span_pow b) := fun a b => by
    rw [← trace_real_matrix_of_int]
    change (etale_solution_span_pow _).trace = _
    rw [homogeneous_eval_mul, homogeneous_eval_mul, homogeneous_eval_mul]
    rfl
  refine ⟨c, fun U y N v n x B o p hB hN hx li st => ?_⟩
  have hH := local_approximation_bound.matrix_pos_def_of_mem o.1
  have bracket_quadratic_form_le := gram_form_eq_quadratic_of_sum hlo_145 o.1
  have c0 : Commute (ad D.L ℝ y) (etale_solution_span_pow v) := sub_eq_zero.1 ((domain_scale_zero_iff_ad_stable p o y).2 o.2.2)
  have c1 : affine_map_intertwines D.L y * etale_solution_span_pow v = etale_solution_span_pow v * affine_map_intertwines D.L y := (Commute.one_left _).add_left ((c0.pow_left 2).smul_left (2 : ℝ))
  let φ : Module.End ℝ (transform_compatible D.n ℝ) := LinearMap.mulRight ℝ (etale_solution_span_pow v) - LinearMap.mulLeft ℝ (etale_solution_span_pow v)
  have hφ : ∀ z, φ (etale_solution_span_pow z) = etale_solution_span_pow (z * v - v * z) := fun z => by rw [etale_solution_span_sub, homogeneous_eval_mul, homogeneous_eval_mul]; rfl
  let local_subgroup_bound : Matrix (Fin n) (Fin n) ℤ := of fun i j => (x i * W * (x j)ᵀ * scaled_mul_mem_filtration D.L ℤ).trace
  let h_loc_4988 : Matrix (Fin n) (Fin n) ℤ := of fun i j => ((x i * v - v * x i) * W * (x j * v - v * x j)ᵀ * scaled_mul_mem_filtration D.L ℤ).trace
  have := SiegelGeometry.weighted_degree_sequence_condition.symplectic_phase_eq _ (block_diagonal_adjoint (etale_solution_span_pow W) (scaled_mul_mem_filtration D.L ℝ)) (LinearMap.mulRight ℝ (affine_map_intertwines D.L y) ∘ₗ LinearMap.mulLeft ℝ (affine_map_intertwines D.L y)) φ n
    (fun i => etale_solution_span_pow (x i)) (N ^ 2) ((Int.castRingHom ℝ).mapMatrix local_subgroup_bound) ((Int.castRingHom ℝ).mapMatrix h_loc_4988)
    (fun u w => (bracket_quadratic_form_le u w).trans ((congrArg _ (trace_pairing_symmetric (transpose_eq_of_positive_semidefinite hH.inv.posSemidef) (auxiliary_polynomial_substitution_1 o.1) _ _)).trans (bracket_quadratic_form_le w u).symm))
    (fun u hu => (mul_pos δ0 (trace_transpose_mul_pos_1 hH.inv hH hu)).trans_eq (bracket_quadratic_form_le u u).symm)
    (LinearMap.ext fun z => by
      change affine_map_intertwines D.L y * (z * etale_solution_span_pow v - etale_solution_span_pow v * z) * affine_map_intertwines D.L y =
        affine_map_intertwines D.L y * z * affine_map_intertwines D.L y * etale_solution_span_pow v - etale_solution_span_pow v * (affine_map_intertwines D.L y * z * affine_map_intertwines D.L y)
      linear_combination (norm := noncomm_ring) -(affine_map_intertwines D.L y * z * c1) - c1 * z * affine_map_intertwines D.L y)
    (fun u => (bracket_quadratic_form_le _ _).trans_le ((mul_le_mul_of_nonneg_left ((exists_trace_commutator_bound hH (ad_sq_sub_two_i_smul_ad_eq_zero p) (transpose_mul_form_eq_form_mul p o) (exists_coordinate_slice_degree_lt_three p o)).1 u) δ0.le).trans_eq
      ((mul_left_comm _ _ _).trans (congrArg _ (bracket_quadratic_form_le u u).symm)))) li
    (fun i => lattice_eq_real_span x ▸ sandwich_mem_real_span o.1 st (mem_generated_submodule ⟨i, rfl⟩)) (fun i j => ⟨eval_eq_zero_of_aeval_eq_zero_of_indep _ _, by rw [hφ, hφ]; exact eval_eq_zero_of_aeval_eq_zero_of_indep _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · exact Or.inl fun z hz => sub_eq_zero.1 (map_span_mem_of_generators φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) z hz)
  have e' : (((Int.castRingHom ℝ).mapMatrix local_subgroup_bound).adjugate * (Int.castRingHom ℝ).mapMatrix h_loc_4988).trace =
      ((local_subgroup_bound.adjugate * h_loc_4988).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e'] at h1 h2
  refine Or.inr ⟨(local_subgroup_bound.adjugate * h_loc_4988).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn : n ≤ D.n * D.n := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, Fintype.card_fin] at this
    have evr_100 : 1 ≤ B ^ e := one_le_pow₀ (by linarith)
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix local_subgroup_bound i j| ≤ ((D.n : ℝ) + 1) * B ^ e := fun i j => by
      have := abs_trace_le_card_mul_1 (he (etale_solution_span_pow (x i), etale_solution_span_pow (x j)) B hB ⟨normalized_inverse_cast_iff.2 (hx i), normalized_inverse_cast_iff.2 (hx j)⟩)
      rw [Pi.one_apply, abs_one, Fintype.card_fin] at this
      exact ((congrArg abs (eval_eq_zero_of_aeval_eq_zero_of_indep (x i) (x j))).trans_le this).trans (by linarith)
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((D.n : ℝ) + 1) * B ^ e := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left D.n.cast_nonneg) evr_100
    calc _ ≤ ((D.n * D.n : ℕ) : ℝ) * B ^ 2 * ((D.n * D.n).factorial * (((D.n : ℝ) + 1) * B ^ e) ^ (D.n * D.n)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · have t : ∀ {m} {A : transform_compatible m ℤ}, Isr_100 l A → (l : ℤ) ∣ A.trace := fun h => Finset.dvd_sum fun q _ => h q q
    exact Int.natCast_dvd.1 (t (relative_derivation_mul_left _ fun i j =>
      t (relative_derivation_mul_right (relative_derivation_mul_right (relative_derivation_mul_right (relative_derivation_commutator (hl i)) W) (x j * v - v * x j)ᵀ) (scaled_mul_mem_filtration D.L ℤ))))

end finite_scale_index.lie_matrix_subgroup.Ab
