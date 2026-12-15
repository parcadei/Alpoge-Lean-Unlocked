import P.CompareLocalSections_M87842
import P.IdealMatrixCompatibility_M86741

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open Matrix X MvPowerSeries
section
variable {n l p m N : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A R : Type} [CommRing A] [CommRing R]
  {φ : A →+* A} {G G' G₁ group_eq Γ c c' s : transform_compatible n A}
theorem PairedRepresentationBounds.low (E : PairedRepresentationBounds H μ A) (P : comm_ring_condition p A) (L' : Lift p φ) (r : nat_comm_ring_condition p A) (w₁ : differential_family_bound p H μ Λ G₁) (w : differential_family_bound p H μ Λ G) (h : com_120 φ G₁ G c)
    (i j : Fin n) (q : H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ) : (p : A) ∣ c i j := dist_le_of_rare_residue_error L' r (by
  obtain ⟨g, -, rfl⟩ := w
  obtain ⟨g₀, g1, rfl⟩ := w₁
  have e : bounded_bilinear_relation_complexity p H μ A * (g * c * g₀⁻¹) = c.map φ * bounded_bilinear_relation_complexity p H μ A := by
    rw [← mul_assoc, ← mul_assoc, h, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (analytic_at_det_of_entries g1)]
  have e := congrFun₂ e i j
  have := abs_le.1 (E.w i); have := abs_le.1 (E.w j)
  obtain ⟨d, hd⟩ : ∃ d, (1 - H.wt i ⬝ᵥ μ).toNat = (1 - H.wt j ⬝ᵥ μ).toNat + (d + 1) :=
    ⟨(H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ - 1).toNat, by omega⟩
  rw [bounded_bilinear_relation_complexity, diagonal_mul, mul_diagonal, hd, pow_add, mul_assoc, mul_comm (c.map φ i j), pow_succ', mul_assoc] at e
  exact ⟨_, ((P.1.pow _).left e).symm⟩)
theorem PairedRepresentationBounds.is_unit_of_invertible_change (E : PairedRepresentationBounds H μ A) (P : comm_ring_condition p A) (L' : Lift p φ) (r : nat_comm_ring_condition p A) (w₁ : differential_family_bound p H μ Λ G₁) (w : differential_family_bound p H μ Λ G) (h : com_120 φ G₁ G c)
    (a : IsUnit c.det) (u : IsUnit (exists_open_root_multiplicity_bound H μ G)) : IsUnit (exists_open_root_multiplicity_bound H μ G₁) := by
  have z : ∀ v, (p : A) ∣ v → Ideal.Quotient.mk (Ideal.span {(p : A)}) v = 0 := fun v d =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 d)
  have m := fun M => root_bound_mul (H := H) (μ := μ) (X' := M) (Y := c.map (Ideal.Quotient.mk (Ideal.span {(p : A)}))) fun j b s t =>
    z _ (E.low P L' r w₁ w h j b (by have := abs_le.1 (E.w j); omega))
  have e := congrArg (fun M => exists_open_root_multiplicity_bound H μ (M.map (Ideal.Quotient.mk (Ideal.span {(p : A)})))) h
  have o := m (c⁻¹.map (Ideal.Quotient.mk _))
  rw [← Matrix.map_mul, nonsing_inv_mul _ a, base_change_compatibility_map, exists_open_root_multiplicity_bound, submatrix_one _ Subtype.val_injective, det_one, map_one] at o
  obtain ⟨g, -, rfl⟩ := w₁
  simp only [Matrix.map_mul (L := G), Matrix.map_mul (L := c.map φ), m] at e
  rw [root_bound_mul (Y := (bounded_bilinear_relation_complexity p H μ A * g).map (Ideal.Quotient.mk _)) fun j b s t => z _ (by
    have := abs_le.1 (E.w j)
    rw [bounded_bilinear_relation_complexity, diagonal_mul]; exact (dvd_pow_self _ (by omega)).mul_right _), base_change_compatibility_map (G := _ * g)] at e
  exact abs_val_eq_one_of_valuation_eq_one ((Ideal.span_singleton_le_iff_mem _).2 (exists_section_derivative_matrix P)) (isUnit_of_mul_isUnit_right
    (e ▸ (is_unit_of_matrix_base_change u _).mul (isUnit_of_mul_isUnit_right (o ▸ isUnit_one))))
theorem conj {ψ : BasePointFreeForms m A →+* BasePointFreeForms m A} (e : ψ.comp C = C.comp φ) (a : valuation_transform_condition H Λ c) (a' : valuation_transform_condition H Λ c') (b : valuation_transform_condition H Λ s)
    (d : c * bounded_bilinear_relation_complexity p H μ A = bounded_bilinear_relation_complexity p H μ A * s) (h : com_120 φ G₁ G c) (h' : com_120 φ group_eq G' c') {U U' V : transform_compatible n (BasePointFreeForms m A)}
    (q : PowerSeriesIntegralModel p H μ Λ ψ G G' Γ U U' V) : ∃ S S', PowerSeriesIntegralModel p H μ Λ ψ G₁ group_eq (c'⁻¹ * Γ * c) S S' ((c'.map C)⁻¹ * V * c.map C) ∧
      com_120 ψ S U (c.map C) ∧ com_120 ψ S' U' (c'.map C) := by
  obtain ⟨g, α, α', β, β', rfl, k, e1, e2, rfl, spe_100, rfl⟩ := q
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at k
  have as : ∀ {a b c d : transform_compatible n (BasePointFreeForms m A)}, a * b = c * d → ∀ X, a * (b * X) = c * (d * X) := fun e X => by rw [← mul_assoc, e, mul_assoc]
  have t : ∀ (u : transform_compatible n (BasePointFreeForms m A)) (c : transform_compatible n A), valuation_transform_condition H Λ c → valuation_transform_condition H Λ u ∧ u.map constantCoeff = 1 →
      valuation_transform_condition H Λ ((c.map C)⁻¹ * u * c.map C) ∧ ((c.map C)⁻¹ * u * c.map C).map constantCoeff = 1 := fun u c a b =>
    ⟨siegel_arithmetic_action_mul (siegel_arithmetic_action_mul (eval_fixed_of_mem (map_aeval_matrix a _)) b.1) (map_aeval_matrix a _), by
      rw [Matrix.map_mul, Matrix.map_mul, b.2, mul_one, ← map_weighted_eval_sum_iff (analytic_at_det_of_entries a)]; exact nonsing_inv_mul _ (analytic_at_det_of_entries a)⟩
  have d0 := congrArg (·.map φ) d
  have d1 := congrArg (·.map (C : A →+* BasePointFreeForms m A)) d
  have d2 := congrArg (·.map ψ) d1
  have d3 : (s.map φ).map C = (s.map C).map ψ := (congrArg (fun f : A →+* BasePointFreeForms m A => s.map f) e).symm
  have analytic_complexity_bound := (nonsing_inv_mul_cancel_left _ _ (analytic_at_det_of_entries (map_aeval_matrix (map_aeval_matrix a' C) ψ))).symm.trans (congrArg (_ * ·) (map_of_intertwining h' C e).symm)
  simp only [Matrix.map_mul, map_canonical_polynomial] at d0 d1 d2
  have h_loc_9570 := as e2
  simp only [mul_assoc] at h_loc_9570
  refine ⟨_, ((c'.map C).map ψ)⁻¹ * U' * c'.map C, ⟨(s.map φ)⁻¹ * g * c, _, _, _, _, (map_aeval_matrix a φ).1.1.mul_left_cancel (by
    rw [← h, ← mul_assoc, d0, mul_assoc _ (s.map φ), mul_assoc _ g, mul_assoc _ g, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries (map_aeval_matrix b φ))]),
    Set.forall_mem_insert.2 ⟨t _ c a k.1, Set.forall_mem_insert.2 ⟨t _ c' a' k.2.1, Set.forall_mem_insert.2 ⟨t _ s b k.2.2.1,
      Set.forall_mem_singleton.2 (t _ c' a' k.2.2.2)⟩⟩⟩, ?_, ?_, rfl, ?_, ?_⟩, ?_, ?_⟩ <;>
  simp only [com_120, Matrix.map_mul, map_weighted_eval_sum_iff (analytic_at_det_of_entries a'), map_weighted_eval_sum_iff (analytic_at_det_of_entries (map_aeval_matrix b φ)), map_weighted_eval_sum_iff (analytic_at_det_of_entries (map_aeval_matrix b C)), d3, analytic_complexity_bound, Matrix.mul_inv_rev,
    nonsing_inv_nonsing_inv _ (analytic_at_det_of_entries (map_aeval_matrix (map_aeval_matrix b C) ψ)), mul_assoc, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries (map_aeval_matrix a C)),
    mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries (map_aeval_matrix a' C)), mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries (map_aeval_matrix b C)),
    mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries (map_aeval_matrix (map_aeval_matrix b C) ψ)), mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries (map_aeval_matrix (map_aeval_matrix a' C) ψ)),
    as e1, h_loc_9570, as spe_100, d1, as d1, as d2]
theorem ring_condition_of_prime_span_maximal (h : (Ideal.span {(p : A)}).IsMaximal) : nat_comm_ring_condition p A := fun _ d =>
  Ideal.mem_span_singleton.1 (h.isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 d))
theorem ring_condition_of_saturated_map {τ : A →+* R} (s : IsSaturated_1 p τ) (h : nat_comm_ring_condition p R) : nat_comm_ring_condition p A := fun v d => s v (h _ (by simpa using map_dvd τ d))
end

variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L N : ℕ} {κ : transform_compatible D.n (EventuallyRingHom p)} {A : Type} [CommRing A]
theorem map_iterated_valuation_endomorphism (b h : transform_compatible e.s.N e.K) (c : transform_compatible e.s.N e.W) (N : ℕ) :
    e.twisted_mul_iterate b N (h * c.map e.W.subtype) = e.twisted_mul_iterate b N h * (c.map (e.valuation_ring_endomorphism ^ N : _ →+* _)).map e.W.subtype := by
  induction N with
  | zero => rfl
  | succ N ih => rw [Loc.twisted_mul_iterate, Loc.twisted_mul_iterate, ih, Matrix.map_mul, ← mul_assoc, ← map_coordinate_pow]; rfl
namespace AdicMatrixLiftingHypotheses
variable (J : AdicMatrixLiftingHypotheses e) {a a' : integral_matrix_polynomial_bound.AnalyticLocalSection e.w 𝒞 e.s (3 * L)} (ha : a ∈ e.𝒜 _) (ha' : a' ∈ e.𝒜 _) {j : e.W →+* A}
include J ha'
theorem realization_mul_right (P : comm_ring_condition p A) {x x' x₂ Γ Y} (h : ValuationPreservingRealization a a' N κ j x x' Γ) (t : matrix_lift_condition a' (Ideal.span {(p : A)}) x' x₂ Y) :
    ValuationPreservingRealization a a' N κ j x x₂ (Y * Γ) := by
  obtain ⟨z, Z, u, s⟩ := h
  have m := weighted_partial_coeff_matrix (analytic_matrix_bounds_symm (t (.id _)).1) (u (.id _)).1
  obtain ⟨Y', t'⟩ := J.exists_unique_self_adjoint_projection ha' (J.deriv_eval_eq_sum_linear_coeff_mul_deriv P) m
  exact ⟨z, Y', t', by rw [← mul_assoc, J.matrix_lift_unique_1 ha' (J.deriv_eval_eq_sum_linear_coeff_mul_deriv P) (u (.id _)).1 (J.matrix_lift_trans ha' (J.deriv_eval_eq_sum_linear_coeff_mul_deriv P) (t (.id _)).1 t m t') u]; exact s⟩
include ha
theorem laurent_specialization_comparison (ok : LaurentSeriesSpecialization e) (c : L.Coprime p) (m : κ ∈ exists_subgroup_matrix_decomposition D p 3) {φ : A →+* A} (t : bounded_correction_condition e j φ) {G G' Γ x x₂ Y x' k'}
    (pr : Pair p e.H e.μ ⊤ φ N G G' Γ) (u : IsUnit (exists_open_root_multiplicity_bound e.H e.μ G)) (u' : IsUnit (exists_open_root_multiplicity_bound e.H e.μ G')) (b : transform_compatible_at e a φ x G)
    (F' : matrix_endomorphism_condition a' φ (G'.map (φ ^ N : A →+* A)) x' k') (y : matrix_lift_condition a (Ideal.span {(p : A)}) x x₂ Y)
    (h : ValuationPreservingRealization a a' N κ j x x' (k'⁻¹ * coordinate_bounds_double_dim φ G Γ N)) : ValuationPreservingRealization a a' N κ j x₂ x' (k'⁻¹ * coordinate_bounds_double_dim φ G Γ N * Y⁻¹) := by
  obtain ⟨φ₀, l₀, b⟩ := b
  have o := MonotoneOrbitBounds.affine_relations_of_lift e ha l₀
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ := J.projection_congruent_one ha (J.deriv_eval_eq_sum_linear_coeff_mul_deriv t.1) (y φ₀).1 y
  obtain ⟨Z, ⟨z, f⟩, -⟩ := (J.g_of_lefschetz_and_symmetric_operators t.1).exists_unique_bifiltration_parameter t.1.1 (exists_section_derivative_matrix t.1) mixed_anticommutator_eq_scaled_delta fun s v q => by
    simpa [one_apply_ne (ne_of_apply_ne (e.H.wt · ⬝ᵥ e.μ) q.ne), Ideal.mem_span_singleton] using y2 s v
  obtain ⟨h_ne_99, φ', l', f1, f2⟩ := (J.prime_ideal_criterion p 0 _ _ J.W.hp.1 t.1 t.2.1).2.2.2.2.2.2.2
  have st : IsSaturated_1 p (Polynomial.coeToPowerSeries.ringHom (R := A)) := fun q ⟨g, d⟩ => map_natCast (Polynomial.C : A →+* _) p ▸
    (Polynomial.C_dvd_iff_dvd_coeff _ _).2 fun k => ⟨PowerSeries.coeff k g, (Polynomial.coeff_coe q k).symm.trans
      ((congrArg _ d).trans (by rw [← map_natCast PowerSeries.C, PowerSeries.coeff_C_mul]))⟩
  have e0 : φ'.comp Polynomial.coeToPowerSeries.ringHom = Polynomial.coeToPowerSeries.ringHom.comp
      (Polynomial.eval₂RingHom (Polynomial.C.comp φ) (Polynomial.X ^ p)) := Polynomial.ringHom_ext (by simp [f2]) (by simp [f1])
  obtain ⟨B, _, i, ψ, β, β₁, PB, h_le_5680, h_arg_8844, -, s₁, exi_122, map_ring_bifiltration_exp_mul_exp, evr_100⟩ := exists_common_ring_extension_1 J.tendsto_of_completion_fixed J.W.hp.1 ((Commute.isRegular_iff (Commute.all _)).2
    fun q q' d => Polynomial.coe_injective A (h_ne_99.1.left (by
      have := congrArg Polynomial.coeToPowerSeries.ringHom (show (p : Polynomial A) * q = p * q' from d)
      rwa [map_mul, map_mul, map_natCast] at this)))
    (fun q => Ideal.mem_span_singleton.2 (st _ (by
      rw [map_sub, map_pow]; exact DFunLike.congr_fun e0 q ▸ Ideal.mem_span_singleton.1 (l' _)))) 1 h_ne_99 st e0 (by simp) t.1
    (Polynomial.evalRingHom 1) (by simp)
  obtain ⟨ι, s, h_arg_1636, c0, s0, c1, s1⟩ : ∃ (ι : A →+* B) (s : B), ψ.comp ι = ι.comp φ ∧ β.comp ι = PowerSeries.C ∧
      PowerSeries.constantCoeff.comp β s = 0 ∧ β₁.comp ι = .id A ∧ β₁ s = 1 := ⟨i.comp Polynomial.C, i Polynomial.X,
    RingHom.ext fun v => (DFunLike.congr_fun h_arg_8844 _).trans (by simp), RingHom.ext fun v => (DFunLike.congr_fun exi_122 _).trans (by simp),
    (congrArg PowerSeries.constantCoeff (DFunLike.congr_fun exi_122 Polynomial.X)).trans (by simp), RingHom.ext fun v => (DFunLike.congr_fun evr_100 _).trans (by simp),
    (DFunLike.congr_fun evr_100 _).trans (by simp)⟩
  have E := J.g_of_lefschetz_and_symmetric_operators PB
  have degree_weight_3 := ring_condition_of_saturated_map s₁ (power_series_ring_condition t.2.2.2 J.W.hp.1.ne_zero)
  have projective_reduction_family := (valuation_tuple_equivalent.map (S := {s | s ⬝ᵥ e.μ = -1 ∧ s ∈ (⊤ : growth_subalgebra.IntegralLieBracketBasis _)}) z ι).smul s
  obtain ⟨K, h_loc_19056, transform_generated_degree, conjugate_field_at⟩ : ∃ K : transform_compatible _ B, valuation_transform_condition e.H ⊤ K ∧ (∃ V, valuation_transform_condition e.H ⊤ V ∧ bounded_bilinear_relation_complexity p e.H e.μ B * V = K * bounded_bilinear_relation_complexity p e.H e.μ B) ∧
      ∀ τ : B →+* A, τ.comp ι = .id A → K.map τ = ex e.H ((p : A) • τ s • Z) := ⟨_, E.extension_condition_of_polynomial_subspace (projective_reduction_family.smul p), ⟨_, E.extension_condition_of_polynomial_subspace projective_reduction_family, E.scaling_intertwines_exponential projective_reduction_family⟩,
    fun τ q => (E.map_exp_sub_of_intertwines τ _).trans (congrArg _ (funext fun v => by simpa using congrArg (fun y => (p : A) * (τ s * y)) (DFunLike.congr_fun q (Z v))))⟩
  have pB := exists_vector_pair_of_map pr h_arg_1636
  have cm : com_120 ψ ((K.map ψ)⁻¹ * (G.map ι * K)) (G.map ι) K := (mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries (map_aeval_matrix h_loc_19056 ψ))).symm
  have wn : differential_family_bound p e.H e.μ ⊤ ((K.map ψ)⁻¹ * (G.map ι * K)) := by
    obtain ⟨V, v, d⟩ := transform_generated_degree
    obtain ⟨g, g1, q⟩ := pB.wn.1
    have d := congrArg (·.map ψ) d
    simp only [Matrix.map_mul, map_canonical_polynomial] at d
    exact ⟨_, siegel_arithmetic_action_mul (eval_fixed_of_mem (map_aeval_matrix v ψ)) (siegel_arithmetic_action_mul g1 h_loc_19056), (map_aeval_matrix h_loc_19056 ψ).1.1.mul_left_cancel (by
      rw [← cm, ← mul_assoc, ← d, mul_assoc, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries (map_aeval_matrix v ψ)), q, mul_assoc])⟩
  obtain ⟨⟨w, k⟩, ⟨F, T, aeval_sum_eq_zero_iff, q⟩, -⟩ := J.W.move o PB h_le_5680 degree_weight_3 (map_eval_specialization b ι h_arg_1636) wn (eval_fixed_of_mem h_loc_19056) (continuous_at_period_matrix cm (analytic_at_det_of_entries h_loc_19056))
  have bracket_quadratic_form_le : K * k * T = 1 := by rw [mul_assoc, q, mul_nonsing_inv _ (analytic_at_det_of_entries h_loc_19056)]
  have definable_formula_exists_arrays : k⁻¹ = T * K := inv_eq_left_inv (by rw [mul_assoc]; exact mul_eq_one_comm.1 bracket_quadratic_form_le)
  have key : ∀ τ : B →+* A, τ.comp ι = .id A → ∀ x₃ Y₃, matrix_lift_condition a (Ideal.span {(p : A)}) x x₃ Y₃ → RingBifiltration e.H e.μ (Y₃ * K.map τ) →
      τ.comp w = x₃ ∧ τ.comp (ι.comp x') = x' ∧ ((k'.map ι)⁻¹ * coordinate_bounds_double_dim ψ ((K.map ψ)⁻¹ * (G.map ι * K)) (Γ.map ι * K) N * k).map τ =
        k'⁻¹ * coordinate_bounds_double_dim φ G Γ N * Y₃⁻¹ := fun τ d x₃ Y₃ y₃ f₃ => by
    have t' := self_adjoint_lie_projection_map aeval_sum_eq_zero_iff τ (pow_le_restrict_scalars τ)
    rw [← RingHom.comp_assoc, d] at t'
    obtain ⟨r1, rfl⟩ := J.W.lie_projection_unique o (J.deriv_eval_eq_sum_linear_coeff_mul_deriv t.1) (analytic_at_det_of_entries (map_aeval_matrix h_loc_19056 τ)).isRegular t'.1 t' (by
      rw [← Matrix.map_mul, ← definable_formula_exists_arrays]; exact induced_homology_map (exists_nonzero_product_inv_mem F.2.1 (analytic_at_det_of_entries F.1)) τ) (y₃ φ₀).1 (y₃ φ₀) f₃
    refine ⟨r1, by rw [← RingHom.comp_assoc, d]; rfl, ?_⟩
    rw [coordinate_bounds_mul_right_1 cm, ← coordinate_bounds_map h_arg_1636, ← map_weighted_eval_sum_iff (analytic_at_det_of_entries (filtered_condition_iff.1 F').1), ← mul_assoc, ← Matrix.map_mul, mul_assoc, ← inv_eq_left_inv bracket_quadratic_form_le,
      Matrix.map_mul, map_weighted_eval_sum_iff (isUnit_det_of_left_inverse bracket_quadratic_form_le)]
    exact congrArg (fun f : A →+* A => Matrix.map _ f * _) d
  obtain ⟨Y₀, y₀⟩ := J.exists_unique_self_adjoint_projection ha (J.deriv_eval_eq_sum_linear_coeff_mul_deriv t.1) (analytic_matrix_bounds_refl (x := x))
  obtain rfl : Y₀ = 1 := (J.projection_congruent_one ha (J.deriv_eval_eq_sum_linear_coeff_mul_deriv t.1) analytic_matrix_bounds_refl y₀).1.1.1.mul_eq_left.1
    (J.matrix_lift_unique_1 ha (J.deriv_eval_eq_sum_linear_coeff_mul_deriv t.1) analytic_matrix_bounds_refl (J.matrix_lift_trans ha (J.deriv_eval_eq_sum_linear_coeff_mul_deriv t.1) analytic_matrix_bounds_refl y₀ analytic_matrix_bounds_refl y₀) y₀)
  have c2 : (PowerSeries.constantCoeff.comp β).comp ι = .id A := by rw [RingHom.comp_assoc, c0]; rfl
  obtain ⟨r1, r2, add_le_mul_add_div⟩ := key _ c2 x 1 y₀ (by
    rw [conjugate_field_at _ c2, s0, zero_smul, smul_zero, PairedRepresentationBounds.ex_zero_2, mul_one]; exact complex_eigenspace_factorization.2 (diagonal_germ_bound (localized_indicator_weight_sub_eq e.μ).zero_mem _))
  obtain ⟨mul_pow_add_sq_le, polynomial_comparison, diff_integral_of_matrix_bounds⟩ := key _ c1 x₂ Y y (by rwa [conjugate_field_at _ c1, s1, one_smul])
  have := valuation_preserving_realization_map (J.compare_local_sections (N := N) ok c ha ha' m t (i := ι.comp j) PB h_le_5680 s₁ (by rw [← RingHom.comp_assoc, c0]) f1 f2 map_ring_bifiltration_exp_mul_exp
    ⟨⟨wn, pB.wn.2⟩, valuation_eq_one_of_mul_eq_one pB.up (padic_subfield_at_zero h_loc_19056), coeff_mul_sub_extremes_mem cm pB.adjoint_commutator_estimate⟩ (E.is_unit_of_invertible_change PB h_le_5680 degree_weight_3 wn pB.wn.1 cm (analytic_at_det_of_entries h_loc_19056) (is_unit_of_matrix_base_change u ι)) (is_unit_of_matrix_base_change u' ι) ⟨φ₀, l₀, F⟩
    (map_iterate_commute h_arg_1636 N G' ▸ matrix_endomorphism_map F' ι h_arg_1636) (by rwa [r1, r2, add_le_mul_add_div, inv_one, mul_one])) β₁
  rwa [mul_pow_add_sq_le, polynomial_comparison, diff_integral_of_matrix_bounds, ← RingHom.comp_assoc, c1] at this
omit ha' in
theorem exists_congruent_matrix_lift (r : BoundedProductRing e.toLoc) {G U f k c} (F : matrix_endomorphism_condition a r.φ₁ G f k) (w : differential_family_bound p e.H e.μ ⊤ U) (u : valuation_transform_condition e.H ⊤ c) (h : com_120 r.φ₁ U G c) :
    ∃ f' k' Y, matrix_endomorphism_condition a r.φ₁ U f' k' ∧ matrix_lift_condition a (Ideal.span {(p : BasePointFreeForms 1 e.W)}) f f' Y ∧ c * (k' * Y) = k := by
  obtain ⟨φ₀, l₀, shifted_commutator_sandwich_eq_zero, -, G₁, b, q⟩ := F
  obtain ⟨s, ⟨F, Y, t, d⟩, -⟩ := J.W.move (MonotoneOrbitBounds.affine_relations_of_lift e ha l₀) J.pS (J.lift_of_bounded_product r) (ring_condition_of_saturated_map r.matrix_bound_of_embedding_weights.2.2.2 (ring_condition_of_prime_span_maximal r.matrix_bound_of_embedding_weights.2.2.1)) b w (siegel_arithmetic_action_mul (eval_fixed_of_mem u) shifted_commutator_sandwich_eq_zero)
    (coeff_mul_sub_extremes_mem q (continuous_at_period_matrix h (analytic_at_det_of_entries u)))
  exact ⟨_, _, Y, ⟨φ₀, l₀, F⟩, matrix_lift_of_local_data t, by rw [d, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries u)]⟩
end AdicMatrixLiftingHypotheses

set_option maxHeartbeats 1000000 in
theorem eventually_analytic_orbit_relation (J : IntegralMatrixHypotheses AdicMatrixLiftingHypotheses) (integral_prime_property_1 : box_prime_integrality_condition) (ideal_condition_of_valuation_reduction : ideal_matrix_compatibility) : intermediate_field_matrix_condition_2 := (J.eve_100 (IntegralMatrixHypotheses.eve_100 integral_prime_property_1 ideal_condition_of_valuation_reduction)).mono fun {_ _ p _} e ⟨J, integral_prime_property_1, ideal_condition_of_valuation_reduction⟩ r ok N => by
  rintro ⟨b, h, h', G, G', Γ, extend_integer_vector⟩ P Q P' Q' h₂ _ h_arg_12012 ⟨⟨k₁, m₁, -, mk⟩, -, s⟩ valuation_eq_uniformizer_pow_2 quadratic_forms_eq_sum_embeddings sum_range_mul_projector v' ⟨c', mc', e'⟩ projective_realization_bound
  obtain ⟨G₀, G₀', γ, w, w', t, pr, ar, n, n'⟩ := id extend_integer_vector
  obtain ⟨U₀, v⟩ := J.exists_compatible_lie_congruences sum_range_mul_projector
  obtain ⟨c, rfl, ac⟩ : ∃ c : transform_compatible _ e.W, h₂ = h * c.map e.W.subtype ∧ valuation_transform_condition e.H ⊤ c := by
    obtain ⟨k₂, m₂, -, mk'⟩ := sum_range_mul_projector
    obtain ⟨k₃, m₃, q⟩ := (((integral_prime_property_1.2 P _ b mk).2.2.2.2.1 P' _ b mk').1 valuation_eq_uniformizer_pow_2).2
    obtain ⟨c, q', ac⟩ := (J.inv_mem_and_exists_lift (mul_mem (mul_mem m₁ m₃) (J.inv_mem_and_exists_lift m₂).1)).2
    exact ⟨c, by rw [q', ← mul_assoc, ← mul_assoc, ← q, mul_assoc, (J.preserves_sum_symplectic_forms (coordinate_valuation_data m₂)).1, mul_one], ac⟩
  obtain ⟨c', rfl, ac'⟩ := (J.inv_mem_and_exists_lift mc').2
  subst e'
  have c1 := J.matrix_compatibility_of_twist w.1 w.2.2 v.2.2
  have c2 := J.matrix_compatibility_of_twist w'.1 w'.2.2 v'.2.2
  have E := J.g_of_lefschetz_and_symmetric_operators J.ad_mul_vec_decomposition
  obtain ⟨d, ad, hd⟩ := E.exists_weighted_intertwiner J.ad_mul_vec_decomposition.1 (exists_section_derivative_matrix J.ad_mul_vec_decomposition) ac (E.low J.ad_mul_vec_decomposition J.has_lift (ring_condition_of_prime_span_maximal (J.maximal_ideal_eq_span_prime ▸ IsLocalRing.maximalIdeal.isMaximal _)) v.2.1 w.2.1 c1)
  obtain ⟨S, S', a₂, q, q'⟩ := conj (RingHom.ext r.exists_uniform_valuation_bound_of_is_algebraic.1.2.2.2) ac ac' ad hd c1 c2 ar
  have p₀ : Pair p e.H e.μ ⊤ e.valuation_ring_endomorphism N U₀ h_arg_12012 (c'⁻¹ * γ * c) := ⟨⟨v.2.1, v'.2.1⟩, padic_subfield_mul_transform (eval_fixed_of_mem ac') pr.up ac,
    coeff_mul_sub_extremes_mem c1 (coeff_mul_sub_extremes_mem pr.adjoint_commutator_estimate (continuous_at_period_matrix c2 (analytic_at_det_of_entries ac')))⟩
  have p₁ := J.analytic_at_orbit_coordinates _ N _ _ _ pr 1 _ _ _ _ r.exists_uniform_valuation_bound_of_is_algebraic.1 ar
  have p₂ := J.analytic_at_orbit_coordinates _ N _ _ _ p₀ 1 _ _ _ _ r.exists_uniform_valuation_bound_of_is_algebraic.1 a₂
  have quotient_valuation_subring : ∀ G, ¬ (p : BasePointFreeForms 1 e.W) ∣ exists_open_root_multiplicity_bound e.H e.μ G → IsUnit (exists_open_root_multiplicity_bound e.H e.μ (G.map r.ι)) := fun G n => by rw [base_change_compatibility_map]; exact is_unit_of_not_dvd_1 n
  have nz : ∀ S G c, differential_family_bound p e.H e.μ ⊤ S → differential_family_bound p e.H e.μ ⊤ G → com_120 r.φ₁ S G c → valuation_transform_condition e.H ⊤ c → ¬ (p : BasePointFreeForms 1 e.W) ∣ exists_open_root_multiplicity_bound e.H e.μ G →
      ¬ (p : BasePointFreeForms 1 e.W) ∣ exists_open_root_multiplicity_bound e.H e.μ S := fun S G c a b q u n d => has_prescribed_valuation_weights_1.exists_fixed_tripotent_of_idempotent r ((J.g_of_lefschetz_and_symmetric_operators r.matrix_bound_of_embedding_weights.1).is_unit_of_invertible_change r.matrix_bound_of_embedding_weights.1 r.matrix_bound_of_embedding_weights.2.1 (ring_condition_of_prime_span_maximal r.matrix_bound_of_embedding_weights.2.2.1)
    (eventually_comap_eq a _) (eventually_comap_eq b _) (map_of_intertwining q r.ι r.exists_uniform_valuation_bound_of_is_algebraic.2.1) (analytic_at_det_of_entries (map_aeval_matrix u _)) (quotient_valuation_subring G n)) (by rw [base_change_compatibility_map]; simpa using map_dvd r.ι d)
  refine ⟨⟨b, _, _, S, S', _, U₀, h_arg_12012, _, v, v', by
    rw [mul_assoc, ← Matrix.map_mul, mul_assoc c'⁻¹, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries ac'), Matrix.map_mul, ← mul_assoc, t,
      smul_mul_assoc], p₀, a₂, nz _ _ _ p₂.wn.1 p₁.wn.1 q (map_aeval_matrix ac _) n, nz _ _ _ p₂.wn.2 p₁.wn.2 q' (map_aeval_matrix ac' _) n'⟩,
    rfl, rfl, rfl, sum_range_mul_projector, projective_realization_bound, fun M scaled_observable_family => ?_⟩
  obtain ⟨P₁, Q₁, a, a', _, _, e1, e2, ha, ha', m, m', f, k, f', k', rfl, rfl, ⟨F, O⟩, ⟨F', O'⟩, transcendence_basis_specialization_step⟩ := s M scaled_observable_family
  dsimp only at F O F' O' transcendence_basis_specialization_step
  have ne : ∀ P P' P₁ : WittCoordinateLift e, rational_matrix_point_condition P P' → Eq P P₁ → rational_matrix_point_condition P₁ P' := fun P P' P₁ n q => (integral_prime_property_1.1 _ _ ((integral_prime_property_1.1 _ _ (integral_prime_property_1.1 _ _ n).1).2.1 _ (.inr q))).1
  have theta_conjugation_inverse_matrix := map_aeval_matrix (map_aeval_matrix ac' C) (r.φ₁ ^ N)
  obtain ⟨f₂, k₂, Y, F₂, y, rfl⟩ := J.exists_congruent_matrix_lift ha r F p₂.wn.1 (map_aeval_matrix ac C) q
  obtain ⟨f₂', k₂', Y', F₂', y', rfl⟩ := J.exists_congruent_matrix_lift ha' r F' (eventually_comap_eq p₂.wn.2 (r.φ₁ ^ N)) theta_conjugation_inverse_matrix
    (map_of_intertwining q' _ ((pow_succ' r.φ₁ N).symm.trans (pow_succ r.φ₁ N)))
  obtain ⟨P₂, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := ideal_condition_of_valuation_reduction M scaled_observable_family a ha P₁ P' b _ h _ _ _ _ _ m O (ne _ _ _ valuation_eq_uniformizer_pow_2 e1) sum_range_mul_projector (matrix_lift_map y constantCoeff (pow_le_restrict_scalars _))
    (map_aeval_matrix (filtered_condition_iff.1 F₂).1 _) (induced_homology_map (filtered_condition_iff.1 F₂).2.1 _) (by simp only [Matrix.map_mul, mul_assoc]; rfl)
  obtain ⟨Q₂, backward_orbit_level_compatibility, h_loc_24544, h_arg_9729, h_arg_9795⟩ := ideal_condition_of_valuation_reduction M scaled_observable_family a' ha' Q₁ Q' b _ _ _ _ _ _ _ m' O' (ne _ _ _ quadratic_forms_eq_sum_embeddings e2) projective_realization_bound (matrix_lift_map y' constantCoeff (pow_le_restrict_scalars _))
    (map_aeval_matrix (filtered_condition_iff.1 F₂').1 _) (induced_homology_map (filtered_condition_iff.1 F₂').2.1 _) (by
      simp only [Matrix.map_mul, mul_assoc, map_iterated_valuation_endomorphism, map_iterate_commute (constant_coeff_commutes_with_lift r)]; rfl)
  refine ⟨P₂, Q₂, a, a', _, _, g1, backward_orbit_level_compatibility, ha, ha', g2, h_loc_24544, f₂, k₂, f₂', k₂', rfl, rfl, ⟨F₂, level_subgroup_of_matrix_and_polynomial⟩, ⟨F₂', h_arg_9795⟩, ?_⟩
  show power_series_matrix_condition a a' r N (Q₂.a * P₂.a⁻¹) f₂ f₂' (k₂'⁻¹ * coordinate_bounds_double_dim r.φ₁ S ((c'.map C)⁻¹ * Γ * c.map C) N * k₂)
  clear * - J ok F F' y y' transcendence_basis_specialization_step ha ha' p₁ q quotient_valuation_subring nz n n' m m' g2 lift_compatibility_of_intertwining h_arg_9729 ac' scaled_observable_family
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, G₁, ⟨φ₀, l₀, b₁⟩, q₁⟩ := filtered_condition_iff.1 F
  have w₁ := J.differential_bound_of_compatible ha J.pS (J.lift_of_bounded_product r) ⟨φ₀, l₀, b₁⟩
  have coordinate_local_weight := (J.projection_congruent_one ha (J.deriv_eval_eq_sum_linear_coeff_mul_deriv J.pS) (y φ₀).1 y).1
  have h_loc_22754 := (J.projection_congruent_one ha' (J.deriv_eval_eq_sum_linear_coeff_mul_deriv J.pS) (y' (.id _)).1 y').1
  have pp : Pair p e.H e.μ ⊤ r.φ₁ N G₁ G' (Γ * _) := ⟨⟨w₁, p₁.wn.2⟩, valuation_eq_one_of_mul_eq_one p₁.up (padic_subfield_at_zero shifted_commutator_sandwich_eq_zero), coeff_mul_sub_extremes_mem q₁ p₁.adjoint_commutator_estimate⟩
  have F₃ := matrix_endomorphism_map F' r.ι r.exists_uniform_valuation_bound_of_is_algebraic.2.1
  rw [map_iterate_commute r.exists_uniform_valuation_bound_of_is_algebraic.2.1] at F₃
  obtain ⟨z, Z, tendsto_padic_of_pow_dvd_sub, s⟩ := J.realization_mul_right ha' r.matrix_bound_of_embedding_weights.1 (J.laurent_specialization_comparison ha ha' ok (scaled_observable_family.pow_left 2) (K.mul_mem_matrix_set m' (K.inv_mem_matrix_set J.binary_cubic_covariant_holds m)) (matrix_bound_of_embedding_weights r)
    (exists_vector_pair_of_map pp r.exists_uniform_valuation_bound_of_is_algebraic.2.1) (quotient_valuation_subring _ (nz _ _ _ w₁ p₁.wn.1 q₁ shifted_commutator_sandwich_eq_zero n)) (quotient_valuation_subring _ n')
    ⟨φ₀, l₀, map_eval_specialization b₁ r.ι r.exists_uniform_valuation_bound_of_is_algebraic.2.1⟩ F₃ (matrix_lift_map y r.ι (pow_le_restrict_scalars _)) (by
      rw [← coordinate_bounds_map r.exists_uniform_valuation_bound_of_is_algebraic.2.1, coordinate_bounds_mul_right_1 q₁, ← map_weighted_eval_sum_iff (analytic_at_det_of_entries (filtered_condition_iff.1 F').1), ← Matrix.map_mul, ← mul_assoc]; exact transcendence_basis_specialization_step)) (matrix_lift_map y' r.ι (pow_le_restrict_scalars _))
  refine ⟨z, Z, tendsto_padic_of_pow_dvd_sub, subspace_weight_mono (κ := Q₁.a * P₁.a⁻¹) (valuation_condition_iff_cartier_1.2 fun q => (valuation_condition_iff_cartier_1.1 h_arg_9729 q).coeff_mul_sub_extremes_mem ?_ (norm_nonneg _) (K.cartier_operator_and_inv m') (K.cartier_operator_and_inv (K.inv_mem_matrix_set J.binary_cubic_covariant_holds g2))) ?_⟩
  · have := ((K.cartier_operator_and_inv (K.inv_mem_matrix_set J.binary_cubic_covariant_holds m)).mul (valuation_condition_iff_cartier_1.1 lift_compatibility_of_intertwining q).symm zero_le_one (norm_nonneg _)).mul (K.cartier_operator_and_inv (K.inv_mem_matrix_set J.binary_cubic_covariant_holds g2))
      (by positivity) zero_le_one
    rwa [one_mul, mul_one, mul_sub, sub_mul, mul_assoc, K.mul_inv_of_mem_fiber J.binary_cubic_covariant_holds g2.1, K.inv_mul_of_mem_fiber J.binary_cubic_covariant_holds m.1, mul_one, one_mul] at this
  rw [← coordinate_bounds_map r.exists_uniform_valuation_bound_of_is_algebraic.2.1, coordinate_bounds_mul_right_1 q₁, ← map_weighted_eval_sum_iff (analytic_at_det_of_entries (filtered_condition_iff.1 F').1), ← map_weighted_eval_sum_iff (analytic_at_det_of_entries coordinate_local_weight), ← Matrix.map_mul, ← Matrix.map_mul,
    ← Matrix.map_mul] at s
  convert s using 3
  rw [coordinate_bounds_mul_right_1 q]
  simp only [coordinate_bounds_double_dim, Matrix.map_mul, map_weighted_eval_sum_iff (analytic_at_det_of_entries (map_aeval_matrix ac' C)), Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv _ (analytic_at_det_of_entries coordinate_local_weight), mul_one,
    mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries h_loc_22754)]

end finite_scale_index.RankedValueSpace.BoundedLieFiltration
