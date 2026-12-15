import P.ArithmeticAction_M57438
import P.PolynomialExpressionBoundMapOfMonomial_M36673
import P.HomogeneousVanishingBound_M68019

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.coordinate_neighborhood
open Matrix Complex Sym_100.B finite_scale_index.RationalBoxApproximation Filter Topology Metric
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal GermExpressionBound PlaceSpecialization exi_130 complex_of_rooted_direction_system exists_derivation_over_algebraic_extension toR toC stacked_period_matrix den witt_function_condition)
open finite_scale_index.analytic_on_complex_ball (local_parameter)
variable {g : ℕ}

theorem character_power_eq_determinant_power {m q : ℕ} (f : WittCoordinateLift (m + 1) →* ℂ) (h : ∀ c : ℂ, f (c • 1) = c ^ q) (a : WittCoordinateLift (m + 1)) (d : a.det ≠ 0) :
    f a ^ (m + 1) = a.det ^ q := by
  have z : ∀ u : WittCoordinateLift (m + 1), u.det ≠ 0 → f u ≠ 0 := fun u p => (((isUnit_iff_isUnit_det u).2 p.isUnit).map f).ne_zero
  have exists_alg_equiv_of_fixed_values : ∀ u a a' : WittCoordinateLift (m + 1), u.det ≠ 0 → u * a = a' * u → f a = f a' := fun u a a' p e =>
    mul_left_cancel₀ (z u p) (by rw [← map_mul, e, map_mul, mul_comm])
  refine diagonal_transvection_induction_of_det_ne_zero (fun a => f a ^ (m + 1) = a.det ^ q) a d (fun D _ => ?_)
    (fun ⟨i, j, weighted_polynomial_degree, c⟩ => ?_) fun A B _ _ p p' => by rw [map_mul, det_mul, mul_pow, mul_pow, p, p']
  · have k : ∀ c, f (diagonal D) = f (diagonal fun p => D (p + c)) := fun c =>
      exists_alg_equiv_of_fixed_values ((1 : WittCoordinateLift (m + 1)).submatrix (Equiv.addRight c) id) _ _ (by
        rw [det_permute, det_one, mul_one]; exact Int.cast_ne_zero.2 (Units.ne_zero _)) (Matrix.ext fun p r => by
          rw [mul_diagonal, diagonal_mul]
          by_cases e : p + c = r <;> simp [one_apply, e])
    have := map_prod (f.comp (diagonalRingHom (Fin (m + 1)) ℂ : (Fin (m + 1) → ℂ) →* _)) (fun c p => D (p + c)) Finset.univ
    rw [show (∏ c, fun p => D (p + c)) = fun _ => ∏ p, D p from funext fun p =>
      (Finset.prod_apply _ _ _).trans (Equiv.prod_comp (Equiv.addLeft p) D)] at this
    rw [det_diagonal, ← h, smul_one_eq_diagonal]
    refine Eq.trans ?_ this.symm
    rw [← Fin.prod_const]
    exact Finset.prod_congr rfl fun c _ => k c
  · change f (transvection i j c) ^ _ = (transvection i j c).det ^ q
    have d1 := det_transvection_of_ne i j weighted_polynomial_degree c
    have := exists_alg_equiv_of_fixed_values (diagonal fun p => if i = p then 2 else 1) (transvection i j c) (transvection i j (c + c)) (by
      rw [det_diagonal]; simp) (Matrix.ext fun p r => by
        rw [mul_diagonal, diagonal_mul]
        simp only [transvection, Matrix.add_apply, one_apply, single_apply]
        split_ifs <;> first | ring1 | (exfalso; grind))
    rw [← transvection_mul_transvection_same i j weighted_polynomial_degree, map_mul] at this
    rw [d1, one_pow, mul_left_cancel₀ (z _ (d1 ▸ one_ne_zero)) (this.symm.trans (mul_one _).symm), one_pow]

def witt_linear_map (τ : WittCoordinateLift g) : WittCoordinateLift g →ₗ[ℂ] upper_half_plane_relation g ℂ := ⟨⟨fun s => stacked_period_matrix τ * s * ((stacked_period_matrix τ)ᵀ * J (Fin g) ℂ), fun _ _ => by
  rw [Matrix.mul_add, Matrix.add_mul]⟩, fun _ _ => (congrArg (· * _) (Matrix.mul_smul _ _ _)).trans (Matrix.smul_mul _ _ _)⟩
theorem witt_linear_map_eq (τ s : WittCoordinateLift g) : witt_linear_map τ s = stacked_period_matrix τ * s * ((stacked_period_matrix τ)ᵀ * J (Fin g) ℂ) := rfl
theorem symmetric_lift_specialization (τ : WittCoordinateLift g) {s : WittCoordinateLift g} (h : s.IsSymm) : PlaceSpecialization (witt_linear_map τ s) := by
  simp only [PlaceSpecialization, witt_linear_map_eq, transpose_mul, transpose_transpose, J_transpose, h.eq, Matrix.neg_mul, Matrix.mul_assoc, neg_add_cancel]
theorem eq_zero_of_witt_linear_map_eq_zero (τ s : WittCoordinateLift g) (h : witt_linear_map τ s = 0) : s = 0 := by
  have e : fromCols (0 : WittCoordinateLift g) (1 : WittCoordinateLift g) * stacked_period_matrix τ = 1 := by simp [stacked_period_matrix, fromCols_mul_fromRows]
  have := congrArg (fun M => fromCols (0 : WittCoordinateLift g) (1 : WittCoordinateLift g) * (M * J (Fin g) ℂ) * (fromCols (0 : WittCoordinateLift g) (1 : WittCoordinateLift g))ᵀ) h
  simp only [witt_linear_map_eq, Matrix.mul_assoc _ _ (J (Fin g) ℂ), J_squared, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_neg, Matrix.mul_one,
    Matrix.neg_mul, neg_eq_zero] at this
  rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.mul_assoc, ← transpose_mul, e, transpose_one, one_mul, mul_one] at this
theorem complex_lift_scalar_identity {τ : WittCoordinateLift g} (t : τ ∈ exi_130 g) (s : WittCoordinateLift g) : toC (complex_of_rooted_direction_system τ) * witt_linear_map τ s - witt_linear_map τ s * toC (complex_of_rooted_direction_system τ) = (2 : ℂ) • I • witt_linear_map τ s := by
  obtain ⟨a, -, -, b⟩ := differential_continuity_condition.ClosedProjectiveEmbedding.symplectic_period_identities t
  rw [witt_linear_map_eq, Matrix.mul_assoc _ _ (toC _), Matrix.mul_assoc _ _ (toC _), ← b, ← transpose_mul, Matrix.mul_assoc (J _ _), a,
    ← Matrix.mul_assoc (toC _), ← Matrix.mul_assoc (toC _), a, Matrix.mul_smul, transpose_smul, transpose_mul, J_transpose,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg, Matrix.mul_neg, smul_neg, sub_neg_eq_add, two_smul]
theorem period_lift_equivariance (β : GermExpressionBound g) {τ : WittCoordinateLift g} (t : τ ∈ exi_130 g) (s : WittCoordinateLift g) : β.1.map (Int.castRingHom ℂ) * witt_linear_map τ s =
    witt_linear_map (SiegelGeometry.arithmeticAction_1 β.1 τ) (den β.1 τ * s * (den β.1 τ)ᵀ) * β.1.map (Int.castRingHom ℂ) := by
  have a : β.1.map (Int.castRingHom ℂ) * stacked_period_matrix τ = stacked_period_matrix (SiegelGeometry.arithmeticAction_1 β.1 τ) * den β.1 τ := by
    rw [← fromBlocks_toBlocks (β.1.map _), stacked_period_matrix, stacked_period_matrix, fromBlocks_mul_fromRows, fromRows_mul, SiegelGeometry.arithmeticAction_1,
      nonsing_inv_mul_cancel_right _ _ (((SiegelGeometry.nondegenerate_matrix_conditions_hold g).2.1 β).2 τ t).1.isUnit, mul_one, mul_one, one_mul]
    rfl
  have b := congrArg (Int.castRingHom ℂ).mapMatrix (SymplecticGroup.mem_iff'.1 β.2)
  rw [map_mul, map_mul, show (Int.castRingHom ℂ).mapMatrix (J (Fin g) ℤ) = J (Fin g) ℂ by
    ext (i | i) (j | j) <;> simp [J, one_apply]] at b
  replace b : (β.1.map (Int.castRingHom ℂ))ᵀ * (J (Fin g) ℂ * β.1.map (Int.castRingHom ℂ)) = J (Fin g) ℂ :=
    (mul_assoc _ _ _).symm.trans b
  simp only [witt_linear_map_eq, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (den β.1 τ)ᵀ, ← transpose_mul, ← Matrix.mul_assoc _ (den β.1 τ), ← a, transpose_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, b]
theorem witt_linear_evaluation_mem_subring {A : Type} {R : Subring (A → ℂ)} (c : ∀ z, (fun _ => z) ∈ R) {t : A → WittCoordinateLift g} (h : ∀ i j, (fun a => t a i j) ∈ R)
    (φ : upper_half_plane_relation g ℂ →ₗ[ℂ] ℂ) (s : WittCoordinateLift g) : (fun a => φ (witt_linear_map (t a) s)) ∈ R := by
  have e : ∀ M, φ M = ∑ p, ∑ q, M p q * φ (single p q 1) := fun M => by
    conv_lhs => rw [matrix_eq_sum_single M]
    simp only [map_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]
  have o : ∀ p q, (fun a => stacked_period_matrix (t a) p q) ∈ R := Sum.rec h fun p q => c ((1 : WittCoordinateLift g) p q)
  rw [funext fun a => e (witt_linear_map (t a) s)]
  simp only [witt_linear_map_eq, Matrix.mul_apply, transpose_apply]
  exact pointwise_sum_mem fun p _ => pointwise_sum_mem fun q _ => mul_mem (pointwise_sum_mem fun _ _ => mul_mem (pointwise_sum_mem fun _ _ => mul_mem (o _ _) (c _))
    (pointwise_sum_mem fun _ _ => mul_mem (o _ _) (c _))) (c _)
def abs_val_form_le (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] : Subring (E → ℂ) where
  carrier := {f | Differentiable ℂ f}
  one_mem' := differentiable_const _
  zero_mem' := differentiable_const _
  neg_mem' := Differentiable.neg
  mul_mem' := Differentiable.mul
  add_mem' := Differentiable.add

variable {D : IsHypersurfacePresentation} {b : Fin D.n → upper_half_plane_relation g ℤ} {π : WittCoordinateLift g → complex_coordinate_condition D.n ℝ} (h : PadicComplexRealization D b π)
include h
theorem PadicComplexRealization.local_orbit_comparison : ∃ c : Sym_100.SeparatingFormFamily D.L D.y₀ g 0, (∀ τ ∈ exi_130 g, c.LocalAutomorphismCompatibility τ (π τ)) ∧ ∀ Y, PlaceSpecialization Y → Y ∈ SiegelGeometry.derivation_residue_set c.transfer_derivation_bounds := by
  obtain ⟨τ₀, t₀, e⟩ := h.bij.2.2 (exists_valuation_adapted_coordinates D)
  let c : Sym_100.SeparatingFormFamily D.L D.y₀ g 0 := ⟨fun i => exists_derivation_over_algebraic_extension (b i), Fin.elim0, Fin.elim0, τ₀,
    Fintype.linearIndependent_iff.2 fun x e => congrFun (h.common_multiple_map_injective (R := ℚ) (a₁ := x) (a₂ := 0) (e.trans (map_zero _).symm)),
    fun i j => by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (h.lie i j)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm),
    fun i => finite_span_of_bounded_images (Int.castRingHom ℚ) (h.sp i), fun k => k.elim0, fun k => k.elim0, t₀,
    (((SiegelGeometry.coefficient_norm_estimate g).1 _ t₀).2.2.2.2 _).2 (by rw [Fin.sum_univ_zero, add_zero, h.complex_of_rooted_direction_system _ t₀, fixed_pair_count, e]; simp only [map_rat_cast_int_matrix])⟩
  have r : ∀ x, real_linear_combination ℝ c x = commute_or_bounded_common_multiple ℝ b x := fun x => by rw [coordinate_map_eq_sum, fixed_pair_count]; simp only [c, map_rat_cast_int_matrix]
  refine ⟨c, fun τ t => local_automorphism_compatibility_of_eq c SiegelGeometry.coefficient_norm_estimate t ?_, fun Y y => ?_⟩
  · rw [translation_cocycle_identity, residue_element_eq_sum, Fin.sum_univ_zero, add_zero, r, h.complex_of_rooted_direction_system τ t]
  · obtain ⟨x, rfl⟩ := h.exists_specialization_preimage y
    exact (mem_real_span_of_rational_duals c _).2 ⟨x, 0, by rw [map_zero, add_zero, r]⟩
theorem PadicComplexRealization.sym : ∃ S : Submodule ℂ (WittCoordinateLift g), (∀ s, s ∈ S ↔ s.IsSymm) ∧ Module.finrank ℂ S = mollify_support_and_fderiv D.L D.y₀ := by
  obtain ⟨c, -, y⟩ := h.local_orbit_comparison
  obtain ⟨a1, -, -, a2⟩ := SiegelGeometry.padic_lie_comparison g _ c.mem
  obtain ⟨s1, -, s2, -⟩ := a2 _ ((SiegelGeometry.polynomial_continuity_holds g _).2.1 _ (valuation_bound_of_canonical_data SiegelGeometry.exponential_coordinate_list_holds (local_automorphism_compatibility c SiegelGeometry.coefficient_norm_estimate))).1
  exact ⟨_, fun s => (s1 s).trans ⟨And.left, fun u => ⟨u, y _ (a1 s u).1⟩⟩,
    s2.trans (is_transcendence_basis_sum_elim SiegelGeometry.coefficient_norm_estimate SiegelGeometry.exponential_coordinate_list_holds g _ 0 _ _ c D.mem).2.2.1.symm⟩
theorem PadicComplexRealization.exists_homogeneous_of_bounded_polynomial : ∃ (F : WittCoordinateLift g → DifferentialGeneratingSystem D.L D.y₀) (p q : ℕ), 0 < p ∧ 0 < q ∧ (∀ i j, ∃ (φ : upper_half_plane_relation g ℂ →ₗ[ℂ] ℂ) (s : WittCoordinateLift g), ∀ τ,
    F τ i j = φ (witt_linear_map τ s)) ∧ ∀ τ ∈ exi_130 g, IntegralDifferentialBasis D.L D.y₀ (π τ) (F τ) ∧ ∀ (β : GermExpressionBound g) (γ : matrix_transformation_group D.n), CompatibleLevelOperators b β.1 γ.1 →
      ∃ u : Matrix _ _ ℂ, local_parameter D γ * of (F τ) = of (F (SiegelGeometry.arithmeticAction_1 β.1 τ)) * u ∧ u.det ^ p = (den β.1 τ).det ^ q := by
  obtain ⟨S, s, weighted_characteristic_integral⟩ := h.sym
  let B := Module.finBasisOfFinrankEq ℂ S weighted_characteristic_integral
  obtain ⟨l, hl⟩ := (commute_or_bounded_common_multiple ℂ b).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h.common_multiple_map_injective)
  let cg : WittCoordinateLift g →* Module.End ℂ S := ⟨⟨fun a => (LinearMap.mulLeftRight ℂ (a, aᵀ)).restrict fun x u => (s _).2 (by
      rw [LinearMap.mulLeftRight_apply, IsSymm, transpose_mul, transpose_mul, transpose_transpose, ((s x).1 u).eq, mul_assoc]),
    LinearMap.ext fun x => Subtype.ext (show 1 * x.1 * 1ᵀ = x.1 by rw [transpose_one, one_mul, mul_one])⟩,
    fun a a' => LinearMap.ext fun x => Subtype.ext (show a * a' * x.1 * (a * a')ᵀ = a * (a' * x.1 * a'ᵀ) * aᵀ by
      simp only [transpose_mul, mul_assoc])⟩
  obtain ⟨p, q, p0, q0, exists_coordinate_slice_degree_lt_three⟩ : ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ a : WittCoordinateLift g, a.det ≠ 0 → LinearMap.det (cg a) ^ p = a.det ^ q := by
    cases g with
    | zero => exact ⟨1, 1, one_pos, one_pos, fun a _ => by rw [Subsingleton.elim a 1, map_one, map_one, det_one]⟩
    | succ m =>
      have : Nontrivial S := ⟨⟨1, (s _).2 isSymm_one⟩, 0, fun e => one_ne_zero (congrArg Subtype.val e)⟩
      refine ⟨m + 1, 2 * Module.finrank ℂ S, m.succ_pos, mul_pos two_pos Module.finrank_pos,
        character_power_eq_determinant_power (LinearMap.det.comp cg) fun c => ?_⟩
      rw [MonoidHom.comp_apply, show cg (c • 1) = c ^ 2 • 1 from LinearMap.ext fun x => Subtype.ext
        (show c • 1 * x.1 * (c • 1)ᵀ = c ^ 2 • x.1 by
          rw [transpose_smul, transpose_one, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_smul, pow_two]),
        LinearMap.det_smul, map_one, mul_one, pow_mul]
  have k : ∀ τ x, commute_or_bounded_common_multiple ℂ b ((of fun i j => l (witt_linear_map τ (B j)) i) *ᵥ x) = witt_linear_map τ (B.equivFun.symm x) := fun τ x => by
    obtain ⟨z, e⟩ := h.exists_specialization_preimage (symmetric_lift_specialization τ ((s _).1 (B.equivFun.symm x).2))
    rw [← e, ← show l (commute_or_bounded_common_multiple ℂ b z) = z from LinearMap.congr_fun hl z, e, Module.Basis.equivFun_symm_apply, Submodule.coe_sum, map_sum,
      map_sum]
    exact congrArg _ (funext fun i => by simp [mulVec, dotProduct, Finset.sum_apply, mul_comm])
  have homogeneous_relation_matrix : ∀ {A A' : Matrix (Fin D.n) (Fin (mollify_support_and_fderiv D.L D.y₀)) ℂ}, (∀ x, commute_or_bounded_common_multiple ℂ b (A *ᵥ x) = commute_or_bounded_common_multiple ℂ b (A' *ᵥ x)) → A = A' := fun e =>
    Matrix.ext fun i j => by simpa using congrFun (h.common_multiple_map_injective (e (Pi.single j 1))) i
  refine ⟨fun τ i j => l (witt_linear_map τ (B j)) i, p, q, p0, q0, fun i j => ⟨LinearMap.proj i ∘ₗ l, B j, fun _ => rfl⟩, fun τ t =>
    ⟨⟨h.bij.1 t, homogeneous_relation_matrix fun x => smul_right_injective _ (two_ne_zero (α := ℂ)) ?_, ?_⟩, fun β γ a =>
      ⟨LinearMap.toMatrix B B (cg (den β.1 τ)), homogeneous_relation_matrix fun x => analytic_growth_of_local_bounds (w := β.1.map (Int.castRingHom ℂ)) (w' := β⁻¹.1.map (Int.castRingHom ℂ))
        (by rw [← Matrix.map_mul, SiegelGeometry.scaled_corrections_mem_valuation_subring.val_mul_inv_val]; exact map_one (Int.castRingHom ℂ).mapMatrix) ?_,
        by rw [LinearMap.det_toMatrix, exists_coordinate_slice_degree_lt_three _ (((SiegelGeometry.nondegenerate_matrix_conditions_hold g).2.1 β).2 τ t).1]⟩⟩⟩
  · have e : toC (SiegelGeometry.complex_of_rooted_direction_system τ) = (2 : ℂ) • commute_or_bounded_common_multiple ℂ b fun i => π τ i := by
      rw [h.complex_of_rooted_direction_system τ t, ← map_smul, ← map_smul]
      exact (map_common_multiple ofRealHom _).trans (congrArg _ (funext fun i => by simp))
    change (2 : ℂ) • _ = (2 : ℂ) • _
    rw [← mulVec_mulVec, Sym_100.MatrixDifferential.intertwine_transformed_weight, h.exists_integral_commutator_expansion, smul_mulVec, map_smul, k, ← complex_lift_scalar_identity t, e, smul_sub, smul_mul_assoc, mul_smul_comm]
  · refine (LinearMap.finrank_range_of_inj ((injective_iff_map_eq_zero _).2 fun x e => ?_)).trans (Module.finrank_fin_fun ℂ)
    exact B.equivFun.symm.map_eq_zero_iff.1 (Subtype.ext (eq_zero_of_witt_linear_map_eq_zero τ _ ((k τ x).symm.trans ((congrArg _ e).trans (map_zero _)))))
  · obtain ⟨z, rfl⟩ := B.equivFun.surjective x
    refine Eq.trans ?_ (congrArg (fun y => commute_or_bounded_common_multiple ℂ b y * _) (mulVec_mulVec _ _ _))
    rw [← mulVec_mulVec, k, show LinearMap.toMatrix B B (cg (den β.1 τ)) *ᵥ B.equivFun z =
      B.equivFun (cg (den β.1 τ) z) from LinearMap.toMatrix_mulVec_repr B B _ z, LinearEquiv.symm_apply_apply]
    refine (a.map (Int.castRingHom ℂ) _).symm.trans ?_
    rw [k, LinearEquiv.symm_apply_apply, period_lift_equivariance β t]
    rfl

variable {t : complex_coordinate_condition D.n ℝ → WittCoordinateLift g} (ht : ∀ τ ∈ exi_130 g, t (π τ) = τ)
include ht
theorem PadicComplexRealization.dyadic_quadratic_valuation_bound (fr : weighted_irreducibility_automorphism_condition) (exists_valuation_comparison_family : Sym_100.dehomogenization_coeff_spec_1) {f : WittCoordinateLift g → ℂ} (a : witt_function_condition f) (p : differential_continuity_condition.rational_box_matrix_norm_bound.witt_coordinate_bound_2 fun τ => ‖f τ‖) : (fun y => f (t y)) ∈ RationalBoxApproximation.dyadic_quadratic_valuation_bound D := by
  obtain ⟨c, o, -⟩ := h.local_orbit_comparison
  obtain ⟨_, T, _, -, ana_103, -, k⟩ := exists_valuation_comparison_family g _ 0 _ _ c D.mem
  obtain ⟨B, _, _, _, -, -, -, k'⟩ := fr D
  have e : ∀ τ ∈ exi_130 g, of (T fun i j => ∑ l, D.e2 (D.co D.y₀ (π τ)) i l * B l j) = τ := fun τ m =>
    ((k τ _ (o τ m)).2.2 _ (k' _ (h.bij.1 m)).1).1
  refine ⟨⟨fun ξ => f (of (T fun i j => ∑ l, D.e2 ξ i l * B l j)), a.comp (ana_103.differentiableOn.comp
    (Differentiable.differentiableOn (differentiable_pi.2 fun i => differentiable_pi.2 fun j => pointwise_sum_mem (R := abs_val_form_le _) fun l _ =>
      mul_mem (fun ξ => (analytic_at_matrix_entry ξ i l).differentiableAt) (differentiable_const _))) ?_) ?_, fun y m₀ => ?_⟩, ?_⟩
  · rintro _ ⟨y, m, rfl⟩
    exact ⟨y, (k' y m).1⟩
  · rintro _ ⟨y, m₀, rfl⟩
    obtain ⟨τ, m, rfl⟩ := h.bij.2.2 m₀
    exact (congrArg (· ∈ exi_130 g) (e τ m)).mpr m
  · obtain ⟨τ, m, rfl⟩ := h.bij.2.2 m₀
    exact congrArg f ((ht τ m).trans (e τ m).symm)
  · obtain ⟨C, n, c0, p⟩ := p
    have r : ReducedPeriodMatrixBounds D.X fun y => (2 : ℝ) • commute_or_bounded_common_multiple ℝ b y := fun i j => by
      simp only [fixed_pair_count, Matrix.smul_apply, Matrix.sum_apply]
      exact mul_mem (const_mem_function_subring _) (pointwise_sum_mem fun l _ => mul_mem ⟨1, 1, fun y _ => (norm_le_pi_norm y l).trans (by simp)⟩ (const_mem_function_subring _))
    obtain ⟨C', n', p'⟩ := mul_mem (const_mem_function_subring C) (pow_mem (add_mem (const_mem_function_subring 1) (pointwise_sum_mem (s := Finset.univ) fun i _ =>
      ReducedPeriodMatrixBounds.mul (A := fun y => ((2 : ℝ) • commute_or_bounded_common_multiple ℝ b y)ᵀ) (fun i j => r j i) r i i)) n)
    refine ⟨C', n', fun y m₀ => le_trans ?_ ((le_abs_self _).trans (p' y m₀))⟩
    obtain ⟨τ, m, rfl⟩ := h.bij.2.2 m₀
    have := (le_abs_self _).trans (p τ m)
    rw [differential_continuity_condition.rational_box_matrix_norm_bound.hom_200, h.complex_of_rooted_direction_system τ m] at this
    beta_reduce
    rw [ht τ m]
    exact this
theorem PadicComplexRealization.exists_uniform_residue_bound (fr : weighted_irreducibility_automorphism_condition) (exists_valuation_comparison_family : Sym_100.dehomogenization_coeff_spec_1) (i j : Fin g) : (fun y => t y i j) ∈ RationalBoxApproximation.dyadic_quadratic_valuation_bound D :=
  h.dyadic_quadratic_valuation_bound ht fr exists_valuation_comparison_family (f := fun τ => τ i j) (Differentiable.differentiableOn (by simp only [of_apply]; fun_prop))
    ⟨g + 1, 2, by positivity, fun τ m => by
      have a := (differential_continuity_condition.rational_box_matrix_norm_bound.hom_100 m).1 i j
      have := differential_continuity_condition.rational_box_matrix_norm_bound.one_le_coordinate_height τ
      rw [abs_norm]
      exact (norm_le_abs_re_add_abs_im _).trans ((add_le_add a.2 a.1).trans (by nlinarith))⟩
theorem PadicComplexRealization.wt (fr : weighted_irreducibility_automorphism_condition) (exists_valuation_comparison_family : Sym_100.dehomogenization_coeff_spec_1) : (∀ y, D.PowerSeriesIntegralModel y → HasDerivAt (fun s i j => t (y s) i j) 0 0 →
    ∀ i, deriv (fun s => D.co D.y₀ (y s) i) 0 = 0) ∧ ∃ H ∈ RationalBoxApproximation.dyadic_quadratic_valuation_bound D, ∃ p q : ℕ, 0 < p ∧ 0 < q ∧ ∀ τ ∈ exi_130 g, H (π τ) ≠ 0 ∧
      ∀ (β : GermExpressionBound g) (γ : matrix_transformation_group D.n), CompatibleLevelOperators b β.1 γ.1 →
        H (π (SiegelGeometry.arithmeticAction_1 β.1 τ)) ^ p * (den β.1 τ).det ^ q = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ) (π τ) ^ p * H (π τ) ^ p := by
  obtain ⟨F, p, q, p0, q0, f1, f2⟩ := h.exists_homogeneous_of_bounded_polynomial
  obtain ⟨B, T, d, _, -, ana_103, ⟨E, e⟩, k⟩ := fr D
  choose φ s f1 using f1
  have k' := fun τ m => (k _ (h.bij.1 m)).2.2.2.2.2 _ (f2 τ m).1
  have d0 : ∀ τ ∈ exi_130 g, d (F τ) ≠ 0 := fun τ m => let ⟨_, a, _, c⟩ := (k' τ m).2; c.trans_ne a
  refine ⟨fun y a z i => ?_, fun y => d (F (t y)), ?_, p, q, p0, q0, fun τ m => ⟨(congrArg (fun x => d (F x)) (ht τ m)).trans_ne (d0 τ m), fun β γ a => ?_⟩⟩
  · have m : ∀ r ∈ ball (0 : ℂ) 1, t (y r) ∈ exi_130 g ∧ D.co D.y₀ (y r) = T (F (t (y r))) := fun r u => by
      obtain ⟨τ, m, c⟩ := h.bij.2.2 (a.2.1 r u)
      rw [← c, ht τ m]
      exact ⟨m, (k' τ m).1.symm⟩
    have pri_104 : Differentiable ℂ fun x : Fin g → Fin g → ℂ => F (of x) := differentiable_pi.2 fun i => differentiable_pi.2 fun j => by
      simp only [f1]
      exact witt_linear_evaluation_mem_subring (R := abs_val_form_le _) (t := of) differentiable_const (fun i j => show Differentiable ℂ fun x : Fin g → Fin g → ℂ => x i j by
        fun_prop) _ _
    have polynomial_bound_transform : DifferentiableAt ℂ (T ∘ fun x : Fin g → Fin g → ℂ => F (of x)) fun i j => t (y 0) i j :=
      .comp _ ((ana_103 _).2 (d0 _ (m 0 (mem_ball_self one_pos)).1)).differentiableAt (pri_104 _)
    have d2 := polynomial_bound_transform.hasFDerivAt.comp_hasDerivAt 0 z
    have := d2.congr_of_eventuallyEq (f₁ := fun r => D.co D.y₀ (y r))
      (mem_of_superset (ball_mem_nhds 0 one_pos) fun r u => (m r u).2)
    rw [map_zero] at this
    exact (hasDerivAt_pi.1 this i).deriv
  · simp only [e, det_apply', Matrix.mul_apply, of_apply, f1]
    exact pointwise_sum_mem fun _ _ => mul_mem (constant_mem_dyadic_bound _) (mul_prod_mem_lie_word_functional fun _ _ => pointwise_sum_mem fun _ _ => mul_mem (constant_mem_dyadic_bound _) (witt_linear_evaluation_mem_subring constant_mem_dyadic_bound (h.exists_uniform_residue_bound ht fr exists_valuation_comparison_family) _ _))
  · obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := (f2 τ m).2 β γ a
    obtain ⟨w, -, tez_100, twm_100⟩ := (k' τ m).2
    beta_reduce
    rw [ht τ m, ht _ (SiegelGeometry.scaled_corrections_mem_valuation_subring.matrix_action_mem_of_maps_le SiegelGeometry.nondegenerate_matrix_conditions_hold β m), ← mem_subfield_of_algebraic_sequence, ← mul_pow, ← mul_pow, twm_100, ← (k _ (h.bij.1 m)).2.2.2.2.1, e,
      show d (local_parameter D γ * projection_inverse_identities D B (π τ) :) = (E * (local_parameter D γ * projection_inverse_identities D B (π τ))).det from e _, ← det_mul, ← det_mul]
    exact congrArg (fun M => det M ^ p) ((Matrix.mul_assoc _ _ _).trans ((congrArg (E * ·) (u1.symm.trans
      (by rw [tez_100]; exact (Matrix.mul_assoc _ _ _).symm : _ = local_parameter D γ * projection_inverse_identities D B (π τ) * w))).trans (Matrix.mul_assoc _ _ _).symm))

end finite_scale_index.fib_100.coordinate_neighborhood
