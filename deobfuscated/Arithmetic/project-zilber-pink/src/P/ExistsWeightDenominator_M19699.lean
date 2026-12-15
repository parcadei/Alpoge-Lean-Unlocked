import P.IsIntegralOfPrimeLocalTests_M18529
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.DeterminantEquationsOfSpecialLinear_M71022
import P.StandardDeterminantEquations_M22567
import P.MatrixMembershipDescentOfFieldMap_M02416
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.growth_subalgebra.ValuedPolynomialModules
open Matrix finite_scale_index.L binary_lie_comparison_property
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l : ℕ} {H : WeightedLieBasis n l} {Λ : IntegralLieBracketBasis l} {F : Type} [Field F] {O : ValuationSubring F} {v u : Fˣ} {g g' : transform_compatible n F} {r s : ℤ}
  {i j : Fin n} {a : Fin n → ℤ}
theorem exists_weight_denominator (σ : Std H) : PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds n).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds l).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds H))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun (D : ℕ) => 0 < D ∧ ∀ r : Fin n → ℤ, ∃ x, ∑ j, (D * r j + H.wt j ⬝ᵥ x) • H.wt j = 0 := by
  obtain ⟨M, bM, hM⟩ : ∃ M : Matrix (Fin l) (Fin l) ℤ, (∀ i j, (M i j).natAbs ≤ n * (n * n)) ∧ ∀ x, M *ᵥ x = ∑ a, (H.wt a ⬝ᵥ x) • H.wt a :=
    ⟨of fun k k' => ∑ a, H.wt a k * H.wt a k', PolynomialMethods.ArithmeticPolynomial_4.weight_pairing_abs_le σ, fun x => funext fun k => by
      simp only [mulVec, dotProduct, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)⟩
  have := PolynomialMethods.ArithmeticPolynomial_4.etale_solution_of_le bM
  refine ⟨M.det.natAbs, Int.natAbs_pos.2 fun z => ?_, fun r => ?_⟩
  · obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 z
    exact x0 (eq_zero_of_sum_weight_pairing_sq_eq_zero σ (by simpa only [hM, sum_dotProduct, sq, smul_dotProduct, smul_eq_mul, zero_dotProduct] using congrArg (· ⬝ᵥ x) e))
  obtain ⟨s, e⟩ := Int.dvd_natAbs.2 (dvd_refl M.det)
  refine ⟨-(s • M.adjugate *ᵥ ∑ j, r j • H.wt j), ?_⟩
  simp only [add_smul, Finset.sum_add_distrib, ← hM, mul_smul, ← Finset.smul_sum]
  rw [mulVec_neg, mulVec_smul, mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec, smul_smul, e, mul_comm, add_neg_cancel]
variable (φ : IsUniformizer_1 O v)
include φ
variable (γ : PolynomialMatrixConditions H O.toSubring) (h : g ∈ G H Λ ⊤) (c : ∀ j, H.wt j ≠ 0 → SubspaceDivisorData O v g j (a j))
include γ h c
omit φ γ h c
theorem ranked_valuation_matrix_estimate : RankedValueSpace.matrix_valuation_comparison_3 := fun s => by
  have σ := s.hH.1
  obtain ⟨c0, c1, h0⟩ := σ.standard_determinant_equations
  obtain ⟨D, padic_field_derivation, hD⟩ := exists_weight_denominator σ
  refine ⟨s.s.N.factorial * D, c0 + s.s.N, by positivity, fun p e eval_sum_smul_basis hp F E is_unit_of_invertible_change Λ ϱ B tor norm_sq_mul_pow_le_sum_of_squares => ?_⟩
  subst eval_sum_smul_basis
  obtain ⟨-, -, -, -, invariant_period_coefficient⟩ := is_unit_of_invertible_change.base
  have pr := E.valuation_of_independent_coordinates.2.2.2.2.1
  have u := eventually_distance_bound_of_rationality E (N := c0.factorial) (pr.coprime_iff_not_dvd.2 fun z => (pr.dvd_factorial.1 z).not_gt (by omega)).symm
  have γ : PolynomialMatrixConditions e.H E.W.toSubring := ⟨(h0 c0 le_rfl _ u).1, (h0 c0 le_rfl _ u).2⟩
  have h_loc_14258 := pol_113 E γ
  have h_loc_16920 := h_loc_14258.map F.subtype
  have δ := h_loc_16920.d.toPairedRepresentationBounds
  have φ := valuation_ideal_data_of_condition E.valuation_of_independent_coordinates.2.1
  have mul_le_small_rpow : ∀ t ∈ T e.H (⊤ : Subring ℂ), ∀ τ, e.OrderedFamilyIso τ → (ϱ * t)⁻¹ * (ϱ * t).map τ ∈ iterated_twisted_derivation e.H Λ ⊤ := fun t a τ i => by
    obtain ⟨t', b, c⟩ := binary_lie_comparison_property.exists_right_inverse_mem_1 a
    rw [Matrix.mul_inv_rev, inv_eq_right_inv c, Matrix.map_mul, mul_assoc, ← mul_assoc ϱ⁻¹]
    exact iterated_twisted_derivation.mul (iterated_twisted_derivation.tor b) (iterated_twisted_derivation.mul (h_loc_16920.d.mem_twisted_derivation_of_mem (tor.2.2 τ i)) (iterated_twisted_derivation.tor (map_mem_transform_group (τ : ℂ →+* ℂ) (fun _ _ => trivial) a)))
  choose k hk using σ.base.1
  choose r hr using exists_ne_zero_in_column (inv_mem_and_mul_eq_one δ tor.1).2.1
  obtain ⟨t, t1, t2, matrix_submodule_bound_combined⟩ : ∃ t ∈ T e.H (⊤ : Subring ℂ), (∀ i, (ϱ * t) (r (k i)) (k i) = 1) ∧ ∀ i j, IsAlgebraic e.K ((ϱ * t) i j) := by
    have al : ∀ i j, ϱ i j ∈ algebraicClosure e.K ℂ := fun i j => mem_algebraicClosure_iff.2 ((tor.2.1 i j).elim fun P a =>
      ⟨P.map (Subfield.inclusion inf_le_left), Polynomial.map_ne_zero a.1, by
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact a.2⟩)
    refine ⟨_, unit_parameter_mem_torus fun i => (Units.mk0 _ (hr (k i)))⁻¹, fun i => ?_, fun i j => mem_algebraicClosure_iff.1 ?_⟩
    · rw [exists_uniform_fixed_space_bounds, mul_diagonal, hk, unit_product_single]; exact mul_inv_cancel₀ (hr _)
    rw [exists_uniform_fixed_space_bounds, mul_diagonal]
    exact mul_mem (al i j) (inv_sqrt_one_add_sq_mem (S := (algebraicClosure e.K ℂ).toSubmonoid.units)
      (fun i => ⟨(algebraicClosure e.K ℂ).inv_mem (al _ _), al _ _⟩) _).1
  obtain ⟨g1, g2, lift_compatibility_of_intertwining⟩ := inv_mem_and_mul_eq_one δ (mul_mem tor.1 (binary_lie_comparison_property.mem_group_of_mem_torus t1))
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Subgroup (ℂ ≃+* ℂ), ∀ τ, τ ∈ Γ ↔ e.OrderedFamilyIso τ ∧ ∀ a ∈ e.K, τ a = a :=
    ⟨{ carrier := {τ | e.OrderedFamilyIso τ ∧ ∀ a ∈ e.K, τ a = a}
       one_mem' := ⟨fun _ => rfl, fun _ _ => rfl⟩
       mul_mem' := fun {a b} p q => ⟨fun x => (p.1 (b x)).trans (q.1 x), fun x m => (congrArg a (q.2 x m)).trans (p.2 x m)⟩
       inv_mem' := fun {a} p => ⟨fun x => (p.1 _).symm.trans (congrArg _ (a.apply_symm_apply x)),
         fun x m => a.symm_apply_eq.2 (p.2 x m).symm⟩ }, fun _ => Iff.rfl⟩
  have polynomial_family_relation_of_det_bound := fun τ : Γ => mul_le_small_rpow t t1 τ.1 ((hΓ _).1 τ.2).1
  choose π hπ using fun τ : Γ => exists_lie_coordinate_transform δ (polynomial_family_relation_of_det_bound τ).1 (polynomial_family_relation_of_det_bound τ).2.choose_spec.1
  have definable_coordinate_bounds := fun i j => is_unit_of_invertible_change.root _ (dvd_mul_right _ D) Γ _ (MonoidHom.mk' π fun a b => lie_coordinate_unique (inv_mem_and_mul_eq_one δ (polynomial_family_relation_of_det_bound _).1).2.1 (hπ _) (by
    obtain ⟨⟨w, p, q⟩, w', p', q'⟩ := And.intro (hπ a) (hπ b)
    refine ⟨w'.trans w, ?_, fun j => ⟨(q _).1.trans (congrArg w (q' j).1), fun z => (congrArg (π a) ((q' j).2 z)).trans ((q j).2 z)⟩⟩
    convert p.mul (g' := Matrix.map _ a.1) fun i j f => (congrArg a.1 (p' i j f)).trans (map_zero _) using 1
    rw [Matrix.map_mul (L := (ϱ * t)⁻¹), mul_assoc, analytic_growth_of_local_bounds (map_mul_eq_one_1 a.1 g2)]
    rfl)) hΓ (by rw [Nat.card_perm, Nat.card_fin]) _ (matrix_submodule_bound_combined i j) fun τ (z : π τ = 1) => by
      obtain ⟨w, p, q⟩ := hπ τ
      obtain ⟨y, -, f⟩ := mem_coordinate_space_iff.1 (h_loc_16920.d.tor (A := ⊤) (parabolic_lie_automorphism_of_mem δ (polynomial_family_relation_of_det_bound τ).1) (inv_mem_and_mul_eq_one δ (polynomial_family_relation_of_det_bound τ).1).2.1
        (fun i j f => p i j fun y => f (sub_eq_zero.2 (by rw [y, ← (q j).1, z]; rfl))) fun _ => trivial)
      replace f := (analytic_growth_of_local_bounds g2 _).symm.trans (congrArg _ f)
      obtain rfl : y = 1 := funext fun i => Units.ext (by
        have := exists_uniform_residue_bound f (r (k i)) (k i)
        rwa [map_apply, exists_uniform_fixed_space_bounds, mul_diagonal, t2, map_one, one_mul, hk, unit_product_single, eq_comm] at this)
      exact exists_uniform_residue_bound (f.trans (by rw [germ_map_one, mul_one])) i j
  rw [Nat.mul_div_cancel_left _ (Nat.factorial_pos _)] at definable_coordinate_bounds
  obtain ⟨g, hg⟩ : ∃ g : transform_compatible _ F, g.map F.subtype = ϱ * t := ⟨of fun i j => ⟨_, (definable_coordinate_bounds i j).1⟩, rfl⟩
  have symmetric_shear_conjugation := height_bound_of_embedding_conjugacy h_loc_14258 F.subtype (hg ▸ mul_mem tor.1 (binary_lie_comparison_property.mem_group_of_mem_torus t1))
  have v0 : 0 < e.v.ν (F.subtype E.v.1) := e.v.ν.pos ((map_ne_zero _).2 E.v.ne_zero)
  have mem_zero_locus_iff : ∀ z : ℤ, e.v.ν (F.subtype (E.v ^ z).1) = e.v.ν (F.subtype E.v.1) ^ z := fun z => by
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀, map_zpow₀]
  choose a ha using fun j => exists_subspace_divisor_data φ (j := j) (D := D) (inv_mem_and_mul_eq_one h_loc_14258.d.toPairedRepresentationBounds symmetric_shear_conjugation).2.1 fun i z => by
    obtain ⟨x, f⟩ := (definable_coordinate_bounds i j).2 (hg ▸ (map_ne_zero F.subtype).2 z)
    have : e.v.ν (F.subtype ((E.v ^ (D * x))⁻¹ * Units.mk0 _ z).1) = 1 := by
      rw [Units.val_mul, map_mul, map_mul, ← _root_.zpow_neg, mem_zero_locus_iff, _root_.zpow_neg]
      exact (inv_mul_eq_one₀ (zpow_ne_zero _ v0.ne')).2 (f.symm.trans (by rw [← hg]; rfl))
    exact ⟨x, (E.v ^ (D * x))⁻¹ * Units.mk0 _ z, ⟨(invariant_period_coefficient _).2 this.le, (invariant_period_coefficient _).2 (show e.v.ν (F.subtype
      ((E.v ^ (D * x))⁻¹ * Units.mk0 _ z)⁻¹.1) ≤ 1 by
      rw [Units.val_inv_eq_inv_val, map_inv₀, map_inv₀, this, inv_one])⟩, (Units.mul_inv_cancel_left _ _).symm⟩
  obtain ⟨x, hx⟩ := hD a
  obtain ⟨b, exi_122, evr_100, blm_100⟩ : ∃ b : _ → ℤ, (∀ j, e.H.wt j = 0 → b j = 0) ∧ ∑ j, b j • e.H.wt j = 0 ∧
      ∀ j, e.H.wt j ≠ 0 → SubspaceDivisorData E.O E.v (g * e.H.exists_uniform_valuation_bound_of_is_algebraic x E.v) j (b j) :=
    ⟨fun j => if e.H.wt j = 0 then 0 else D * a j + e.H.wt j ⬝ᵥ x, fun j z => if_pos z, (Finset.sum_congr rfl fun j _ => by
      by_cases z : e.H.wt j = 0
      · rw [z, smul_zero, smul_zero]
      · simp only [if_neg z]).trans hx, fun j z => by
        simp only [if_neg z]
        exact (ha j).mul (one_mem _) fun _ => by rw [WeightedLieBasis.exists_uniform_valuation_bound_of_is_algebraic, mul_diagonal, Units.val_one, mul_one]⟩
  have level_subgroup_of_matrix_and_polynomial := mul_mem symmetric_shear_conjugation (binary_lie_comparison_property.mem_group_of_mem_torus (unit_parameter_mem_top x E.v))
  have integral_base_of_positive_level := mul_mem t1 (map_mem_transform_group F.subtype (fun _ _ => trivial) (unit_parameter_mem_top (H := e.H) x E.v))
  have polynomial_bound_of_joint_filtration : (g * e.H.exists_uniform_valuation_bound_of_is_algebraic x E.v).map F.subtype = _ := Matrix.map_mul.trans ((congrArg (· * _) hg).trans (mul_assoc _ _ _))
  generalize g * e.H.exists_uniform_valuation_bound_of_is_algebraic x E.v = g at blm_100 level_subgroup_of_matrix_and_polynomial polynomial_bound_of_joint_filtration
  refine ⟨_, integral_base_of_positive_level, g, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, fun i j => ?_, fun τ m => ?_⟩
  swap
  · obtain ⟨τ', i, f⟩ := is_unit_of_invertible_change.ext τ m
    obtain ⟨determinant_bounds_of_local_subgroups, continuous_polynomial_of_lie_reduction, -⟩ := inv_mem_and_mul_eq_one h_loc_14258.d.toPairedRepresentationBounds level_subgroup_of_matrix_and_polynomial
    have := (iterated_twisted_derivation.N δ (mul_le_small_rpow _ integral_base_of_positive_level τ' i)).2
    rw [← polynomial_bound_of_joint_filtration, inv_eq_right_inv (map_mul_eq_one_1 F.subtype continuous_polynomial_of_lie_reduction), show (g.map F.subtype).map τ' = (g.map τ).map F.subtype from
      Matrix.ext fun _ _ => (f _).symm, ← Matrix.map_mul] at this
    replace this : g⁻¹ * g.map τ ∈ N e.H Λ ⊤ := ⟨mul_mem determinant_bounds_of_local_subgroups (map_mem_of_maps_to_subring (τ : F →+* F) h_loc_14258.d.two (fun _ _ => trivial) level_subgroup_of_matrix_and_polynomial),
      fun j z => (this j z).imp fun _ y i f => (map_eq_zero F.subtype).1 (y i f)⟩
    rcases m with rfl | rfl
    exacts [galois_coboundary_mem_integral_subgroup φ (valuation_matrix_structure E γ) level_subgroup_of_matrix_and_polynomial blm_100 evr_100 (E.s : F →+* F) (fun a => (E.iso a).1.2) (one_mem _) (common_quadratic_bound E) this,
      galois_coboundary_mem_integral_subgroup φ (valuation_matrix_structure E γ) level_subgroup_of_matrix_and_polynomial blm_100 evr_100 (E.τ : F →+* F) (fun a => (E.iso a).2.1.2) (std_add_char_one_mem E) (invariant_form_period E) this]
  obtain ⟨y, -, f⟩ := mem_coordinate_space_iff.1 integral_base_of_positive_level
  replace f : ∀ i j, F.subtype (g i j) = ϱ i j * exi_103 y (e.H.wt j) := fun i j => (exists_uniform_residue_bound (polynomial_bound_of_joint_filtration.trans (congrArg _ f)) i j).trans
    (mul_diagonal _ _ _ _)
  have p1 : (1 : ℝ) < p := Nat.one_lt_cast.2 pr.one_lt
  by_cases z : e.H.wt j = 0
  · refine (invariant_period_coefficient _).2 (show e.v.ν (F.subtype ((p : F) ^ ((c0 + e.s.N) * B) * g i j)) ≤ 1 from ?_)
    rw [map_mul, f, z, unit_product_zero, Units.val_one, mul_one, map_mul, map_pow, map_pow, map_natCast, e.v.hp.2, inv_pow,
      inv_mul_le_iff₀ (by positivity), mul_one]
    exact (norm_sq_mul_pow_le_sum_of_squares i j).trans (pow_le_pow_right₀ p1.le (Nat.le_mul_of_pos_left _ (by omega)))
  generalize e.s.N.factorial * D = ε at *
  have lp : Real.log p = ε * -Real.log (e.v.ν (F.subtype E.v.1)) := by
    rw [mul_neg, ← Real.log_pow, ← map_pow, ← map_pow, E.valuation_of_independent_coordinates.2.2.2.1, map_natCast, e.v.hp.2, Real.log_inv, neg_neg]
  have frame_residual : ∀ w, 0 < e.v.ν (exi_103 y w).1 := fun w => e.v.ν.pos (Units.ne_zero _)
  obtain ⟨eta_100, hl⟩ : ∃ eta_100 : (Fin e.l → ℤ) →+ ℝ, ∀ w, eta_100 w = Real.log (e.v.ν (exi_103 y w).1) := ⟨.mk' (fun w => Real.log (e.v.ν (exi_103 y w).1)) fun a b => by
    beta_reduce
    rw [evaluation_add, Units.val_mul, map_mul, Real.log_mul (frame_residual a).ne' (frame_residual b).ne'], fun _ => rfl⟩
  have com_109 := (pos_iff_pos_of_mul_pos (lp ▸ Real.log_pos p1)).1 (Nat.cast_pos.2 E.valuation_of_independent_coordinates.2.2.2.2.2)
  have lo : ∀ j, e.H.wt j ≠ 0 → -(B * ε * -Real.log (e.v.ν (F.subtype E.v.1))) ≤
      b j * -Real.log (e.v.ν (F.subtype E.v.1)) + eta_100 (e.H.wt j) := fun j z => by
    obtain ⟨i, x, m, q⟩ := (blm_100 j z).2
    have := Real.log_le_log (zpow_pos v0 _) (show _ ≤ p ^ B * e.v.ν (exi_103 y (e.H.wt j)).1 by
      rw [← mem_zero_locus_iff (b j), ← q, map_mul, map_mul, f, map_mul]
      exact (mul_le_of_le_one_right (by positivity) ((invariant_period_coefficient _).1 m)).trans (mul_le_mul_of_nonneg_right (norm_sq_mul_pow_le_sum_of_squares i j) (frame_residual _).le))
    rw [Real.log_zpow, Real.log_mul (by positivity) (frame_residual _).ne', Real.log_pow, lp, ← hl] at this
    linarith
  have := dist_add_le (β := B * ε) com_109 (by positivity) eta_100 evr_100 (fun i => (em (e.H.wt i = 0)).elim (fun z => by
    rw [exi_122 i z, z, map_zero, Int.cast_zero, zero_mul, add_zero, abs_zero]; positivity) fun z => abs_le.2 ⟨lo i z, by
      obtain ⟨i', q⟩ := adj_100 σ i
      have a1 := lo i' (opposite_weight_ne_zero q z)
      have a2 : (b i + b i' : ℝ) ≤ 0 := by exact_mod_cast opposite_weights_sum_nonpos φ (valuation_matrix_structure E γ) level_subgroup_of_matrix_and_polynomial blm_100 z q
      rw [eq_neg_of_add_eq_zero_right q, map_neg] at a1
      linarith [mul_nonpos_of_nonpos_of_nonneg a2 com_109.le]⟩) j
  replace this : -(e.s.N * (B * ε) : ℤ) ≤ b j := by exact_mod_cast this
  have := mul_mem ((blm_100 j z).1 i) ((φ.pow (b j + (ε * ((c0 + e.s.N) * B) : ℕ))).2 (by
    push_cast
    linarith [show (0 : ℤ) ≤ ε * (c0 * B) by positivity]))
  rwa [mul_assoc, ← Units.val_mul, ← _root_.zpow_add, neg_add_cancel_left, zpow_natCast, Units.val_pow_eq_pow_val, pow_mul,
    E.valuation_of_independent_coordinates.2.2.2.1, mul_comm] at this
end finite_scale_index.growth_subalgebra.ValuedPolynomialModules
