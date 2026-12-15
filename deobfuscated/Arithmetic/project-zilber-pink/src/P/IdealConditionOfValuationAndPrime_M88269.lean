import P.IsUnitOfMatrixBaseChange_M05687
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.LocalProductBound_M37438
import P.WeightedBasisBoundOfIdealMatrix_M05700
import P.EventualPrimeDeterminantBound_M01517
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open Matrix X
abbrev local_coefficient_adic_lifting : Prop := local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 4)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {_ _ p _} e => AdicLiftingConditions p e.H e.μ ⊤
theorem ideal_matrix_condition_implies_ideal (ty : matrix_ideal_condition_2) (fb : ideal_condition) (exists_congruent_lift_of_small_coordinates : ideal_matrix_condition_1) : local_coefficient_adic_lifting := finite_scale_index.RankedValueSpace.X.local_coefficient_condition.up ( (weighted_basis_bound_transfer_1 (weighted_basis_bound_of_ideal_matrix ty fb exists_congruent_lift_of_small_coordinates)).mono fun _ ⟨_, h⟩ => h)
theorem ideal_condition_of_valuation_and_prime (W : local_coefficient_adic_lifting) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) : prime_ideal_comparison_condition := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up ( W.mono fun {_ _ p _} e W ok M c a ha O _ j φ t N a' ha' κ hκ B _ i ψ β φ' x x' G G' Γ Z
    P l st bi f1 f2 map_ring_bifiltration_exp_mul_exp ⟨φ₁, l₁, b⟩ ⟨φ₀, l₀, b'⟩ u pr z f => by
  intro β₀ ⟨x₂, Y₂, t₂, s⟩
  have o := MonotoneOrbitBounds.affine_relations_of_lift e ha' l₀
  obtain ⟨x₁, Y₁, m₁, t₁, f₁⟩ := W.exists_lie_projection_bifiltration o (deriv_eval_eq_sum_linear_coeff_mul_deriv W.hp.1 W.hp.2 P) x' z f
  obtain ⟨rfl, rfl⟩ := W.lie_projection_unique o (deriv_eval_eq_sum_linear_coeff_mul_deriv W.hp.1 W.hp.2 t.1) (is_regular_det_of_prime_regular t.1.1 (padic_subfield_map pr.up β₀)) (map_derivation_det m₁ β₀ (pow_le_restrict_scalars _)) (self_adjoint_lie_projection_map t₁ β₀ (pow_le_restrict_scalars _))
    (by rw [← Matrix.map_mul]; exact induced_homology_map f₁ _) (t₂ φ₀).1 (t₂ φ₀) (ring_bifiltration_of_point_compatibility (matrix_compatibility_of_subspace_weight t.1 s))
  obtain ⟨G₁, b₁, -⟩ := ((W.ch _ _ _ o).2.1 B ψ x₁ P l).1
  rw [← Matrix.map_mul] at s
  have := ok.polynomial_criterion_of_basis_eval M c a ha O j φ t N a' ha' κ hκ φ' (β.comp x) (β.comp x₁) (G.map β) (G₁.map β) ((Y₁ * Γ).map β) f1 f2
    ⟨φ₁, l₁, map_eval_specialization b β map_ring_bifiltration_exp_mul_exp⟩ ⟨φ₀, l₀, map_eval_specialization b₁ β map_ring_bifiltration_exp_mul_exp⟩ (is_unit_of_matrix_base_change u β)
    (map_of_intertwining (coeff_mul_sub_extremes_mem pr.adjoint_commutator_estimate ((((W.ch _ _ _ o).2.1 B ψ x' P l).2 _ b').2.2 _ _ _ b₁ t₁)) β map_ring_bifiltration_exp_mul_exp) (induced_homology_map f₁ β) s
  rw [← bi] at this
  exact ⟨x₁, Y₁, matrix_lift_of_local_data t₁, fun k q h => mem_ideal_power_of_constant_mul_mem st (zero_free_polydisc_iff_ring_bifiltration p 0 O φ W.hp.1 t.1 t.2.1).2.2.2.2.2.2.2.1.1 k _ (val_map_ring_hom β q ▸ this k q h)⟩)
theorem valuation_and_power_bound_of_translation (W : local_coefficient_adic_lifting) (ideal_condition_of_translation : matrix_ideal_condition) : bounded_product_prime_ideal_condition := finite_scale_index.RankedValueSpace.bounded_product_condition.up ( (W.eve_100 (local_coefficient_bound_1 ideal_condition_of_translation)).mono fun {_ _ p _} e ⟨W, _, ideal_condition_of_translation⟩ r ok M c a ha a' ha' N κ f f' Γ k k' j d
    ⟨x₂, Y₂, t₂, s⟩ up hk ⟨Z, z, finite_of_separating_valuations, int_109⟩ differentiable_at_jacobian_det i u π hi hu hπ => by
  obtain ⟨local_congruence_of_intertwining, iA, -, ad⟩ := ideal_condition_of_translation r
  obtain ⟨u', π', hu', hπ', pd', -⟩ := ad d j differentiable_at_jacobian_det
  obtain rfl : u = u' := Subtype.ext (hu.trans hu'.symm)
  obtain rfl : π = π' := Subtype.ext (hπ.trans hπ'.symm)
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := hk k (Or.inl rfl)
  obtain ⟨k1', ad_inclusion_eq⟩ := hk k' (Or.inr rfl)
  obtain ⟨φ₀, l₀⟩ := MonotoneOrbitBounds.exists_lift_of_mem e ha'
  have o := MonotoneOrbitBounds.affine_relations_of_lift e ha' l₀
  have := pd'.2.2.1
  have E := W.g_of_lefschetz_and_symmetric_operators _ _ this pd'.2.2.2.1
  have le : ∀ (v : r.A d) z, v.1 = p * z → Ideal.span {v} ≤ (Ideal.span {(p : r.O)}).comap (r.A d).subtype := fun v z h =>
    (Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton.2 ⟨z, h⟩)
  obtain ⟨Z', hZ'⟩ : ∃ Z' : complex_coordinate_condition _ (r.A d), ∀ c, (Z' c).1 = r.τ.1 ^ j * Z c := ⟨fun c => ⟨_, local_congruence_of_intertwining (by omega) (int_109 c)⟩, fun _ => rfl⟩
  have e1 : (ex e.H (π • Z') * Γ.map i).map (r.A d).subtype = ex e.H ((p : r.O) • Z) * Γ.map r.ι := by
    rw [Matrix.map_mul, E.map_exp_sub_of_intertwines, ← hi, show (r.A d).subtype ∘ (π • Z') = (p : r.O) • Z from funext fun c =>
      show π.1 * (Z' c).1 = p * Z c by rw [hπ, hZ', mul_assoc, ← mul_assoc _ _ (Z c), ← mul_pow, Units.inv_mul, one_pow, one_mul]]
    rfl
  obtain ⟨Z₁, z₁, f₁⟩ := E.left (Γ := (k'⁻¹ * Γ * k).map i) (Z := Z') pd'.2.1 (IsAdicComplete.le_jacobson_bot _ pd'.2.2.2.2.1) (map_aeval_matrix k1' i)
    (induced_homology_map ad_inclusion_eq i) (fun c h => z c fun q => h (Subtype.ext (by rw [hZ', q, mul_zero]; rfl))) (by
      rw [← Matrix.map_mul, mul_assoc k'⁻¹, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries k1'), Matrix.map_mul, ← mul_assoc]
      exact exists_leibniz_correction (fun s t h => Subtype.ext ((congrFun₂ e1 s t).trans (finite_of_separating_valuations s t h))) (induced_homology_map mul_106 i))
  obtain ⟨x', Y, m₁, t₁, f₂⟩ := W.exists_lie_projection_bifiltration o pd' (i.comp f') z₁ f₁
  have U := is_regular_det_of_prime_regular r.matrix_bound_of_embedding_weights.1.1 (padic_subfield_map (padic_subfield_mul_transform (eval_fixed_of_mem k1') up shifted_commutator_sandwich_eq_zero) r.ι)
  have aeval_tower_eq_eval_map : ∀ t ev, r.IntegralMatrixHypotheses d t ev → ev.comp (i.comp MvPowerSeries.C) = e.ι := fun t ev h => RingHom.ext fun c =>
    (congrArg ev (Subtype.ext (DFunLike.congr_fun hi (MvPowerSeries.C c)))).trans (h.2.2.1 c (iA d _))
  rw [← hi] at t₂ s U ⊢
  have f₃ := induced_homology_map f₂ (r.A d).subtype
  rw [Matrix.map_mul] at f₃
  obtain ⟨rfl, rfl⟩ := W.lie_projection_unique o (deriv_eval_eq_sum_linear_coeff_mul_deriv W.hp.1 W.hp.2 r.matrix_bound_of_embedding_weights.1) U (map_derivation_det m₁ _ (le π _ hπ)) (self_adjoint_lie_projection_map t₁ _ (le u _ hu)) f₃ (t₂ φ₀).1 (t₂ φ₀)
    (ring_bifiltration_of_point_compatibility (matrix_compatibility_of_subspace_weight r.matrix_bound_of_embedding_weights.1 s))
  have s' : subspace_weight e N a a' κ ((r.A d).subtype.comp (i.comp MvPowerSeries.C)) ((r.A d).subtype.comp (i.comp f))
      ((r.A d).subtype.comp x') ((Y * (k'⁻¹ * Γ * k).map i).map (r.A d).subtype) := by rw [Matrix.map_mul]; exact s
  exact ⟨x', Y, m₁, matrix_lift_of_local_data t₁, s', fun t ev h => ok.vanishing_of_monomial_relations M c a ha a' ha' N κ _ _ _
    (aeval_tower_eq_eval_map t ev h ▸ homogeneous_component_map ev (matrix_point_compatibility_descend _ Subtype.val_injective (matrix_compatibility_of_subspace_weight r.matrix_bound_of_embedding_weights.1 s')))⟩)
end finite_scale_index.RankedValueSpace.BoundedLieFiltration
