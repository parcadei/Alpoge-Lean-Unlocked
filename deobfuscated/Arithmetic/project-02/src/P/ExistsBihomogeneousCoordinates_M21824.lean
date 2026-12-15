import P.Bounded_M94421

noncomputable section
namespace w_arith.UniformTestBounds.separates_subsets
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor

namespace ValuedFieldSums
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {q : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}
  {x y : X} {U : ValuationSubring L}

theorem lift_unique_of_jacobian (h : has_rational_function_value q f a) (h' : has_rational_function_value q f b) : a = b := by
  obtain ⟨φ, e, -⟩ := (bound_index.dedekind_integrality X L q).1
  obtain ⟨_, rfl⟩ := (e _ _).1 h
  obtain ⟨_, rfl⟩ := (e _ _).1 h'
  rfl

theorem ex (h : f ∈ localRing_1 (combine_projector_height_bounds q)) : ∃ a, has_rational_function_value q f a := by
  obtain ⟨s, rfl⟩ := h
  exact ⟨_, s, rfl, rfl⟩

theorem mul (h : has_rational_function_value q f a) (h' : has_rational_function_value q g b) : has_rational_function_value q (f * g) (a * b) := by
  obtain ⟨s, rfl, rfl⟩ := h
  obtain ⟨t, rfl, rfl⟩ := h'
  exact ⟨s * t, map_mul _ _ _, map_mul _ _ _⟩

theorem pow (h : has_rational_function_value q f a) (n : ℕ) : has_rational_function_value q (f ^ n) (a ^ n) := by
  obtain ⟨s, rfl, rfl⟩ := h
  exact ⟨s ^ n, map_pow _ _ _, map_pow _ _ _⟩

theorem tendsto_of_flat_valuation_transfer : has_rational_function_value q 1 1 := ⟨1, map_one _, map_one _⟩

theorem lattice_condition_mul_vec_iff (h : has_rational_function_value q f a) : a ≠ 0 ↔ is_unit_at (combine_projector_height_bounds q) f := by
  obtain ⟨φ, e, u⟩ := (bound_index.dedekind_integrality X L q).1
  obtain ⟨_, rfl⟩ := (e _ _).1 h
  exact u _

theorem exi_104 (h : has_rational_function_value q f a) (h0 : a ≠ 0) : has_rational_function_value q f⁻¹ a⁻¹ := by
  have u := (lattice_condition_mul_vec_iff h).1 h0
  obtain ⟨b, hb⟩ := ex u.2.2
  have := mul h hb
  rw [mul_inv_cancel₀ u.1] at this
  rwa [← eq_inv_of_mul_eq_one_right (lift_unique_of_jacobian this tendsto_of_flat_valuation_transfer)]

theorem le (h : x ⤳ y) : localRing_1 y ≤ localRing_1 x := (bound_index.witt_integrality X).2.1 y x h

theorem abs_val_eq_one_of_valuation_eq_one (h : x ⤳ y) (u : is_unit_at y f) : is_unit_at x f := ⟨u.1, le h u.2.1, le h u.2.2⟩

theorem place_condition_mul_unit (h : is_unit_at y f) (h' : is_unit_at y g) : is_unit_at y (f * g) :=
  ⟨mul_ne_zero h.1 h'.1, mul_mem h.2.1 h'.2.1, by rw [mul_inv]; exact mul_mem h.2.2 h'.2.2⟩

theorem order_zero_inv (h : is_unit_at y f) : is_unit_at y f⁻¹ := ⟨inv_ne_zero h.1, h.2.2, by rw [inv_inv]; exact h.2.1⟩

theorem is_unit_ratio_of_specializes {c : X → X.functionField} (h : kernel_continuity_condition c) (s : x ⤳ y) : is_unit_at x (c y / c x) :=
  (Filter.Eventually.filter_mono s (h y)).self_of_nhds

theorem kernel_coordinate_ne_zero {c : X → X.functionField} (h : kernel_continuity_condition c) (y : X) : c y ≠ 0 :=
  fun e => (h y).self_of_nhds.1 (by simp [e])

theorem val_100 (h : a ≠ 0) (m : a ∈ U) (m' : a⁻¹ ∈ U) : U.valuation a = 1 := by
  have := (U.valuation_le_one_iff _).2 m'
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.2 (by simpa using h))] at this
  exact le_antisymm ((U.valuation_le_one_iff _).2 m) this

theorem normalized_relation_descent (h : ∃ z ∈ U, has_rational_function_value q f z) (v : has_rational_function_value q f a) : a ∈ U := by
  obtain ⟨z, m, e⟩ := h
  exact lift_unique_of_jacobian e v ▸ m

theorem quadratic_valuation_bound (n : SquareCornerBounds q U y) (u : is_unit_at y f) (v : has_rational_function_value q f a) : U.valuation a = 1 :=
  have h := (lattice_condition_mul_vec_iff v).2 (abs_val_eq_one_of_valuation_eq_one n.1 u)
  val_100 h (normalized_relation_descent (n.2 _ u.2.1) v) (normalized_relation_descent (n.2 _ u.2.2) (exi_104 v h))

theorem hom (O : X.Opens) (g : genericPoint X ∈ O) (h : combine_projector_height_bounds q ∈ O) :
    ∃ ρ : Γ(X, O) →+* L, ∀ s, has_rational_function_value q (X.presheaf.germ O _ g s) (ρ s) := by
  obtain ⟨ρ, e⟩ := ((bound_index.homogeneous_scheme_condition X O L).1 q).1 h
  exact ⟨ρ, fun s => ((bound_index.dedekind_integrality X L q).2.1 O g s _ h).2 (((e s).1 _).2 rfl)⟩

theorem exists_bihomogeneous_coordinates : marked_family_local_unit_locus := scheme_theoretic_result bound_index

variable {K : Type} [Field K] [Algebra K L] {Φ : MarkedFamilyRationalFunctions} {d : Derivation K L L} (S : RelativeDifferentialPointData Φ d)

theorem exists_balanced_affine_rescaling (h : cartier_image_condition U) : ∃ y, SquareCornerBounds S.q U y :=
  bound_index.intermediate_field_valuation_data_1 Φ.X (Φ.π ≫ Φ.b) L S.q U fun n => by
    have := h ((n : ℚ)⁻¹)
    rwa [Rat.cast_inv_nat] at this

theorem exists_projector_unit : ∃ f ∈ localRing_1 (combine_projector_height_bounds S.q), ∃ e, Φ.ApproximateInvariantBounds (Φ.log_abs_eq_neg_weight_mul_ord (combine_projector_height_bounds S.q)) f e ∧ is_unit_at (combine_projector_height_bounds S.q) e := by
  obtain ⟨f, m, e, s, u⟩ := S.smooth
  have v := ((exists_bihomogeneous_coordinates Φ.toEtaleMarkedSchemeFamily).2.2 _).2.2 S.off
  refine ⟨f, m, e * Φ.f (combine_projector_height_bounds S.q), s.trans ?_, place_condition_mul_unit u v⟩
  rw [EtaleMarkedSchemeFamily.log_abs_eq_neg_weight_mul_ord, mul_assoc, mul_div_cancel₀ _ v.1]

variable {S} {γ : Φ.X → L} {y : Φ.X}

theorem size (g : S.polynomial_system_point_condition γ) (n : SquareCornerBounds S.q U y) : S.Pol_100 U (γ y) := by
  obtain ⟨T, m, s⟩ := (g y n.1).2.2.2
  exact s U fun f h => n.2 f (m f h)

theorem finsum_over_fiber_eq_base_add_ite (g : S.polynomial_system_point_condition γ) (n : combine_projector_height_bounds S.q ⤳ y) {f e : Φ.K} (s : Φ.ApproximateInvariantBounds (Φ.log_abs_eq_neg_weight_mul_ord y) f e) (h : has_rational_function_value S.q f a)
    (h' : has_rational_function_value S.q e b) (U : ValuationSubring L) : U.valuation (d a) = U.valuation b * U.valuation (γ y) := by
  have := congrArg U.valuation ((g y n).2.2.1 f e a b s h h')
  rwa [map_pow, map_pow, pow_left_inj₀ zero_le zero_le Φ.pos.ne', map_mul] at this

end ValuedFieldSums
end w_arith.UniformTestBounds.separates_subsets
