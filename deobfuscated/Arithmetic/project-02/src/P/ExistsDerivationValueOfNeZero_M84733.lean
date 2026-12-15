import P.ExistsBihomogeneousCoordinates_M21824

noncomputable section
namespace w_arith.UniformTestBounds.separates_subsets
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor
open ValuedFieldSums

namespace ValuationSubextension

theorem exists_derivation_value_of_ne_zero {A B L : Type} [CommRing A] [CommRing B] [Algebra A B] [Field L] (δ : Derivation A B B)
    (h : relative_derivation_condition_1 δ) (h' : mordell_derivation_hypothesis δ) (U : ValuationSubring L) (ρ : B →+* L) (m : ∀ b, ρ b ∈ U) (a : B)
    (ha : ρ (δ a) ≠ 0) : ∃ u, ρ (δ u) ≠ 0 ∧ U.valuation (ρ u) ≤ U.valuation (ρ (δ u)) := by
  obtain ⟨_, P, -⟩ := h
  obtain ⟨n, u, hu, e⟩ := bound_index.ideal_submodule_data_1 A B δ P.toGenerators.finiteType h'
  have key : ∀ c, (∀ l, U.valuation (ρ (δ (u l))) ≤ c) → ∀ b ∈ Ideal.span (Set.range δ), U.valuation (ρ b) ≤ c := by
    intro c hc b hb
    rw [← e] at hb
    induction hb using Submodule.span_induction with
    | mem x hx => obtain ⟨l, rfl⟩ := hx; exact hc l
    | zero => simp
    | add x y _ _ p q => rw [map_add]; exact U.valuation.map_add_le p q
    | smul r x _ p =>
      rw [smul_eq_mul, map_mul, map_mul]
      exact (mul_le_of_le_one_left' ((U.valuation_le_one_iff _).2 (m r))).trans p
  have k := fun c hc => key c hc _ (Ideal.subset_span ⟨a, rfl⟩)
  cases isEmpty_or_nonempty (Fin n) with
  | inl i => exact (ha (by simpa using k 0 i.elim)).elim
  | inr i =>
    obtain ⟨l, hl⟩ := Finite.exists_max fun l => U.valuation (ρ (δ (u l)))
    exact ⟨u l, fun z => ha (by simpa [z] using k _ hl), key _ hl _ (hu l)⟩

end ValuationSubextension

theorem convex_chart_polynomial_theorem (h : FiniteNumberFieldData) : Log_1 := by
  intro K L _ _ _ _ Φ d S U hU
  obtain ⟨γ, g⟩ := h.general_position K L Φ d S
  obtain ⟨y, n⟩ := exists_balanced_affine_rescaling S hU
  obtain ⟨ν, O, P, a, top, r⟩ := scheme_local_property bound_index exists_bihomogeneous_coordinates (global_estimate_hypothesis_holds bound_index (polynomial_condition_of_valuation_extension bound_index) exists_bihomogeneous_coordinates)
    Φ.toEtaleMarkedSchemeFamily
  obtain ⟨j, self_adjoint_lie_projection_option⟩ := TopologicalSpace.Opens.mem_iSup.1 (top.ge (Set.mem_univ y))
  obtain ⟨-, sub, transform_germ_index, alt⟩ := r j
  have mem_valuation_subring := n.1.mem_open (O j).2 self_adjoint_lie_projection_option
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (P j).B →+* L, ∀ s, has_rational_function_value S.q ((P j).ι s) (ρ s) := hom (P j).U (P j).mem (sub mem_valuation_subring)
  have ul := (bound_index.witt_integrality Φ.X).2.2 (P j).U (P j).mem
  have m : ∀ b, ρ b ∈ U := fun b => normalized_relation_descent (n.2 _ (ul b y (sub self_adjoint_lie_projection_option)).1) (hρ b)
  have distinguished_exponent_value := place_condition_mul_unit ((P j).unit y (sub self_adjoint_lie_projection_option)) (order_zero_inv (transform_germ_index y self_adjoint_lie_projection_option))
  obtain ⟨w, hw⟩ := ex (abs_val_eq_one_of_valuation_eq_one n.1 distinguished_exponent_value).2.1
  have mem_of_differential_valuation := place_condition_mul_unit (transform_germ_index _ mem_valuation_subring) (((exists_bihomogeneous_coordinates Φ.toEtaleMarkedSchemeFamily).2.2 _).2.2 S.off)
  rw [div_mul_cancel₀ _ (kernel_coordinate_ne_zero (exists_bihomogeneous_coordinates _).1 _)] at mem_of_differential_valuation
  have a0 := (lattice_condition_mul_vec_iff (hρ (a j))).2 mem_of_differential_valuation
  have key : ∀ u, U.valuation (d (ρ u)) = U.valuation (ρ ((P j).δ u)) * U.valuation (ρ (a j)) * U.valuation (γ y) := by
    intro u
    rw [finsum_over_fiber_eq_base_add_ite g n.1 (((P j).slope u).trans ?_) (hρ u) (mul (mul (hρ ((P j).δ u)) (hρ (a j))) hw) U, map_mul, map_mul,
      quadratic_valuation_bound n distinguished_exponent_value hw, mul_one]
    have := mem_of_differential_valuation.1
    have := kernel_coordinate_ne_zero (exists_bihomogeneous_coordinates Φ.toEtaleMarkedSchemeFamily).1 y
    have := (bound_index.witt_homogeneity_condition Φ.toSchemeFamilyOverRationals y).1
    congr 1
    rw [EtaleMarkedSchemeFamily.log_abs_eq_neg_weight_mul_ord]
    field_simp
  rcases alt with c | c
  · obtain ⟨b, hb⟩ := ((bound_index.finite_field_condition_3 Φ.toSchemeFamilyOverRationals).2.2 (P j).toAnalyticLocalSection _ (sub mem_valuation_subring)).1 S.smooth
    obtain ⟨u, u0, root_system_element⟩ := ValuationSubextension.exists_derivation_value_of_ne_zero (P j).δ (P j).delta_condition (P j).nodal U ρ m b
      ((lattice_condition_mul_vec_iff (hρ _)).2 ((ul _ _ (sub mem_valuation_subring)).2.2 hb))
    have k := key u
    rw [quadratic_valuation_bound n (c y self_adjoint_lie_projection_option) (hρ _), mul_one] at k
    have : ρ u ≠ 0 := fun z => by simp [z, u0, (g y n.1).1] at k
    refine ⟨γ y, ρ u, size g n, ?_⟩
    rw [map_div₀, le_div_iff₀ (zero_lt_iff.2 (by simpa using this)), k, mul_comm]
    gcongr
  · refine ⟨γ y, ρ (a j), size g n, ?_⟩
    rw [map_div₀, key, quadratic_valuation_bound n (c y self_adjoint_lie_projection_option) (hρ _), one_mul, mul_div_cancel_left₀ _ (by simpa using a0)]

end w_arith.UniformTestBounds.separates_subsets
