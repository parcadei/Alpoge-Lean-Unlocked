module
public import P.CompatiblePolynomialPresentation_M33740
public import P.EvalWeightedHomogeneousScale_M12844

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition.SquareZeroPolynomials

open MvPolynomial

noncomputable abbrev standard_cone : Cone where
  θ := Unit
  η := Empty
  Φ := Unit
  A := Unit
  wt := Empty.elim
  I := ⊥
  eventually_filtration_succ_eq _ hG _ := by rw [Ideal.mem_bot.1 hG, map_zero]; exact zero_mem _
  integral y := y.elim
  k₁ := 0
  W _ := 1
  weighted_homogeneous_2 _ := isWeightedHomogeneous_one _ _
  bound _ := ∅
  eqn _ _ := 0
  section_mem_ring_of_prime_power_window _ _ := zero_mem _
  Δ _ := 1
  polynomial_family_spec _ := ⟨0, isWeightedHomogeneous_one _ _⟩
  mul_right_compatibility _ := by simp
  span _ _ hG := by rw [Ideal.mem_bot.1 hG, mul_zero]; exact zero_mem _

variable (k : Type) [Field k] [CharP k 2]

noncomputable def compatible_presentation_of_gap_basis : standard_cone.CompatiblePolynomialPresentation (valuation_cover_of_finite_family k) where
  toBase := (renameEquiv ℤ (Equiv.sumEmpty Unit Empty)).toRingEquiv.toRingHom
  projection_map := (renameEquiv k (Equiv.sumEmpty Unit Empty)).toAlgHom
  algebra_map_surjective := (renameEquiv ℤ _).surjective
  surjectivity_eq := (renameEquiv k _).surjective
  quotient_ker_eq := (RingHom.injective_iff_ker_eq_bot _).1 (renameEquiv ℤ _).injective
  nonzero_condition := by
    rw [Ideal.map_bot]
    exact (RingHom.injective_iff_ker_eq_bot _).1 (renameEquiv k _).injective
  polynomial_witness G := map_rename _ _ G
  exists_auxiliary_of_orbit_approximation d c hc := by
    refine ⟨rename Sum.inl c, ?_, ?_⟩
    · have h : standard_cone.weighted_norm_mul_le = 1 := by
        funext l
        rcases l with _ | l
        exacts [rfl, l.elim]
      rw [h]
      exact IsHomogeneous.rename_isHomogeneous hc
    · exact (rename_rename _ _ c).trans (rename_id_apply c)
  index := Function.Embedding.refl _
  exists_marked_curve_family _ _ := ()
  frame_eq _ _ := by simp
  localized_derivation_coordinates _ := (map_one _).symm
  quotient_identity φ h := (h ⟨φ, rfl⟩).elim
  covers _ _ x _ _ := unit_field_coordinate_relations k x
  regular x _ _ := ⟨unit_coordinate_regular k _, (), by simp⟩

end w_arith.AbelianHeights_1.valuation_level_condition.SquareZeroPolynomials
