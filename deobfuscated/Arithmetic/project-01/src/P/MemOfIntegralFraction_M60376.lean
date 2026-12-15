module
public import P.ScaledVolumeFormIntegralExpansion_M67380

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.exists_nonzero_smooth_multiplier

namespace integral_mem_closure_of_base_change

private theorem mem_of_integral_fraction {L K : Type} [Field L] [Field K] [Algebra L K] (O : ValuationSubring K)
    (hO : ∀ c : L, algebraMap L K c ∈ O) {x : K} (hx : IsIntegral L x) : x ∈ O := by
  obtain ⟨p, h_monic_17, hp⟩ := hx
  let f : L →+* O := (algebraMap L K).codRestrict O hO
  have h_loc_12522 : IsIntegral O x := ⟨p.map f, h_monic_17.map f, by
    rw [Polynomial.eval₂_map, show (algebraMap O K).comp f = algebraMap L K from RingHom.ext fun _ => rfl]
    exact hp⟩
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (K := K)).1 h_loc_12522
  exact y.2

end integral_mem_closure_of_base_change

open integral_mem_closure_of_base_change in
public theorem valuation_normalization_1 : integral_mem_closure_of_base_change := by
  intro L K L' K' _ _ _ _ _ _ _ _ _ b O hK hO z hz
  let _ : Algebra L L' := b.toAlgebra
  let _ : Algebra L K' := ((algebraMap K K').comp (algebraMap L K)).toAlgebra
  have _ : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun l => RingHom.congr_fun hK.1 l
  let _ : Algebra O K' := ((algebraMap K K').comp (algebraMap O K)).toAlgebra
  have _ : IsScalarTower O K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have _ : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have _ : IsScalarTower ℚ L L' := IsScalarTower.of_algebraMap_eq fun q =>
    RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ L') ((algebraMap L L').comp (algebraMap ℚ L))) q
  have _ : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  obtain ⟨θ, hθ⟩ := Field.exists_primitive_element L L'
  have h_mem_679 : IsIntegral L (algebraMap L' K' θ) := (IsIntegral.of_finite L θ).algebraMap
  let f : L →+* O := (algebraMap L K).codRestrict O hO
  have mem_valuation_subring_of_is_integral_3 : ∀ w : K', IsIntegral L w → IsIntegral O w := fun w ⟨p, h_monic_17, hp⟩ =>
    ⟨p.map f, h_monic_17.map f, by
      rw [Polynomial.eval₂_map, show (algebraMap O K').comp f = algebraMap L K' from RingHom.ext fun _ => rfl]
      exact hp⟩
  have hrange : ∀ l : L', algebraMap L' K' l ∈ IntermediateField.adjoin K {algebraMap L' K' θ} := by
    intro l
    have hl : l ∈ Algebra.adjoin L {θ} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (IsIntegral.of_finite L θ).isAlgebraic, hθ]
      trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hl
    obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hl
    rw [← Polynomial.aeval_algebraMap_apply, ← Polynomial.aeval_map_algebraMap K]
    exact IntermediateField.algebra_adjoin_le_adjoin K _ (Polynomial.aeval_mem_adjoin_singleton K _)
  have hE : IntermediateField.adjoin K {algebraMap L' K' θ} = ⊤ := by
    rw [eq_top_iff]
    intro w _
    have hw : w ∈ Subfield.closure (Set.range (algebraMap L' K') ∪ Set.range (algebraMap K K')) :=
      hK.2.2 ▸ Subfield.mem_top w
    refine (Subfield.closure_le (t := (IntermediateField.adjoin K {algebraMap L' K' θ}).toSubfield)).2 ?_ hw
    rintro _ (⟨l, rfl⟩ | ⟨c, rfl⟩)
    · exact hrange l
    · exact IntermediateField.algebraMap_mem _ c
  let B : PowerBasis K K' := (IntermediateField.adjoin.powerBasis h_mem_679.tower_top).map
    ((IntermediateField.equivOfEq hE).trans IntermediateField.topEquiv)
  have h_loc_16915 : B.gen = algebraMap L' K' θ := by
    simp [B, IntermediateField.adjoin.powerBasis_gen]
  have _ : FiniteDimensional K K' := B.finite
  have hmem := Algebra.discr_mul_isIntegral_mem_adjoin (R := O) K (B := B) (by rw [h_loc_16915]; exact mem_valuation_subring_of_is_integral_3 _ h_mem_679)
    (show IsIntegral O z from hz)
  have has_matrix_derivative_at_ratio : Algebra.discr K B.basis ≠ 0 := Algebra.discr_not_zero_of_basis K B.basis
  have h_le_6417 : IsIntegral L (Algebra.discr K B.basis) :=
    Algebra.discr_isIntegral K fun i => by rw [PowerBasis.coe_basis, h_loc_16915]; exact h_mem_679.pow _
  have h_loc_4709 : (Algebra.discr K B.basis)⁻¹ ∈ O := mem_of_integral_fraction O hO h_le_6417.inv
  have h1 : Algebra.discr K B.basis • z ∈
      Subring.closure (algebraMap K K' '' O ∪ Set.range (algebraMap L' K')) := by
    rw [h_loc_16915] at hmem
    have h : Algebra.discr K B.basis • z ∈ (Algebra.adjoin O {algebraMap L' K' θ}).toSubring := hmem
    rw [Algebra.adjoin_eq_ring_closure] at h
    refine Subring.closure_mono ?_ h
    rintro _ (⟨y, rfl⟩ | h)
    · exact Or.inl ⟨y, y.2, rfl⟩
    · exact Or.inr ⟨θ, (Set.mem_singleton_iff.1 h).symm⟩
  have h2 : algebraMap K K' (Algebra.discr K B.basis)⁻¹ ∈
      Subring.closure (algebraMap K K' '' O ∪ Set.range (algebraMap L' K')) :=
    Subring.subset_closure (Or.inl ⟨_, h_loc_4709, rfl⟩)
  have hz' : z = algebraMap K K' (Algebra.discr K B.basis)⁻¹ * (Algebra.discr K B.basis • z) := by
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ has_matrix_derivative_at_ratio, map_one, one_mul]
  rw [hz']
  exact mul_mem h2 h1

end w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39.exists_nonzero_smooth_multiplier
