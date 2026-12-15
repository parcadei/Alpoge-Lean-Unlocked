module
public import P.UniformSectionFrameBounds_M55377

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field

namespace exists_section_with_wronskian_product_bounds

abbrev exists_valuation_adapted_coordinates : IntermediateField ℚ ℚ := IntermediateField.adjoin ℚ (Set.range fun e : Empty => e.elim)

theorem polynomial_mem_adjoin_ratfunc_x (s : Set ℚ) (x : ℚ) : x ∈ IntermediateField.adjoin ℚ s := by
  simpa using (IntermediateField.adjoin ℚ s).algebraMap_mem x

theorem is_transcendence_basis_empty_rat : IsTranscendenceBasis exists_valuation_adapted_coordinates (Fin.elim0 : Fin 0 → ℚ) := by
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic]
  refine ⟨algebraicIndependent_empty_type, ⟨fun x => ?_⟩⟩
  have h := Subalgebra.algebraMap_mem (Algebra.adjoin exists_valuation_adapted_coordinates (Set.range (Fin.elim0 : Fin 0 → ℚ)))
    (⟨x, polynomial_mem_adjoin_ratfunc_x _ x⟩ : exists_valuation_adapted_coordinates)
  exact isAlgebraic_algebraMap (⟨x, h⟩ : Algebra.adjoin exists_valuation_adapted_coordinates (Set.range (Fin.elim0 : Fin 0 → ℚ)))

theorem rat_top_finitely_generated : (⊤ : IntermediateField exists_valuation_adapted_coordinates ℚ).FG := by
  refine ⟨∅, ?_⟩
  rw [Finset.coe_empty, IntermediateField.adjoin_empty, eq_comm, eq_bot_iff]
  intro x _
  exact (⊥ : IntermediateField exists_valuation_adapted_coordinates ℚ).algebraMap_mem ⟨x, polynomial_mem_adjoin_ratfunc_x _ x⟩

abbrev transcendence_basis_derivations : FieldWithFinitelyGeneratedSubfield where
  K := ℚ
  κ := exists_valuation_adapted_coordinates
  local_field_condition_5 := ⟨∅, by
    show _ = IntermediateField.adjoin ℚ _
    rw [Finset.coe_empty, Set.range_eq_empty, IntermediateField.adjoin_empty]⟩
  fg := rat_top_finitely_generated
  s := 0
  T := Fin.elim0
  basis := is_transcendence_basis_empty_rat
  D := Fin.elim0
  vertical := fun i => i.elim0
  dual := fun i => i.elim0

abbrev exists_chart_for_parameter_fiber : AnalyticLocalSection where
  toFieldWithFinitelyGeneratedSubfield := transcendence_basis_derivations
  γ := Empty
  ι := Empty
  c := fun e => e.elim
  w := fun e => e.elim
  m := 0
  j := Fin.elim0
  z := ⟨⊤, (⊤ : Subring ℚ).subtype⟩
  isLocal := fun f _ _ => Subring.mem_top f⁻¹
  mem := ⟨fun e => e.elim, fun e => e.elim, fun i => i.elim0⟩

theorem eq_zero_of_aeval_eq_zero_2 {σ R : Type} [CommRing R] [Algebra R ℚ] [IsEmpty σ] (H : MvPolynomial σ R)
    (t : σ → ℚ) (hR : Function.Injective (algebraMap R ℚ)) (h : aeval t H = 0) : H = 0 := by
  rw [MvPolynomial.eq_C_of_isEmpty H] at h ⊢
  rw [aeval_C] at h
  rw [hR (h.trans (map_zero _).symm), map_zero]

theorem size (g : ℕ) : exists_chart_for_parameter_fiber.Pol_100 g where
  indep := algebraicIndependent_empty_type
  base := rfl
  top := by
    rw [eq_top_iff]
    intro x _
    exact polynomial_mem_adjoin_ratfunc_x _ x
  card_le := by simp
  size := ⟨fun e => e.elim, fun e => e.elim, fun i => i.elim0⟩

theorem not_degree_radius_condition (e : ℕ) (r : ℝ) : ¬ exists_chart_for_parameter_fiber.degree_radius_condition e r := by
  rintro (⟨H, hH, -, h⟩ | ⟨H, hH, -, -, h⟩)
  · exact hH (eq_zero_of_aeval_eq_zero_2 (σ := Fin 0 ⊕ Fin 0) H _ (algebraMap ℤ ℚ).injective_int h)
  · exact hH (eq_zero_of_aeval_eq_zero_2 (σ := Fin 0) H _ (algebraMap ℚ ℚ).injective h)

end exists_section_with_wronskian_product_bounds

open exists_section_with_wronskian_product_bounds in
theorem subfield_degree_condition_holds_1 : exists_section_with_wronskian_product_bounds :=
  ⟨exists_chart_for_parameter_fiber, fun _ g _ blo_104 => ⟨size g, ⟨fun e => e.elim, fun i => i.elim0⟩, g, le_rfl, ⟨blo_104, fun e => e.elim⟩,
    not_degree_radius_condition _ _⟩⟩

end w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality
