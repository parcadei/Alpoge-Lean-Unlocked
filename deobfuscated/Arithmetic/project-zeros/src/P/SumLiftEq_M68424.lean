module

public import P.MinpolyEqOfMonicIrreducible_M26907

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B} {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ}

namespace AuxiliaryParameterBounds

variable (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1) (v : R.supp → Fin GeneratedFunctionAlgebra.I → BlowupSequenceOpenCover.PrimeSumParameters_1 L)
  (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q')

open Classical in
def equivariant_residue_point (p : PadicComplexValuation L) : (R.equivariant_residue_model p).X :=
  if hp : p ∈ R.supp then
    if K₀ < (p.1.P : ℕ) then (R.equivariant_residue_model p).exists_fixed_tripotent_of_idempotent (R.local_differential_average p hp (v ⟨p, hp⟩) X SiegelGeometryCoreHypotheses) else (R.equivariant_residue_model p).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)
  else ProjectiveKobayashiChain.o

theorem compact_chart_density_eq_zero (p : PadicComplexValuation L) : (R.equivariant_residue_model p).compact_chart_density_gluing (R.equivariant_residue_point v X SiegelGeometryCoreHypotheses p) = 0 := by
  unfold equivariant_residue_point
  split_ifs
  · exact ((R.equivariant_residue_model p).exists_alg_closed_valuation_extension.filtration_projection_properties _ (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)).2.1
  · exact ((R.equivariant_residue_model p).exists_alg_closed_valuation_extension.filtration_projection_properties _ (R.generated_coordinate_element X SiegelGeometryCoreHypotheses)).2.1
  · exact (R.equivariant_residue_model p).exists_alg_closed_valuation_extension.map_origin_eq_zero

def residue_section : ResidueModelSection R.equivariant_residue_model where
  supp := R.supp
  n := R.equivariant_residue_point v X SiegelGeometryCoreHypotheses
  compact_chart_density_gluing := R.compact_chart_density_eq_zero v X SiegelGeometryCoreHypotheses

open Classical in
def equivariant_residue_section : ResidueModelSection R.equivariant_residue_model where
  supp := R.supp
  n := fun p => if K₀ < (p.1.P : ℕ) then ProjectiveKobayashiChain.o else R.equivariant_residue_point v X SiegelGeometryCoreHypotheses p
  compact_chart_density_gluing := fun p => by
    split_ifs
    · exact (R.equivariant_residue_model p).exists_alg_closed_valuation_extension.map_origin_eq_zero
    · exact R.compact_chart_density_eq_zero v X SiegelGeometryCoreHypotheses p

theorem local_average_fixed_point (p : R.supp) (hp : K₀ < (p.1.1.P : ℕ)) :
    R.equivariant_residue_point v X SiegelGeometryCoreHypotheses p.1 = (R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.local_differential_average p.1 p.2 (v p) X SiegelGeometryCoreHypotheses) := by
  unfold equivariant_residue_point
  rw [dif_pos p.2, if_pos hp]

theorem generated_coordinate_fixed_point (p : R.supp) (hp : (p.1.1.P : ℕ) = Q) :
    R.equivariant_residue_point v X SiegelGeometryCoreHypotheses p.1 = (R.equivariant_residue_model p.1).exists_fixed_tripotent_of_idempotent (R.generated_coordinate_element X SiegelGeometryCoreHypotheses) := by
  have hQ := R.q_le_initial_bound
  unfold equivariant_residue_point
  rw [dif_pos p.2, if_neg (by omega)]

theorem local_order_on_polynomial_support {p : PadicComplexValuation L} (hp : p ∈ R.polynomial_condition_of_lift) : (R.equivariant_residue_section v X SiegelGeometryCoreHypotheses).n p = ProjectiveKobayashiChain.o := by
  have h := (Finset.mem_filter.1 hp).2
  simp only [equivariant_residue_section, if_pos h]

theorem local_order_on_valuation_support {p : PadicComplexValuation L} (hp : p ∈ R.valuation_support_1) : (R.equivariant_residue_section v X SiegelGeometryCoreHypotheses).n p = (R.residue_section v X SiegelGeometryCoreHypotheses).n p := by
  have h := (Finset.mem_filter.1 hp).2
  have hQ := R.q_le_initial_bound
  simp only [equivariant_residue_section, residue_section, if_neg (show ¬ K₀ < (p.1.P : ℕ) by omega)]

open Classical in
theorem support_eq_union : R.polynomial_condition_of_lift ∪ R.valuation_support_1 = R.supp := by
  ext p
  simp only [polynomial_condition_of_lift, valuation_support_1, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro (h | h)
    · exact h.1
    · exact h.1
  · intro hp
    by_cases h : K₀ < (p.1.P : ℕ)
    · exact Or.inl ⟨hp, h⟩
    · right
      refine ⟨hp, ?_⟩
      rcases (R.mem_supp p).1 hp with h' | h'
      · exact absurd h'.1 h
      · exact h'

theorem support_parts_disjoint : Disjoint R.polynomial_condition_of_lift R.valuation_support_1 := by
  have hQ := R.q_le_initial_bound
  refine Finset.disjoint_filter.2 fun p _ h1 h2 => ?_
  omega

theorem sum_lift_eq (f : PadicComplexValuation L → ℝ) : ∑ p ∈ R.lie_102, f p.1 = ∑ p ∈ R.polynomial_condition_of_lift, f p := by
  unfold lie_102 polynomial_condition_of_lift
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_attach R.supp (fun p => if K₀ < (p.1.P : ℕ) then f p else 0)

theorem sum_selected_support (f : PadicComplexValuation L → ℝ) : ∑ p ∈ R.selected_support, f p.1 = ∑ p ∈ R.valuation_support_1, f p := by
  unfold selected_support valuation_support_1
  rw [Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_attach R.supp (fun p => if (p.1.P : ℕ) = Q then f p else 0)

theorem prime_gt_of_mem_disjoint_support {p : R.supp} (hp : p ∈ R.lie_102) : K₀ < (p.1.1.P : ℕ) := (Finset.mem_filter.1 hp).2

theorem prime_eq_of_mem_selected_support {p : R.supp} (hp : p ∈ R.selected_support) : (p.1.1.P : ℕ) = Q := (Finset.mem_filter.1 hp).2

end AuxiliaryParameterBounds

end ExtendedRiemannHypothesis_1
