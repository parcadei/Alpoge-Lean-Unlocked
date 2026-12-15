module

public import P.ExistsColumnChoiceForDetProduct_M03686
public import P.GaloisCountingBounds_M46463
public import P.WeightedPrimeIntervalEstimate_M53759

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1

open com_125 com_125.Field Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {GeneratedFunctionAlgebra : ArithmeticEstimateData L β₀ A a c B} {K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1 : ℕ}

namespace ArithmeticEstimateData

variable (GeneratedFunctionAlgebra)

def a₀ : ℝ := GeneratedFunctionAlgebra.h * GeneratedFunctionAlgebra.x

def ControlledFiberMap (b : Fin GeneratedFunctionAlgebra.I) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := galois_block_weight L GeneratedFunctionAlgebra.η GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul GeneratedFunctionAlgebra.start GeneratedFunctionAlgebra.ψ b

def minpoly_eq_of_monic_irreducible : ℕ := ⌈GeneratedFunctionAlgebra.x * Real.log GeneratedFunctionAlgebra.x ^ 2⌉₊

def etale_solution_of_mem_span_pow_mul : ℝ := 2 * GeneratedFunctionAlgebra.x ^ 2 * GeneratedFunctionAlgebra.a₀

def eventual_branched_fiber_bound (p : PadicComplexValuation L) : ℝ := GeneratedFunctionAlgebra.minpoly_eq_of_monic_irreducible * GeneratedFunctionAlgebra.a₀ / (p.1.P : ℕ)

end ArithmeticEstimateData

def BlowupSequenceOpenCover.witt_root_prime_sum_condition (E : BlowupSequenceOpenCover L) (m : ℕ) (s : ℝ) (v : BlowupSequenceOpenCover.PrimeSumParameters_1 L) : Prop :=
  (∀ τ j d, v τ j d ≤ 1) ∧ (∀ τ j d, m ≤ d → v τ j d = 0) ∧ (∀ τ j d, (E.A : ℝ) * v τ j d ≤ s) ∧
    galois_weight_type.power_series_evaluation_condition E.g m (E.frame_vanishing_and_independence v) ∧
    ∃ f : BlowupSequenceOpenCover.PolynomialListBounds L, (∀ τ j, f τ j ≤ m) ∧ (∀ τ k μ, E.frame_vanishing_and_independence v τ k μ ≤ E.exists_multiple_of_eigenvalue_mem f τ k μ) ∧
      ∀ V, E.conjugate_index_1 f V ≤ m / 2


namespace AuxiliaryParameterBounds

variable (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1)

def section_induced_morphism : ℝ := Real.log R.q₀

def exists_denominator_dual_derivation_basis : ℕ := log_interval_count R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism

abbrev FinitePadicDifferentialData : Type := Fin GeneratedFunctionAlgebra.N ⊕ (Fin GeneratedFunctionAlgebra.I × Fin R.exists_denominator_dual_derivation_basis)

def differential_coordinate_index : R.FinitePadicDifferentialData → Fin GeneratedFunctionAlgebra.I
  | .inl ν => GeneratedFunctionAlgebra.eval_sum_elim_eq_algebra_map_mul ν
  | .inr bi => bi.1

def S : R.FinitePadicDifferentialData → (L ≃ₐ[ℚ] L) → ℝ → ℝ
  | .inl ν => fun τ u => distance_sq_extrapolation_bound GeneratedFunctionAlgebra.η (fun j => (GeneratedFunctionAlgebra.ψ ν τ j : ℝ)) (GeneratedFunctionAlgebra.start ν) u
  | .inr bi => localized_function_piece R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap bi.1) bi.2

def galois_basis_weight (b : Fin GeneratedFunctionAlgebra.I) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := GeneratedFunctionAlgebra.ControlledFiberMap b + generic_point_degree_comparison R.exists_integral_tuple_of_valuation_bound R.section_induced_morphism GeneratedFunctionAlgebra.sc.n (GeneratedFunctionAlgebra.ControlledFiberMap b)

def padic_family_element (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) : GeneratedFunctionAlgebra.w.W.M.F :=
  haveI := GeneratedFunctionAlgebra.modulus_ne_zero
  prime_power_fiber_scaling_finset_sum Finset.univ fun k => R.ℛ.pow_100 (galois_weight_of_family GeneratedFunctionAlgebra.a₀ (R.S k)) GeneratedFunctionAlgebra.q (X k)

def q' : ℕ := Q ^ R.r' * R.q₀ ^ GeneratedFunctionAlgebra.sc.n

def characteristic_coordinate_family (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q') :
    R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q :=
  fun k => GeneratedFunctionAlgebra.w.galois_translate 1 (X k) fun o => -GeneratedFunctionAlgebra.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses (R.differential_coordinate_index k)) o

def differential_coordinate_value (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q') : GeneratedFunctionAlgebra.w.W.M.F :=
  witt_lift_matrix_condition GeneratedFunctionAlgebra.w.W fun o => fun k => R.characteristic_coordinate_family X SiegelGeometryCoreHypotheses k o

def log_q_card_factor : ℝ := Fintype.card R.FinitePadicDifferentialData * Fintype.card GeneratedFunctionAlgebra.w.D * Real.log GeneratedFunctionAlgebra.q

def joint_observable_filtration (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q') : GeneratedFunctionAlgebra.w.W.M.F :=
  witt_lift_matrix_condition GeneratedFunctionAlgebra.w.W fun o => ((fun b => basis_coordinates_mod (GeneratedFunctionAlgebra.w.is_transcendence_basis_sum_elim 1) (Q ^ R.r') (GeneratedFunctionAlgebra.w.conjugate_integer_family 1 (SiegelGeometryCoreHypotheses b) o)), fun k => R.characteristic_coordinate_family X SiegelGeometryCoreHypotheses k o)

end AuxiliaryParameterBounds

namespace AuxiliaryParameterBounds

variable (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1)

instance ne_zero_auxiliary_modulus : NeZero R.q' := ⟨by
  unfold q'; exact mul_ne_zero (pow_ne_zero _ R.q_prime.ne_zero) (pow_ne_zero _ R.base_prime.ne_zero)⟩


def polynomial_condition_of_lift : Finset (PadicComplexValuation L) := R.supp.filter fun p => K₀ < (p.1.P : ℕ)

def valuation_support_1 : Finset (PadicComplexValuation L) := R.supp.filter fun p => (p.1.P : ℕ) = Q



def local_differential_average (p : PadicComplexValuation L) (hp : p ∈ R.supp) (v : Fin GeneratedFunctionAlgebra.I → BlowupSequenceOpenCover.PrimeSumParameters_1 L) (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q)
    (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q') : GeneratedFunctionAlgebra.w.W.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ (fun b => (R.exists_column_choice_for_det_product p hp).A • R.ℛ.pow_100 ((R.exists_column_choice_for_det_product p hp).frame_vanishing_and_independence (v b)) R.q' (SiegelGeometryCoreHypotheses b)) ⊞₂
    (GeneratedFunctionAlgebra.eventual_branched_fiber_bound p).toNNReal • R.differential_coordinate_value X SiegelGeometryCoreHypotheses

def generated_coordinate_element (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q') : GeneratedFunctionAlgebra.w.W.M.F :=
  GeneratedFunctionAlgebra.etale_solution_of_mem_span_pow_mul.toNNReal • R.joint_observable_filtration X SiegelGeometryCoreHypotheses

def local_polynomial_bounds (p : PadicComplexValuation L) (hp : p ∈ R.supp) (b : Fin GeneratedFunctionAlgebra.I) : BlowupSequenceOpenCover.PolynomialListBounds L := fun τ j =>
  ∑ k ∈ Finset.univ.filter (fun k => R.differential_coordinate_index k = b), (R.exists_column_choice_for_det_product p hp).flat GeneratedFunctionAlgebra.a₀ (R.S k) τ j

def padic_coordinate_compatibility (X : R.FinitePadicDifferentialData → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D GeneratedFunctionAlgebra.q) (SiegelGeometryCoreHypotheses : Fin GeneratedFunctionAlgebra.I → characteristic_locus → mem_of_coordinate_extension GeneratedFunctionAlgebra.w.D R.q') : Prop :=
  haveI := GeneratedFunctionAlgebra.modulus_ne_zero
  siegel_uniformization_1 fun o => ((fun k => X k o), fun b => SiegelGeometryCoreHypotheses b o)

end AuxiliaryParameterBounds

namespace AuxiliaryParameterBounds

variable (R : AuxiliaryParameterBounds GeneratedFunctionAlgebra K₀ Q cH eq_zero_of_forall_lie_eq_zero h_arg_5990 primitiveElementConstant_1)

def lie_102 : Finset R.supp := R.supp.attach.filter fun p => K₀ < (p.1.1.P : ℕ)

def selected_support : Finset R.supp := R.supp.attach.filter fun p => (p.1.1.P : ℕ) = Q

abbrev L' (p : R.supp) : BlowupSequenceOpenCover L := R.exists_column_choice_for_det_product p.1 p.2

end AuxiliaryParameterBounds

end ExtendedRiemannHypothesis_1
