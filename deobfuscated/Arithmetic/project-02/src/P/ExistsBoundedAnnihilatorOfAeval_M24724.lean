import P.Bounded_M98742
import P.EventuallyPlaneIntegralEstimate_M51342
import P.WronskianValuationBounds_M38850

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

def map_aeval_eq_zero_of_ker_le {W : Type} [AddCommGroup W] [Module F W] (V : ValuationSubring F) (a : F) (S : Set W) : Submodule V W :=
  .span V ((a • ·) '' S)

structure Loc (V : ValuationSubring F) (N : ℕ) (κ : Fin ρ → Ω) (E G G' : Set (GermExpressionBound F ρ)) (Λ : Set (F × F))
    (p l : GermExpressionBound F ρ) (u ξ z m : F) : Prop where
  hermitian_pairing_eq_twice_norm_sq : ξ ∈ V
  adjoint_conjugate_bracket_coordinates : z ^ N * ξ ^ 2 ∈ V
  mm : m ^ N / ξ ∈ V
  one : l.2 = 1
  sec : ∀ g ∈ G, g - g.2 • l ∈ map_aeval_eq_zero_of_ker_le V (u * ξ) (insert (z • p) E)
  log : ∀ g ∈ G, lie_representation_of_adjoint_generation κ g ∈ map_aeval_eq_zero_of_ker_le V (u * ξ) Λ
  lie_representation_mem_chart : lie_representation_of_adjoint_generation κ p ∈ map_aeval_eq_zero_of_ker_le V m Λ
  sub : ∀ v ∈ G', v ∈ map_aeval_eq_zero_of_ker_le V u {p} ⊔ map_aeval_eq_zero_of_ker_le V (u * ξ) E
  gen : u • p ∈ Submodule.span V G' ⊔ map_aeval_eq_zero_of_ker_le V (u * ξ) E

section Num_100

variable (t : Ω) (E : Ext Ω F ρ r) (n N : ℕ) (b : Valuation Ω ℝ≥0) (d d' : Finset (ValuedLinearData Ω F ρ))

def padic_power_estimate : Set (F × F) := {ω | ∃ i ∈ d, ω = det_linear_evaluations_eq_det_mul_det E.a E.X.D i.φ}

def InvariantPairApproximation (V : ValuationSubring F) : Prop := ∃ (u ξ z m : F) (p : Fin ρ → Ω) (l : GermExpressionBound F ρ), u ≠ 0 ∧ ξ ≠ 0 ∧
  V.valuation u = exists_injective_matrix_extension d V ∧ exists_combined_theta_data d V ^ 3 * exists_ring_maps_with_nilpotent_images t E V = V.valuation (ξ * u) ^ 3 * E.l.sup V.valuation ∧ p ∈ exists_ball_differentiable_scaled_chart b d ∧
  (∃ c : Ω, ∃ p₀ ∈ eval_sum_smul_basis d, p = c • p₀) ∧ Loc V N E.κ (up F '' exists_ball_differentiable_scaled_chart b d) (integral_and_residue_independent d) (integral_and_residue_independent d')
    (padic_power_estimate E d) (up F p) l u ξ z m

def AdmissibleIntegralTuple : Prop := ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → ∀ i ∈ d, ∀ e : Fin ρ → Ω,
  i.s • up F e ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d') V

variable (L) in
structure CommonFormallyEtaleHypersurfaceChart : Prop where
  adm : SmallRangeSequence E n d
  fill : AdmissibleIntegralTuple d d ∧ AdmissibleIntegralTuple d d'
  exists_integral_tuple_of_valuation_bound : ∀ V, PolynomialTraceRealization b V → InvariantPairApproximation t E N b d d' V
  valuation_matrix_eq : ∃ c : L, ∀ v ∈ exists_ball_differentiable_scaled_chart b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

variable (L) in
def Num_100 (y : ℝ) : Prop :=
  CommonFormallyEtaleHypersurfaceChart L t E n N b d d' ∧ ∃ z μ 𝒱, valuation_comparison_relation E b d z y ∧ Count_1 t E n b d μ 𝒱 (N ^ 2 * z)

def valued_linear_condition (i : ValuedLinearData Ω F ρ) : Prop := ∀ V : ValuationSubring F, PolynomialTraceRealization b V → i.g ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V

end Num_100

section Model

variable {S : FiniteFieldFamily L} (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : AnalyticLocalSection Ω F S) (P : Finset S.monodromy_comparison_condition)

def submodule_dimension_bound_of_span (ω : Ω) (ξ : Fin r → F →ₗ[Ω] Ω) : ℝ := (2 * prime_matrix_condition_of_siegel_geometry Ω F - 2) * drop (affine_relation_bifiltration_transfer b (local_section_fibre X b M P ω))
  (affine_relation_bifiltration_transfer b (local_section_fibre X b M P ω) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) +
    3 * ∑ β ∈ P, eta_100 (b ω) ^ 2 / M.sum_nat_abs_coeff_le β

structure ApproximateInvariantBounds (ω : Ω) (N : ℕ) (k : S.monodromy_comparison_condition → ℕ) : Prop where
  adj_100 : ∀ β, k (S.adj_100 β) = k β
  one : ∀ β, 1 ≤ k β ∧ k β ≤ N
  pow : ∀ β ∈ P, ω ≠ 0 ∧ b ω ^ N = M.v (S.adj_100 β).1 (M.par β) ^ k β

structure ScaleHierarchy (ω : Ω) (io : S.monodromy_comparison_condition → Fin ρ) (la : Fin ρ → Ω) : Prop where
  node : ∀ β ∈ P, la (io β) • (M.par β * M.par (S.adj_100 β)) = algebraMap Ω F ω
  one : ∀ j, (∀ β ∈ P, io β ≠ j) → la j = 1
  size : ∀ j, 1 ≤ b (la j)

def EtaleSolution (β : S.monodromy_comparison_condition) (V : ValuationSubring F) : Prop := (∀ a ∈ M.Pol_101 β, a ∈ V) ∧ indexed_univariate_polynomial M P (S.adj_100 β) / indexed_univariate_polynomial M P β ∈ V

def exi_101 (io : S.monodromy_comparison_condition → Fin ρ) (la : Fin ρ → Ω) (β : S.monodromy_comparison_condition) : Fin ρ → Ω :=
  if β ∈ P ∨ S.adj_100 β ∈ P then Pi.single (io β) (la (io β)) else 0

variable (F) in
def bounded_aeval_of_common_denominator (la : Fin ρ → Ω) : Set (GermExpressionBound F ρ) := .range fun j => up F (Pi.single j (la j))

structure NormalizedValuedLinearData (τ : Ω) (lam : S.monodromy_comparison_condition → Fin ρ → F) (G : S.monodromy_comparison_condition → F) (k : S.monodromy_comparison_condition → ℕ) (io : S.monodromy_comparison_condition → Fin ρ) (la : Fin ρ → Ω)
    (d d' : Finset (ValuedLinearData Ω F ρ)) : Prop where
  exists_uniformization_lattice : (∀ i ∈ d, i.c = 1) ∧ (eval_sum_smul_basis d : Set (Fin ρ → Ω)) = insert 0 (.range fun j => Pi.single j (la j))
  padic_complex_valuation_partial_deriv : ∃ d₀, NormalizedValuedFrame X M P τ lam G d₀ ∧ (∀ V, exists_injective_matrix_extension d V = exists_injective_matrix_extension d₀ V) ∧ ∀ i ∈ d₀, ∃ i' ∈ d, i'.φ = i.φ
  top : ∀ β V, EtaleSolution M P β V → exists_combined_theta_data d V = V.valuation (G β * indexed_univariate_polynomial M P β ^ k β / M.gen X β)
  sec : ∀ β V, EtaleSolution M P β V → ∀ g ∈ integral_and_residue_independent d, g - g.2 • (lam β, 1) ∈
    map_aeval_eq_zero_of_ker_le V (G β * indexed_univariate_polynomial M P β ^ k β) (insert ((indexed_univariate_polynomial M P β ^ 2)⁻¹ • up F (exi_101 P io (1 : Fin ρ → Ω) β)) (bounded_aeval_of_common_denominator F la))
  fill : ∀ β V, EtaleSolution M P β V → map_aeval_eq_zero_of_ker_le V (G β * indexed_univariate_polynomial M P β ^ k β) (bounded_aeval_of_common_denominator F la) ≤ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V ⊓ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d') V
  sub : ∀ β V, EtaleSolution M P β V →
    exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d') V = map_aeval_eq_zero_of_ker_le V (G β) {up F (exi_101 P io la β)} ⊔ map_aeval_eq_zero_of_ker_le V (G β * indexed_univariate_polynomial M P β ^ k β) (bounded_aeval_of_common_denominator F la)

end Model

section differentiable_germ_flag_compatibility

variable {K : Type} [Field K] [Algebra Ω K]

def frame_index_condition (D : is_metric_interpolant K) : Prop := ∃ S : Finset K, ∀ V, SaturatedSiegelFamilyData.hom_100 D V = S.sup V.valuation

structure FermionicVacuumRelations {t : Ω} (A A' : Derivation ℤ K K) (κ : Fin r → Ω) (ν : AbsoluteValueExtensionPoint L t → (Fin r → Ω) → ℝ≥0)
    (P : Finset (Fin r → Ω)) (G G' : Finset (GermExpressionBound K r)) (Ψ : Finset K) (N : ℕ) (D CompatibleTorsionAction DefinableFormula : is_metric_interpolant K) : Prop where
  valuation_group_data : is_bounded_subspace ν (⊤ : Submodule Ω (Fin r → Ω))
  valuation_matrix_eq : finite_shift_set_for_dot_product_bound ν κ
  pos : 0 < N
  loc : ∀ b V, PolynomialTraceRealization b.1 V → ∃ u θ x z m p l, GeneralPosition_1 D V u ∧ GeneralPosition_1 CompatibleTorsionAction V θ ∧ GeneralPosition_1 (-DefinableFormula) V x ∧ ν b p ≤ 1 ∧
    (∃ c : Ω, ∃ p₀ ∈ P, p = c • p₀) ∧ (G.sup fun g => V.valuation g.2) = V.valuation (u * θ * x ^ N) ∧
      Loc V N κ (up K '' {v | ν b v ≤ 1}) G G' (det_linear_evaluations_eq_det_mul_det A A' '' Ψ) (up K p) l u (x ^ N) z m
  flat : uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => ∀ V, PolynomialTraceRealization b.1 V → GeneralPosition_1 DefinableFormula V 1

variable (L Ω) in
def Sub (G G' : Finset (GermExpressionBound K r)) (D D' : is_metric_interpolant K) : Prop := ∀ V, Over L Ω V → ∀ u u', GeneralPosition_1 D V u → GeneralPosition_1 D' V u' →
  ∀ w : GermExpressionBound K r, u' • w ∈ exists_kernel_vector_or_bounded_multiplier G' V ↔ w.2 = 0 ∧ u • w ∈ exists_kernel_vector_or_bounded_multiplier G V

end differentiable_germ_flag_compatibility

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.AdmissibleScale
