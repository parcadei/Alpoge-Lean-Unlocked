import P.ExistsMultipleOfEigenvalueMem_M99354
import P.FieldRangeLeOfRatiosGenerate_M82759

noncomputable section

open MvPolynomial Topology SmoothHypersurfaces_1 MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped InnerProductSpace ContDiff ComplexOrder

namespace ProjectiveVarieties_1

variable {σ : ValuativeRankOneBounds} {J' : Type}

def SubspaceDivisorData.aeval_zero_of_universal_vanishing (J : Type) (ϑ : indexed_valuation_space σ J') : Prop :=
  uniform_coordinate_family_property J J' fun _ U _ G' P => ∀ y ∈ U, ∀ v : Fin (σ.r * σ.n + 1) → _, valuation_le_aeval_pow ϑ G' P y v = 0
def SubspaceDivisorData.const (J : Type) (ν : (J' → GeneratedDegreeBound σ.N') → CompatibleCoordinateModel σ ℂ → ℝ) : Prop :=
  uniform_coordinate_family_property J J' fun _ U _ G' P => ∀ y ∈ U, ∀ᶠ y' in 𝓝 y, ν (G' y') (P y') = ν (G' y) (P y)
def SubspaceDivisorData.con_101 (J : Type) (θ : reindexed_weighted_element σ.N' J') (ϑ : indexed_valuation_space σ J') (ν : (J' → GeneratedDegreeBound σ.N') → CompatibleCoordinateModel σ ℂ → ℝ) : Prop :=
  uniform_coordinate_family_property J J' fun _ U _ G' P => ∀ y ∈ U, ∀ (j : ℕ) (v₀) (v : Fin j → _),
    ‖valuation_le_aeval_pow ϑ G' P y (Fin.cons v₀ v : Fin (j + 1) → _)‖ ≤ ν (G' y) (P y) * ‖exists_rational_intertwiner_of_weight_vanishing σ.d' θ G' y v₀‖ * ‖valuation_le_aeval_pow ϑ G' P y v‖
def SubspaceDivisorData.integral_of_derivation_valuation_bounds (J : Type) (ϑ : indexed_valuation_space σ J') : Prop :=
  uniform_coordinate_family_property J J' fun p U _ G' P => ∀ y ∈ U, ∃ (m : ℕ) (T : (Fin p → ℂ) → (Fin m → ℂ) →ₗ[ℂ] analytic_parameter_space_3),
    (∀ a b, ContinuousAt (fun y' => ⟪T y' a, T y' b⟫_ℂ) y) ∧ Function.Injective (T y) ∧ ∀ (j : ℕ) (v : Fin j → _),
      ∃ η : (Fin p → ℂ) → Fin m → ℂ, AnalyticAt ℂ η y ∧ ∀ᶠ y' in 𝓝 y, valuation_le_aeval_pow ϑ G' P y' v = T y' (η y')
def SubspaceDivisorData.valuation_specialization (J : Type) (ϑ : indexed_valuation_space σ J') : Prop :=
  uniform_coordinate_family_property J J' fun p U _ G' P => ∀ y ∈ U, ∀ (j m : ℕ) (v : Fin m → Fin j → Fin p → ℂ),
    (∀ a v₀, valuation_le_aeval_pow ϑ G' P y (Fin.cons v₀ (v a) : Fin (j + 1) → _) = 0) → 0 < vector_family_size (fun a => valuation_le_aeval_pow ϑ G' P y (v a)) → ∀ w,
      local_growth_condition (fun t => vector_family_size fun a => valuation_le_aeval_pow ϑ G' P (y + t • w) (v a)) 0 0
def SubspaceDivisorData.first (J : Type) (ϑ : indexed_valuation_space σ J') : Prop :=
  uniform_coordinate_family_property J J' fun _ U _ G' P => ∀ y ∈ U, valuation_le_aeval_pow ϑ G' P y ![] ≠ 0 → ∀ w,
    local_growth_condition (fun t => ‖valuation_le_aeval_pow ϑ G' P (y + t • w) ![]‖ ^ 2) 0 (-(‖valuation_le_aeval_pow ϑ G' P y ![w]‖ ^ 2 / ‖valuation_le_aeval_pow ϑ G' P y ![]‖ ^ 2))
def SubspaceDivisorData.eval_ne_zero_iff_eventually (J : Type) (ϑ : indexed_valuation_space σ J') : Prop :=
  uniform_coordinate_family_property J J' fun _ U _ G' P => ∀ y ∈ U, valuation_le_aeval_pow ϑ G' P y ![] = 0 → ∀ x ∈ con_100 (G' y), ∀ β w,
    (∀ a, w a ∈ tangent_1 (gen (G' y)) (RingHom.id ℂ) x) → (P y).gram_form_eq_quadratic_of_sum (RingHom.id ℂ) β x w = 0
def SubspaceDivisorData.matrix_relation_of_modular_compatibility (J : Type) (u u' : ℕ) (ϑ : indexed_valuation_space σ J') : Prop :=
  ∃ B : ℝ, uniform_coordinate_family_property J J' fun p U G G' P => ∀ (G₁ : (Fin p → ℂ) → J → GeneratedDegreeBound σ.N)
    (g : (Fin p → ℂ) → Matrix (Fin σ.N) (Fin σ.N) ℂ), SmoothHomogeneousFamily σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ con_100 (G₁ y) ↔ (g y).mulVec x ∈ con_100 (G y)) →
    ∀ y ∈ U, ∀ (j : ℕ) (v : Fin j → Fin p → ℂ) (R ρ : ℝ), 1 ≤ R → 0 ≤ ρ →
      (∀ m α, ‖(G₁ y m).coeff α‖ ≤ R ∧ ∀ i, ‖(has_deriv_at_matrix_subst σ.d G₁ y (v i) m).coeff α‖ ≤ 1) →
      (∀ x ∈ con_100 (G₁ y), ‖x‖ = 1 → ∃ (ι : Fin (σ.N - (σ.n + 1)) → J) (κ : Fin (σ.N - (σ.n + 1)) → Fin σ.N),
        ρ ≤ ‖eval x (row_100 (G₁ y) ι κ)‖) →
      ‖valuation_le_aeval_pow ϑ G' P y v‖ * ρ ^ (u' * j) ≤ (B * R ^ u) ^ j * ‖valuation_le_aeval_pow ϑ G' P y ![]‖
def SubspaceDivisorData.ana_100 (J : Type) (ϑ : indexed_valuation_space σ J') (ν : (J' → GeneratedDegreeBound σ.N') → CompatibleCoordinateModel σ ℂ → ℝ) : Prop :=
  uniform_coordinate_family_property J J' fun _ U G G' P => ∀ y ∈ U, ∀ s : ℝ, (∀ x ∈ con_100 (G' y), ∀ β, eval x ((P y).h β) ≠ 0 →
      ∀ w : Fin σ.r → Fin (σ.n + 1) → Fin σ.N → ℂ,
        (∀ i, (∀ a, w i a ∈ tangent_1 (gen (G y)) (RingHom.id ℂ) ((P y).field_range_le_of_ratios_generate (RingHom.id ℂ) β x i)) ∧
          ∀ S : Fin (σ.n + 1) → Fin σ.N,
            ‖(Matrix.of fun a b => w i a (S b)).det‖ ≤ ‖(P y).field_range_le_of_ratios_generate (RingHom.id ℂ) β x i‖ ^ (σ.n + 1)) →
        ‖eval x ((P y).u β) / eval x ((P y).h β) *
          ∏ i, (Matrix.of fun a b => w i a ((Fin.cons (σ.l β i) (σ.S β i) : Fin (σ.n + 1) → _) b)).det‖ ≤ s) →
    ‖valuation_le_aeval_pow ϑ G' P y ![]‖ ^ 2 ≤ ν (G' y) (P y) * s ^ 2
def SubspaceDivisorData.paired_integrals_eq_diagonal (J : Type) (ϑ : indexed_valuation_space σ J') : Prop :=
  uniform_coordinate_family_property J J' fun p U _ G' P => Nonempty (Fin σ.q) →
    ∃ (D : ℕ → Set ((Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ)))
      (x : ℕ → (Fin p → ℂ) × (Fin σ.r × Fin σ.n → ℂ) → Fin σ.N' → ℂ) (β : ℕ → Fin σ.q),
      (∀ i, MeasurableSet (D i) ∧ ∀ z ∈ D i, z.1 ∈ U ∧ AnalyticAt ℂ (x i) z ∧ eval (x i z) ((P z.1).h (β i)) ≠ 0 ∧
        (∀ᶠ z' in 𝓝 z, x i z' ∈ con_100 (G' z'.1)) ∧
        ∀ i', ∀ z' ∈ D i', ∀ t : ℂ, z'.1 = z.1 → x i' z' = t • x i z → i' = i ∧ z' = z) ∧
      ∀ y ∈ U, ENNReal.ofReal (‖valuation_le_aeval_pow ϑ G' P y ![]‖ ^ 2) ≤ ∑' i, ∫⁻ z in {z | (y, z) ∈ D i},
        ‖(P y).gram_form_eq_quadratic_of_sum (RingHom.id ℂ) (β i) (x i (y, z)) fun a => fderiv ℂ (x i) (y, z) (0, Pi.single a 1)‖ₑ ^ 2

end ProjectiveVarieties_1

namespace ProjectiveVarieties_1.centralizes_rational_vector
open SmoothHypersurfaces_1.centralizes_rational_vector

variable {σ : ValuativeRankOneBounds} {J J' : Type}

def exists_homogeneous_of_bounded_polynomial (p : E (σ.r * σ.n) → E σ.N') (y : E (σ.r * σ.n)) (a : Fin σ.r × Fin σ.n) : E σ.N' := exists_polynomial_eval_sum_det p y (finProdFinEquiv a)

def transformed_chart_condition (G' : J' → GeneratedDegreeBound σ.N') (P : CompatibleCoordinateModel σ ℂ) {Z : CompactChartedSpace (σ.r * σ.n)} (ε : Z.M → transform_compatible σ.N') (Ω : Z.M → ℂ) : Prop :=
  NonvanishingThetaIndex (n := σ.r * σ.n) Ω ∧ ∀ (c : AnalyticLocalSection (σ.r * σ.n) Z.M) p x β, differentiable_chart_transitions c → HomogeneousEliminationData G' ε c p x → eval (p (c x)) (P.h β) ≠ 0 →
    local_section_value_1 Ω c (c x) = P.gram_form_eq_quadratic_of_sum (RingHom.id ℂ) β (p (c x)) (exists_homogeneous_of_bounded_polynomial p (c x))
def transform_family_condition (G' : J' → GeneratedDegreeBound σ.N') (P : CompatibleCoordinateModel σ ℂ) {M : Type} (ε : M → transform_compatible σ.N') (g : transform_compatible σ.N) (e : Fin σ.r → M → transform_compatible σ.N) :
    Prop := ∀ x ∈ con_100 G', ∀ β z i, eval x (P.h β) ≠ 0 → ε z = proj_comp_smul_add x → e i z = proj_comp_smul_add (g *ᵥ P.field_range_le_of_ratios_generate (RingHom.id ℂ) β x i)

structure Data_1 (σ : ValuativeRankOneBounds) (J' : Type) where
  m : ℕ
  𝒢 : ExteriorOperatorData (σ.r * σ.n) (Fin m → ℂ)
  Z : (J' → GeneratedDegreeBound σ.N') → CompactChartedSpace (σ.r * σ.n)
  ε : ∀ G', (Z G').M → transform_compatible σ.N'
  K : ∀ G', ProjectiveImageCriterion 𝒢 (Z G')
  Ω : ∀ G', CompatibleCoordinateModel σ ℂ → (Z G').M → ℂ
  e : ∀ G', CompatibleCoordinateModel σ ℂ → Fin σ.r → (Z G').M → transform_compatible σ.N
  γ : ∀ G', CompatibleCoordinateModel σ ℂ → Fin σ.r → (Z G').M → transform_compatible (σ.r * σ.n)
  θ : reindexed_weighted_element σ.N' J'
  ϑ : indexed_valuation_space σ J'

def Data_1.ν (D : Data_1 σ J') (G' : J' → GeneratedDegreeBound σ.N') (P : CompatibleCoordinateModel σ ℂ) : ℝ := √((D.K G').exi_111 : ℝ) +
  (σ.N : ℝ) ^ ((σ.n + 1) * σ.r) * |∫ x, (∑ i, D.γ G' P i x).det.re / ((D.Z G').g x).det.re ∂(D.K G').μ|

def Data_1.AffineRelationSystem (D : Data_1 σ J') (J : Type) : Prop := ∀ G',
  (∃ (Z' : CompactChartedSpace (σ.r * σ.n)) (ε' : Z'.M → transform_compatible σ.N'), HomogeneousMetricData σ.d' G' Z' ε') → HomogeneousMetricData σ.d' G' (D.Z G') (D.ε G') ∧
    (∀ k, (D.K G').exi_111 = k → ∃ (b : Fin k → Completion (D.K G').S) (ι : EuclideanSpace ℂ (Fin k × Fin k) →ₗᵢ[ℂ] analytic_parameter_space_3)
      (ι' : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] analytic_parameter_space_3), (D.K G').P.IntegralDifferentialBasis b ∧
      (∀ ξ μ, bounded_algebraic_relation σ.d' G' ξ (D.ε G') μ → D.θ G' ξ = ((√(k : ℝ) : ℝ) : ℂ)⁻¹ • ι (exi_110 (completion_tuple b ((D.K G').translated_coordinate_estimate μ)))) ∧
      ∀ P (j : ℕ) (ξ : Fin j → _) (μ : Fin j → _), (∀ i, bounded_algebraic_relation σ.d' G' (ξ i) (D.ε G') (μ i)) →
        D.ϑ G' P j ξ = ι' (ev ((D.K G').exists_multiple_of_eigenvalue_mem b (List.ofFn μ) (D.Ω G' P)))) ∧
    ∀ (G : J → GeneratedDegreeBound σ.N) P, HomogeneousCoordinateCompatibility G G' P → transformed_chart_condition G' P (D.ε G') (D.Ω G' P) ∧ transform_family_condition G' P (D.ε G') 1 (D.e G' P) ∧
      ∀ i, chart_coordinate_compatibility (D.e G' P i) (D.γ G' P i)

def presentation_stability_condition (q : ∀ (σ : ValuativeRankOneBounds) (J J' : Type) [Fintype J] [Fintype J'] (h_arg_13812 : Data_1 σ J'), Prop) : Prop :=
  ∀ (σ : ValuativeRankOneBounds) (J J' : Type) [Fintype J] [Fintype J'] (D : Data_1 σ J'), D.AffineRelationSystem J → q σ J J' D

def compatible_model_criterion (q : ∀ (σ : ValuativeRankOneBounds) (J J' : Type) (_G : J → GeneratedDegreeBound σ.N) (h_arg_1395 : J' → GeneratedDegreeBound σ.N') (_P : CompatibleCoordinateModel σ ℂ)
    (Z : CompactChartedSpace (σ.r * σ.n)) (_ε : Z.M → transform_compatible σ.N'), Prop) : Prop := ∀ (σ : ValuativeRankOneBounds) (J J' : Type) (G : J → GeneratedDegreeBound σ.N)
  (G' : J' → GeneratedDegreeBound σ.N') (P : CompatibleCoordinateModel σ ℂ) (Z : CompactChartedSpace (σ.r * σ.n)) (ε : Z.M → transform_compatible σ.N'), HomogeneousCoordinateCompatibility G G' P → HomogeneousMetricData σ.d' G' Z ε →
    q σ J J' G G' P Z ε

def log_deriv_pullback_differential_condition : Prop := ∀ (σ : ValuativeRankOneBounds) (J J' : Type), ProjectiveVarieties_1.uniform_coordinate_family_property (σ := σ) J J' fun p U _ _ P => ∀ y ∈ U, ∀ x β,
  AnalyticAt ℂ (fun q : E σ.N' × E p => eval q.1 ((P q.2).h β)) (x, y) ∧
  (∀ a : ℂ, a ≠ 0 → eval (a • x) ((P y).h β) = a ^ σ.e * eval x ((P y).h β) ∧
    (P y).field_range_le_of_ratios_generate (RingHom.id ℂ) β (a • x) = (P y).field_range_le_of_ratios_generate (RingHom.id ℂ) β x) ∧
  (eval x ((P y).h β) ≠ 0 → (∀ i, AnalyticAt ℂ (fun q : E σ.N' × E p => (P q.2).field_range_le_of_ratios_generate (RingHom.id ℂ) β q.1 i) (x, y)) ∧
    ∀ w, AnalyticAt ℂ (fun q : (E σ.N' × E p) × (Fin σ.r × Fin σ.n → E σ.N') =>
      (P q.1.2).gram_form_eq_quadratic_of_sum (RingHom.id ℂ) β q.1.1 q.2) ((x, y), w))

def analytic_differential_condition_38 : Prop := compatible_model_criterion fun σ _ _ _ G' P _ ε => (∃ Ω, transformed_chart_condition G' P ε Ω) ∧
  (transformed_chart_condition G' P ε 0 → ∀ x ∈ con_100 G', ∀ β w, (∀ a, w a ∈ tangent_1 (gen G') (RingHom.id ℂ) x) →
    P.gram_form_eq_quadratic_of_sum (RingHom.id ℂ) β x w = 0) ∧
  ∀ (p : E (σ.r * σ.n) → E σ.N') y β, AnalyticAt ℂ p y → eval (p y) (P.h β) ≠ 0 →
    (∀ i, AnalyticAt ℂ (fun z => P.field_range_le_of_ratios_generate (RingHom.id ℂ) β (p z) i) y) ∧ P.gram_form_eq_quadratic_of_sum (RingHom.id ℂ) β (p y) (exists_homogeneous_of_bounded_polynomial p y) =
      eval (p y) (P.u β) / eval (p y) (P.h β) * (Matrix.of fun a b : Fin σ.r × Fin σ.n =>
        exists_polynomial_eval_sum_det (fun z => P.field_range_le_of_ratios_generate (RingHom.id ℂ) β (p z) b.1) y (finProdFinEquiv a) (σ.S β b.1 b.2)).det
def transformed_local_section_compatibility : Prop := compatible_model_criterion fun σ _ _ _ G' P Z ε => ∀ g : transform_compatible σ.N, g.det ≠ 0 → (∃ e, transform_family_condition G' P ε g e) ∧
  ∀ e, transform_family_condition G' P ε g e → (∀ i x, ∃ c q, local_section_compatibility (e i) c q x) ∧
    ∀ (c : AnalyticLocalSection (σ.r * σ.n) Z.M) p x β i, differentiable_chart_transitions c → HomogeneousEliminationData G' ε c p x → eval (p (c x)) (P.h β) ≠ 0 →
      local_section_compatibility (e i) c (fun y => g *ᵥ P.field_range_le_of_ratios_generate (RingHom.id ℂ) β (p y) i) x

def log_deriv_analytic_chart_condition : Prop := ∀ (σ : ValuativeRankOneBounds) (J J' : Type), ∃ D : Data_1 σ J', D.AffineRelationSystem J

def local_section_representation_under_presentation : Prop := presentation_stability_condition fun σ J J' _ _ D => ProjectiveVarieties_1.uniform_coordinate_family_property J J' fun p U _ G' P => ∀ (s : E p) (O : Set (E p)) Φ A c₀ c φ Q,
  O ⊆ U → LocalFamilyTrivialization G' O (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) s Φ A c₀ c φ Q → ∀ q ∈ A, ∃ A', IsOpen A' ∧ q ∈ A' ∧
    A' ⊆ A ∧ ∃ F : E (σ.r * σ.n) × E p → ℂ, ContDiffOn ℝ ∞ F A' ∧
      (∀ q ∈ A', DifferentiableAt ℂ (fun t => F (q.1, t)) q.2) ∧
      ∀ (t : O) y, (y, t.1) ∈ A' → local_section_value_1 (D.Ω (G' t) (P t)) (c t) (φ (y, t)) = F (y, t)
def eventually_trace_mul_ne_zero : Prop := presentation_stability_condition fun _ J J' _ _ D => ProjectiveVarieties_1.uniform_coordinate_family_property J J' fun p U _ G' P => ∀ (s : E p) (O : Set (E p)) (hs : s ∈ O)
  (Φ : ∀ t : O, (D.Z (G' s)).M ≃ₜ (D.Z (G' t)).M), O ⊆ U → Φ ⟨s, hs⟩ = Homeomorph.refl _ →
  (∀ x, ∃ A c₀ c φ Q, LocalFamilyTrivialization G' O (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) s Φ A c₀ c φ Q ∧ x ∈ c₀.source ∧
    (c₀ x, s) ∈ A) →
  ∀ᶠ t in 𝓝 s, ∀ (ht : t ∈ O) i x, trace (D.e (G' s) (P s) i x * D.e (G' t) (P t) i (Φ ⟨t, ht⟩ x)) ≠ 0

def log_deriv_pullback_derivative_condition : Prop := presentation_stability_condition fun σ J J' _ _ D => ProjectiveVarieties_1.uniform_coordinate_family_property J J' fun p U _ G' P => ∀ s ∈ U, ∃ O : Set (E p), s ∈ O ∧
  O ⊆ U ∧ ∃ Φ μ', ChartwiseTriviality O (fun t => D.Z (G' t)) (D.Z (G' s)) Φ μ' {fun t => D.Ω (G' t) (P t)} ∧
    (∀ t ∈ O, ∀ v μ, bounded_algebraic_relation σ.d' (G' t) (has_deriv_at_matrix_subst σ.d' G' t v) (D.ε (G' t)) μ → continuous_linear_family_condition (μ' t v - μ)) ∧
    ∀ᶠ t in 𝓝 s, ∀ (ht : t ∈ O) i x, trace (D.e (G' s) (P s) i x * D.e (G' t) (P t) i (Φ ⟨t, ht⟩ x)) ≠ 0
def log_deriv_analytic_derivative_condition : Prop := presentation_stability_condition fun σ J J' _ _ D => ProjectiveVarieties_1.uniform_coordinate_family_property J J' fun p U _ G' P => ∀ s ∈ U, ∃ (k : ℕ) (O : Set (E p))
  (θ' : E p → E p →ₗ[ℂ] Matrix (Fin k) (Fin k) ℂ) (x : E p → Fin k → ℂ), s ∈ O ∧
    CommutingNilpotentFamily (σ.r * σ.n) k O θ' (fun _ => {x}) ∧ ∀ t ∈ O, (D.K (G' t)).exi_111 = k ∧
      (∀ v, ‖exi_110 (θ' t v)‖ = √(k : ℝ) * ‖exists_rational_intertwiner_of_weight_vanishing σ.d' D.θ G' t v‖) ∧ ∃ ι' : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] analytic_parameter_space_3,
        ∀ (j : ℕ) (v : Fin j → E p), valuation_le_aeval_pow D.ϑ G' P t v = ι' (ev ((List.ofFn fun i => θ' t (v i)).prod *ᵥ x t))

def analytic_differential_condition_2 : Prop := presentation_stability_condition fun _ J J' _ _ D => ProjectiveVarieties_1.uniform_coordinate_family_property J J' fun _ U _ G' P => ∀ y ∈ U,
  Continuous (fun x => ‖D.Ω (G' y) (P y) x‖ ^ 2 / ((D.Z (G' y)).g x).det.re) ∧ ‖valuation_le_aeval_pow D.ϑ G' P y ![]‖ ^ 2 =
    ∫ x, ‖D.Ω (G' y) (P y) x‖ ^ 2 / ((D.Z (G' y)).g x).det.re ∂(D.K (G' y)).μ

def local_function_bound_1 : Prop := ∀ (σ : ValuativeRankOneBounds) (J J' : Type) [Fintype J'], ProjectiveVarieties_1.uniform_coordinate_family_property (σ := σ) J J' fun p U _ G' P =>
  Nonempty (Fin σ.q) → ∃ (Q : ℕ → E (σ.r * σ.n) × E p → E σ.N') (β : ℕ → Fin σ.q) (A : ℕ → Set (E (σ.r * σ.n) × E p)),
    (∀ i, MeasurableSet (A i) ∧ (∃ Ω D O l L, AnalyticSolutionChart G' Ω D O l L (Q i) ∧ O ⊆ U ∧ A i ⊆ D ×ˢ O) ∧ ∀ z ∈ A i,
      eval (Q i z) ((P z.2).h (β i)) ≠ 0 ∧ ∀ i', ∀ z' ∈ A i', ∀ a : ℂ, z'.2 = z.2 → Q i' z' = a • Q i z → i' = i ∧ z' = z) ∧
    ∀ t ∈ U, ∀ x ∈ con_100 (G' t), ∃ i y, ∃ a : ℂ, (y, t) ∈ A i ∧ x = a • Q i (y, t)

def analytic_family_regularity : Prop := compatible_model_criterion fun σ J _ G G' P Z ε => ∀ (G₁ : J → GeneratedDegreeBound σ.N) (X : CompactChartedSpace σ.n) (ε₁ : X.M → transform_compatible σ.N) (g : transform_compatible σ.N) Ω,
  HomogeneousMetricData σ.d G₁ X ε₁ → g.det ≠ 0 → (∀ x, x ∈ con_100 G₁ ↔ g *ᵥ x ∈ con_100 G) → transformed_chart_condition G' P ε Ω →
    ∃ ψ : Fin σ.r → Z.M → X.M, transform_family_condition G' P ε g⁻¹ (fun i z => ε₁ (ψ i z)) ∧ chart_family_condition ψ Ω

def push {p : ℕ} (P : E p → CompatibleCoordinateModel σ ℂ) (g : E p → transform_compatible σ.N) (β : Fin σ.q) (i : Fin σ.r) (q : E σ.N' × E p) : E σ.N :=
  (g q.2)⁻¹ *ᵥ (P q.2).field_range_le_of_ratios_generate (RingHom.id ℂ) β q.1 i

def generated_degree_pair_condition {N : ℕ} (G ξ : J → GeneratedDegreeBound N) (x ν : E N) : Prop :=
  x ∈ con_100 G ∧ (∀ j, bounded_relation_complexity_comp G x ν j + eval x (ξ j) = 0) ∧ ∀ w, bounded_relation_complexity_comp G x w = 0 → analytic_pairing_at x ν w = 0

def uniform_chart_criterion (q : ∀ (σ : ValuativeRankOneBounds) (Z : CompactChartedSpace (σ.r * σ.n)) (X : CompactChartedSpace σ.n) (h_arg_7797 : Fin σ.r → Z.M → X.M)
    (_μ : Z.M → E (σ.r * σ.n) →L[ℝ] E (σ.r * σ.n)) (h_arg_4072 : X.M → E σ.n →L[ℝ] E σ.n)
    (h_arg_8441 : (Fin σ.r → Z.M → E σ.n) → Prop), Prop) : Prop :=
  ∀ (σ : ValuativeRankOneBounds) (J J' : Type) [Fintype J] [Fintype J'], ProjectiveVarieties_1.uniform_coordinate_family_property (σ := σ) J J' fun p U G G' P =>
  ∀ (G₁ : E p → J → GeneratedDegreeBound σ.N) (g : E p → transform_compatible σ.N), ProjectiveVarieties_1.SmoothHomogeneousFamily σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ con_100 (G₁ y) ↔ g y *ᵥ x ∈ con_100 (G y)) → ∀ y ∈ U,
    ∀ (Z : CompactChartedSpace (σ.r * σ.n)) (ε : Z.M → transform_compatible σ.N') (X : CompactChartedSpace σ.n) (ε₁ : X.M → transform_compatible σ.N) (ψ : Fin σ.r → Z.M → X.M) v μ ν,
      HomogeneousMetricData σ.d' (G' y) Z ε → HomogeneousMetricData σ.d (G₁ y) X ε₁ → transform_family_condition (G' y) (P y) ε (g y)⁻¹ (fun i z => ε₁ (ψ i z)) →
      (∀ i, Continuous (ψ i)) → bounded_algebraic_relation σ.d' (G' y) (has_deriv_at_matrix_subst σ.d' G' y v) ε μ → bounded_algebraic_relation σ.d (G₁ y) (has_deriv_at_matrix_subst σ.d G₁ y v) ε₁ ν →
      q σ Z X ψ μ ν fun w => ∀ z i x η β (c' : AnalyticLocalSection σ.n X.M) p₁ (s : ℂ), ε z = proj_comp_smul_add x →
        generated_degree_pair_condition (G' y) (has_deriv_at_matrix_subst σ.d' G' y v) x η → eval x ((P y).h β) ≠ 0 → differentiable_chart_transitions c' → HomogeneousEliminationData (G₁ y) ε₁ c' p₁ (ψ i z) →
        push P g β i (x, y) = s • p₁ (c' (ψ i z)) → section_linearization c' (c' (ψ i z)) (w i z) =
          eval_and_directional_vanish_of_mem_span p₁ (fun _ => s⁻¹ • fderiv ℂ (push P g β i) (x, y) (η, v)) (c' (ψ i z))

def push_and_fderiv_rescaling : Prop := ∀ (σ : ValuativeRankOneBounds) (J J' : Type) [Fintype J] [Fintype J'], ProjectiveVarieties_1.uniform_coordinate_family_property (σ := σ) J J' fun p U G G' P =>
  ∀ (G₁ : E p → J → GeneratedDegreeBound σ.N) (g : E p → transform_compatible σ.N), ProjectiveVarieties_1.SmoothHomogeneousFamily σ.n σ.d 0 0 U G₁ →
    (∀ i j, AnalyticOnNhd ℂ (fun y => g y i j) U) →
    (∀ y ∈ U, (g y).det ≠ 0 ∧ ∀ x, x ∈ con_100 (G₁ y) ↔ g y *ᵥ x ∈ con_100 (G y)) → ∀ y ∈ U, ∀ x ∈ con_100 (G' y), ∀ β i,
      eval x ((P y).h β) ≠ 0 → AnalyticAt ℂ (push P g β i) (x, y) ∧ push P g β i (x, y) ∈ con_100 (G₁ y) ∧ ∀ v η,
        (∀ j, bounded_relation_complexity_comp (G' y) x η j + eval x (has_deriv_at_matrix_subst σ.d' G' y v j) = 0) →
        (∀ j, bounded_relation_complexity_comp (G₁ y) (push P g β i (x, y)) (fderiv ℂ (push P g β i) (x, y) (η, v)) j +
          eval (push P g β i (x, y)) (has_deriv_at_matrix_subst σ.d G₁ y v j) = 0) ∧
        ∀ β' (a b : ℂ), a ≠ 0 → eval (a • x) ((P y).h β') ≠ 0 → ∃ a' b' : ℂ,
          push P g β' i (a • x, y) = a' • push P g β i (x, y) ∧ fderiv ℂ (push P g β' i) (a • x, y) (a • η + b • x, v) =
            a' • fderiv ℂ (push P g β i) (x, y) (η, v) + b' • push P g β i (x, y)
def uniform_chart_witness_existence : Prop := uniform_chart_criterion fun _ _ _ _ _ _ H => ∃ w, H w
def log_deriv_pullback_differential_condition_1 : Prop := uniform_chart_criterion fun _ _ _ ψ μ ν _ => chart_differential_compatibility ψ μ ν

structure ScaledAnalyticConditions : Prop extends AnalyticContinuityHypotheses where
  (ScaledDerivationConditions : log_deriv_pullback_differential_condition) (rational_matrix_subspace_power_bounds : analytic_differential_condition_38) (polynomial_identity_property_1 : transformed_local_section_compatibility) (matrix_index_family_2 : log_deriv_pullback_derivative_condition) (mv_polynomial_derivative_bound : log_deriv_analytic_derivative_condition) (analytic_ball_bound_1 : analytic_differential_condition_2) (polynomial_map_differential_condition : local_function_bound_1) (elliptic_derivative_bound : analytic_family_regularity) (AnalyticLinearMaps : log_deriv_pullback_differential_condition_1)

structure AnalyticDerivationHypotheses : Prop where
  ScaledDerivationConditions : log_deriv_pullback_differential_condition
  rational_matrix_subspace_power_bounds : AnalyticContinuityHypotheses → analytic_differential_condition_38
  polynomial_identity_property_1 : AnalyticContinuityHypotheses → analytic_differential_condition_38 → transformed_local_section_compatibility
  special_linear_polynomial_differential_condition : AnalyticContinuityHypotheses → analytic_differential_condition_38 → transformed_local_section_compatibility → log_deriv_analytic_chart_condition
  centralizer_analytic_condition : AnalyticContinuityHypotheses → log_deriv_pullback_differential_condition → local_section_representation_under_presentation
  ContinuousEvaluation : AnalyticContinuityHypotheses → log_deriv_pullback_differential_condition → eventually_trace_mul_ne_zero
  matrix_index_family_2 : AnalyticContinuityHypotheses → local_section_representation_under_presentation → eventually_trace_mul_ne_zero → log_deriv_pullback_derivative_condition
  mv_polynomial_derivative_bound : AnalyticContinuityHypotheses → log_deriv_pullback_derivative_condition → log_deriv_analytic_derivative_condition
  analytic_ball_bound_1 : AnalyticContinuityHypotheses → analytic_differential_condition_2
  polynomial_map_differential_condition : AnalyticContinuityHypotheses → log_deriv_pullback_differential_condition → local_function_bound_1
  elliptic_derivative_bound : AnalyticContinuityHypotheses → analytic_differential_condition_38 → transformed_local_section_compatibility → analytic_family_regularity
  AnalyticLinearMaps : AnalyticContinuityHypotheses → log_deriv_pullback_differential_condition → push_and_fderiv_rescaling
  PolynomialFieldGenerators_1 : AnalyticContinuityHypotheses → push_and_fderiv_rescaling → uniform_chart_witness_existence
  AnalyticExtension_4 : AnalyticContinuityHypotheses → push_and_fderiv_rescaling → uniform_chart_witness_existence → log_deriv_pullback_differential_condition_1
  PolynomialEvaluation_6 : ScaledAnalyticConditions → presentation_stability_condition fun _ J _ _ _ D => SubspaceDivisorData.aeval_zero_of_universal_vanishing J D.ϑ ∧ SubspaceDivisorData.con_101 J D.θ D.ϑ D.ν ∧ SubspaceDivisorData.integral_of_derivation_valuation_bounds J D.ϑ
  ProjectiveFinitePlaces : ScaledAnalyticConditions → presentation_stability_condition fun _ J _ _ _ D => SubspaceDivisorData.valuation_specialization J D.ϑ ∧ SubspaceDivisorData.first J D.ϑ
  measure_lower_bound_1 : ScaledAnalyticConditions → presentation_stability_condition fun _ J _ _ _ D => SubspaceDivisorData.const J D.ν ∧ SubspaceDivisorData.eval_ne_zero_iff_eventually J D.ϑ
  FieldDifferential : ScaledAnalyticConditions → presentation_stability_condition fun _ J _ _ _ D => SubspaceDivisorData.ana_100 J D.ϑ D.ν
  DifferentiableFieldMaps : ScaledAnalyticConditions → presentation_stability_condition fun _ J _ _ _ D => SubspaceDivisorData.paired_integrals_eq_diagonal J D.ϑ
  exists_centralizer_measure : ScaledAnalyticConditions → ∀ N n d : ℕ, ∃ u u' : ℕ, presentation_stability_condition fun σ J _ _ _ D => σ.N = N → σ.n = n → σ.d = d → SubspaceDivisorData.matrix_relation_of_modular_compatibility J u u' D.ϑ

theorem AnalyticDerivationHypotheses.wed_100 (R : AnalyticDerivationHypotheses) (o : AnalyticContinuityHypotheses) (tm : exists_intertwiner_kernel_bounds) : ProjectiveVarieties_1.arithmetic_valuation_hypothesis_3 := by
  have map_zeta_ratio_inv_action := R.rational_matrix_subspace_power_bounds o
  have determinant_product_equations_of_fintype := R.polynomial_identity_property_1 o map_zeta_ratio_inv_action
  have four_tuple_coordinates := R.matrix_index_family_2 o (R.centralizer_analytic_condition o R.ScaledDerivationConditions) (R.ContinuousEvaluation o R.ScaledDerivationConditions)
  have h_loc_13042 := R.AnalyticLinearMaps o R.ScaledDerivationConditions
  have q : ScaledAnalyticConditions := ⟨o, R.ScaledDerivationConditions, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, four_tuple_coordinates, R.mv_polynomial_derivative_bound o four_tuple_coordinates, R.analytic_ball_bound_1 o, R.polynomial_map_differential_condition o R.ScaledDerivationConditions, R.elliptic_derivative_bound o map_zeta_ratio_inv_action determinant_product_equations_of_fintype, R.AnalyticExtension_4 o h_loc_13042 (R.PolynomialFieldGenerators_1 o h_loc_13042)⟩
  intro N n d
  obtain ⟨u, u', hl⟩ := R.exists_centralizer_measure q N n d
  refine ⟨u, u', fun σ J J' _ _ hN hn hd => ?_⟩
  obtain ⟨D, hD⟩ := R.special_linear_polynomial_differential_condition o map_zeta_ratio_inv_action determinant_product_equations_of_fintype σ J J'
  obtain ⟨κ, hκ⟩ := tm (σ.r * σ.n) σ.N' σ.d' J' D.θ ⟨D.m, D.𝒢, D.Z, D.ε, D.K, fun G' hG => ⟨(hD G' hG).1, fun k hk =>
    let ⟨b, ι, _, h1, h2, _⟩ := (hD G' hG).2.1 k hk; ⟨b, ι, h1, h2⟩⟩⟩ 0 0
  have a := R.PolynomialEvaluation_6 q σ J J' D hD
  have b := R.ProjectiveFinitePlaces q σ J J' D hD
  have e := R.measure_lower_bound_1 q σ J J' D hD
  exact ⟨κ, D.θ, D.ϑ, D.ν, hκ, a.1, e.1, a.2.1, a.2.2, b.1, b.2, e.2, hl σ J J' D hD hN hn hd, R.FieldDifferential q σ J J' D hD,
    R.DifferentiableFieldMaps q σ J J' D hD⟩

end ProjectiveVarieties_1.centralizes_rational_vector
