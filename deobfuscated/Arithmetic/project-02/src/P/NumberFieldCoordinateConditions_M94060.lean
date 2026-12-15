import P.IntegralZeroSetBounds_M73250
import P.PointSubgroupData_M89319

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

abbrev GermExpressionBound (F : Type) (ρ : ℕ) : Type := (Fin ρ → F) × F

variable (F) in
def up (e : Fin ρ → Ω) : GermExpressionBound F ρ := (fun j => algebraMap Ω F (e j), 0)

def lie_representation_of_adjoint_generation (κ : Fin ρ → Ω) (g : GermExpressionBound F ρ) : F × F := (∑ j, κ j • g.1 j, g.2)

def det_linear_evaluations_eq_det_mul_det (a a' : F → F) (f : F) : F × F := (a f / f, a' f / f)

def ValuativeRankOneBounds (E P : Set (Fin ρ → Ω)) (G : Set (GermExpressionBound F ρ)) (V : ValuationSubring F) (u x σ : F) : Prop :=
  ∃ p ∈ E, (∃ c : Ω, ∃ p₀ ∈ P, p = c • p₀) ∧ ∃ w,
    Submodule.span V G = .span V ((fun e => u • up F e) '' E ∪ {(u / x) • up F p, (w, σ)})

section Base

variable {t : Ω} {V : Type} [AddCommGroup V] [Module Ω V]

def con_101 (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (ε : Fin r → V) (i : Fin r) : ℝ :=
  weighted_subspace_height ν (.span Ω (ε '' {j | j ≤ i})) - weighted_subspace_height ν (.span Ω (ε '' {j | j < i}))

variable (ν : AbsoluteValueExtensionPoint L t → (Fin r → Ω) → ℝ≥0)

def finite_shift_set_for_dot_product_bound (κ : Fin r → Ω) : Prop :=
  ∃ Z : Finset L, ∀ b, ∃ c ∈ Z, ∀ v, ν b v ≤ 1 → b.1 (κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

def IndicatorDecomposition (ε : Matrix (Fin r) (Fin r) Ω) (m : AbsoluteValueExtensionPoint L t → Matrix (Fin r) (Fin r) Ω) : Prop :=
  ∀ b, (∀ i j, i < j → m b i j = 0) ∧ valued_family_condition b.1 (ν b) (m b * ε)

def local_log_height (Ξ : Matrix (Fin ρ) (Fin r) Ω) (b : AbsoluteValueExtensionPoint L t) : ℝ :=
  drop (ν b) (ν b ⊔ fun v => Finset.univ.sup fun a => b.1 ((Ξ *ᵥ v) a)) (⊤ : Submodule Ω (Fin r → Ω))

end Base

def projective_valuation_matrix_condition {t : Ω} (ν : AbsoluteValueExtensionPoint L t → (Fin (r + 1) → Ω) → ℝ≥0) (P : Finset (Fin (r + 1) → Ω)) (a : Ω)
    (ε : Matrix (Fin (r + 1)) (Fin (r + 1)) Ω) : Prop := ∀ b, b.1 a ≠ 1 → ∀ p ∈ P,
  ∀ v ∈ Submodule.span Ω (Set.range fun i : Fin r => ε i.castSucc), ν b p ≤ ν b (p + v)

section differentiable_germ_flag_compatibility

variable {K : Type} [Field K] [Algebra Ω K]

variable (L) in
structure NormalizedDerivationPair (t : Ω) (x : K) (A A' : Derivation ℤ K K) : Prop where
  const : ∀ c : L, A (algebraic_relation_of_cofinite_specializations Ω c) = 0
  map_of_equiv_add_smul : A (algebraMap Ω K t) = 1
  vert : ∀ c, A' (algebraMap Ω K c) = 0
  one : A' x = 1

structure HomogeneousMonomialCircuit {t : Ω} (A A' : Derivation ℤ K K) (κ : Fin r → Ω) (ν : AbsoluteValueExtensionPoint L t → (Fin r → Ω) → ℝ≥0)
    (P : Finset (Fin r → Ω)) (G : Finset (GermExpressionBound K r)) (D CompatibleTorsionAction DefinableFormula : is_metric_interpolant K) : Prop where
  valuation_group_data : is_bounded_subspace ν (⊤ : Submodule Ω (Fin r → Ω))
  shape : ∀ b V, PolynomialTraceRealization b.1 V → ∃ u θ x, GeneralPosition_1 D V u ∧ GeneralPosition_1 CompatibleTorsionAction V θ ∧ GeneralPosition_1 (-DefinableFormula) V x ∧ x ∈ V ∧
    ValuativeRankOneBounds {v | ν b v ≤ 1} P G V u x (u * θ * x)
  flat : uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => ∀ V, PolynomialTraceRealization b.1 V → GeneralPosition_1 DefinableFormula V 1
  log : ∃ Ψ : Finset K, ∀ V, Over L Ω V → ∀ u, GeneralPosition_1 D V u → ∀ g ∈ G,
    lie_representation_of_adjoint_generation κ g ∈ Submodule.span V ((fun f => u • det_linear_evaluations_eq_det_mul_det A A' f) '' Ψ)

def germ_basis_matrix_condition (ε : Matrix (Fin r) (Fin r) Ω) (e : Basis (Fin (r + 1)) K (GermExpressionBound K r)) : Prop :=
  (∀ i, e i.castSucc = up K (ε i)) ∧ e (Fin.last r) = (0, 1)

variable (L Ω) in
def bilinear_form_condition (B : is_metric_interpolant K →ₗ[ℚ] is_metric_interpolant K →ₗ[ℚ] ℝ) (H : is_metric_interpolant K) : Prop := ∀ E, EffectiveForm_1 L Ω E → 0 ≤ B H E

variable (L) in
structure ScaleSeparationBounds_1 (t : Ω) (B : is_metric_interpolant K →ₗ[ℚ] is_metric_interpolant K →ₗ[ℚ] ℝ) (D CompatibleTorsionAction DefinableFormula : is_metric_interpolant K) (z : ℝ) : Prop where
  valuation_linear_independence_5 : bilinear_form_condition L Ω B D
  torsion_action_independence : bilinear_form_condition L Ω B CompatibleTorsionAction
  admissible_weight_valuation_bound_1 : B (exi_113 K t) (exi_113 K t) = 0
  fL : 0 < B (exi_113 K t) CompatibleTorsionAction
  galois_double_theta_translate : 0 ≤ B CompatibleTorsionAction CompatibleTorsionAction
  arithmetic_parameter_bound_3 : B (exi_113 K t) DefinableFormula = 0
  FieldPredicateClosure : B D DefinableFormula = 0
  bounded_affine_hypersurface_realization : B CompatibleTorsionAction DefinableFormula = 0
  assemble_coefficient_data : -z ≤ B DefinableFormula DefinableFormula

end differentiable_germ_flag_compatibility

variable (Ω F ρ r) in
structure Ext where
  X : Frame Ω F
  a : Derivation ℤ F F
  h : Fin ρ → F
  κ : Fin ρ → Ω
  Ξ : Matrix (Fin r) (Fin ρ) Ω
  l : Finset F
  k : ℕ

variable (Ω F ρ) in
structure ValuedLinearData where
  g : GermExpressionBound F ρ
  s : F
  e : Fin ρ → Ω
  c : Ω
  φ : F

def ValuedLinearData.cont_diff_at_smul_fderiv_apply (c : Ω) (i : ValuedLinearData Ω F ρ) : ValuedLinearData Ω F ρ := ⟨c • i.g, c • i.s, c • i.e, c * i.c, i.φ⟩

def ValuedLinearData.aeval_preserves_congruence (j : SemilinearFieldEquiv Ω F F) (i : ValuedLinearData Ω F ρ) : ValuedLinearData Ω F ρ :=
  ⟨(j.σ ∘ i.g.1, j.σ i.g.2), j.σ i.s, j.τ ∘ i.e, j.τ i.c, j.σ i.φ⟩

def ValuedLinearData.exi_103 (m : Matrix (Fin ρ) (Fin ρ) Ω) (i : ValuedLinearData Ω F ρ) : ValuedLinearData Ω F ρ :=
  ⟨(i.g.1 ᵥ* m.map (algebraMap Ω F), i.g.2), i.s, i.e ᵥ* m, i.c, i.φ⟩

variable (L) in
def frame_valuation_condition_1 (t : Ω) (X : Frame Ω F) (l : Finset F) (k : ℕ) : Prop := ∀ b : AbsoluteValueExtensionPoint L t,
  (∀ q ∈ l, q ∈ X.R 3 0 ∧ frame_valuation X 3 b.1 q ≤ max 1 (b.1 t) ^ k) ∧ ∀ v ∈ X.R 3 0, frame_valuation X 3 b.1 v ≤ max 1 (b.1 t) ^ k →
    ∃ c : F → Ω, (∀ q, b.1 (c q) ≤ 1) ∧ v = ∑ q ∈ l, c q • q

def sum_eq_zero_of_moments_eq_zero (X : Frame Ω F) (μ : Place_1 Ω F → ℝ) (n : ℤ) (q : F) : ℝ := (hol_100 Ω q + n • X.K).sum fun y k => k * μ y

namespace Ext

variable (E : Ext Ω F ρ r)

def transfer_derivation_bounds (V : ValuationSubring F) (j : Fin ρ) : F := if E.X.x ∈ V then 0 else E.h j

def exi_103 (m : Matrix (Fin ρ) (Fin ρ) Ω) : Ext Ω F ρ r :=
  { E with h := E.h ᵥ* m⁻¹.map (algebraMap Ω F), κ := m *ᵥ E.κ, Ξ := E.Ξ * mᵀ }

variable (L) in
structure Is (t : Ω) (η : Fin ρ → F) (ξ : Fin r → F →ₗ[Ω] Ω) : Prop where
  span : Submodule.span Ω (Set.range η) = E.X.R 2 0
  ind : LinearIndependent Ω η
  dual : ∀ i j, ∑ᶠ y : Place_1 Ω F, E.X.exists_residue_specialization y (E.transfer_derivation_bounds y.R i * η j) = if i = j then 1 else 0
  lift : ∃ d : Derivation ℤ Ω Ω, d t = 1 ∧ (∀ c, d (algebraMap L Ω c) = 0) ∧ CompatibleReductionLift d E.a
  pair : ∀ j, E.κ j = translated_coordinate_estimate E.X E.a (η j)
  reg : ∀ y : Place_1 Ω F, y.finrank_le_sum_local_contributions (E.X.K y) (E.a y.exists_bounded_homogeneous_reduction / E.X.D y.exists_bounded_homogeneous_reduction - ∑ j, E.κ j • E.transfer_derivation_bounds y.R j)
  filtered_piece_le_homogeneous_image : ∀ a j, E.Ξ a j = ξ a (η j)
  can : frame_valuation_condition_1 L t E.X E.l E.k

variable (L) in
structure FunctionFieldFrameBounds (t : Ω) (j : SemilinearFieldEquiv Ω F F) : Prop where
  const : ∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c
  base : j.τ t = t
  x : j.σ E.X.x = E.X.x
  a : ∀ f, E.a (j.σ f) = j.σ (E.a f)
  h : ∀ i, j.σ (E.h i) = E.h i
  κ : ∀ i, j.τ (E.κ i) = E.κ i
  Ξ : ∀ a i, j.τ (E.Ξ a i) = E.Ξ a i
  l : ∀ q ∈ E.l, j.σ q = q

end Ext

section Num_100

variable (t : Ω) (E : Ext Ω F ρ r) (n : ℕ) (b : Valuation Ω ℝ≥0) (d : Finset (ValuedLinearData Ω F ρ))

def integral_and_residue_independent : Finset (GermExpressionBound F ρ) := d.image ValuedLinearData.g

def eval_sum_smul_basis : Finset (Fin ρ → Ω) := d.image ValuedLinearData.e

def exists_injective_matrix_extension (V : ValuationSubring F) : V.ValueGroup := d.sup fun i => V.valuation i.s

def exists_combined_theta_data (V : ValuationSubring F) : V.ValueGroup := d.sup fun i => V.valuation i.g.2

def exists_ring_maps_with_nilpotent_images (V : ValuationSubring F) : V.ValueGroup := max 1 (V.valuation (algebraMap Ω F t)) ^ E.k

def exists_ball_differentiable_scaled_chart : Set (Fin ρ → Ω) := {v | ∀ i ∈ d, i.c • v ∈ Submodule.span b.integer (eval_sum_smul_basis d : Set (Fin ρ → Ω))}

structure SmallRangeSequence : Prop where
  base : (∃ i ∈ d, i.c ≠ 0) ∧ Submodule.span Ω (eval_sum_smul_basis d : Set (Fin ρ → Ω)) = ⊤
  sec : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → exists_injective_matrix_extension d V ^ 3 = E.l.sup V.valuation ^ n ∧
    exists_combined_theta_data d V ^ 3 = E.l.sup V.valuation ^ (n + 1) ∧ ∀ i ∈ d, ∀ j, V.valuation (i.g.1 j - i.g.2 * E.transfer_derivation_bounds V j) ≤ exists_injective_matrix_extension d V

def InvariantPairApproximation (V : ValuationSubring F) : Prop := ∃ u x σ : F, u ≠ 0 ∧ x ≠ 0 ∧ σ ≠ 0 ∧ V.valuation u = exists_injective_matrix_extension d V ∧ x ∈ V ∧
  ValuativeRankOneBounds (exists_ball_differentiable_scaled_chart b d) (eval_sum_smul_basis d) (integral_and_residue_independent d) V u x σ ∧
    V.valuation σ ^ 3 * exists_ring_maps_with_nilpotent_images t E V = V.valuation (x * u) ^ 3 * E.l.sup V.valuation

def adjoint_mem_span_coordinate_derivatives (V : ValuationSubring F) : Prop :=
  ∀ i ∈ d, lie_representation_of_adjoint_generation E.κ i.g ∈ Submodule.span V {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • det_linear_evaluations_eq_det_mul_det E.a E.X.D i''.φ}

variable (L) in
structure CommonFormallyEtaleHypersurfaceChart : Prop where
  adm : SmallRangeSequence E n d
  exists_integral_tuple_of_valuation_bound : ∀ V, PolynomialTraceRealization b V → InvariantPairApproximation t E b d V
  log : ∀ V, PolynomialTraceRealization b V → adjoint_mem_span_coordinate_derivatives E d V
  valuation_matrix_eq : ∃ c : L, ∀ v ∈ exists_ball_differentiable_scaled_chart b d, b (E.κ ⬝ᵥ v * (t - algebraMap L Ω c)) ≤ 1

def valuation_comparison_relation (z y : ℝ) : Prop := ∃ m m' : Matrix (Fin ρ) (Fin ρ) Ω,
  (∀ v ∈ exists_ball_differentiable_scaled_chart b d, v ∈ Submodule.span b.integer (Set.range m)) ∧
  (∀ j, m' j ∈ exists_ball_differentiable_scaled_chart b d ∧ ∀ a, b ((E.Ξ *ᵥ m' j) a) ≤ 1) ∧ m'.det ≠ 0 ∧
    (2 * prime_matrix_condition_of_siegel_geometry Ω F - 2) * (eta_100 (b m'.det) - eta_100 (b m.det)) + 3 * z ≤ y

def place_weight_condition (μ : Place_1 Ω F → ℝ) : Prop := ∀ (y : Place_1 Ω F) (V : ValuationSubring F),
  (∀ f, f ∈ V ↔ y.finrank_le_sum_local_contributions 0 f ∧ b (y.val f) ≤ 1) → ∃ c : Ω, c ≠ 0 ∧ eta_100 (b c) ≤ μ y ∧
    (V.valuation (algebraMap Ω F c) * exists_injective_matrix_extension d V) ^ 3 * E.l.sup V.valuation ≤ exists_combined_theta_data d V ^ 3 * exists_ring_maps_with_nilpotent_images t E V

structure Count_1 (μ : Place_1 Ω F → ℝ) (𝒱 : Finset (ValuationSubring F)) (z : ℝ) : Prop where
  statement_proved_2 : ∀ V ∈ 𝒱, PolynomialTraceRealization b V
  depth : place_weight_condition t E b d μ
  top : ∀ q ∈ E.X.R (n + 1) 0, q ≠ 0 → (∀ V ∈ 𝒱, V.valuation q = exists_combined_theta_data d V) → sum_eq_zero_of_moments_eq_zero E.X μ (n + 1) q ≤ z
  twist : ∀ q ∈ E.X.R n 0, q ≠ 0 → (∀ V ∈ 𝒱, V.valuation q = exists_injective_matrix_extension d V) → sum_eq_zero_of_moments_eq_zero E.X μ n q ≤ 0
  can : ∀ q ∈ E.X.R 3 0, q ≠ 0 → (∀ V ∈ 𝒱, V.valuation q = E.l.sup V.valuation) → sum_eq_zero_of_moments_eq_zero E.X μ 3 q ≤ 0

variable (L) in
def Num_100 (y : ℝ) : Prop := CommonFormallyEtaleHypersurfaceChart L t E n b d ∧ ∃ z μ 𝒱, valuation_comparison_relation E b d z y ∧ Count_1 t E n b d μ 𝒱 z

def BoundedArithmeticTheta (i : ValuedLinearData Ω F ρ) : Prop :=
  (∀ V, PolynomialTraceRealization b V → i.g ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V ∧ V.valuation i.s ≤ exists_injective_matrix_extension d V) ∧
    i.e ∈ Submodule.span b.integer (eval_sum_smul_basis d : Set (Fin ρ → Ω)) ∧ b i.c ≤ d.sup fun i' => b i'.c

end Num_100

section Model

variable {S : FiniteFieldFamily L} (E : Ext Ω F ρ r) (X : Frame Ω F) (b : Valuation Ω ℝ≥0) (M : AnalyticLocalSection Ω F S) (P : Finset S.monodromy_comparison_condition)

def submodule_dimension_bound_of_span (ξ : Fin r → F →ₗ[Ω] Ω) : ℝ := (2 * prime_matrix_condition_of_siegel_geometry Ω F - 2) * drop (affine_relation_bifiltration_transfer b (valuation_locus_1 X b M P))
  (affine_relation_bifiltration_transfer b (valuation_locus_1 X b M P) ⊔ fun η => Finset.univ.sup fun a => b (ξ a η)) (X.R 2 0) + 3 * ∑ β ∈ P, M.sum_nat_abs_coeff_le β

def indexed_univariate_polynomial (β : S.monodromy_comparison_condition) : F := if β ∈ P ∨ S.adj_100 β ∈ P then M.par β else 1

structure ContainsSpecialLinear_1 (n : ℕ) (G : S.monodromy_comparison_condition → F) : Prop where
  exists_finite_bihomogeneous_relations : CompatibleLocalFactors M G
  exists_linear_derivation_matrix : height_ratio_le M G = n • X.K
  deg : ∀ i, S.d i + S.val i + 2 < valuation_exponent M G i

structure InvariantSpanningFamily (η : Fin ρ → F) (w : Fin ρ → Ω) (io : S.monodromy_comparison_condition → Fin ρ) : Prop where
  on : valued_family_condition b (frame_valuation X 2 b) fun j => (w j)⁻¹ • η j
  ball : valued_family_condition b (affine_relation_bifiltration_transfer b (valuation_locus_1 X b M P)) η
  edge : ∀ β ∈ P, S.adj_100 β ∉ P
  adj_100 : ∀ β, io (S.adj_100 β) = io β
  inj : Set.InjOn io P
  width : ∀ β ∈ P, M.par β * M.par (S.adj_100 β) = algebraMap Ω F (w (io β))
  one : ∀ j, (∀ β ∈ P, io β ≠ j) → w j = 1
  value : ∀ β ∈ P, ∀ j, ∃ a ∈ M.Pol_101 β, ∃ a' ∈ M.Pol_101 β,
    (w j)⁻¹ • η j * M.gen X β ^ 2 - (if j = io β then 1 else 0) = M.par β * a + M.par (S.adj_100 β) * a'

structure Fra_100 (io : S.monodromy_comparison_condition → Fin ρ) (f : Fin ρ → F) (lam : S.monodromy_comparison_condition → Fin ρ → F) : Prop where
  reg : ∀ β y, M.Over y β → ∀ j, y.finrank_le_sum_local_contributions 0 ((E.transfer_derivation_bounds y.R j - lam β j) / M.gen E.X β)
  mab_100 : ∀ β j, M.v β.1 ((lam β j - f j) / M.gen E.X β) ≤ 1
  jump_1 : ∀ β j, lam (S.adj_100 β) j = lam β j +
    if (β ∈ P ∨ S.adj_100 β ∈ P) ∧ j = io β then M.gen E.X β / (M.par β * M.par (S.adj_100 β)) else 0

def exists_uniform_exponent_for_matrix_coefficients (lam : S.monodromy_comparison_condition → Fin ρ → F) (β : S.monodromy_comparison_condition) : GermExpressionBound F ρ := (indexed_univariate_polynomial M P β / M.gen X β) • (lam β, 1)

def PlaneCurveAtInfinity (lam : S.monodromy_comparison_condition → Fin ρ → F) (G : S.monodromy_comparison_condition → F) (β : S.monodromy_comparison_condition) (g : GermExpressionBound F ρ) (a a' : F) : Prop :=
  ∃ o : Fin ρ → F, (∀ j, o j ∈ M.Pol_101 β) ∧ g = G β • ((o, 0) + a • exists_uniform_exponent_for_matrix_coefficients X M P lam β + a' • exists_uniform_exponent_for_matrix_coefficients X M P lam (S.adj_100 β))

structure ScaledIntegralLift (τ : Ω) (lam : S.monodromy_comparison_condition → Fin ρ → F) : Prop where
  base : ∀ j, b (τ * E.κ j) ≤ 1
  lift : ∀ β, τ • (∑ j, E.κ j • lam β j - E.a (M.par β) / E.X.D (M.par β)) / M.gen E.X β ∈ M.Pol_101 β
  keep : ∀ β, ∀ o ∈ M.Pol_101 β, τ • (E.a o - E.a (M.par β) / E.X.D (M.par β) * E.X.D o) ∈ M.Pol_101 β

structure NormalizedValuedFrame (τ : Ω) (lam : S.monodromy_comparison_condition → Fin ρ → F) (G : S.monodromy_comparison_condition → F) (d : Finset (ValuedLinearData Ω F ρ)) : Prop where
  exists_uniformization_lattice : (∀ i ∈ d, i.c = 1) ∧ (eval_sum_smul_basis d : Set (Fin ρ → Ω)) = insert 0 (Set.range fun j => Pi.single j 1)
  size : ∀ β (V : ValuationSubring F), (∀ a ∈ M.Pol_101 β, a ∈ V) → exists_injective_matrix_extension d V = V.valuation (G β)
  span : ∀ β (V : ValuationSubring F), (∀ a ∈ M.Pol_101 β, a ∈ V) → exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V = .span V ((G β • ·) ''
    (Set.range (fun j => (Pi.single j 1, 0)) ∪ {exists_uniform_exponent_for_matrix_coefficients X M P lam β, exists_uniform_exponent_for_matrix_coefficients X M P lam (S.adj_100 β)}))
  base : ∃ i ∈ d, i.φ = algebraMap Ω F τ
  node : ∀ β ∈ S.filtration_data_of_injective_cast, ∃ i ∈ d, i.φ = M.par β
  smooth : ∀ β ∉ S.filtration_data_of_injective_cast, ∃ i ∈ d, i.φ ∈ M.Pol_101 β ∧ X.D i.φ ≠ 0 ∧ M.gen X β * X.D i.φ ∈ M.Pol_101 β ∧
    (M.gen X β * X.D i.φ)⁻¹ ∈ M.Pol_101 β

end Model

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
