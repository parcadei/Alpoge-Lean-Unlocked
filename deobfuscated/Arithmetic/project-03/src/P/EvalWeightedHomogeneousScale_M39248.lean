module
public import P.EncardGeOfShortVector_M56525
public import P.ExponentialIntegrabilityBounds_M64703

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

@[ext] structure MarkedLineFamily (s : WeightedBasisData) where
  infinite : Bool
  good : Bool
  lines : Set s.polynomial_family_index_1
  line : Fin (two_mul_sub_one_mul_pred s.σ.g 4) → s.polynomial_family_index_1
  exists_polynomial_gl_curve_of_nilpotent : Fin (two_mul_sub_one_mul_pred s.σ.g 4) → dimension_indexed_polynomial_indices s.σ.g → Fin s.scaled_genus_degree_succ
  exists_smooth_cutoff_ball : Fin (two_mul_sub_one_mul_pred s.σ.g 4) → Fin (two_mul_sub_one_mul_pred s.σ.g 4) → dimension_indexed_polynomial_indices s.σ.g → Fin s.scaled_genus_degree_succ
  index : Fin (two_mul_sub_one_mul_pred s.σ.g 4) → Fin (s.unimodular_tuple_pair_height_weight + 1)
  shifted_point_mem_ball : ∀ l, line l ∈ lines
  map_compatibility_1 : ∀ l c i, (exists_smooth_cutoff_ball l c i : ℕ) = exists_polynomial_gl_curve_of_nilpotent l i + if i = s.weighted_basis_entry c then 1 else 0

namespace MarkedLineFamily

variable {s : WeightedBasisData}

instance : Finite (MarkedLineFamily s) :=
  Finite.of_injective (fun t : MarkedLineFamily s => (t.infinite, t.good, t.lines, t.line, t.exists_polynomial_gl_curve_of_nilpotent, t.exists_smooth_cutoff_ball, t.index))
    fun t t' h => by
      simp only [Prod.mk.injEq] at h
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
      exact MarkedLineFamily.ext h₁ h₂ h₃ h₄ h₅ h₆ h₇

def place_degree_bound (t : MarkedLineFamily s) : ℕ := if t.infinite then 1 else 0

def eval_weighted_homogeneous_scale {R : Type} [CommRing R] (t : MarkedLineFamily s) (A : ℕ) (tendsto_inv_one : chart_finite_index s.σ.g → R) (computable_inv : R) :
    dimension_indexed_polynomial_indices s.σ.g → R
  | .inl i => if t.infinite then (if i.1.1 = 4 then tendsto_inv_one i else computable_inv ^ A) else 1
  | .inr true => 1
  | .inr false => if t.good then 1 else 0

def affine_chart_of_stalk_condition (Λ : Set (MarkedLineFamily s)) (A : ℕ) (pivot : Fin (two_mul_sub_one_mul_pred s.σ.g 4)) : PivotLineSystem s Λ where
  lines f := f.1.lines
  ε f := f.1.place_degree_bound
  epsilon_le_one_div_hundred f := by unfold place_degree_bound; split_ifs <;> simp
  A := A
  pivot := pivot
  line f := f.1.line
  shifted_point_mem_ball f := f.1.shifted_point_mem_ball
  exists_polynomial_gl_curve_of_nilpotent f := f.1.exists_polynomial_gl_curve_of_nilpotent
  exists_smooth_cutoff_ball f := f.1.exists_smooth_cutoff_ball
  map_compatibility_1 f := f.1.map_compatibility_1
  index f l := f.1.index l

end MarkedLineFamily

namespace LocalPolynomialData

variable {s : WeightedBasisData} {d : ℕ} {la : s.σ.Γ → FiniteSetWithZeroAndFinset s.σ.g d} {X : ApproximateRootTranslations s.σ.g d}
  {e : Fin (dimension_degree_bound s.σ.g d) → X.K} (C : LocalPolynomialData la X e) (f : chart_finite_index s.σ.g → X.K) (t : MarkedLineFamily s)
  (sc : dimension_indexed_polynomial_indices s.σ.g → X.F)

def period_matrix : Matrix (Fin (two_mul_sub_one_mul_pred s.σ.g 4)) (Fin (two_mul_sub_one_mul_pred s.σ.g 4)) X.F := Matrix.of fun l a =>
  ((C.valuation_comparison_of_linear_forms (t.line l)).polynomial_of_adjoin_element (∏ c, (sc c • C.transformed_coordinate_bound f (t.line l) c) ^ (t.exists_smooth_cutoff_ball l a c : ℕ))).coeff (t.index l)

variable (z : X.F) (pivot : Fin (two_mul_sub_one_mul_pred s.σ.g 4))

structure FinitePlaceIntegralInverse (l : HeightOneSpectrum (𝓞 X.F)) : Prop where
  finite : t.infinite = false
  mem : ∀ η ∈ t.lines, ∀ c, sc c • C.transformed_coordinate_bound f η c ∈ (C.valuation_comparison_of_linear_forms η).finite_place_subring l
  inverse : ∃ N, N * C.period_matrix f t sc = 1 ∧ ∀ j, l.valuation X.F (z * sc (s.weighted_basis_entry pivot) * N pivot j) ≤ 1

structure InfinitePlaceLineBounds (v : InfinitePlace X.F) (B : ℝ) : Prop where
  infinite : t.infinite = true
  norm_le : ∀ η ∈ t.lines, ∀ c, (C.valuation_comparison_of_linear_forms η).valued_linear_size v s.unimodular_tuple_pair_height_weight (sc c • C.transformed_coordinate_bound f η c) ≤ (s.β.r + 2) ^ s.β.r
  inverse : ∃ N, N * C.period_matrix f t sc = 1 ∧ ∀ j, v (z * sc (s.weighted_basis_entry pivot) * N pivot j) ≤ B

end LocalPolynomialData

variable {hT : FramePoleHypotheses} {s : WeightedBasisData} {d : ℕ} {Ω : Type}

structure LocalMarkedLineData (V : LocalHeightFamily hT s d Ω) (pivot : Fin (two_mul_sub_one_mul_pred s.σ.g 4)) (A : ℕ) (c δ : ℝ) (o : Ω) where
  q : ℕ
  U : ℕ
  t : chart_finite_index s.σ.g → (V.X o).F
  number_field_extension_identity : HeightOneSpectrum (𝓞 (V.X o).F) → MarkedLineFamily s
  dedekind_extension_identity : InfinitePlace (V.X o).F → MarkedLineFamily s
  q_pos : 0 < q
  dedekind_data_eq : 0 < U
  laurent_single_one_ne_zero : ∀ i, t i ≠ 0
  log_modulus_le : Real.log q ≤ c * V.J o
  log_height_parameter_bound : Real.log U ≤ c * V.J o
  field_data_eq : ∀ i, ht (t i) ≤ c * V.J o
  local_data_eq_1 : δ * V.J o / 8 ≤ Real.log q
  power_bound_of_exponent_cases : ∀ (v : InfinitePlace (V.X o).F) a,
    v (t ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩ * (q : (V.X o).F)⁻¹ ^ 8) ≤ 2
  ideal_data_eq : ∀ l, (V.C o).FinitePlaceIntegralInverse (V.f o) (number_field_extension_identity l)
    ((number_field_extension_identity l).eval_weighted_homogeneous_scale A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) U pivot l
  inherited_eq : ∀ v, (V.C o).InfinitePlaceLineBounds (V.f o) (dedekind_extension_identity v)
    ((dedekind_extension_identity v).eval_weighted_homogeneous_scale A (fun i => (t i)⁻¹) (q : (V.X o).F)⁻¹) (U * (q : (V.X o).F) ^ 8) pivot v
    (Real.exp (c * (V.X o).size))

namespace LocalMarkedLineData

variable {V : LocalHeightFamily hT s d Ω} {pivot : Fin (two_mul_sub_one_mul_pred s.σ.g 4)} {A : ℕ} {c δ : ℝ} {o : Ω}
  (h : LocalMarkedLineData V pivot A c δ o)

def filtration_pair_component : Set (MarkedLineFamily s) := Set.range h.number_field_extension_identity ∪ Set.range h.dedekind_extension_identity

abbrev eval_weighted_homogeneous_scale (t : MarkedLineFamily s) : dimension_indexed_polynomial_indices s.σ.g → (V.X o).F :=
  t.eval_weighted_homogeneous_scale A (fun i => (h.t i)⁻¹) (h.q : (V.X o).F)⁻¹

structure Isw_100 {Λ : Set (MarkedLineFamily s)} (D : WeightedThetaTable s Λ (V.X o).F) : Prop where
  size_le_2 : D.base.size_le_2 = (h.U : (V.X o).F)⁻¹
  computable_inv : D.base.computable_inv = (h.q : (V.X o).F)⁻¹
  table : ∀ f η, (D.classes.table f η).ExponentialIntegrabilityBounds ((V.C o).valuation_comparison_of_linear_forms η)
    fun i => h.eval_weighted_homogeneous_scale f.1 i • (V.C o).transformed_coordinate_bound (V.f o) η i
  θ : ∀ f a, D.θ f a =
    if f.1.infinite then h.t ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩ * (h.q : (V.X o).F)⁻¹ ^ 8 else 1
  M : ∀ f N, N * (V.C o).period_matrix (V.f o) f.1 (h.eval_weighted_homogeneous_scale f.1) = 1 → ∀ j, D.M f j =
    h.U * (h.q : (V.X o).F) ^ (8 * f.1.place_degree_bound) * h.eval_weighted_homogeneous_scale f.1 (s.weighted_basis_entry pivot) * N pivot j

end LocalMarkedLineData

end w_arith.scalar_extension_condition_1
