module

public import P.SmallRangeSequence_M22798
public import P.DistLeOfRareResidueError_M97387
public import P.BasisCoordinatesMod_M45971

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def finite_ball_pairs {w : Quantitative_1.FlatUltrafilterModel L} {sc : RationalUltrascale} {c : ℕ} {B : ℝ} (ℛ : EquivariantArithmeticFamily w sc c B) (g : FiniteSetWithZeroAndFinset) :
    Set (w.W.M.F × w.W.M.F) :=
  {y | ∃ (m q : ℕ) (_ : NeZero q) (a a' : galois_weight_type L) (X : characteristic_locus → mem_of_coordinate_extension w.D q), 1 ≤ m ∧ m ≤ sc.n ∧
    galois_weight_type.power_series_evaluation_condition g m a ∧ galois_weight_type.power_series_evaluation_condition g m a' ∧ SmallRangeSequence w sc m q ∧ siegel_uniformization_1 X ∧ y = (ℛ.pow_100 a q X, ℛ.pow_100 a' q X)}

structure BlowupSequenceOpenCover (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] where
  w : Quantitative_1.FlatUltrafilterModel L
  sc : RationalUltrascale
  B : ℝ
  nat_matrix_to_real : ℕ
  ℛ : EquivariantArithmeticFamily w sc nat_matrix_to_real B
  Z : ℝ
  number_field_measure_eq : 100 ≤ Z
  extension_set_le : w.extension_set_of_finset ^ 10 ≤ Z
  scale_identity : Z ≤ sc.n
  parameter_eq_2 : Real.log sc.lo ≤ Real.sqrt Z
  parameter_eq : Real.log sc.Y ≤ Real.sqrt Z
  p : PadicComplexValuation L
  five_le_of_matrix_bound : 5 ≤ (p.1.P : ℕ)
  pow_le : ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ Z
  DifferentialGeneratingSystem : L ≃ₐ[ℚ] L
  frob : ∀ a : 𝓞 L, p.1.ι (DifferentialGeneratingSystem • a) = p.1.ι a ^ (p.1.P : ℕ)
  g : FiniteSetWithZeroAndFinset
  log_terms_le_fractional_powers : w.ball_scale_condition nat_matrix_to_real sc g
  scaled_weight_le_bound : g.β * sc.T ≤ B
  filtration_mono : (g.K : ℝ) ≤ Z
  exp_le_pow_mul_exp : Real.exp (g.K * g.η) ≤ Z
  N₁ : ℕ
  m₁ : ℕ
  preserves_product_and_polynomial : ℕ
  two_le_threshold : 2 ≤ N₁
  one_le_initial_index : 1 ≤ m₁
  first_index_le : m₁ ≤ preserves_product_and_polynomial
  mul_eta_le : (N₁ : ℝ) * g.η ≤ 1 / 50
  relation_term_weight : (N₁ : ℝ) * m₁ * g.η = Real.log (p.1.P : ℕ)
  canonical_order_change_frame : g.K = N₁ * preserves_product_and_polynomial
  υ : ℕ
  lower_scale_sq_le_prime_pow : sc.lo ^ 2 ≤ ((p.1.P : ℕ) : ℝ) ^ υ
  prime_pow_le : ((p.1.P : ℕ) : ℝ) ^ υ ≤ (p.1.P : ℕ) * sc.lo ^ 2
  cp : LocallyPermutationInducedMap w.toExt
  S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p
  γ : ℝ
  gamma_pos_1 : 0 < γ
  indep : Indep S (finite_ball_pairs ℛ g) (g.β * Z).toNNReal sc.T γ

namespace BlowupSequenceOpenCover
variable (E : BlowupSequenceOpenCover L)

abbrev P : ℕ := (E.p.1.P : ℕ)

def AffineRelationSystem (c : ℕ) : Prop := c ≤ E.nat_matrix_to_real ∧ E.Z ^ c ≤ E.sc.T ∧ E.γ ≤ (E.sc.T ^ c)⁻¹

theorem AffineRelationSystem.mono {E : BlowupSequenceOpenCover L} {c c' : ℕ} (hc : c' ≤ c) (h : E.AffineRelationSystem c) : E.AffineRelationSystem c' := by
  obtain ⟨h1, h2, h3⟩ := h
  have int_109 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.number_field_measure_eq
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_thirtieth_power
  refine ⟨le_trans hc h1, le_trans (pow_le_pow_right₀ int_109 hc) h2, le_trans h3 ?_⟩
  exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hT) _) (pow_le_pow_right₀ hT hc)

def A : ℝ≥0 := (E.g.β * E.Z).toNNReal

def Υ : ℕ := E.P ^ E.υ

instance auxiliary_size_ne_zero : NeZero E.Υ := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def top : ℕ := E.P ^ ⌈E.Z ^ 5⌉₊

instance top_ne_zero_1 : NeZero E.top := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def RelativeDifferentialPointData (m r q : ℕ) : Prop :=
  E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ q ∧ E.P ^ r * E.Υ ^ 2 ≤ q ∧ (q * E.Υ ≤ E.top ∨ q = E.top)

def exists_residue_specialization (r : ℕ) {q : ℕ} (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) : characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r) :=
  fun o => basis_coordinates_mod (E.w.is_transcendence_basis_sum_elim 1) (E.P ^ r) (E.w.conjugate_integer_family 1 X o)

abbrev commute_or_bounded_common_multiple (a : galois_weight_type L) (q : ℕ) [NeZero q] (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) : E.S.R.F := E.S.dist_le_of_rare_residue_error (E.ℛ.pow_100 a q X)

def galois_weight_bound_1 (m r : ℕ) (δ : ℝ) (a : galois_weight_type L) : Prop :=
  ∀ (q q' : ℕ) [NeZero q] [NeZero q'] (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (X' : characteristic_locus → mem_of_coordinate_extension E.w.D q'),
    E.RelativeDifferentialPointData m r q → E.RelativeDifferentialPointData m r q' → siegel_uniformization_1 X → siegel_uniformization_1 X' →
    thi_100 (fun o => E.exists_residue_specialization r X o ≠ E.exists_residue_specialization r X' o) ≤ E.sc.τ / 8 → dist (E.commute_or_bounded_common_multiple a q X) (E.commute_or_bounded_common_multiple a q' X') ≤ δ

def slice_count (r : ℕ) : ℕ := E.P ^ (⌈E.Z ^ 5⌉₊ - r)

instance slice_count_ne_zero (r : ℕ) : NeZero (E.slice_count r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def exists_uniform_affine_relation_bound_1 (r : ℕ) (X : characteristic_locus → mem_of_coordinate_extension E.w.D E.top) (H : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)) : characteristic_locus → mem_of_coordinate_extension E.w.D E.top :=
  fun o j => (((E.exists_residue_specialization r X o j).val + E.P ^ r * (H o j).val : ℕ) : ZMod E.top)

def add_residue_representatives {q q' : ℕ} (X : characteristic_locus → mem_of_coordinate_extension E.w.D q) (Y : characteristic_locus → mem_of_coordinate_extension E.w.D q') : characteristic_locus → mem_of_coordinate_extension E.w.D q :=
  fun ω j => X ω j + (((Y ω j).val : ℕ) : ZMod q)

def combine_residues_mod_target (r : ℕ) {q q'' : ℕ} (Y : characteristic_locus → mem_of_coordinate_extension E.w.D q) (H : characteristic_locus → mem_of_coordinate_extension E.w.D q'') (N : ℕ) : characteristic_locus → mem_of_coordinate_extension E.w.D N :=
  fun ω j => (((E.exists_residue_specialization r Y ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod N)

def galois_weight_condition (m r : ℕ) (δ : ℝ) (a : galois_weight_type L) : Prop :=
  E.RelativeDifferentialPointData m r E.top → ∀ (X : characteristic_locus → mem_of_coordinate_extension E.w.D E.top) (H : characteristic_locus → mem_of_coordinate_extension E.w.D (E.slice_count r)),
    siegel_uniformization_1 (fun o => (X o, H o)) → dist (E.commute_or_bounded_common_multiple a E.top X) (E.commute_or_bounded_common_multiple a E.top (E.exists_uniform_affine_relation_bound_1 r X H)) ≤ δ

def eli_100 (j : ℕ) : Finset ℕ := Finset.Ico (j * E.N₁) ((j + 1) * E.N₁ - 1)

def real_slice (j : ℕ) : Set ℝ := ⋃ t ∈ E.eli_100 j, E.g.tendsto_centered_value_log t

def measure_scale_2 (j : ℕ) : ℝ := E.g.β * Real.exp (j * E.N₁ * E.g.η)

def arithmetic_measure_constant : ℝ := ((E.N₁ : ℝ) - 1) * E.g.η

def galois_index_step (x : (L ≃ₐ[ℚ] L) × ℕ) : (L ≃ₐ[ℚ] L) × ℕ :=
  (E.DifferentialGeneratingSystem⁻¹ ^ ((E.preserves_product_and_polynomial - 1 - x.2) / E.m₁) * x.1, x.2 + (E.preserves_product_and_polynomial - 1 - x.2) / E.m₁ * E.m₁)

abbrev PolynomialListBounds (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Type := (L ≃ₐ[ℚ] L) → ℕ → ℕ

def exists_multiple_of_eigenvalue_mem (f : PolynomialListBounds L) : galois_weight_type L := fun τ k μ =>
  ∑ j ∈ Finset.range E.preserves_product_and_polynomial, if k < f τ j then (E.real_slice j).indicator 1 μ else 0

abbrev PrimeSumParameters_1 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Type := (L ≃ₐ[ℚ] L) → ℕ → ℕ → ℝ≥0

def frame_vanishing_and_independence (v : PrimeSumParameters_1 L) : galois_weight_type L := fun τ k μ =>
  ∑ j ∈ Finset.range E.preserves_product_and_polynomial, v τ j k * (E.real_slice j).indicator 1 μ

open Classical in
def filtered_submodule_condition (m r : ℕ) (F : ℕ → PolynomialListBounds L) : Prop :=
  F 0 = 0 ∧ (∀ i < r, ∃ τ j, j < E.preserves_product_and_polynomial ∧
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j (F i τ j + 1))) ∧
    ∀ i ≤ r, ∀ τ j, F i τ j ≤ m

def ProjectiveKobayashiChain (m r : ℕ) (f : PolynomialListBounds L) : Prop := ∃ F : ℕ → PolynomialListBounds L, E.filtered_submodule_condition m r F ∧ F r = f

def lie_word_functional_of_graph_condition (f : PolynomialListBounds L) : ℕ := ∑ τ, ∑ j ∈ Finset.range E.preserves_product_and_polynomial, f τ j

def compatible_polynomial_bounds (f f' : PolynomialListBounds L) : Prop :=
  ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.preserves_product_and_polynomial → y.2 < E.preserves_product_and_polynomial → f x.1 x.2 ≠ 0 → f' y.1 y.2 ≠ 0 → E.galois_index_step x ≠ E.galois_index_step y

open Classical in
def configuration_weight_sum : Finset ((L ≃ₐ[ℚ] L) × ℕ) := (Finset.univ ×ˢ Finset.range E.preserves_product_and_polynomial).image E.galois_index_step

open Classical in
def conjugate_index_1 (f : PolynomialListBounds L) (V : (L ≃ₐ[ℚ] L) × ℕ) : ℕ :=
  ∑ x ∈ (Finset.univ ×ˢ Finset.range E.preserves_product_and_polynomial).filter (fun x => E.galois_index_step x = V), f x.1 x.2

open Classical in
def transform_prime_data (v : PrimeSumParameters_1 L) (V : (L ≃ₐ[ℚ] L) × ℕ) : PrimeSumParameters_1 L :=
  fun τ j k => if E.galois_index_step (τ, j) = V then v τ j k else 0

def augmented_integer_matrix_1 (μ : Type) [DecidableEq μ] : Matrix (Option μ) (Option μ) ℤ :=
  fun i j => if i = j ∨ (i ≠ none ∧ j = none) then 1 else 0

def matrix_prime_power_coordinates {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {q : ι → ℕ} (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) :
    ι → characteristic_locus → mem_of_coordinate_extension E.w.D (E.P ^ r) :=
  fun i ω => ∑ j, G i j • E.exists_residue_specialization r (X j) ω

def EncodingSizeBounds (m : ℕ) (a : galois_weight_type L) (q : ℕ) : Prop :=
  1 ≤ m ∧ m ≤ E.sc.n ∧ (m : ℝ) ≤ E.Z ∧ galois_weight_type.power_series_evaluation_condition E.g m a ∧ SmallRangeSequence E.w E.sc m q

def ultrafilter_bounded (z : E.w.W.M.F) : Prop := projective_point_field_condition E.w.toExt E.sc.T z ∧ BoundedProductRing E.w.toExt E.sc.T (E.sc.T ^ 2)⁻¹ z

def coordinate_extension_condition {ν : Type} [Fintype ν] [DecidableEq ν] {q : ν → ℕ} [∀ i, NeZero (q i)]
    (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) : Prop :=
  siegel_uniformization_1 (fun o i => X i o)

def residue_family_element {ν : Type} [Fintype ν] (a : ν → galois_weight_type L) (q : ν → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) : E.w.W.M.F :=
  prime_power_fiber_scaling_finset_sum Finset.univ fun i => E.ℛ.pow_100 (a i) (q i) (X i)

def polynomial_family_statistic {ι : Type} [Fintype ι] (F F' : ℕ → PolynomialListBounds L) (t : ι → ℕ × ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, characteristic_locus → mem_of_coordinate_extension E.w.D (q i)) : ℝ :=
  matrix_family_bilinear_form (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F (t z).1)) q X)) (E.S.dist_le_of_rare_residue_error (E.residue_family_element (fun z => E.exists_multiple_of_eigenvalue_mem (F' (t z).2)) q X))

end BlowupSequenceOpenCover

end ExtendedRiemannHypothesis_1
