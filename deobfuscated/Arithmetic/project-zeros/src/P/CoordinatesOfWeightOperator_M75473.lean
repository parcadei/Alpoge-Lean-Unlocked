module
public import P.ExistsIntegralAdjointSeparator_M34069
public import P.Eval2PderivSumSmulMap_M00513
public import P.SeparatedScaleBounds_M23067

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory

open Classical

section RankLevelSizeBounds

def coordinates_of_weight_operator (β : ℝ) (r : ℕ) : ℕ := ⌈60 * (r : ℝ) / β⌉₊

def scale_threshold (β : ℝ) (r : ℕ) : ℕ := coordinates_of_weight_operator β r + 2 * r

def iterated_measure_bound (β : ℝ) (r : ℕ) : ℝ := (2 - β / 2) * coordinates_of_weight_operator β r / (3 * scale_threshold β r)

def scale_by_seven_fifths (h : ℝ) : ℝ := 7 / 5 * h

def is_term_mul (h η : ℝ) (k : ℤ) : ℝ := h * Real.exp ((k + 1) * η)

def interval_index_condition (h η β : ℝ) (k : ℤ) : Prop :=
  scale_by_seven_fifths h * (1 - β) ≤ h * Real.exp (k * η) ∧ is_term_mul h η k ≤ scale_by_seven_fifths h * (1 + β)

def integer_threshold (η : ℝ) : ℤ := ⌈Real.log 2 / η⌉

def determinant_equation_bound (η : ℝ) (k₀ k : ℤ) : Prop := k₀ ≤ k ∧ k < integer_threshold η

def scale_window (h η : ℝ) (k₀ : ℤ) : Set ℝ :=
  {μ | h * Real.exp (k₀ * η) < μ ∧ μ ≤ h * Real.exp (integer_threshold η * η)}

end RankLevelSizeBounds

section FiniteIndexData_1

variable (h η β : ℝ) (r : ℕ)

def measure_error_bound (b c : ℝ) (l : ℕ) (μ : ℝ) : ℝ :=
  (3 * scale_by_seven_fifths h * (c + coordinates_of_weight_operator β r * b / 2) +
      max 0 (6 * min (scale_by_seven_fifths h * b) μ - 3 * scale_by_seven_fifths h * b - 2 * μ) * ((coordinates_of_weight_operator β r : ℝ) / 2 - l)) /
    (3 * scale_by_seven_fifths h * scale_threshold β r)

def combine_root_certificates_1 (b c : RootEnumerationCertificate) (l : ℕ) : RootEnumerationCertificate := fun j k =>
  Real.toNNReal (measure_error_bound h β r (b j k) (c j k) l (is_term_mul h η k))

def matrix_constraint_submodule (ω : RootEnumerationCertificate) (l : ℕ) : RootEnumerationCertificate := combine_root_certificates_1 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l

variable (k₀ : ℤ)

def transform_root_certificate (ω : RootEnumerationCertificate) : RootEnumerationCertificate := fun j k =>
  if interval_index_condition h η β k then ω j k else if determinant_equation_bound η k₀ k then (if j < r then 1 else 0) else 0

def coordinate_field_const (ω : RootEnumerationCertificate) : RootEnumerationCertificate := fun j k =>
  if interval_index_condition h η β k then (r : ℝ≥0) * ω j k
  else if determinant_equation_bound η k₀ k then (if j < r then ((2 * r - j : ℕ) : ℝ≥0) else 0) else 0

def reindex_root_certificate (ω : RootEnumerationCertificate) (l : ℕ) : RootEnumerationCertificate := fun j k =>
  (((coordinates_of_weight_operator β r - l : ℕ) : ℝ≥0) * transform_root_certificate h η β r k₀ ω j k + coordinate_field_const h η β r k₀ ω j k) / (scale_threshold β r : ℝ≥0)

def subset_polynomial (ω : RootEnumerationCertificate) (l : ℕ) : RootEnumerationCertificate := fun j k =>
  if interval_index_condition h η β k then combine_root_certificates_1 h η β r ω (fun j k => (r : ℝ≥0) * ω j k) l j k
  else if determinant_equation_bound η k₀ k then
    (if j < r then Real.toNNReal ((2 - 4 / 5 * β) * coordinates_of_weight_operator β r / (3 * scale_threshold β r)) else 0)
  else 0

def projections_preserve_neg_eigenspace (l : ℕ) : RootEnumerationCertificate := fun ν k =>
  if interval_index_condition h η β k then
    Real.toNNReal (measure_error_bound h β r (max 0 (1 - (ν : ℝ) / r)) (r * max 0 (1 - (ν : ℝ) / r)) l (is_term_mul h η k) -
      iterated_measure_bound β r)
  else 0

end FiniteIndexData_1

section IndexedClassPresentation

variable (Φ : Type) (β : ℝ) (r : ℕ)

abbrev AdmissibleScale : Type := (Φ × Fin (r + 1)) × Fin (coordinates_of_weight_operator β r + 1)

variable {Φ β r} (h η : ℝ) (k₀ : ℤ)

def root_certificate_at_admissible_scale (h_loc_23096 : Φ × Fin (r + 1) → RootEnumerationCertificate) : AdmissibleScale Φ β r → RootEnumerationCertificate := fun x =>
  matrix_constraint_submodule h η β r (h_loc_23096 x.1) x.2

def root_enumeration_of_admissible_scale : AdmissibleScale Φ β r → RootEnumerationCertificate := fun x => subset_polynomial h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ x.1.2) x.2

def root_certificate_of_scale_1 : AdmissibleScale Φ β r → RootEnumerationCertificate := fun x => reindex_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ x.1.2) x.2

def root_certificate_of_scale_2 : AdmissibleScale Φ β r → RootEnumerationCertificate := fun x j k => projections_preserve_neg_eigenspace h η β r x.2 (x.1.2 + j) k

end IndexedClassPresentation

section Map

variable {w : com_125.FlatUltrafilterModel} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

def operator_coordinate_weight (β : ℝ) (r : ℕ) (l : Fin (coordinates_of_weight_operator β r + 1)) : ℝ≥0 :=
  ((coordinates_of_weight_operator β r - l + r : ℕ) : ℝ≥0) / (scale_threshold β r : ℝ≥0)

def scale_box_equiv (q : ℕ) :
    ScaledFiltrationCompatibility.Box (fun _ : AdmissibleScale Φ β r => q) ≃ (Fin (coordinates_of_weight_operator β r + 1) → ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => q) where
  toFun X l α := X (α, l)
  invFun Y x := Y x.2 x.1
  left_inv X := rfl
  right_inv Y := rfl

def admissible_scale_preimage_shear {q : ℕ} [NeZero q] (y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : Φ × Fin (r + 1) => q)) :
    Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => q) :=
  FiniteIndexData.exi_108 (scale_box_equiv q) (FiniteIndexData.uniform_fibers_of_equiv _) (Inv_100.wei_100 fun l => Inv_100.smul (operator_coordinate_weight β r l) y)

def change_box_modulus {q : ℕ} [NeZero q] (v : marked_geometric_fiber) (q' : ℕ) [NeZero q'] (Y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => q)) :
    Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => q') :=
  Inv_100.smul ((scale_threshold β r : ℝ≥0)⁻¹)
    (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : AdmissibleScale Φ β r => q') v (2 * r : ℝ≥0) (Inv_100.smul (scale_threshold β r : ℝ≥0) Y))

def projective_residue_finset : Fin 3 → ℤ := ![1, 2, -1]

theorem projective_residue_finset_injective : Function.Injective projective_residue_finset := by
  unfold Function.Injective projective_residue_finset
  decide

def change_siegel_modulus (h : ℝ) {q : ℕ} [NeZero q] (q' : ℕ) [NeZero q'] (R₀ : ℕ)
    (Y : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => q)) : Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : AdmissibleScale Φ β r => q') :=
  FiniteIndexData.has_100 projective_residue_finset_injective (0, 1) (Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r)) R₀ fun i =>
    change_box_modulus (some (projective_residue_finset i)) q' Y

end Map

section Hyp

structure FiniteScaleParameters (h η β : ℝ) (r : ℕ) (k₀ : ℤ) : Prop where
  h_pos : 0 < h
  beta_condition : 0 < β
  beta_le_one_twentieth : β ≤ 1 / 20
  inv_sq_pos : 0 < η
  scale_eq_4 : η ≤ β / 100
  one_le_rank : 1 ≤ r
  initial_index_nonpos : k₀ ≤ 0

end Hyp

end ExtendedRiemannHypothesis_1.CutOutInWeight_1
