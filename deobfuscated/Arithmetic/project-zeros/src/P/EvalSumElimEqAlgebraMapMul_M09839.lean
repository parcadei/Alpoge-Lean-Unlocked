module

public import P.MeasurableConcatenateIntervals_M64885
public import P.LatticePointHeightEstimate_M82320

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1

variable (h η β : ℝ) (r : ℕ) (k₀ : ℤ)

def mem_103 : ℝ≥0 := Real.toNNReal (scale_by_seven_fifths h * scale_threshold β r)

def root_certificate_at (i l : ℕ) : RootEnumerationCertificate := fun j k =>
  (((coordinates_of_weight_operator β r - l : ℕ) : ℝ≥0) * transform_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) j k + coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i) j k) /
    (((coordinates_of_weight_operator β r - l : ℕ) : ℝ≥0) + 2 * r)

def preserves_sum_symplectic_forms (i l : ℕ) : ℕ → ℝ → ℝ≥0 := (root_certificate_at h η β r k₀ i l).concatenate_intervals h η

open Classical in
def induction_majorant : ℕ → ℝ → ℝ≥0 :=
  RootEnumerationCertificate.concatenate_intervals (fun j k => if j < r ∧ determinant_equation_bound η k₀ k then 1 else 0) h η

def rational_scale_bound (sc : RationalUltrascale) (h_arg_10194 US : ℝ) (RationalGradedStabilizer Q : ℕ) : Prop :=
  (4 : ℝ) ^ coordinates_of_weight_operator β r * (coordinates_of_weight_operator β r + 1) * sc.T ^ 10 * Q ≤ RationalGradedStabilizer ∧ h_arg_10194 ≤ Real.log RationalGradedStabilizer ∧ Real.log RationalGradedStabilizer ≤ US ∧
    2 * Real.log RationalGradedStabilizer ≤ sc.T ^ (1 / 1000 : ℝ) ∧ 10 * sc.Y ^ sc.n * sc.T ^ 2 ≤ sc.τ * Q

def scale_box_equiv_1 (Φ : Type) (Q : ℕ) :
    ScaledFiltrationCompatibility.Box (fun _ : AdmissibleScale Φ β r => Q) ≃ (Φ × Fin (r + 1) → ScaledFiltrationCompatibility.Box fun _ : Unit × Fin (coordinates_of_weight_operator β r + 1) => Q) where
  toFun X α b := X (α, b.2)
  invFun Y x := Y x.1 ((), x.2)
  left_inv _ := rfl
  right_inv _ := rfl

def ultrascale_index (sc : RationalUltrascale) : ℕ := ⌈scale_by_seven_fifths h * scale_threshold β r * sc.G ^ 2⌉₊ + 2

def eval_sum_elim_eq_algebra_map_mul {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {RationalGradedStabilizer : ℕ} [NeZero RationalGradedStabilizer] (Q : ℕ) [NeZero Q]
    (J : ∀ x : AdmissibleScale Φ β r, w.InvariantPairApproximation sc RationalGradedStabilizer (preserves_sum_symplectic_forms h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ))) (α : Φ × Fin (r + 1)) :
    Inv_100 w (ScaledFiltrationCompatibility.Box fun _ : Unit × Fin (coordinates_of_weight_operator β r + 1) => Q) :=
  FiniteIndexData.has_100 projective_residue_finset_injective (0, 1) (mem_103 h β r) (ultrascale_index h β r sc) fun v =>
    Inv_100.smul ((scale_threshold β r : ℝ≥0)⁻¹)
      (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (coordinates_of_weight_operator β r + 1) => Q) (some (projective_residue_finset v)) (2 * r : ℝ≥0)
        (complex_period_condition.invariant_family_of_approximations (Q := fun _ : Unit × Fin (coordinates_of_weight_operator β r + 1) => RationalGradedStabilizer) (2 * r : ℝ≥0) fun b => J (α, b.2)))

open Classical in
def residue_weight_element (w : com_125.FlatUltrafilterModel) (n i : ℕ) (P : Nat.Primes)
    (E : characteristic_locus → Unit × Fin (coordinates_of_weight_operator β r + 1) → ZMod ((P : ℕ) ^ n)) : (w.core P).W'.M.F :=
  (((3 : ℕ) : ℝ≥0) * mem_103 h β r)⁻¹ •
    real_place_factor (P : ℕ) (Finset.univ.image fun v : Fin 3 => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (projective_residue_finset v)))
      (complex_period_condition.extended_residue_parameter (w := w) P n projective_residue_finset (fun v => some (projective_residue_finset v)) (mem_103 h β r) (fun _ => (scale_threshold β r : ℝ≥0)⁻¹)
        (fun _ => (2 * r : ℝ≥0)) (fun _ b => preserves_sum_symplectic_forms h η β r k₀ i (b.2 : ℕ)) E)
      (complex_period_condition.projective_reduction_1 (P : ℕ) (0, 1))

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate
