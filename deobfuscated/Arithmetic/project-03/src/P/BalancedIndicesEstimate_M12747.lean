module

public import P.EventuallyExistsAlgebraicModel_M18949
public import P.ChartActionReindex_M78526

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
open MetricCone EquivariantVectorCovectorFamily
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {L : Type}

theorem linear_independent_pair {i j : ℕ} (h : i ≠ j) : LinearIndependent (ZMod p) ![e p i, e p j] :=
  LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa [h] using congrArg (indexed_coordinate_functional p i) hst, by simpa [h.symm] using congrArg (indexed_coordinate_functional p j) hst⟩

theorem measure_condition_of_perfect_residue {X Y : EquivariantVectorCovectorFamily a} (h : theta_transformation_law X Y) (i j : ℕ) : Y.local_height_condition_on_valuation_subring i (X.f j) ∧ Y.local_height_condition_on_valuation_subring i (X.h j) := by
  rcases eq_or_ne i j with rfl | ne
  · exact ⟨h.weighted_condition_of_kernel_or_span (coordinate_functional_condition i) (by simp) (exponent_ne_zero_1 i) (.inr ⟨1, (one_smul _ _).symm⟩),
      h.weighted_matrix_of_theta_law (coordinate_functional_condition i) (by simp) (coordinate_functional_condition i) (.inr ⟨1, (one_smul _ _).symm⟩)⟩
  · exact ⟨h.weighted_condition_of_kernel_or_span (coordinate_functional_condition i) (by simp) (exponent_ne_zero_1 j) (.inl (by simp [ne])),
      h.weighted_matrix_of_theta_law (coordinate_functional_condition i) (by simp) (coordinate_functional_condition j) (.inl (by simp [ne.symm]))⟩

section Block
variable [Fintype L] {t : L → ℕ ↪ ℕ} (ht : quadruple_pair_condition t) {δ : residue_linear_subgroup p →* residue_linear_subgroup p} (hδ : residue_action_compatible t Finset.univ δ)
include ht hδ
theorem residue_equivariance_reindex (X : EquivariantVectorCovectorFamily a) (l : L) :
    ResidueActionEquivariance (a.comp δ) (fun d => X.F (rescale_invariant_form (t l) d)) fun φ => X.H (chart_condition_reindex (t l) φ) :=
  { equivariance_reindex X (t l) with
    equivariant_on_nonzero g d hd := by rw [AdmissibleSubobjectAction.filtration_map_comp, X.equivariant_on_nonzero _ _ (rescale_invariant_form_ne_zero hd), (hδ g).1 l (Finset.mem_univ l)]
    dual_equivariant g φ hφ := (X.dual_equivariant _ _ (hφ.chart_condition_reindex _)).trans (congrArg X.H (hδ.chart_action_reindex ht g l φ)) }
def bal_100 (X : EquivariantVectorCovectorFamily a) (l : L) : EquivariantVectorCovectorFamily (a.comp δ) := (residue_equivariance_reindex ht hδ X l).exists_marked_curve_family
theorem balanced_indices_apply (X : EquivariantVectorCovectorFamily a) (l : L) (i : ℕ) : (bal_100 ht hδ X l).f i = X.f (t l i) := residue_mul_basis_eq_sum X (t l) i
theorem reindexed_height_apply (X : EquivariantVectorCovectorFamily a) (l : L) (i : ℕ) : (bal_100 ht hδ X l).h i = X.h (t l i) := specialization_apply X (t l) i
theorem theta_transformation_reindex {X Y : EquivariantVectorCovectorFamily a} (h : theta_transformation_law X Y) (l l' : L) : theta_transformation_law (bal_100 ht hδ X l) (bal_100 ht hδ Y l') := by
  simp only [theta_transformation_law, local_height_condition_on_valuation_subring, balanced_indices_apply, reindexed_height_apply]
  exact ⟨(measure_condition_of_perfect_residue h _ _).1, (measure_condition_of_perfect_residue h _ _).2, (measure_condition_of_perfect_residue h _ _).1, (measure_condition_of_perfect_residue h _ _).2⟩
theorem balanced_pairing_eq_ite [DecidableEq L] {X Y : EquivariantVectorCovectorFamily a} (h : theta_transformation_law X Y) (l l' : L) :
    has_line_deriv_at_pairing (bal_100 ht hδ X l) (bal_100 ht hδ Y l') = if l = l' then has_line_deriv_at_pairing X Y else 0 := by
  rw [has_line_deriv_at_pairing, balanced_indices_apply, balanced_indices_apply]
  split_ifs with e
  · exact e ▸ h.bilinear_form_eq_integral_mul (exponent_ne_zero_1 _)
  · exact h.pairing_eq_zero_of_independent (linear_independent_pair fun e' => Set.disjoint_left.1 (ht e) ⟨0, rfl⟩ ⟨0, e'.symm⟩)
end Block

section Products
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {m : Measure ℝ} [IsFiniteMeasure m]
  (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {f : galois_weight_type (p := p) → X}
  (hf : ∀ γ γ', matrix_family_bilinear_form (f γ) (f γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)
include supp hf
theorem map_weight_add {γ γ' h_arg_8510 : galois_weight_type} (h : ∀ μ, h_arg_8510.1 μ = γ.1 μ + γ'.1 μ) : f h_arg_8510 = f γ ⊞₂ f γ' := by
  have add : ∀ η, matrix_family_bilinear_form (f η) (f h_arg_8510) = matrix_family_bilinear_form (f η) (f γ) + matrix_family_bilinear_form (f η) (f γ') := fun η => by
    rw [hf, hf, hf, ← integral_add (int_101 supp η.2 γ.2) (int_101 supp η.2 γ'.2)]
    simp only [h, NNReal.coe_add, mul_add]
  have sq : isi_100 (f γ ⊞₂ f γ') ^ 2 = isi_100 (f h_arg_8510) ^ 2 := by
    rw [norm_add_sq_1, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, add, matrix_family_pairing_comm (f h_arg_8510), matrix_family_pairing_comm (f h_arg_8510), add, add,
      matrix_family_pairing_comm (f γ') (f γ)]
    ring
  exact add_of_eventual_residue_model ((sq_le_sq₀ (matrix_norm_nonneg _) (matrix_norm_nonneg _)).1 sq.ge) (by rw [sq, ← pairing_self_eq_norm_sq, add])
omit supp [Fact p.Prime] [IsFiniteMeasure m] in
theorem map_weight_smul {c : ℝ≥0} {γ γ' : galois_weight_type} (h : ∀ μ, γ'.1 μ = c * γ.1 μ) : f γ' = c • f γ := by
  have mul : ∀ η, matrix_family_bilinear_form (f η) (f γ') = c * matrix_family_bilinear_form (f η) (f γ) := fun η => by
    rw [hf, hf, ← integral_const_mul]
    simp only [h, NNReal.coe_mul, mul_left_comm]
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, bilinear_form_smul_invariant, matrix_family_bilinear_form_smul_right, mul, matrix_family_pairing_comm (f γ'), mul]
  ring
end Products

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
def induced_galois_weight (P : galois_weight_type (p := p) → EquivariantVectorCovectorFamily a) (m : Measure ℝ) [fin : IsFiniteMeasure m]
    (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : ∀ γ γ', theta_transformation_law (P γ) (P γ'))
    (hip : ∀ γ γ', has_line_deriv_at_pairing (P γ) (P γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)
    (place_outside : ∀ (I : Set ℝ) (γ : galois_weight_type), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) → (P γ).equivariant_pair_condition) :
    FundamentalIntervalMeasure (P (.const 1)) :=
  have h_loc_20412 := fun γ γ' => ((hc γ γ').pairing_eq_integral_mul (coordinate_functional_condition 0)).trans (hip γ γ')
  { m := m, fin := fin, supp := supp, frame_vanishing_and_independence := P, independent_sum_matrix_estimate := hip, one := ⟨rfl, rfl⟩, indicator_weight_condition := place_outside
    add γ γ' _ h := ⟨hc γ γ', map_weight_add supp hip h, map_weight_add supp h_loc_20412 h⟩
    smul _ _ _ h := ⟨map_weight_smul hip h, map_weight_smul h_loc_20412 h⟩ }

variable [IsAlgClosed K]
private theorem exists_equivariant_family_sum (hM : M.paired_integrals_eq_diagonal = 1) (X₀ : EquivariantVectorCovectorFamily a) (Y : L → EquivariantVectorCovectorFamily a) (hc : ∀ i j, theta_transformation_law (Y i) (Y j))
    {s : List L} (hs : s.Nodup) : ∃ Z : EquivariantVectorCovectorFamily a, (∀ d, Z.F d = (s.map fun i => (Y i).F d).foldr (· ⊞₂ ·) 0) ∧
      (∀ φ, Z.H φ = (s.map fun i => (Y i).H φ).foldr (· ⊞₂ ·) 0) ∧
      (∀ V, (∀ i, theta_transformation_law (Y i) V) → theta_transformation_law Z V ∧ has_line_deriv_at_pairing Z V = (s.map fun i => has_line_deriv_at_pairing (Y i) V).sum) ∧
      ((∀ i j, i ≠ j → has_line_deriv_at_pairing (Y i) (Y j) = 0) → (∀ i, (Y i).equivariant_pair_condition) → Z.equivariant_pair_condition) := by
  induction s with
  | nil =>
    refine ⟨(0 : ℝ≥0) • X₀, by simp, by simp, fun V _ => ⟨?_, by simp [has_line_deriv_at_pairing, EquivariantVectorCovectorFamily.f]⟩, fun _ _ => zero_smul_equivariant hM X₀⟩
    have : V.local_height_condition_on_valuation_subring 0 0 := (V.adj_100.filtration_split_iff 0).2 (by simp)
    simp only [theta_transformation_law, smul_family_apply, covector_eval_smul, MetricCone.nnreal_zero_smul, this, and_self]
  | cons i s ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.1 hs
    obtain ⟨Z, hF, hH, hV, hU⟩ := ih hs
    obtain ⟨nat_matrix_cast, h_arg_8300⟩ := hV (Y i) fun j => hc j i
    have sum := box_scalar_retraction nat_matrix_cast.symm
    refine ⟨(Y i).box Z nat_matrix_cast.symm, fun d => congrArg ((Y i).F d ⊞₂ ·) (hF d), fun φ => congrArg ((Y i).H φ ⊞₂ ·) (hH φ),
      fun V h => ⟨sum.local_sections_of_radial_contraction (h i) (hV V h).1, ?_⟩, fun ske_100 place_outside => equivariant_pair_condition.pol_100 hM sum ?_ (place_outside i) (hU ske_100 place_outside)⟩
    · rw [sum.has_line_deriv_at_pairing (h i) (hV V h).1, (hV V h).2, List.map_cons, List.sum_cons]
    · rw [has_line_deriv_at_pairing, matrix_family_pairing_comm]
      refine h_arg_8300.trans (List.sum_eq_zero fun x hx => ?_)
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact ske_100 j i fun e => hi (e ▸ hj)

theorem exi_105 [Fintype L] (hM : M.paired_integrals_eq_diagonal = 1) (X₀ : EquivariantVectorCovectorFamily a) (Y : L → EquivariantVectorCovectorFamily a)
    (hc : ∀ i j, theta_transformation_law (Y i) (Y j)) : ∃ Z : EquivariantVectorCovectorFamily a, (∀ d, Z.F d = prime_power_fiber_scaling_finset_sum Finset.univ fun i => (Y i).F d) ∧
      (∀ φ, Z.H φ = prime_power_fiber_scaling_finset_sum Finset.univ fun i => (Y i).H φ) ∧
      (∀ V, (∀ i, theta_transformation_law (Y i) V) → theta_transformation_law Z V ∧ has_line_deriv_at_pairing Z V = ∑ i, has_line_deriv_at_pairing (Y i) V) ∧
      ((∀ i j, i ≠ j → has_line_deriv_at_pairing (Y i) (Y j) = 0) → (∀ i, (Y i).equivariant_pair_condition) → Z.equivariant_pair_condition) := by
  simpa only [Finset.sum_map_toList, prime_power_fiber_scaling_finset_sum] using exists_equivariant_family_sum hM X₀ Y hc (Finset.nodup_toList Finset.univ)

end Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
