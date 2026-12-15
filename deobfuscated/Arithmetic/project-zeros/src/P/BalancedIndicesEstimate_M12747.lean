module

public import P.EventuallyExistsAlgebraicModel_M18949

public import P.ChartActionReindex_M78526

import P.MatrixFamilyPairingComm_M50574

@[expose] public section

open MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6

open MetricCone EquivariantVectorCovectorFamily

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {L : Type}

theorem linear_independent_pair {i j : ℕ} (h : i ≠ j) : LinearIndependent (ZMod p) ![e p i, e p j] :=
  LinearIndependent.pair_iff.2 fun s u finite_family_of_valuation_bound => by
    simpa [e, h, h.symm] using And.intro (congrArg (· i) finite_family_of_valuation_bound) (congrArg (· j) finite_family_of_valuation_bound)

theorem measure_condition_of_perfect_residue {X Y : EquivariantVectorCovectorFamily a} (h : theta_transformation_law X Y) (i j : ℕ) : Y.local_height_condition_on_valuation_subring i
    (X.f j) ∧ Y.local_height_condition_on_valuation_subring i (X.h j) := by
  have hii : indexed_coordinate_functional p i (e p i) ≠ 0 := by simp
  refine ⟨h.weighted_condition_of_kernel_or_span (coordinate_functional_condition i) hii (exponent_ne_zero_1 j) ?_, h.weighted_matrix_of_theta_law (coordinate_functional_condition i) hii
      (coordinate_functional_condition j) ?_⟩ <;>
  · by_cases hij : i = j
    · exact Or.inr ⟨1, by rw [one_smul, hij]⟩
    · exact Or.inl (by simp [hij, Ne.symm hij])

section Block

variable [Fintype L] {t : L → ℕ ↪ ℕ} (ht : quadruple_pair_condition t) {δ : residue_linear_subgroup p →* residue_linear_subgroup p}
    (hδ : residue_action_compatible t Finset.univ δ)

include ht hδ

theorem residue_equivariance_reindex (X : EquivariantVectorCovectorFamily a) (l : L) :
    ResidueActionEquivariance (a.comp δ) (fun d => X.F (rescale_invariant_form (t l) d)) fun φ => X.H (chart_condition_reindex (t l) φ) := by
  have h_loc_8311 : t l 0 ≠ t l 1 := (t l).injective.ne zero_ne_one
  have contract_wedge : LinearIndependent (ZMod p) ![indexed_coordinate_functional p (t l 0), indexed_coordinate_functional p (t l 1)] :=
    LinearIndependent.pair_iff.2 fun s u finite_family_of_valuation_bound => by
      simpa [h_loc_8311, h_loc_8311.symm] using
        And.intro (LinearMap.congr_fun finite_family_of_valuation_bound (e p (t l 0))) (LinearMap.congr_fun finite_family_of_valuation_bound (e p (t l 1)))
  have span : ∀ {V : Type} [AddCommGroup V] [Module (ZMod p) V] (x y : V),
      Submodule.span (ZMod p) {x + y, y} = Submodule.span (ZMod p) {x, y} := fun {V} _ _ x y => by
    have m := fun {s : Set V} {z : V} (h : z ∈ s) => Submodule.subset_span (R := ZMod p) h
    apply le_antisymm <;> rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
      refine ⟨?_, m (by simp)⟩
    · exact Submodule.add_mem _ (m (by simp)) (m (by simp))
    · simpa using Submodule.sub_mem _ (m (Set.mem_insert (x + y) {y})) (m (by simp : y ∈ ({x + y, y} : Set _)))
  constructor
  · intro g d hd
    rw [AdmissibleSubobjectAction.filtration_map_comp, X.equivariant_on_nonzero _ _ (rescale_invariant_form_ne_zero hd), (hδ g).1 l (Finset.mem_univ _)]
  · intro g φ hφ
    rw [AdmissibleSubobjectAction.filtration_map_comp, X.dual_equivariant _ _ (hφ.chart_condition_reindex _)]
    exact congrArg X.H (hδ.chart_action_reindex ht g l φ)
  · intro c d hc
    rw [map_smul, X.map_smul_of_ne_zero _ _ hc]
  · intro c φ hc
    rw [show chart_condition_reindex (t l) (c • φ) = c • chart_condition_reindex (t l) φ from LinearMap.smul_comp _ _ _]
    exact X.h_smul c _ hc
  · simpa using X.eventual_residue_invariants (exponent_ne_zero_1 (t l 0))
  · simpa using X.compatible_pair_of_eval_ne_zero (coordinate_functional_condition (t l 0)) (by simp)
  · simpa using X.theta_transformation_refl.pairing_eq_zero_of_independent (linear_independent_pair h_loc_8311)
  · simpa [Ne.symm h_loc_8311] using X.theta_transformation_refl.theta_pairing_eq_ite (coordinate_functional_condition (t l 1)) (exponent_ne_zero_1 (t l 0))
  · simpa using X.theta_transformation_refl.pairing_eq_zero_of_linear_independent (coordinate_functional_condition _) (coordinate_functional_condition _) contract_wedge
  · simpa using X.pair_sum_eq_of_span_eq (LinearIndependent.pair_add_left_iff.mpr (linear_independent_pair h_loc_8311)) (span _ _)
  · rw [show chart_condition_reindex (t l) (indexed_coordinate_functional p 0 + indexed_coordinate_functional p 1) = indexed_coordinate_functional p (t l 0) + indexed_coordinate_functional p (t l 1) by
      rw [← reindex_coordinate_functional, ← reindex_coordinate_functional]; exact LinearMap.add_comp _ _ _]
    simpa using X.sum_eq_of_span_pair_eq (⟨fun e0 => by simpa [h_loc_8311] using LinearMap.congr_fun e0 (e p (t l 0)),
      ((coordinate_functional_condition (p := p) (t l 0)).2.and (coordinate_functional_condition (p := p) (t l 1)).2).mono
          fun n hn => by
        rw [LinearMap.add_apply, hn.1, hn.2, add_zero]⟩) (coordinate_functional_condition _)
            (LinearIndependent.pair_add_left_iff.mpr contract_wedge) (span _ _)

def bal_100 (X : EquivariantVectorCovectorFamily a) (l : L) : EquivariantVectorCovectorFamily (a.comp δ) := (residue_equivariance_reindex ht hδ X l).exists_marked_curve_family

theorem balanced_indices_apply (X : EquivariantVectorCovectorFamily a) (l : L) (i : ℕ) : (bal_100 ht hδ X l).f i = X.f (t l i) := congrArg X.F
    (reindex_basis (t l) i)

theorem reindexed_height_apply (X : EquivariantVectorCovectorFamily a) (l : L) (i : ℕ) : (bal_100 ht hδ X l).h i = X.h (t l i) := congrArg X.H
    (reindex_coordinate_functional (t l) i)

theorem theta_transformation_reindex {X Y : EquivariantVectorCovectorFamily a} (h : theta_transformation_law X Y) (l l' : L) : theta_transformation_law (bal_100 ht hδ X l)
    (bal_100 ht hδ Y l') := by
  have key : ∀ j, (bal_100 ht hδ Y l').local_height_condition_on_valuation_subring 0 ((bal_100 ht hδ X l).f j) ∧
      (bal_100 ht hδ Y l').local_height_condition_on_valuation_subring 0 ((bal_100 ht hδ X l).h j) := fun j => by
    simp only [EquivariantVectorCovectorFamily.local_height_condition_on_valuation_subring, balanced_indices_apply, reindexed_height_apply]
    exact measure_condition_of_perfect_residue h _ _
  exact ⟨(key 0).1, (key 0).2, (key 1).1, (key 1).2⟩

theorem balanced_pairing_eq_ite [DecidableEq L] {X Y : EquivariantVectorCovectorFamily a} (h : theta_transformation_law X Y) (l l' : L) :
    has_line_deriv_at_pairing (bal_100 ht hδ X l) (bal_100 ht hδ Y l') = if l = l' then has_line_deriv_at_pairing X Y else 0 := by
  simp only [EquivariantVectorCovectorFamily.has_line_deriv_at_pairing, balanced_indices_apply]
  split_ifs with hl
  · subst hl
    exact h.bilinear_form_eq_integral_mul (exponent_ne_zero_1 _)
  · exact h.pairing_eq_zero_of_independent (linear_independent_pair fun h' => Set.disjoint_left.1 (ht hl) ⟨0, rfl⟩ ⟨0, h'.symm⟩)

end Block

section Products

variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {m : Measure ℝ} [IsFiniteMeasure m]
  (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {f : galois_weight_type (p := p) → X}
  (hf : ∀ γ γ', matrix_family_bilinear_form (f γ) (f γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)

include supp hf

theorem map_weight_add {γ γ' h_arg_8510 : galois_weight_type} (h : ∀ μ, h_arg_8510.1 μ = γ.1 μ + γ'.1 μ) : f h_arg_8510 = f γ ⊞₂ f γ' := by
  have I := fun (γ γ' : galois_weight_type (p := p)) => PrimeMeasureBounds_6.int_101 supp γ.2 γ'.2
  have g : ∀ γ₀ : galois_weight_type, ∫ μ, (h_arg_8510.1 μ * γ₀.1 μ : ℝ) ∂m =
      ∫ μ, (γ.1 μ * γ₀.1 μ : ℝ) ∂m + ∫ μ, (γ'.1 μ * γ₀.1 μ : ℝ) ∂m := fun γ₀ => by
    rw [← integral_add (I _ _) (I _ _)]; congr 1; ext μ; simp only [h]; push_cast; ring
  have c : ∀ a b : galois_weight_type (p := p), ∫ μ, (a.1 μ * b.1 μ : ℝ) ∂m = ∫ μ, (b.1 μ * a.1 μ : ℝ) ∂m :=
    fun a b => by simp only [mul_comm]
  refine Ari_102.MetricCone.ContinuousWeights.eq_of_sq_le_of_pairing_le ((le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_left (pairing_box_add_of_opposite _ _ _) two_pos.le))
  rw [norm_add_sq_1, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq]
  simp only [hf, g, c γ h_arg_8510, c γ' h_arg_8510, c γ' γ]
  ring

omit supp [Fact p.Prime] [IsFiniteMeasure m] in
theorem map_weight_smul {c : ℝ≥0} {γ γ' : galois_weight_type} (h : ∀ μ, γ'.1 μ = c * γ.1 μ) : f γ' = c • f γ := by
  have e1 : ∫ μ, (γ'.1 μ * γ'.1 μ : ℝ) ∂m = c ^ 2 * ∫ μ, (γ.1 μ * γ.1 μ : ℝ) ∂m := by
    rw [← integral_const_mul]; congr 1; ext μ; simp [h]; ring
  have e2 : ∫ μ, (γ'.1 μ * γ.1 μ : ℝ) ∂m = c * ∫ μ, (γ.1 μ * γ.1 μ : ℝ) ∂m := by
    rw [← integral_const_mul]; congr 1; ext μ; simp [h]; ring
  refine Ari_102.MetricCone.ContinuousWeights.eq_of_sq_le_of_pairing_le (le_of_eq ?_)
  rw [matrix_family_bilinear_form_smul_right, hf, gauss_valuation_smul, mul_pow, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, hf, hf, e1, e2]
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

private theorem exists_equivariant_family_sum (hM : M.paired_integrals_eq_diagonal = 1) (X₀ : EquivariantVectorCovectorFamily a) (Y : L → EquivariantVectorCovectorFamily a)
    (hY : ∀ i j, theta_transformation_law (Y i) (Y j)) (l : List L) (hl : l.Nodup) :
    ∃ Z : EquivariantVectorCovectorFamily a, (∀ d, Z.F d = (l.map fun i => (Y i).F d).foldr MetricCone.box 0) ∧
      (∀ φ, Z.H φ = (l.map fun i => (Y i).H φ).foldr MetricCone.box 0) ∧
      (∀ V : EquivariantVectorCovectorFamily a, (∀ i ∈ l, theta_transformation_law (Y i) V) → theta_transformation_law Z V ∧ has_line_deriv_at_pairing Z V =
          (l.map fun i => has_line_deriv_at_pairing (Y i) V).sum) ∧
      ((∀ i ∈ l, ∀ j ∈ l, i ≠ j → has_line_deriv_at_pairing (Y i) (Y j) = 0) → (∀ i ∈ l, (Y i).equivariant_pair_condition) →
          Z.equivariant_pair_condition) := by
  induction l with
  | nil =>
    refine ⟨0 • X₀, fun d => by simp, fun φ => by simp, fun V _ => ⟨?_, ?_⟩, fun _ _ =>
        EquivariantVectorCovectorFamily.zero_smul_equivariant hM X₀⟩
    · have h0 := (EquivariantVectorCovectorFamily.theta_transformation_refl V).smul 0 1
      rw [EquivariantVectorCovectorFamily.one_smul_family] at h0
      simpa [EquivariantVectorCovectorFamily.theta_transformation_law, EquivariantVectorCovectorFamily.local_height_condition_on_valuation_subring] using h0
    · simp [EquivariantVectorCovectorFamily.has_line_deriv_at_pairing]
  | cons i l ih =>
    obtain ⟨Z, hF, hH, hC, hU⟩ := ih (List.nodup_cons.1 hl).2
    have h_loc_5685 := hC (Y i) fun j _ => hY j i
    have hs := EquivariantVectorCovectorFamily.box_scalar_retraction h_loc_5685.1.symm
    refine ⟨(Y i).box Z h_loc_5685.1.symm, fun d => by simp [hF], fun φ => by simp [hH], fun V hV => ?_,
        fun h_loc_2977 h_loc_23147 => ?_⟩
    · have h_loc_6571 := hC V fun j hj => hV j (List.mem_cons_of_mem _ hj)
      refine ⟨hs.local_sections_of_radial_contraction (hV i List.mem_cons_self) h_loc_6571.1, ?_⟩
      rw [hs.has_line_deriv_at_pairing (hV i List.mem_cons_self) h_loc_6571.1, h_loc_6571.2, List.map_cons, List.sum_cons]
    · refine EquivariantVectorCovectorFamily.equivariant_pair_condition.pol_100 hM hs ?_ (h_loc_23147 i List.mem_cons_self)
        (hU (fun j hj k hk => h_loc_2977 j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk))
          fun j hj => h_loc_23147 j (List.mem_cons_of_mem _ hj))
      have house_zero_2 : has_line_deriv_at_pairing Z (Y i) = 0 := by
        rw [h_loc_5685.2]
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        exact h_loc_2977 j (List.mem_cons_of_mem _ hj) i List.mem_cons_self fun h =>
            (List.nodup_cons.1 hl).1 (h ▸ hj)
      rw [EquivariantVectorCovectorFamily.has_line_deriv_at_pairing, matrix_family_pairing_comm]
      exact house_zero_2

theorem exi_105 [Fintype L] (hM : M.paired_integrals_eq_diagonal = 1) (X₀ : EquivariantVectorCovectorFamily a) (Y : L → EquivariantVectorCovectorFamily a)
    (hc : ∀ i j, theta_transformation_law (Y i) (Y j)) : ∃ Z : EquivariantVectorCovectorFamily a,
        (∀ d, Z.F d = prime_power_fiber_scaling_finset_sum Finset.univ fun i => (Y i).F d) ∧
      (∀ φ, Z.H φ = prime_power_fiber_scaling_finset_sum Finset.univ fun i => (Y i).H φ) ∧
      (∀ V, (∀ i, theta_transformation_law (Y i) V) → theta_transformation_law Z V ∧ has_line_deriv_at_pairing Z V = ∑ i, has_line_deriv_at_pairing (Y i) V) ∧
      ((∀ i j, i ≠ j → has_line_deriv_at_pairing (Y i) (Y j) = 0) → (∀ i, (Y i).equivariant_pair_condition) → Z.equivariant_pair_condition) := by
  classical
  obtain ⟨Z, hF, hH, hC, hU⟩ := exists_equivariant_family_sum hM X₀ Y hc Finset.univ.toList
      (Finset.nodup_toList _)
  refine ⟨Z, hF, hH, fun V hV => ?_, fun h_loc_2977 h_loc_23147 => hU (fun i _ j _ hij => h_loc_2977 i j hij)
      fun i _ => h_loc_23147 i⟩
  obtain ⟨h1, h2⟩ := hC V fun i _ => hV i
  exact ⟨h1, h2.trans (Finset.sum_map_toList _ _)⟩

end Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
