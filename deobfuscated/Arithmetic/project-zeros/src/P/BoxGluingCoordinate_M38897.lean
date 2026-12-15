module
public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.PolynomialExpressionBoundMapOfMonomial_M92575
public import P.EvalEqZeroOfMappedThetaVanishing_M28054
public import P.TendstoOfFlatValuationTransfer_M24690
public import P.CompletionLimitOfLieRelations_M73641
public import P.FgAdjoinAndIsTranscendenceBasis_M36623

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeFiberMeasure_1

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ)

theorem submodule_expr_neg {w : ℕ → ℤ} {B : WeightedIrreducibilityBounds p m} (h : X.SubmoduleExpr w B) : X.SubmoduleExpr (-w) B := by
  refine ⟨h.1, fun k hk => ?_⟩
  have hk' : B ≤ weighted_bounds_of_set p m {l | (-k) l = w l} := by
    refine le_trans hk (supported_submodule_mono ?_)
    intro l hl
    simp only [Set.mem_setOf_eq, Pi.neg_apply, Finsupp.coe_neg] at hl ⊢
    omega
  have h2 := h.2 (-k) hk'
  unfold EquivariantPrimeFamily.weighted_support_condition at h2 ⊢
  have h3 := EquivariantPrimeFamily.signed_level_condition_neg_index h2
  rwa [neg_neg] at h3

def finset_weighted_polynomial (s : Finset ℕ) : weighted_polynomial_submodule_of_lattice_pairs p m := ∑ l ∈ s, (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)

theorem finset_weight_apply_mem {s : Finset ℕ} {a : ℕ} (ha : a ∈ s) : (finset_weighted_polynomial s : weighted_polynomial_submodule_of_lattice_pairs p m) a = 1 := by
  unfold finset_weighted_polynomial
  rw [Finsupp.finset_sum_apply]
  simp [Finsupp.single_apply, ha]

theorem finset_vector_mem_bounds (s : Finset ℕ) : (finset_weighted_polynomial s : weighted_polynomial_submodule_of_lattice_pairs p m) ∈ weighted_bounds_of_set p m (s : Set ℕ) := by
  unfold finset_weighted_polynomial
  exact Submodule.sum_mem _ fun l hl => lie_equations_mem_weighted_bounds (Finset.mem_coe.2 hl)

theorem finset_vector_submodule_expr (s : Finset ℕ) (k : ℕ →₀ ℤ) : X.SubmoduleExpr k (map_aeval_eq_zero_of_ker_le (finset_weighted_polynomial s : weighted_polynomial_submodule_of_lattice_pairs p m)) := by
  have hB : (map_aeval_eq_zero_of_ker_le (finset_weighted_polynomial s : weighted_polynomial_submodule_of_lattice_pairs p m)).FG := Submodule.fg_span_singleton _
  have hle : map_aeval_eq_zero_of_ker_le (finset_weighted_polynomial s : weighted_polynomial_submodule_of_lattice_pairs p m) ≤ weighted_bounds_of_set p m (s : Set ℕ) :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (finset_vector_mem_bounds s)
  induction k using Finsupp.induction_linear with
  | zero =>
    exact EquivariantPrimeFamily.SubmoduleExpr.exists_homogeneous_substitution hB (c := 0) (le_trans hle (supported_submodule_mono fun l _ => by simp))
  | add f g hf hg =>
    have h := EquivariantPrimeFamily.SubmoduleExpr.add hf hg
    rwa [← Finsupp.coe_add] at h
  | single a c =>
    by_cases ha : a ∈ s
    · have h1 : X.SubmoduleExpr (Finsupp.single a (1 : ℤ)) (map_aeval_eq_zero_of_ker_le (finset_weighted_polynomial s : weighted_polynomial_submodule_of_lattice_pairs p m)) :=
        EquivariantPrimeFamily.SubmoduleExpr.submodule_expr_of_weighted_support hB (X.single_support_of_eval_eq_one (finset_weight_apply_mem ha))
      induction c using Int.induction_on with
      | zero => simpa using EquivariantPrimeFamily.SubmoduleExpr.exists_homogeneous_substitution hB (w := (0 : ℕ → ℤ)) (c := 0) (le_trans hle (supported_submodule_mono fun l _ => by simp))
      | succ n ih =>
        have h := EquivariantPrimeFamily.SubmoduleExpr.add ih h1
        rwa [← Finsupp.coe_add, ← Finsupp.single_add] at h
      | pred n ih =>
        have h := EquivariantPrimeFamily.SubmoduleExpr.add ih (submodule_expr_neg X h1)
        rwa [← Finsupp.coe_neg, ← Finsupp.coe_add, ← Finsupp.single_neg, ← Finsupp.single_add,
          ← sub_eq_add_neg] at h
    · refine EquivariantPrimeFamily.SubmoduleExpr.exists_homogeneous_substitution hB (c := 0) (le_trans hle (supported_submodule_mono fun l hl => ?_))
      have hla : l ≠ a := fun e => ha (e ▸ Finset.mem_coe.1 hl)
      simp [Finsupp.single_apply, Ne.symm hla]

def weighted_polynomial_endomorphism (v : weighted_polynomial_submodule_of_lattice_pairs p m) : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] weighted_polynomial_submodule_of_lattice_pairs p m :=
  Finsupp.linearCombination (ZMod (p ^ (m + 1))) fun l => Finsupp.single l (v l)

theorem endomorphism_support_vector (v : weighted_polynomial_submodule_of_lattice_pairs p m) : weighted_polynomial_endomorphism v (finset_weighted_polynomial v.support) = v := by
  unfold weighted_polynomial_endomorphism finset_weighted_polynomial
  rw [map_sum]
  simp only [Finsupp.linearCombination_single, one_smul]
  exact Finsupp.sum_single v

theorem endomorphism_preserves_weights (v : weighted_polynomial_submodule_of_lattice_pairs p m) (w : ℕ → ℤ) : MonodromySubspaceConditions (weighted_polynomial_endomorphism v) w w := by
  intro l
  unfold weighted_polynomial_endomorphism
  rw [Finsupp.linearCombination_single, one_smul]
  exact Finsupp.single_mem_supported _ _ (show l ∈ {l' | w l' = w l} from rfl)

theorem chart_weighted_support (v : weighted_polynomial_submodule_of_lattice_pairs p m) (k : ℕ →₀ ℤ) : X.weighted_support_condition k (map_aeval_eq_zero_of_ker_le v) := by
  have h := EquivariantPrimeFamily.SubmoduleExpr.map (finset_vector_submodule_expr X v.support k) (endomorphism_preserves_weights v k)
  rw [Submodule.map_span, Set.image_singleton, endomorphism_support_vector] at h
  exact EquivariantPrimeFamily.SubmoduleExpr.weighted_support_of_submodule_expr h

theorem box_gluing_coordinate (k : ℕ →₀ ℤ) (w : weighted_polynomial_submodule_of_lattice_pairs p m) (j : ℕ) : signed_level_condition (X.sq_box_card_le_pow k) p fun _ (_ : Unit) => X.ζ (homogeneous_gluing_base_change w j) := by
  have h := chart_weighted_support X ((p : ZMod (p ^ (m + 1))) ^ (m + 1 - j) • w) k
  unfold EquivariantPrimeFamily.weighted_support_condition at h
  unfold homogeneous_gluing_base_change
  exact h

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeFiberMeasure_1
