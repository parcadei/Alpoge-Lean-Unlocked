module

public import P.AdjointRelationOfTraceSqEq_M12741
public import P.AlgebraicIndependentOfAdjoinEqTop_M28404
import P.BoxZeroEqTop_M91774

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition.PrimePowerMeasureBounds
open MetricCone Ari_102.PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime]

abbrev residue_weight_bounds (p m : ℕ) : WeightedIrreducibilityBounds p m := homogeneous_gluing_base_change (lie_preservation_equations 0) m ⊔ homogeneous_gluing_base_change (lie_preservation_equations 1) 1

theorem prime_submodule_fg : (residue_weight_bounds p m).FG := (homogeneous_base_change_fg _ _).sup (homogeneous_base_change_fg _ _)

omit [Fact p.Prime] in
theorem gluing_le_span_singleton (a : weighted_polynomial_submodule_of_lattice_pairs p m) (i : ℕ) : homogeneous_gluing_base_change a i ≤ .span _ {a} :=
  Submodule.span_singleton_smul_le _ _ _

omit [Fact p.Prime] in
theorem basis_weight_le_of_ne {a b : ℕ} (h : a ≠ b) (i : ℕ) : homogeneous_gluing_base_change (lie_preservation_equations a : weighted_polynomial_submodule_of_lattice_pairs p m) i ≤ hyp 1 b :=
  (gluing_le_span_singleton _ i).trans <| Submodule.span_le.2 <| Set.singleton_subset_iff.2 <|
    FinitelySupportedSubmodules.mem_hyp_one_iff.2 (Finsupp.single_eq_of_ne' h)

theorem disjoint_base_change (i i' : ℕ) : Disjoint (homogeneous_gluing_base_change (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m) i) (homogeneous_gluing_base_change (lie_preservation_equations 1) i') :=
  (is_compl_span_hyperplane 1 0).disjoint.mono (gluing_le_span_singleton _ i) (basis_weight_le_of_ne one_ne_zero i')

theorem residue_filtration_sup :
    homogeneous_gluing_base_change (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m) (m + 1) ⊔ homogeneous_gluing_base_change (lie_preservation_equations 0 + (p ^ m : ZMod (p ^ (m + 1))) • lie_preservation_equations 1) (m + 1) =
    residue_weight_bounds p m ⊔ homogeneous_gluing_base_change (lie_preservation_equations 0) (m + 1) := by
  rw [residue_weight_bounds, sup_right_comm, sup_eq_right.2 (base_change_mono _ m.le_succ), gluing_at_succ, gluing_at_succ, homogeneous_gluing_base_change,
    Nat.add_sub_cancel]
  refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_) <;>
    refine (Submodule.span_singleton_le_iff_mem _ _).2 ?_
  · exact add_mem (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  · exact Submodule.mem_sup.2 ⟨_, neg_mem (Submodule.mem_span_singleton_self _), _,
      Submodule.mem_span_singleton_self _, neg_add_cancel_left _ _⟩

theorem residue_filtration_inf :
    homogeneous_gluing_base_change (lie_preservation_equations 0 : weighted_polynomial_submodule_of_lattice_pairs p m) (m + 1) ⊓ homogeneous_gluing_base_change (lie_preservation_equations 0 + (p ^ m : ZMod (p ^ (m + 1))) • lie_preservation_equations 1) (m + 1) =
    residue_weight_bounds p m ⊓ homogeneous_gluing_base_change (lie_preservation_equations 0) (m + 1) := by
  have e : (p : ZMod (p ^ (m + 1))) • (lie_preservation_equations 0 + (p : ZMod (p ^ (m + 1))) ^ m • lie_preservation_equations 1 : weighted_polynomial_submodule_of_lattice_pairs p m) =
      (p : ZMod (p ^ (m + 1))) • lie_preservation_equations 0 := by
    rw [smul_add, smul_smul, ← pow_succ', PrimeResidue_1.generator_pow_prime_pow_eq_zero le_rfl, zero_smul, add_zero]
  rw [residue_weight_bounds, sup_inf_assoc_of_le _ (base_change_mono _ m.le_succ), (disjoint_base_change _ _).symm.eq_bot, sup_bot_eq,
    gluing_at_succ, gluing_at_succ, homogeneous_gluing_base_change, Nat.add_sub_cancel_left, pow_one]
  refine le_antisymm (fun v ⟨h0, h1⟩ => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2
    ⟨Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), by
      rw [← e]; exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)⟩)
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h1
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h0
  have h1 := congrArg (· 1) hb
  simp at h1
  obtain ⟨c, rfl⟩ := (PrimeResidue_1.prime_pow_dvd_mul_iff le_rfl m a).1
    (PrimeResidue_1.prime_pow_dvd_iff_zero.2 (by simpa [mul_comm] using h1.symm))
  rw [Nat.add_sub_cancel_left, pow_one, mul_comm, mul_smul, e]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

variable {M : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} {ζ : WeightedIrreducibilityBounds p m → M.F} (h : NormalizedWeightHypotheses m κ ζ)
include h

theorem residue_weight_fixed : ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) m) ⊞₂ ζ (homogeneous_gluing_base_change (lie_preservation_equations 1) 1) = ζ (residue_weight_bounds p m) :=
  h.zeta_join_of_disjoint (.inl (homogeneous_base_change_fg _ _)) (.inl (homogeneous_base_change_fg _ _)) (disjoint_base_change _ _)

theorem residue_weight_sup_formula :
    ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) (m + 1)) ⊞₂ ζ (homogeneous_gluing_base_change (lie_preservation_equations 0 + (p ^ m : ZMod (p ^ (m + 1))) • lie_preservation_equations 1) (m + 1)) =
    ζ (residue_weight_bounds p m) ⊞₂ ζ (homogeneous_gluing_base_change (lie_preservation_equations 0) (m + 1)) := by
  rw [h.mod _ _ (.inl (homogeneous_base_change_fg _ _)) (.inl (homogeneous_base_change_fg _ _)), residue_filtration_sup, residue_filtration_inf,
    ← h.mod _ _ (.inl prime_submodule_fg) (.inl (homogeneous_base_change_fg _ _))]

theorem residue_weight_hyp_comparison {l : ℕ} (hl : l = 0 ∨ l = 1) :
    Mri_100.weighted_witt_matrix_condition (ζ (homogeneous_gluing_base_change (lie_preservation_equations l) (m + 1))) (ζ (hyp 1 l)) (ζ (residue_weight_bounds p m)) := by
  refine h.the_104 (homogeneous_base_change_fg _ _) (hyp_satisfies_condition 1 l) (by rw [gluing_at_succ]; exact is_compl_span_hyperplane 1 l) (.inl prime_submodule_fg)
    (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  rcases hl with rfl | rfl
  · exact sup_le_sup (le_inf le_sup_left (base_change_mono _ m.le_succ))
      (le_inf le_sup_right (basis_weight_le_of_ne one_ne_zero 1))
  · rw [sup_comm (residue_weight_bounds p m ⊓ _)]
    exact sup_le_sup (le_inf le_sup_left (basis_weight_le_of_ne zero_ne_one m))
      (le_inf le_sup_right (base_change_mono _ (by omega)))

end Ari_102.Pri_101.prime_power_bound_condition.PrimePowerMeasureBounds
