module

public import P.ModularMatrixBound_M34014
public import P.IsIntegralOfPrimeLocalTests_M27881
public import P.PartialAddInterchange_M65867
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305
public import P.AevalPreservesCongruence_M00706
public import P.DisjointAverageNormDistBounds_M28661

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
open ExtendedRiemannHypothesis_1.PrimeReduction_3 Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace residue_matrix_condition_1

variable {p : ℕ} [Fact p.Prime]

theorem reindex_mul {Γ : Type} (a b : configuration_permutation_subgroup) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex (a * b) Z = prime_power_lift_condition_reindex a (prime_power_lift_condition_reindex b Z) :=
  rfl

theorem one_fiber_action {m : ℕ} (v : prime_residue_space_3 p) : fiber_action (1 : fib_100 p m) v = v := by
  have one : (((1 : ZMod (p ^ (m + 1))).val : ℕ) : witt_vector_ring p) = 1 := by
    have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (by omega) (Fact.out : p.Prime).one_lt⟩
    rw [ZMod.val_one, Nat.cast_one]
  unfold fiber_action
  conv_rhs => rw [← Finsupp.sum_single v]
  refine Finsupp.sum_congr fun l _ => ?_
  ext k
  simp [assemble_polynomial_family, lie_preservation_equations, Finsupp.single_apply, -ZMod.natCast_val, one]

theorem witt_invariant_zero {A : Type} [Fintype A] (r : A → witt_vector_ring p) : witt_family_invariant r 0 = 0 := by
  simp [witt_family_invariant, Finsupp.finsetSum_apply, split_two_indices]

theorem eval_single_basis {A : Type} [Fintype A] (r : A → witt_vector_ring p) (k : A) : witt_family_invariant r (split_two_indices A k) = r k := by
  simp only [witt_family_invariant, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single k (fun b _ hb => ite_eq_right ((split_two_indices A).injective.ne hb)) (by simp), ite_eq_left rfl]

theorem exists_split_of_witt_invariant_ne_zero {A : Type} [Fintype A] (r : A → witt_vector_ring p) (l : ℕ) (h : witt_family_invariant r l ≠ 0) :
    ∃ k, split_two_indices A k = l := by
  by_contra hl
  push Not at hl
  apply h
  simp [witt_family_invariant, Finsupp.finsetSum_apply, hl]

theorem admissible_residue_of_row {A σ : Type} [Fintype A] {w : Matrix σ A (witt_vector_ring p)} (hw : IntegralDifferentialBasis w) (α : σ) :
    (witt_family_invariant (w α)).admissible_residue := by
  have eva_108 : (fun l => (w α l).coeff 0) ≠ 0 := hw.ne_zero α
  obtain ⟨l, hl⟩ : ∃ l, (w α l).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact eva_108 (funext h)
  exact ⟨split_two_indices A l, by rw [eval_single_basis]; exact WittVector.isUnit_of_coeff_zero_ne_zero _ hl⟩

end residue_matrix_condition_1

open residue_matrix_condition_1 in
theorem residue_matrix_condition_holds_6 : residue_matrix_condition_1 := by
  intro hC hM p _ _ W _ D S U lam m hU hUI h_loc_2816 R A σ _ _ _ Z w a g int_109 hw
  have hZ' : siegel_uniformization_1 (fun ω α => prime_power_lift_condition_reindex g (fun ω α => Z α ω) ω α) := int_109.prime_power_lift_condition_reindex g
  have line : ∀ α (j : Fin (m + 1)), (g * equivariant_action_of_compatibility m Z) • induced_element_map R.hφ (R.Λ.line (witt_family_invariant (w α)) ((j : ℕ) + 1)) =
      equivariant_action_of_compatibility m (fun α => prime_power_lift_condition_reindex g (Z α)) • induced_element_map R.hφ (R.Λ.line (witt_family_invariant (w α)) ((j : ℕ) + 1)) := by
    intro α j
    have key := hM p W D S U lam m hU hUI h_loc_2816 R (equivariant_action_of_compatibility m fun α => prime_power_lift_condition_reindex g (Z α)) (g * equivariant_action_of_compatibility m Z) 1 (witt_family_invariant (w α))
      ((j : ℕ) + 1) (witt_invariant_zero _) (admissible_residue_of_row hw α) (by omega) rfl (one_action_eq _) (by
        intro l hl
        obtain ⟨k, rfl⟩ := exists_split_of_witt_invariant_ne_zero _ l hl
        rw [reindex_mul, hC p m Z int_109 k]
        exact (hC p m (fun α => prime_power_lift_condition_reindex g (Z α)) hZ' k).symm)
    rwa [one_fiber_action] at key
  unfold theta_residue_matrix
  rw [smul_smul, PrimeLocalAnalysis.smul_finset_sum_character_1, PrimeLocalAnalysis.smul_finset_sum_character_1]
  congr 1
  funext α
  rw [PrimeLocalAnalysis.smul_finset_sum_character_1, PrimeLocalAnalysis.smul_finset_sum_character_1]
  congr 1
  funext j
  rw [smul_comm (g * equivariant_action_of_compatibility m Z), smul_comm (equivariant_action_of_compatibility m _), line α j]

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
