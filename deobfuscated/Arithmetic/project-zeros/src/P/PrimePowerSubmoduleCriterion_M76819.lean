module

public import P.LocalPrimeConditionOfGluing_M26387
public import P.DerivationEmbeddingInvariance_M21443
public import P.ExistsRootReflectionMatrix_M22305
public import P.ExistsFractionOfAdjoinEq_M60767

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

variable {p m : ℕ}

private lemma basis_mem_hyp_of_ne {k l : ℕ} (exists_compatible_local_transform : k ≠ l) : (lie_preservation_equations k : weighted_polynomial_submodule_of_lattice_pairs p m) ∈ hyp (1 : fib_100 p m) l :=
  Submodule.subset_span ⟨k, Set.mem_compl_singleton_iff.2 exists_compatible_local_transform, rfl⟩

private lemma apply_eq_zero_of_mem_hyp {l : ℕ} {x : weighted_polynomial_submodule_of_lattice_pairs p m} (hx : x ∈ hyp (1 : fib_100 p m) l) : x l = 0 := by
  have hle : hyp (1 : fib_100 p m) l ≤ LinearMap.ker (Finsupp.lapply l) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    have exists_compatible_local_transform : k ≠ l := Set.mem_compl_singleton_iff.1 hk
    simp [Ari_102.PrimeLocalAnalysis.exists_fraction_of_adjoin_eq, lie_preservation_equations, exists_compatible_local_transform]
  simpa using hle hx

private lemma coordinate_swap_single {s : fib_100 p m} {i : ℕ} (hs : is_coordinate_automorphism s i) (k : ℕ) (c : ZMod (p ^ (m + 1))) :
    s.1 (Finsupp.single k c) = Finsupp.single (Equiv.swap 0 i k) c := by
  have hk : (Finsupp.single k c : weighted_polynomial_submodule_of_lattice_pairs p m) = c • lie_preservation_equations k := by simp [lie_preservation_equations]
  rw [hk, map_smul, hs k]
  simp [lie_preservation_equations]

private lemma coordinate_swap_eq_self_of_zero {s : fib_100 p m} {i : ℕ} (hs : is_coordinate_automorphism s i) {x : weighted_polynomial_submodule_of_lattice_pairs p m} (h0 : x 0 = 0)
    (hi : x i = 0) : s.1 x = x := by
  conv_lhs => rw [← Finsupp.sum_single x]
  rw [Finsupp.sum, map_sum]
  conv_rhs => rw [← Finsupp.sum_single x]
  refine Finset.sum_congr rfl fun k hk => ?_
  have matrix_comparison_of_local_data : k ≠ 0 := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) h0
  have hki : k ≠ i := by rintro rfl; exact (Finsupp.mem_support_iff.1 hk) hi
  rw [coordinate_swap_single hs, Equiv.swap_apply_of_ne_of_ne matrix_comparison_of_local_data hki]

private lemma coordinate_swap_commutes_of_fixed {g s : fib_100 p m} {i : ℕ} (hs : is_coordinate_automorphism s i) (hg0 : g.1 (lie_preservation_equations 0) = lie_preservation_equations 0)
    (hgi : g.1 (lie_preservation_equations i) = lie_preservation_equations i) (log_height_linear_family : aeval_preserves_congruence g (hyp 1 0) = hyp 1 0) (hhi : aeval_preserves_congruence g (hyp 1 i) = hyp 1 i) (k : ℕ) :
    s.1 (g.1 (lie_preservation_equations k)) = g.1 (s.1 (lie_preservation_equations k)) := by
  by_cases matrix_comparison_of_local_data : k = 0
  · subst matrix_comparison_of_local_data
    rw [hg0, hs 0, Equiv.swap_apply_left, hgi]
  by_cases hki : k = i
  · subst hki
    rw [hgi, hs k, Equiv.swap_apply_right, hg0]
  have h_mem_2540 : g.1 (lie_preservation_equations k) ∈ hyp (1 : fib_100 p m) 0 := by
    rw [← log_height_linear_family]; exact Submodule.mem_map_of_mem (basis_mem_hyp_of_ne matrix_comparison_of_local_data)
  have h_mem_906 : g.1 (lie_preservation_equations k) ∈ hyp (1 : fib_100 p m) i := by
    rw [← hhi]; exact Submodule.mem_map_of_mem (basis_mem_hyp_of_ne hki)
  rw [coordinate_swap_eq_self_of_zero hs (apply_eq_zero_of_mem_hyp h_mem_2540) (apply_eq_zero_of_mem_hyp h_mem_906), hs k,
    Equiv.swap_apply_of_ne_of_ne matrix_comparison_of_local_data hki]

theorem prime_power_submodule_criterion : prime_set_bound := by
  intro p _ m g s i hs hg0 hgi log_height_linear_family hhi
  refine Subtype.ext (LinearEquiv.toLinearMap_injective (Finsupp.lhom_ext fun k c => ?_))
  have hk : (Finsupp.single k c : weighted_polynomial_submodule_of_lattice_pairs p m) = c • lie_preservation_equations k := by simp [lie_preservation_equations]
  simp only [Subgroup.coe_mul, LinearEquiv.coe_toLinearMap, LinearEquiv.mul_apply, hk, map_smul]
  rw [coordinate_swap_commutes_of_fixed hs hg0 hgi log_height_linear_family hhi k]

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
