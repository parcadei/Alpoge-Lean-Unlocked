module

public import P.PolynomialExpressionBoundMapOfMonomial_M92575
public import P.AevalPreservesCongruence_M00706

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace Ari_102.Pri_101.PrimeIdealTheory_1
open Ari_102.PrimeLocalAnalysis

section Lattice
variable {α : Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α] {A A' : α} (c : IsCompl A A') (B : α)
include c

theorem adic_subobject_compatibility : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊔ A = B ⊔ A := by
  rw [sup_assoc, sup_eq_right.2 (inf_le_right : B ⊓ A ≤ A), inf_sup_assoc_of_le _ le_sup_right,
    c.symm.sup_eq_top, inf_top_eq]

theorem normalized_quadratic_identity : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊓ A = B ⊓ A := by
  rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right, inf_assoc, c.symm.inf_eq_bot, inf_bot_eq, sup_bot_eq]
end Lattice

variable {p m : ℕ} [Fact p.Prime] {N N' : WeightedIrreducibilityBounds p m} {a : ℕ}

theorem ideal_zmod_prime_pow_eq_span {n : ℕ} (I : Ideal (ZMod (p ^ n))) : ∃ i ≤ n, I = .span {(p : ZMod (p ^ n)) ^ i} := by
  have exists_theta_mem_mul_with_smul_identity : Function.Surjective (Int.castRingHom (ZMod (p ^ n))) := ZMod.ringHom_surjective _
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (I.comap (Int.castRingHom (ZMod (p ^ n))))).principal
  have dvd : d ∣ (p : ℤ) ^ n := by
    rw [← Ideal.mem_span_singleton, ← Ideal.submodule_span_eq, ← hd, Ideal.mem_comap, ← Nat.cast_pow, map_natCast,
      ZMod.natCast_self]
    exact I.zero_mem
  obtain ⟨i, hi, assoc⟩ := (dvd_prime_pow (Nat.prime_iff_prime_int.1 Fact.out) n).1 dvd
  refine ⟨i, hi, ?_⟩
  rw [← I.map_comap_of_surjective _ exists_theta_mem_mul_with_smul_identity, hd, Ideal.submodule_span_eq, Ideal.span_singleton_eq_span_singleton.2 assoc,
    Ideal.map_span, Set.image_singleton, map_pow, map_natCast]

theorem exists_chart_index {v : weighted_polynomial_submodule_of_lattice_pairs p m} (h : N ≤ map_aeval_eq_zero_of_ker_le v) : ∃ j ≤ m + 1, N = homogeneous_gluing_base_change v j := by
  obtain ⟨i, hi, e⟩ := ideal_zmod_prime_pow_eq_span (N.comap (LinearMap.toSpanSingleton _ _ v))
  refine ⟨m + 1 - i, Nat.sub_le _ _, ?_⟩
  rw [← Submodule.map_comap_eq_self (h.trans (LinearMap.span_singleton_eq_range _ _ v).le), e, homogeneous_gluing_base_change,
    Nat.sub_sub_self hi, ← Ideal.submodule_span_eq, Submodule.map_span, Set.image_singleton]
  rfl

theorem gluing_le_chart (v : weighted_polynomial_submodule_of_lattice_pairs p m) (j : ℕ) : homogeneous_gluing_base_change v j ≤ map_aeval_eq_zero_of_ker_le v :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))

theorem disjoint_base_change {g : fib_100 p m} {l : ℕ} (h : N ≤ hyp g l) (j : ℕ) : Disjoint N (homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) j) :=
  (is_compl_span_hyperplane g l).disjoint.symm.mono h (gluing_le_chart _ j)

theorem other_chart_le_hyperplane (g : fib_100 p m) {l l' : ℕ} (h : l' ≠ l) : map_aeval_eq_zero_of_ker_le (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l') ≤ hyp g l :=
  Submodule.span_mono (Set.singleton_subset_iff.2 ⟨l', h, rfl⟩)

theorem linearized_chart_is_compl (a : ℕ) : IsCompl (map_aeval_eq_zero_of_ker_le (lie_preservation_equations a) : WeightedIrreducibilityBounds p m) (hyp 1 a) := is_compl_span_hyperplane 1 a

theorem projection_eq_sup_inf (B : WeightedIrreducibilityBounds p m) (a : ℕ) : B.map (proj_comp_smul_add a) = (B ⊔ map_aeval_eq_zero_of_ker_le (lie_preservation_equations a)) ⊓ hyp 1 a := by
  have h_loc_3897 : ∀ v : weighted_polynomial_submodule_of_lattice_pairs p m, proj_comp_smul_add a v = v - v a • lie_preservation_equations a := fun v => by simp [proj_comp_smul_add]
  have line : ∀ r : ZMod (p ^ (m + 1)), r • lie_preservation_equations a ∈ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations a) : WeightedIrreducibilityBounds p m) :=
    fun r => Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
  ext w
  rw [Submodule.mem_map, Submodule.mem_inf, mem_hyp_one_iff_1]
  constructor
  · rintro ⟨v, wed_100, rfl⟩
    rw [h_loc_3897]
    exact ⟨Submodule.sub_mem _ (Submodule.mem_sup_left wed_100) (Submodule.mem_sup_right (line _)), by simp⟩
  · rintro ⟨hw, h0⟩
    obtain ⟨v, wed_100, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hr : r = -v a := eq_neg_of_add_eq_zero_right (by simpa using h0)
    exact ⟨v, wed_100, by rw [h_loc_3897, hr, neg_smul, sub_eq_add_neg]⟩

theorem integer_weight_single (h : N ≤ hyp 1 a) (h' : N' ≤ map_aeval_eq_zero_of_ker_le (lie_preservation_equations a)) (c : ℤ) : finsupp_integer_weight_compatibility (Finsupp.single a c) (N ⊔ N') := by
  refine le_antisymm (sup_le ?_ ?_) (iSup_le fun _ => inf_le_left)
  · refine le_iSup_of_le 0 (le_inf le_sup_left fun v wed_100 => ?_)
    refine (Finsupp.mem_supported' _ _).2 fun l hl => ?_
    obtain rfl : l = a := by_contra fun ne => hl (Finsupp.single_eq_of_ne ne)
    exact mem_hyp_one_iff_1.1 (h wed_100)
  · refine le_iSup_of_le c (le_inf le_sup_right (h'.trans ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)))
    exact Finsupp.single_mem_supported _ _ Finsupp.single_eq_same

theorem fiber_irreducibility_pair {l : ℕ} (h : l ≠ a) : fiber_irreducibility_condition 1 a (map_aeval_eq_zero_of_ker_le (lie_preservation_equations l) : WeightedIrreducibilityBounds p m) ∧ fiber_irreducibility_condition 1 a (hyp 1 l : WeightedIrreducibilityBounds p m) :=
  ⟨.inl ⟨Submodule.fg_span_singleton _, other_chart_le_hyperplane 1 h⟩, .inr ⟨hyp_satisfies_condition 1 l, Submodule.subset_span ⟨a, h.symm, rfl⟩⟩⟩

end Ari_102.Pri_101.PrimeIdealTheory_1
