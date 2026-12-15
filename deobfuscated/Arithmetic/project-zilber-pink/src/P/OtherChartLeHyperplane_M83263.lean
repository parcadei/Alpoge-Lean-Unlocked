module

public import P.PolynomialExpressionBoundMapOfMonomial_M92575
public import P.AevalPreservesCongruence_M00706

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace Ari_102.Pri_101.PrimeIdealTheory_1
open Ari_102.PrimeLocalAnalysis

section Lattice
variable {α : Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α] {A A' : α} (c : IsCompl A A')
  (B : α)
include c

theorem adic_subobject_compatibility : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊔ A = B ⊔ A := by
  rw [sup_assoc, sup_eq_right.2 (inf_le_right : B ⊓ A ≤ A), inf_sup_assoc_of_le _ le_sup_right,
    c.symm.sup_eq_top, inf_top_eq]

theorem normalized_quadratic_identity : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊓ A = B ⊓ A := by
  rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right, inf_assoc, inf_comm A', c.inf_eq_bot,
    inf_bot_eq, sup_bot_eq]
end Lattice

variable {p m : ℕ} [Fact p.Prime] {N N' : WeightedIrreducibilityBounds p m} {a : ℕ}

theorem ideal_zmod_prime_pow_eq_span {n : ℕ} (I : Ideal (ZMod (p ^ n))) :
    ∃ i ≤ n, I = .span {(p : ZMod (p ^ n)) ^ i} := by
  let f := Int.castRingHom (ZMod (p ^ n))
  obtain ⟨d, hd⟩ := IsPrincipalIdealRing.principal (I.comap f)
  have h0 : f ((p : ℤ) ^ n) = 0 := by
    rw [map_pow, map_natCast, ← Nat.cast_pow, ZMod.natCast_self]
  have hmem : (p : ℤ) ^ n ∈ I.comap f := Ideal.mem_comap.2 (by rw [h0]; exact I.zero_mem)
  rw [hd, Ideal.submodule_span_eq, Ideal.mem_span_singleton] at hmem
  obtain ⟨i, hi, e⟩ := (Nat.dvd_prime_pow (Fact.out : p.Prime)).1
    (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.2 hmem)
  refine ⟨i, hi, ?_⟩
  rw [← Ideal.map_comap_of_surjective f ZMod.intCast_surjective I, hd, Ideal.submodule_span_eq,
    Ideal.span_singleton_eq_span_singleton.2 (Int.associated_natAbs d), e, Ideal.map_span,
    Set.image_singleton]
  simp [f]

theorem exists_chart_index {v : weighted_polynomial_submodule_of_lattice_pairs p m} (h : N ≤ map_aeval_eq_zero_of_ker_le v) : ∃ j ≤ m + 1, N = homogeneous_gluing_base_change v j := by
  let f := LinearMap.toSpanSingleton (ZMod (p ^ (m + 1))) (weighted_polynomial_submodule_of_lattice_pairs p m) v
  obtain ⟨i, hi, e⟩ := ideal_zmod_prime_pow_eq_span (N.comap f)
  refine ⟨m + 1 - i, Nat.sub_le _ _, ?_⟩
  rw [← Submodule.map_comap_eq_self (f := f)
    (h.trans (LinearMap.span_singleton_eq_range _ _ v).le), e, ← Ideal.submodule_span_eq, homogeneous_gluing_base_change,
    Nat.sub_sub_self hi, Submodule.map_span, Set.image_singleton]
  simp [f]

theorem gluing_le_chart (v : weighted_polynomial_submodule_of_lattice_pairs p m) (j : ℕ) : homogeneous_gluing_base_change v j ≤ map_aeval_eq_zero_of_ker_le v :=
  (Submodule.span_singleton_le_iff_mem _ _).2
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

theorem disjoint_base_change {g : fib_100 p m} {l : ℕ} (h : N ≤ hyp g l) (j : ℕ) :
    Disjoint N (homogeneous_gluing_base_change (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) j) :=
  (is_compl_span_hyperplane g l).symm.disjoint.mono h (gluing_le_chart _ j)

theorem other_chart_le_hyperplane (g : fib_100 p m) {l l' : ℕ} (h : l' ≠ l) : map_aeval_eq_zero_of_ker_le (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l') ≤ hyp g l :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.subset_span ⟨l', h, rfl⟩)

theorem linearized_chart_is_compl (a : ℕ) : IsCompl (map_aeval_eq_zero_of_ker_le (lie_preservation_equations a) : WeightedIrreducibilityBounds p m) (hyp 1 a) := is_compl_span_hyperplane 1 a

theorem projection_eq_sup_inf (B : WeightedIrreducibilityBounds p m) (a : ℕ) : B.map (proj_comp_smul_add a) = (B ⊔ map_aeval_eq_zero_of_ker_le (lie_preservation_equations a)) ⊓ hyp 1 a := by
  have hp (v : weighted_polynomial_submodule_of_lattice_pairs p m) : proj_comp_smul_add a v = v - v a • lie_preservation_equations a := by simp [proj_comp_smul_add]
  ext w
  simp only [Submodule.mem_map, Submodule.mem_inf, Submodule.mem_sup,
    Submodule.mem_span_singleton, mem_hyp_one_iff_1, hp]
  refine ⟨?_, fun ⟨⟨b, hb, _, ⟨c, e⟩, hw⟩, h0⟩ => ⟨b, hb, ?_⟩⟩
  · rintro ⟨b, hb, rfl⟩
    exact ⟨⟨b, hb, _, ⟨-b a, rfl⟩, by simp [sub_eq_add_neg]⟩, by simp⟩
  · subst e hw
    simp at h0
    simp [eq_neg_of_add_eq_zero_right h0, sub_eq_add_neg]

theorem integer_weight_single (h : N ≤ hyp 1 a) (h' : N' ≤ map_aeval_eq_zero_of_ker_le (lie_preservation_equations a)) (c : ℤ) :
    finsupp_integer_weight_compatibility (Finsupp.single a c) (N ⊔ N') := by
  refine le_antisymm (sup_le (fun v wed_100 => ?_) fun v wed_100 => ?_) (iSup_le fun _ => inf_le_left)
  · exact Submodule.mem_iSup_of_mem 0 ⟨Submodule.mem_sup_left wed_100, (Finsupp.mem_supported' _ _).2
      fun x hx => (Finsupp.single_apply_ne_zero.1 hx).1 ▸ mem_hyp_one_iff_1.1 (h wed_100)⟩
  · exact Submodule.mem_iSup_of_mem c ⟨Submodule.mem_sup_right wed_100,
      (Submodule.span_singleton_le_iff_mem _ _).2
        (Finsupp.single_mem_supported _ _ (by simp)) (h' wed_100)⟩

theorem fiber_irreducibility_pair {l : ℕ} (h : l ≠ a) :
    fiber_irreducibility_condition 1 a (map_aeval_eq_zero_of_ker_le (lie_preservation_equations l) : WeightedIrreducibilityBounds p m) ∧ fiber_irreducibility_condition 1 a (hyp 1 l : WeightedIrreducibilityBounds p m) :=
  ⟨.inl ⟨Submodule.fg_span_singleton _, other_chart_le_hyperplane 1 h⟩,
    .inr ⟨hyp_satisfies_condition 1 l, Submodule.subset_span ⟨a, h.symm, rfl⟩⟩⟩

end Ari_102.Pri_101.PrimeIdealTheory_1
