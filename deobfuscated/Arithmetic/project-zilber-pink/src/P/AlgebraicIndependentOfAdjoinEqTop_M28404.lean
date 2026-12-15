module

public import P.WeightedIrreducibilityBounds_M30832

@[expose] public section

open Filter
noncomputable section
namespace Ari_102.Pri_101.FinitelySupportedSubmodules
open Ari_102.PrimeLocalAnalysis
variable {p m : ℕ}

abbrev co (p m : ℕ) (s : Set ℕ) : WeightedIrreducibilityBounds p m := Finsupp.supported _ _ s

theorem unit_hyperplane_support (a : ℕ) : hyp (1 : fib_100 p m) a = co p m {a}ᶜ := by
  rw [co, Finsupp.supported_eq_span_single]; rfl

theorem span_equation_eq_singleton_space (a : ℕ) : Submodule.span _ {(lie_preservation_equations a : weighted_polynomial_submodule_of_lattice_pairs p m)} = co p m {a} := by
  rw [co, Finsupp.supported_eq_span_single, Set.image_singleton]

theorem mem_hyp_one_iff {a : ℕ} {v : weighted_polynomial_submodule_of_lattice_pairs p m} : v ∈ hyp (1 : fib_100 p m) a ↔ v a = 0 := by
  simp [unit_hyperplane_support, Finsupp.mem_supported']

theorem co_submodule_fg (s : Finset ℕ) : (co p m s).FG := by
  rw [co, Finsupp.supported_eq_span_single]
  exact Submodule.fg_span (s.finite_toSet.image _)

theorem finite_index_stabilizer_of_cofinite {s : Set ℕ} (hs : sᶜ.Finite) : FiniteIndexStabilizerSubgroup (co p m s) := by
  rw [FiniteIndexStabilizerSubgroup, ← Nat.cofinite_eq_atTop]
  exact mem_of_superset hs.compl_mem_cofinite fun l hl =>
    show lie_preservation_equations l ∈ co p m s from Finsupp.single_mem_supported _ _ (by simpa using hl)

theorem is_compl_co (s : Set ℕ) : IsCompl (co p m s) (co p m sᶜ) :=
  ⟨Finsupp.disjoint_supported_supported disjoint_compl_right, codisjoint_iff.2 (by
    rw [co, co, ← Finsupp.supported_union, Set.union_compl_self, Finsupp.supported_univ])⟩

theorem prime_local_span_condition {a : ℕ} {v : weighted_polynomial_submodule_of_lattice_pairs p m} (h : v a = 1) :
    IsCompl (Submodule.span _ {v}) (hyp (1 : fib_100 p m) a) := by
  refine ⟨Submodule.disjoint_def.2 fun w hw hw' => ?_,
    codisjoint_iff.2 (eq_top_iff.2 fun w _ => ?_)⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    simp [(by simpa [h] using mem_hyp_one_iff.1 hw' : c = 0)]
  · exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton.2 ⟨w a, rfl⟩, _,
      mem_hyp_one_iff.2 (by simp [h]), add_sub_cancel _ w⟩

theorem hyp_stabilizer_finite_index (a : ℕ) : FiniteIndexStabilizerSubgroup (hyp (1 : fib_100 p m) a) :=
  unit_hyperplane_support a ▸ finite_index_stabilizer_of_cofinite (by simp)

def algebraic_independent_of_adjoin_eq_top (k : ℕ →₀ ℤ) (c : ℤ) : ℕ →₀ ℤ :=
  k.mapRange (fun z => if z = c ∧ z ≠ 0 then 1 else 0) (by simp)

theorem eq_zero_of_independent_aeval (k : ℕ →₀ ℤ) : algebraic_independent_of_adjoin_eq_top k 0 = 0 := by
  ext; simp [algebraic_independent_of_adjoin_eq_top]

theorem level_indicator_apply (k : ℕ →₀ ℤ) {c : ℤ} (hc : c ≠ 0) (l : ℕ) :
    algebraic_independent_of_adjoin_eq_top k c l = if k l = c then 1 else 0 := by
  by_cases h : k l = c <;> simp [algebraic_independent_of_adjoin_eq_top, h, hc]

theorem sum_indicator_unique (k : ℕ →₀ ℤ) {s : Finset ℤ} (hs : k.frange ⊆ s) : ∑ c ∈ s, c • algebraic_independent_of_adjoin_eq_top k c = k := by
  ext l
  rw [Finsupp.finset_sum_apply]
  by_cases h0 : k l = 0
  · exact (Finset.sum_eq_zero fun c _ => by simp [algebraic_independent_of_adjoin_eq_top, h0]).trans h0.symm
  · rw [Finset.sum_eq_single_of_mem (k l) (hs (Finsupp.mem_frange.2 ⟨h0, l, rfl⟩))
      fun c _ hc => by simp [algebraic_independent_of_adjoin_eq_top, Ne.symm hc]]
    simp [algebraic_independent_of_adjoin_eq_top, h0]

theorem coeff_ne_zero_of_det_transform (k : ℕ →₀ ℤ) (c : ℤ) :
    co p m {l | k l = c}ᶜ = ⨆ c' : {c' // c' ≠ c}, co p m {l | k l = c'} := by
  rw [← Finsupp.supported_iUnion]; congr; ext; simp

theorem submodule_split_level_compl {k : ℕ →₀ ℤ} {N : WeightedIrreducibilityBounds p m} (e : N = ⨆ c, N ⊓ co p m {l | k l = c}) (c : ℤ) :
    N = N ⊓ co p m {l | k l = c} ⊔ N ⊓ co p m {l | k l = c}ᶜ := by
  refine le_antisymm ?_ (sup_le inf_le_left inf_le_left)
  conv_lhs => rw [e]
  refine iSup_le fun c' => ?_
  rcases eq_or_ne c' c with rfl | h
  · exact le_sup_left
  · exact le_sup_of_le_right (inf_le_inf_left _
      (Finsupp.supported_mono fun _ hl => Eq.trans_ne hl h))

end Ari_102.Pri_101.FinitelySupportedSubmodules
