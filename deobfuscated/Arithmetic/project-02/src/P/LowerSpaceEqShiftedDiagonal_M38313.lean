module
public import P.ExistsValuationComparisonFamily_M93186

@[expose] public section
open scoped BigOperators
noncomputable section
namespace Ari_102.Pri_101.ResidueSubspaces
open PrimeLocalAnalysis
variable {p m : ℕ} {ι : ℕ ↪ ℕ} {g : fib_100 p m} {d : ℕ} {a : weighted_polynomial_submodule_of_lattice_pairs p m}

theorem cone_condition_of_power_sum : a ∈ low p m d ↔ ∀ l, d ≤ l → a l = 0 := by
  simp only [low, Finsupp.mem_supported', Set.mem_Iio, not_lt]

theorem low_eq_sum_coordinates (h : a ∈ low p m d) : a = ∑ l : Fin d, a l • lie_preservation_equations l := by
  ext k
  rw [Finsupp.finsetSum_apply]
  by_cases hk : k < d
  · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun l _ e => by simp [Fin.val_ne_of_ne e]) (by simp)]
    simp
  · rw [cone_condition_of_power_sum.1 h k (not_lt.1 hk)]
    exact (Finset.sum_eq_zero fun l _ => by simp [(l.2.trans_le (not_lt.1 hk)).ne]).symm

theorem valuation_comparison_product (h : g.1.symm a ∈ low p m d) :
    exists_valuation_comparison_family ι a = fun ω => ∑ l : Fin d, g.1.symm a l * exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) ω := by
  have sum : ∀ (s : Finset (Fin d)) (b : Fin d → weighted_polynomial_submodule_of_lattice_pairs p m), exists_valuation_comparison_family ι (∑ l ∈ s, b l) = fun ω => ∑ l ∈ s, exists_valuation_comparison_family ι (b l) ω := by
    intro s b
    induction s using Finset.induction_on with
    | empty => exact funext fun ω => by simp [gram_form_eq_quadratic_of_sum]
    | insert l s hl ih => simp only [Finset.sum_insert hl, form_add_period, ih]
  have coords : a = ∑ l : Fin d, g.1.symm a l • PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l := by
    conv_lhs => rw [← g.1.apply_symm_apply a, low_eq_sum_coordinates h]
    simp only [map_sum, map_smul]
  conv_lhs => rw [coords, sum]
  simp only [gram_form_smul]

theorem action_mem_low (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) (h : a ∈ low p m d) : g.1 a ∈ low p m d := by
  rw [low_eq_sum_coordinates h, map_sum]
  refine Submodule.sum_mem _ fun l _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ fun k hk => Finset.mem_range.1 (hg.2 l l.2 hk)

variable [Fact p.Prime]

theorem lower_space_eq_shifted_diagonal (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) (hg' : finitary_linear_group.GeneratedFunctionAlgebra g⁻¹ d) : low p m d = exists_rational_shift_diagonal g fun _ : Fin d => m + 1 := by
  ext a
  rw [mem_box_iff_1 fun _ => le_rfl, ← cone_condition_of_power_sum]
  simp only [Nat.sub_self, pow_zero, one_dvd, implies_true, true_and]
  exact ⟨action_mem_low hg', fun h => g.1.apply_symm_apply a ▸ action_mem_low hg h⟩

theorem valuation_comparison_of_generated_algebra (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) (hg' : finitary_linear_group.GeneratedFunctionAlgebra g⁻¹ d) :
    observable_relation (fin_110 (prime_measure_indices (p ^ (m + 1)) ι d)) (fun ω (l : Fin d) => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) ω) ∧
    observable_relation (fun ω (l : Fin d) => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) ω) (fin_110 (prime_measure_indices (p ^ (m + 1)) ι d)) := by
  have two : 2 ≤ p ^ (m + 1) := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow m.succ_ne_zero p)
  have one : ∀ l : Fin d, (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m) ∈ low p m d := fun l =>
    cone_condition_of_power_sum.2 fun k hk => by simp [(l.2.trans_le hk).ne]
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => funext fun l => ?_⟩
  · refine (Setoid.ext_iff.1 (weighted_indices_spec ι two d) ω ω').1 (funext fun l => ?_)
    beta_reduce
    rw [← gram_single_eq, show gram_form_eq_quadratic_of_sum _ ι (Finsupp.single (l : ℕ) 1) = _ from valuation_comparison_product (action_mem_low hg' (one l))]
    exact Finset.sum_congr rfl fun k _ => congrArg _ (congrFun e k)
  · exact depends_on_of_support_subset_range ι (hg.2 l l.2) fun n hn => congrFun e ⟨n, hn⟩

theorem exists_bounded_diagonal_shift {N : WeightedIrreducibilityBounds p m} (h : N.FG) :
    ∃ (g : fib_100 p m) (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ N = exists_rational_shift_diagonal g j :=
  let ⟨d, hd⟩ := fg_iff_le_low.1 h
  let ⟨g, j, _, _, hj, e⟩ := exists_weighted_local_family hd
  ⟨g, d, j, hj, e⟩

end Ari_102.Pri_101.ResidueSubspaces
