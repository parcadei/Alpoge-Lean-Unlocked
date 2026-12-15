module
public import P.ExistsValuationComparisonFamily_M93186

@[expose] public section
open scoped BigOperators
noncomputable section
namespace Ari_102.Pri_101.ResidueSubspaces
open PrimeLocalAnalysis
variable {p m : ℕ} {ι : ℕ ↪ ℕ} {g : fib_100 p m} {d : ℕ} {a : weighted_polynomial_submodule_of_lattice_pairs p m}

private def witt_polynomial_eval_hom (ι : ℕ ↪ ℕ) (ω : characteristic_locus) : weighted_polynomial_submodule_of_lattice_pairs p m →ₗ[ZMod (p ^ (m + 1))] ZMod (p ^ (m + 1)) where
  toFun a := exists_valuation_comparison_family ι a ω
  map_add' a b := congrFun (form_add_period ι a b) ω
  map_smul' c a := congrFun (gram_form_smul ι c a) ω

theorem cone_condition_of_power_sum : a ∈ low p m d ↔ ∀ l, d ≤ l → a l = 0 := by
  simp only [low, Finsupp.mem_supported', Set.mem_Iio, not_lt]

theorem low_eq_sum_coordinates (h : a ∈ low p m d) : a = ∑ l : Fin d, a l • lie_preservation_equations l := by
  ext k
  rw [Finsupp.finsetSum_apply]
  simp only [lie_preservation_equations, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun l => if l = k then a l else 0), Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · exact cone_condition_of_power_sum.1 h k (by simpa using hk)

private theorem generator_mem_low (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) (l : Fin d) : PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l ∈ low p m d :=
  cone_condition_of_power_sum.2 fun k hk => Finsupp.notMem_support_iff.1 fun hm => by
    have := Finset.mem_range.1 (hg.2 l l.2 hm)
    omega

theorem valuation_comparison_product (h : g.1.symm a ∈ low p m d) :
    exists_valuation_comparison_family ι a = fun ω => ∑ l : Fin d, g.1.symm a l * exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) ω := by
  funext ω
  change witt_polynomial_eval_hom ι ω a = _
  conv_lhs => rw [← g.1.apply_symm_apply a, low_eq_sum_coordinates h]
  simp only [map_sum, map_smul, smul_eq_mul]
  rfl

theorem action_mem_low (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) (h : a ∈ low p m d) : g.1 a ∈ low p m d := by
  rw [low_eq_sum_coordinates h, map_sum]
  exact Submodule.sum_mem _ fun l _ => by
    rw [map_smul]
    exact Submodule.smul_mem _ _ (generator_mem_low hg l)

variable [Fact p.Prime]

theorem lower_space_eq_shifted_diagonal (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) (hg' : finitary_linear_group.GeneratedFunctionAlgebra g⁻¹ d) :
    low p m d = exists_rational_shift_diagonal g fun _ : Fin d => m + 1 := by
  ext a
  rw [mem_box_iff_1 fun _ => le_rfl]
  simp [← cone_condition_of_power_sum]
  exact ⟨action_mem_low hg', fun h => by simpa using action_mem_low hg h⟩

theorem valuation_comparison_of_generated_algebra (hg : finitary_linear_group.GeneratedFunctionAlgebra g d) (hg' : finitary_linear_group.GeneratedFunctionAlgebra g⁻¹ d) :
    observable_relation (fin_110 (prime_measure_indices (p ^ (m + 1)) ι d)) (fun ω (l : Fin d) => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) ω) ∧
    observable_relation (fun ω (l : Fin d) => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g l) ω) (fin_110 (prime_measure_indices (p ^ (m + 1)) ι d)) := by
  refine ⟨fun ω ω' e => funext fun ⟨n, hn⟩ => ?_, fun ω ω' e => funext fun l => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    have sum :=
      congrFun (valuation_comparison_product (ι := ι) (a := lie_preservation_equations k) (generator_mem_low hg' ⟨k, Finset.mem_range.1 hk⟩))
    have : exists_valuation_comparison_family ι (lie_preservation_equations k : weighted_polynomial_submodule_of_lattice_pairs p m) ω = exists_valuation_comparison_family ι (lie_preservation_equations k : weighted_polynomial_submodule_of_lattice_pairs p m) ω' := by
      rw [sum, sum]
      exact Finset.sum_congr rfl fun l _ => congrArg (_ * ·) (congrFun e l)
    have lt : ∀ ω : characteristic_locus, (ω (sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (m + 1)) (ι k)) : ℕ) < p ^ (m + 1) := fun ω =>
      (ω _).2.trans_eq (Nat.sub_add_cancel ((Fact.out : p.Prime).two_le.trans (Nat.le_self_pow
        m.succ_ne_zero p)))
    rw [exists_valuation_comparison_family, lie_preservation_equations, gram_single_eq, exists_geometric_bound_of_generators, exists_geometric_bound_of_generators, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω),
      Nat.mod_eq_of_lt (lt ω')] at this
    exact Fin.ext this
  · exact depends_on_of_support_subset_range ι (hg.2 l l.2) fun n hn => congrFun e ⟨n, hn⟩

theorem exists_bounded_diagonal_shift {N : WeightedIrreducibilityBounds p m} (h : N.FG) :
    ∃ (g : fib_100 p m) (d : ℕ) (j : Fin d → ℕ), (∀ l, j l ≤ m + 1) ∧ N = exists_rational_shift_diagonal g j := by
  obtain ⟨d, hd⟩ := fg_iff_le_low.1 h
  obtain ⟨g, j, -, -, hj, rfl⟩ := exists_weighted_local_family hd
  exact ⟨g, d, j, hj, rfl⟩

end Ari_102.Pri_101.ResidueSubspaces
