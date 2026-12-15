module

public import P.IsAlgebraicOfPolynomialRelation_M18057

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.PrimeResidueMatrices
open Ari_102.PrimeLocalAnalysis
variable {p m a b : ℕ}

def kronecker_mul_vec_apply_1 (a b : ℕ) : ℕ →₀ ℤ := Finsupp.single a 1 + Finsupp.single b 1
theorem pair_indicator_apply (h : a ≠ b) (l : ℕ) : kronecker_mul_vec_apply_1 a b l = if l ∈ ({a, b} : Finset ℕ) then 1 else 0 := by
  simp only [kronecker_mul_vec_apply_1, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert, Finset.mem_singleton]
  grind
theorem pair_indicator_span (h : a ≠ b) : weighted_bounds_of_coefficients p m (kronecker_mul_vec_apply_1 a b) 1 = .span _ {lie_preservation_equations a, lie_preservation_equations b} := by
  have : {l | kronecker_mul_vec_apply_1 a b l = 1} = {a, b} := Set.ext fun l => by
    simp only [Set.mem_ofPred_eq, pair_indicator_apply h, Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    grind
  rw [weighted_bounds_of_coefficients, this, Finsupp.supported_eq_span_single, Set.image_pair]

theorem linearized_chart_neg_1 (v : weighted_polynomial_submodule_of_lattice_pairs p m) : map_aeval_eq_zero_of_ker_le (-v) = map_aeval_eq_zero_of_ker_le v := by
  rw [← neg_one_smul (ZMod (p ^ (m + 1))) v]
  exact Submodule.span_singleton_smul_eq isUnit_neg_one v
theorem linearized_chart_nsmul_unit {u : ZMod (p ^ (m + 1))} (hu : IsUnit u) (n : ℕ) (v : weighted_polynomial_submodule_of_lattice_pairs p m) : map_aeval_eq_zero_of_ker_le (n • u • v) = map_aeval_eq_zero_of_ker_le (n • v) := by
  rw [smul_comm]
  exact Submodule.span_singleton_smul_eq hu _
theorem normalized_coordinate_ratio_fg (i : ℕ) (s : ZMod (p ^ (m + 1))) : (normalized_coordinate_ratio i a b s).FG :=
  (Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _)
theorem span_pair_fg (v w : weighted_polynomial_submodule_of_lattice_pairs p m) : (Submodule.span _ {v, w} : WeightedIrreducibilityBounds p m).FG := Submodule.fg_span (Set.toFinite _)
theorem coordinate_ratio_le_span (i : ℕ) (s : ZMod (p ^ (m + 1))) : normalized_coordinate_ratio i a b s ≤ .span _ {lie_preservation_equations a, lie_preservation_equations b} := by
  have ha : lie_preservation_equations a ∈ (.span _ {lie_preservation_equations a, lie_preservation_equations b} : WeightedIrreducibilityBounds p m) := Submodule.subset_span (by simp)
  have hb : lie_preservation_equations b ∈ (.span _ {lie_preservation_equations a, lie_preservation_equations b} : WeightedIrreducibilityBounds p m) := Submodule.subset_span (by simp)
  exact sup_le ((Submodule.span_singleton_le_iff_mem ..).2 (nsmul_mem (add_mem ha (Submodule.smul_mem _ _ hb)) _))
    ((Submodule.span_singleton_le_iff_mem ..).2 (nsmul_mem hb _))
theorem fiber_residue_eq_coordinate_ratio {g : fib_100 p m} (h₀ : PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0 = lie_preservation_equations a) (h₁ : PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1 = lie_preservation_equations b) (s : ZMod (p ^ (m + 1))) :
    fiber_residue_data g s = normalized_coordinate_ratio 0 a b s := by
  rw [fiber_residue_data, normalized_coordinate_ratio, h₀, h₁, Submodule.span_insert, pow_zero, one_smul, zero_add, pow_one, Nat.cast_smul_eq_nsmul]

theorem span_pair_eq_top [Fact p.Prime] : hyp 1 a ⊔ .span _ {lie_preservation_equations a, lie_preservation_equations b} = (⊤ : WeightedIrreducibilityBounds p m) :=
  top_le_iff.1 ((is_compl_span_hyperplane (1 : fib_100 p m) a).symm.sup_eq_top.ge.trans
    (sup_le_sup_left (Submodule.span_mono (by simp [is_algebraic_of_polynomial_relation])) _))
theorem singleton_span_eq_chart [Fact p.Prime] (h : a ≠ b) : hyp 1 a ⊓ .span _ {lie_preservation_equations a, lie_preservation_equations b} = (map_aeval_eq_zero_of_ker_le (lie_preservation_equations b) : WeightedIrreducibilityBounds p m) := by
  have le : (map_aeval_eq_zero_of_ker_le (lie_preservation_equations b) : WeightedIrreducibilityBounds p m) ≤ hyp 1 a :=
    (Submodule.span_singleton_le_iff_mem ..).2 (mem_hyp_one_iff_1.2 (Finsupp.single_eq_of_ne h))
  rw [Submodule.span_insert, sup_comm, inf_comm, sup_inf_assoc_of_le _ le,
    ← is_algebraic_of_polynomial_relation a, (is_compl_span_hyperplane (1 : fib_100 p m) a).inf_eq_bot, sup_bot_eq]

theorem coordinate_ratio_congr (h : a ≠ b) (u : (ZMod (p ^ (m + 1)))ˣ) (i : ℕ) (s : ZMod (p ^ (m + 1))) :
    aeval_preserves_congruence (successor_field_condition b u) (normalized_coordinate_ratio i a b s) = normalized_coordinate_ratio i a b (s * u.1) := by
  rw [normalized_coordinate_ratio, normalized_coordinate_ratio, aeval_preserves_congruence, Submodule.map_sup, ← aeval_preserves_congruence, ← aeval_preserves_congruence, linearized_chart_equivariant, linearized_chart_equivariant, map_nsmul, map_nsmul, map_add, map_smul, scale_basis_self,
    scale_basis_ne u h, linearized_chart_nsmul_unit u.isUnit, smul_smul]

def modular_fiber_index (p m a b : ℕ) : fib_100 p m := update_index_pair a (lie_preservation_equations b) * successor_field_condition b (-1)
theorem fiber_map_first_basis (h : a ≠ b) : (modular_fiber_index p m a b).1 (lie_preservation_equations a) = lie_preservation_equations a + lie_preservation_equations b := by
  rw [modular_fiber_index, fib_100.group_mul_apply, scale_basis_ne _ h, update_basis_eq_add_erase, Finsupp.erase_single_ne h]
theorem fiber_map_second_basis (h : a ≠ b) : (modular_fiber_index p m a b).1 (lie_preservation_equations b) = -lie_preservation_equations b := by
  rw [modular_fiber_index, fib_100.group_mul_apply, scale_basis_self, map_smul, update_preserves_other_lie_equations _ h.symm, Units.val_neg, Units.val_one, neg_one_smul]
theorem coordinate_ratio_one_to_zero (h : a ≠ b) : aeval_preserves_congruence (modular_fiber_index p m a b) (normalized_coordinate_ratio 0 a b 1) = normalized_coordinate_ratio 0 a b 0 := by
  rw [normalized_coordinate_ratio, normalized_coordinate_ratio, aeval_preserves_congruence, Submodule.map_sup, ← aeval_preserves_congruence, ← aeval_preserves_congruence, linearized_chart_equivariant, linearized_chart_equivariant, map_nsmul, map_nsmul, map_add, map_smul, fiber_map_first_basis h,
    fiber_map_second_basis h, smul_neg (p ^ (0 + 1)), linearized_chart_neg_1, one_smul, zero_smul, add_neg_cancel_right, add_zero]
theorem fiber_exponent_relation_of_ne (h : a ≠ b) : fiber_exponent_relation (modular_fiber_index p m a b) (kronecker_mul_vec_apply_1 a b) (kronecker_mul_vec_apply_1 a b) := by
  refine (update_preserves_fiber_exponents ?_).mul (fiber_exponent_relation_refl _ b _)
  rw [Finsupp.erase_single_ne h, pair_indicator_apply h a, ite_eq_left (by simp), pair_indicator_span h]
  exact Submodule.subset_span (by simp)

end Ari_102.Pri_101.PrimeResidueMatrices
