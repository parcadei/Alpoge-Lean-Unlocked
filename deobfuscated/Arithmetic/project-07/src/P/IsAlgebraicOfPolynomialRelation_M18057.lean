module

public import P.PolynomialExpressionBoundMapOfMonomial_M92575
public import P.AevalPreservesCongruence_M00706
public import P.MapAevalEqZeroOfKerLe_M05139

@[expose] public section

open Filter
noncomputable section
namespace Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis
variable {p m : ℕ} {k k' : ℕ →₀ ℤ} {g : fib_100 p m}

theorem mem_weight_space_iff_support {c : ℤ} {v : weighted_polynomial_submodule_of_lattice_pairs p m} : v ∈ weighted_bounds_of_coefficients p m k c ↔ ∀ l, k l ≠ c → v l = 0 := Finsupp.mem_supported' _ _

theorem mem_transport_iff_symm_mem {N : WeightedIrreducibilityBounds p m} {v : weighted_polynomial_submodule_of_lattice_pairs p m} : v ∈ aeval_preserves_congruence g N ↔ g.1.symm v ∈ N := Submodule.mem_map_equiv _

theorem map_eq_of_mem_iff {N N' : WeightedIrreducibilityBounds p m} (h : ∀ v, g.1 v ∈ N' ↔ v ∈ N) : aeval_preserves_congruence g N = N' :=
  Submodule.ext fun v => by rw [mem_transport_iff_symm_mem, ← h, LinearEquiv.apply_symm_apply]

theorem linearized_chart_equivariant (g : fib_100 p m) (v : weighted_polynomial_submodule_of_lattice_pairs p m) : aeval_preserves_congruence g (map_aeval_eq_zero_of_ker_le v) = map_aeval_eq_zero_of_ker_le (g.1 v) := by
  rw [aeval_preserves_congruence, Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe]

theorem is_algebraic_of_polynomial_relation (l : ℕ) : PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p m) l = lie_preservation_equations l := rfl
theorem fib_100.group_mul_apply (g g' : fib_100 p m) (v : weighted_polynomial_submodule_of_lattice_pairs p m) : (g * g').1 v = g.1 (g'.1 v) := rfl

theorem fiber_exponent_relation.mul {g' : fib_100 p m} {k'' : ℕ →₀ ℤ} (h : fiber_exponent_relation g k' k'') (h' : fiber_exponent_relation g' k k') : fiber_exponent_relation (g * g') k k'' :=
  fun c => by rw [← h c, ← h' c, aeval_preserves_congruence, aeval_preserves_congruence, aeval_preserves_congruence, ← Submodule.map_comp]; rfl
theorem integer_weight_of_coefficient_bounds {N : WeightedIrreducibilityBounds p m} {c : ℤ} (h : N ≤ weighted_bounds_of_coefficients p m k c) : finsupp_integer_weight_compatibility k N :=
  le_antisymm (le_iSup_of_le c (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem update_basis_eq_add_erase (a : ℕ) (u : weighted_polynomial_submodule_of_lattice_pairs p m) : (update_index_pair a u).1 (lie_preservation_equations a) = lie_preservation_equations a + u.erase a := by
  rw [transvection_apply_1, Finsupp.single_eq_same, one_smul]
theorem update_fixed_of_coord_zero {a : ℕ} (u : weighted_polynomial_submodule_of_lattice_pairs p m) {v : weighted_polynomial_submodule_of_lattice_pairs p m} (h : v a = 0) : (update_index_pair a u).1 v = v := by
  rw [transvection_apply_1, h, zero_smul, add_zero]
theorem update_preserves_other_lie_equations {a l : ℕ} (u : weighted_polynomial_submodule_of_lattice_pairs p m) (h : l ≠ a) : (update_index_pair a u).1 (lie_preservation_equations l) = lie_preservation_equations l :=
  update_fixed_of_coord_zero u (Finsupp.single_eq_of_ne h.symm)
theorem update_pair_apply_self (a : ℕ) (u v : weighted_polynomial_submodule_of_lattice_pairs p m) : (update_index_pair a u).1 v a = v a := by simp [transvection_apply_1]
theorem update_preserves_fiber_exponents {a : ℕ} {u : weighted_polynomial_submodule_of_lattice_pairs p m} (h : u.erase a ∈ weighted_bounds_of_coefficients p m k (k a)) : fiber_exponent_relation (update_index_pair a u) k k := fun c =>
  map_eq_of_mem_iff fun v => by
    rcases eq_or_ne (k a) c with rfl | ne
    · rw [transvection_apply_1, Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ h)]
    · refine ⟨fun H => ?_, fun H => ?_⟩
      · rwa [update_fixed_of_coord_zero u ((update_pair_apply_self a u v).symm.trans (mem_weight_space_iff_support.1 H a ne))] at H
      · rwa [update_fixed_of_coord_zero u (mem_weight_space_iff_support.1 H a ne)]

def successor_field_condition (b : ℕ) (u : (ZMod (p ^ (m + 1)))ˣ) : fib_100 p m :=
  PrimeMeasureTheory_1.finitary_rank_one_update (Finsupp.lapply b) ((u.1 - 1) • lie_preservation_equations b) (by simp)
    ((eventually_gt_atTop b).mono fun l hl => by simp [Finsupp.single_eq_of_ne hl.ne])
variable {a b l : ℕ} (u : (ZMod (p ^ (m + 1)))ˣ)
theorem coordinate_scaling_apply (v : weighted_polynomial_submodule_of_lattice_pairs p m) : (successor_field_condition b u).1 v = v + v b • (u.1 - 1) • lie_preservation_equations b := PrimeMeasureTheory_1.finitary_rank_one_update_apply _ _ v
theorem scale_coordinate_self (v : weighted_polynomial_submodule_of_lattice_pairs p m) : (successor_field_condition b u).1 v b = u * v b := by
  simp [coordinate_scaling_apply, sub_mul, mul_comm (v b)]
theorem scale_coordinate_ne (h : l ≠ b) (v : weighted_polynomial_submodule_of_lattice_pairs p m) : (successor_field_condition b u).1 v l = v l := by
  simp [coordinate_scaling_apply, Finsupp.single_eq_of_ne h]
theorem scale_basis_self : (successor_field_condition b u).1 (lie_preservation_equations b) = u.1 • lie_preservation_equations b := by
  rw [coordinate_scaling_apply, Finsupp.single_eq_same, one_smul, sub_smul, one_smul, add_sub_cancel]
theorem scale_basis_ne (h : l ≠ b) : (successor_field_condition b u).1 (lie_preservation_equations l) = lie_preservation_equations l := by
  rw [coordinate_scaling_apply, Finsupp.single_eq_of_ne h.symm, zero_smul, add_zero]
theorem successor_coordinate_zero_iff (v : weighted_polynomial_submodule_of_lattice_pairs p m) (l : ℕ) : (successor_field_condition b u).1 v l = 0 ↔ v l = 0 := by
  rcases eq_or_ne l b with rfl | h
  · rw [scale_coordinate_self, Units.mul_right_eq_zero]
  · rw [scale_coordinate_ne u h]
theorem fiber_exponent_relation_refl (b : ℕ) (k : ℕ →₀ ℤ) : fiber_exponent_relation (successor_field_condition b u) k k := fun _ =>
  map_eq_of_mem_iff fun v => by simp only [mem_weight_space_iff_support, successor_coordinate_zero_iff]

def transform_function_pair (p m a b : ℕ) : fib_100 p m :=
  ⟨Finsupp.domLCongr (Equiv.swap a b), ((eventually_ne_atTop a).and (eventually_ne_atTop b)).mono fun l hl => by
    rw [Finsupp.domLCongr_single, Equiv.swap_apply_of_ne_of_ne hl.1 hl.2]⟩
theorem swap_apply_generator (a b l : ℕ) : (transform_function_pair p m a b).1 (lie_preservation_equations l) = lie_preservation_equations (Equiv.swap a b l) := Finsupp.domLCongr_single ..

theorem exists_map_basis_pair (h : a ≠ b) : ∃ g : fib_100 p m, PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 0 = lie_preservation_equations a ∧ PrimeLocalAnalysis.exists_fraction_of_adjoin_eq g 1 = lie_preservation_equations b := by
  refine ⟨transform_function_pair p m 0 a * transform_function_pair p m 1 (Equiv.swap 0 a b), ?_, ?_⟩
  · have : Equiv.swap 0 a b ≠ 0 := fun e => h (by simpa using (Equiv.swap_apply_eq_iff.1 e).symm)
    rw [PrimeLocalAnalysis.exists_fraction_of_adjoin_eq, fib_100.group_mul_apply, swap_apply_generator, Equiv.swap_apply_of_ne_of_ne zero_ne_one this.symm, swap_apply_generator,
      Equiv.swap_apply_left]
  · rw [PrimeLocalAnalysis.exists_fraction_of_adjoin_eq, fib_100.group_mul_apply, swap_apply_generator, Equiv.swap_apply_left, swap_apply_generator, Equiv.swap_apply_self]

end Ari_102.Pri_101
