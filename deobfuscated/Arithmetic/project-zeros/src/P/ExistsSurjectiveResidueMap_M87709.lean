module

public import P.WeightedChartCondition_M85788
public import P.ExistsRootReflectionMatrix_M22305

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
open Ari_102 ExtendedRiemannHypothesis_1.PrimeReduction_3
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations)

namespace prime_residue_constraint
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

theorem lie_equations_evaluation (g : fib_100 p m) (v : prime_residue_space_3 p) :
    fiber_action g v = Finsupp.linearCombination (witt_vector_ring p) (fun l => assemble_polynomial_family (g.1 (lie_preservation_equations l))) v :=
  (Finsupp.linearCombination_apply _ _).symm

theorem fiber_action_eq_zero_of_support_vanishing (g : fib_100 p m) (v : prime_residue_space_3 p) (i : ℕ)
    (h : ∀ l, v l ≠ 0 → g.1 (lie_preservation_equations l) i = 0) : fiber_action g v i = 0 := by
  unfold fiber_action
  rw [Finsupp.sum_apply]
  refine Finset.sum_eq_zero fun l hl => ?_
  simp [assemble_polynomial_family, h l (Finsupp.mem_support_iff.1 hl)]

omit [Fact p.Prime] in
theorem zero_coordinate_of_mem_hyperplane {a : weighted_polynomial_submodule_of_lattice_pairs p m} (ha : a ∈ Pri_101.hyp (1 : fib_100 p m) 0) : a 0 = 0 := by
  have hle : Pri_101.hyp (1 : fib_100 p m) 0 ≤ LinearMap.ker (Finsupp.lapply 0) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨k, hk, rfl⟩
    change (Finsupp.single k (1 : ZMod (p ^ (m + 1)))) 0 = 0
    rw [Finsupp.single_apply]
    exact ite_eq_right_iff.2 fun h => absurd h (Set.mem_compl_singleton_iff.1 hk)
  simpa using hle ha

def prime_power_residue_hom_1 (p m : ℕ) [Fact p.Prime] : ZMod (p ^ (m + 1)) →+* padic_matrix_set_transform p :=
  ZMod.castHom (dvd_pow_self p m.succ_ne_zero) (padic_matrix_set_transform p)

def exists_surjective_residue_map_1 : prime_residue_space_3 p →+ (ℕ →₀ padic_matrix_set_transform p) :=
  Finsupp.mapRange.addMonoidHom (WittVector.constantCoeff (p := p) (R := padic_matrix_set_transform p)).toAddMonoidHom

def reduce (g : fib_100 p m) : (ℕ →₀ padic_matrix_set_transform p) →ₗ[padic_matrix_set_transform p] (ℕ →₀ padic_matrix_set_transform p) :=
  Finsupp.linearCombination (padic_matrix_set_transform p) fun l => (g.1 (lie_preservation_equations l)).mapRange (prime_power_residue_hom_1 p m) (map_zero _)

theorem witt_constant_coeff_cast_val (x : ZMod (p ^ (m + 1))) :
    WittVector.constantCoeff ((x.val : witt_vector_ring p)) = prime_power_residue_hom_1 p m x := by
  rw [map_natCast, prime_power_residue_hom_1, ZMod.castHom_apply, ZMod.natCast_val]

theorem residue_smul_assemble_eq_constant_coeff_smul (x : witt_vector_ring p) (a : weighted_polynomial_submodule_of_lattice_pairs p m) :
    exists_surjective_residue_map_1 (x • assemble_polynomial_family a) = WittVector.constantCoeff x • a.mapRange (prime_power_residue_hom_1 p m) (map_zero _) := by
  ext i
  show WittVector.constantCoeff (x * ((a i).val : witt_vector_ring p)) = WittVector.constantCoeff x * prime_power_residue_hom_1 p m (a i)
  rw [map_mul, witt_constant_coeff_cast_val]

theorem residue_factor_equivariant (g : fib_100 p m) (v : prime_residue_space_3 p) : exists_surjective_residue_map_1 (fiber_action g v) = reduce g (exists_surjective_residue_map_1 v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp [lie_equations_evaluation]
  | add v w wed_100 hw =>
    rw [lie_equations_evaluation, map_add, ← lie_equations_evaluation,
      ← lie_equations_evaluation, map_add, wed_100, hw, map_add, map_add]
  | single l x =>
    rw [fiber_action, Finsupp.sum_single_index (by rw [zero_smul]), residue_smul_assemble_eq_constant_coeff_smul]
    simp [exists_surjective_residue_map_1, reduce, Finsupp.linearCombination_single]

theorem residue_map_equivariant (g : fib_100 p m) (a : weighted_polynomial_submodule_of_lattice_pairs p m) :
    reduce g (a.mapRange (prime_power_residue_hom_1 p m) (map_zero _)) = (g.1 a).mapRange (prime_power_residue_hom_1 p m) (map_zero _) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [Finsupp.mapRange_add (map_add _), map_add, ha, hb]
  | single l r =>
    have h_loc_6107 : (Finsupp.single l r : weighted_polynomial_submodule_of_lattice_pairs p m) = r • lie_preservation_equations l := by simp
    rw [Finsupp.mapRange_single, reduce, Finsupp.linearCombination_single, h_loc_6107, map_smul]
    ext i
    simp

theorem reduce_injective (g : fib_100 p m) : Function.Injective (reduce g) := by
  have hinv : (reduce g⁻¹).comp (reduce g) = LinearMap.id := by
    refine Finsupp.lhom_ext fun l b => ?_
    have hlo_120 : (g⁻¹).1 (g.1 (lie_preservation_equations l)) = lie_preservation_equations l := by
      rw [← LinearEquiv.mul_apply, ← Subgroup.coe_mul, inv_mul_cancel]
      rfl
    have h_loc_6107 : reduce g (Finsupp.single l b) = b • (g.1 (lie_preservation_equations l)).mapRange (prime_power_residue_hom_1 p m) (map_zero _) :=
      Finsupp.linearCombination_single _ _ _
    rw [LinearMap.comp_apply, h_loc_6107, map_smul, residue_map_equivariant, hlo_120, Finsupp.mapRange_single, map_one, Finsupp.smul_single_one, LinearMap.id_apply]
  exact Function.LeftInverse.injective (g := reduce g⁻¹) fun w => LinearMap.congr_fun hinv w

theorem witt_is_unit_iff_constant_coeff_ne_zero (x : witt_vector_ring p) : IsUnit x ↔ WittVector.constantCoeff x ≠ 0 :=
  ⟨fun h => (h.map _).ne_zero, fun h => WittVector.isUnit_of_coeff_zero_ne_zero x (by simpa using h)⟩

theorem admissible_fiber_action (g : fib_100 p m) {v : prime_residue_space_3 p} (wed_100 : v.admissible_residue) : (fiber_action g v).admissible_residue := by
  obtain ⟨l, hl⟩ := wed_100
  have eva_108 : exists_surjective_residue_map_1 v ≠ 0 := fun h =>
    (witt_is_unit_iff_constant_coeff_ne_zero _).1 hl (by simpa [exists_surjective_residue_map_1] using DFunLike.congr_fun h l)
  have hne' : exists_surjective_residue_map_1 (fiber_action g v) ≠ 0 := by
    rw [residue_factor_equivariant]
    exact fun h => eva_108 (reduce_injective g (h.trans (map_zero _).symm))
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hne'
  exact ⟨i, (witt_is_unit_iff_constant_coeff_ne_zero _).2 (by simpa [exists_surjective_residue_map_1] using hi)⟩

end prime_residue_constraint

open prime_residue_constraint in
theorem prime_residue_constraint_holds : prime_residue_constraint := by
  intro p _ m g v i height_cons_one_le_sum _ h_cont_63 wed_100
  refine ⟨fiber_action_eq_zero_of_support_vanishing g v 0 fun l hl => ?_, admissible_fiber_action g wed_100,
    fiber_action_eq_zero_of_support_vanishing g v i, fun c => ?_⟩
  · have hlo_200 : l ≠ 0 := by
      rintro rfl
      exact hl height_cons_one_le_sum
    have hmem : lie_preservation_equations l ∈ Pri_101.hyp (1 : fib_100 p m) 0 := Submodule.subset_span ⟨l, hlo_200, rfl⟩
    refine zero_coordinate_of_mem_hyperplane ?_
    rw [← h_cont_63]
    exact Submodule.mem_map_of_mem hmem
  · simp only [lie_equations_evaluation, map_smul]

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.discriminant_error_bound
