module
public import P.WeierstrassLevelStructure_M98458
public import P.ExistsSurjectiveResidueMap_M51820
public import P.MonicRelationFromPointwiseBounds_M28838
public import P.ReducedEvaluationEqOneIff_M21930
public import P.ProdMulMemPowerSpan_M20434

@[expose] public section

noncomputable section

open Ari_102 has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module w_arith.scalar_extension_condition_1.prime_poly_ring
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {s : WeightedBasisData} {A : Type} [CommRing A] {p : ℕ} [Fact p.Prime]

def WittCoordinatePoint.truncated_coefficient_matrix (x : WittCoordinatePoint p A) : A →+* prime_poly_ring p (PrimeLocalAnalysis.padic_matrix_set_transform p) := trunc.comp x

theorem WittCoordinatePoint.eval_comp_truncated_matrix (x : WittCoordinatePoint p A) : prime_polynomial_eval.comp x.truncated_coefficient_matrix = x.exists_surjective_residue_map_1 := by
  ext a
  simp [WittCoordinatePoint.truncated_coefficient_matrix, WittCoordinatePoint.exists_surjective_residue_map_1, WittVector.constantCoeff_apply]

theorem exists_witt_coordinate_point (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] :
    ∃ g : A →+* prime_poly_ring p (prime_submodule p A), (∀ a, prime_polynomial_eval (g a) = constant_degree_atlas p a) ∧
      (∀ a, residue_polynomial_value (g a) = cone_relation_term p a) ∧
      ∀ x : WittCoordinatePoint p A, (map_cell_measure (Pi.evalRingHom (fun _ => PrimeLocalAnalysis.padic_matrix_set_transform p) x)).comp g = x.truncated_coefficient_matrix := by
  let ev : WittCoordinatePoint p A → prime_poly_ring p (prime_submodule p A) →+* prime_poly_ring p (PrimeLocalAnalysis.padic_matrix_set_transform p) :=
    fun x => map_cell_measure (Pi.evalRingHom (fun _ => PrimeLocalAnalysis.padic_matrix_set_transform p) x)
  have key : ∀ u v : prime_poly_ring p (prime_submodule p A), (∀ x, ev x u = ev x v) → u = v := by
    intro u v h
    refine prime_residue_joint_injective (funext fun x => ?_) (funext fun x => ?_)
    · simpa [ev] using congrArg prime_polynomial_eval (h x)
    · simpa [ev] using congrArg residue_polynomial_value (h x)
  let f : A → prime_poly_ring p (prime_submodule p A) := fun a => twist_by_torsion (constant_degree_atlas p a) (cone_relation_term p a)
  have hf : ∀ x a, ev x (f a) = trunc (x a) := fun x a =>
    prime_residue_joint_injective (by simp [ev, f]) (by simp [ev, f, cone_relation_term])
  refine ⟨{ toFun := f
            map_one' := key _ _ fun x => by rw [hf, map_one, map_one, map_one]
            map_mul' := fun a b => key _ _ fun x => by rw [hf, map_mul, map_mul, map_mul, hf, hf]
            map_zero' := key _ _ fun x => by rw [hf, map_zero, map_zero, map_zero]
            map_add' := fun a b => key _ _ fun x => by rw [hf, map_add, map_add, map_add, hf, hf] },
    fun a => by simp [f], fun a => by simp [f], fun x => RingHom.ext fun a => hf x a⟩

structure BranchCoordinateAlgebra (b : BranchCoordinateData s A) (x : WittCoordinatePoint p A) : Type 1 where
  has_100 : WeierstrassLevelStructure (b.map_abelian_variety_points x.exists_surjective_residue_map_1).core
  B : Type
  [commRing : CommRing B]
  [algebra : Algebra (prime_poly_ring p (PrimeLocalAnalysis.padic_matrix_set_transform p)) B]
  M : LocalReductionData p (PrimeLocalAnalysis.padic_matrix_set_transform p) has_100.K B
  z : B
  fiber_of_bijective_sections : M.exists_valuation_adapted_coordinates = has_100.ξ
  residue_map_eq_of_prime : M.red z = has_100.υ
  point_core_condition : ValuativeRankOneBounds.AdaptedPolynomialRoot (b.map_abelian_variety_points x.truncated_coefficient_matrix).core M z
  family : RegularValuationLift M (ValuativeRankOneBounds.chart_coordinate_value (b.map_abelian_variety_points x.truncated_coefficient_matrix).core M.coord z)

attribute [instance] BranchCoordinateAlgebra.commRing BranchCoordinateAlgebra.algebra

variable {b : BranchCoordinateData s A} {x : WittCoordinatePoint p A}

private theorem mapped_core_eq (x : WittCoordinatePoint p A) :
    ValuativeRankOneBounds.witt_to_projective_point (b.map_abelian_variety_points x.truncated_coefficient_matrix).core = (b.map_abelian_variety_points x.exists_surjective_residue_map_1).core :=
  funext fun l => RingHom.congr_fun x.eval_comp_truncated_matrix (b.core l)

theorem BranchCoordinateData.IsNormalizedClassScaling.nonempty_branch_coordinate_algebra (hb : b.IsNormalizedClassScaling) (hp : s.σ.eight_times_genus_sub_one < p) (x : WittCoordinatePoint p A) :
    Nonempty (BranchCoordinateAlgebra b x) := by
  obtain ⟨C⟩ := (hb.map x.exists_surjective_residue_map_1).core.nonempty_weierstrass_level_structure (polynomial_condition_of_lt_char (PrimeLocalAnalysis.padic_matrix_set_transform p) hp)
  have hA : ValuativeRankOneBounds.PolynomialValueReconstruction (ValuativeRankOneBounds.witt_to_projective_point (b.map_abelian_variety_points x.truncated_coefficient_matrix).core) C.ξ C.υ := by
    rw [mapped_core_eq]
    exact C.finite_condition_of_core
  obtain ⟨B, _, _, M, z, hbase, h_loc_10644, hw⟩ := (hb.map x.truncated_coefficient_matrix).core.exists_adapted_polynomial_root hA
  obtain ⟨F⟩ := hw.nonempty_regular_valuation_lift
  exact ⟨{ has_100 := C, B := B, M := M, z := z, fiber_of_bijective_sections := hbase, residue_map_eq_of_prime := h_loc_10644, point_core_condition := hw, family := F }⟩

namespace BranchCoordinateAlgebra

variable (C : BranchCoordinateAlgebra b x)

abbrev exists_etale_factorization_1 (i : chart_finite_index s.σ.g) : C.has_100.K := (b.map_abelian_variety_points x.exists_surjective_residue_map_1).polynomial_coordinate C.has_100 i

def padic_matrix_coefficient (i j : chart_finite_index s.σ.g) (m : ℕ) : PrimeLocalAnalysis.padic_matrix_set_transform p := C.family.valuation_coefficient (C.exists_etale_factorization_1 i ^ m * C.exists_etale_factorization_1 j)

theorem branch_coordinate_weight_bound {i j : chart_finite_index s.σ.g} {m : ℕ} (h : i.1.1 * m + j.1.1 = p + 1) :
    C.exists_etale_factorization_1 i ^ m * C.exists_etale_factorization_1 j ∈ power_span_1 (PrimeLocalAnalysis.padic_matrix_set_transform p) C.has_100.ξ (p + 1) := by
  have hm := prod_mul_mem_power_span (k := PrimeLocalAnalysis.padic_matrix_set_transform p) (f := fun _ : Fin m => C.exists_etale_factorization_1 i)
    (fun _ => (b.map_abelian_variety_points x.exists_surjective_residue_map_1).coefficient_mem_power_span C.has_100 i) ((b.map_abelian_variety_points x.exists_surjective_residue_map_1).coefficient_mem_power_span C.has_100 j)
  rwa [Fin.prod_const, h] at hm

omit C in
theorem core_base_change : ValuativeRankOneBounds.witt_to_projective_point (b.map_abelian_variety_points x.truncated_coefficient_matrix).core = (b.map_abelian_variety_points x.exists_surjective_residue_map_1).core :=
  mapped_core_eq x

omit C in
theorem branch_eq_of_base_change : ValuativeRankOneBounds.witt_to_projective_point (b.map_abelian_variety_points x.truncated_coefficient_matrix).branch = (b.map_abelian_variety_points x.exists_surjective_residue_map_1).branch :=
  funext fun l => RingHom.congr_fun x.eval_comp_truncated_matrix (b.branch l)

theorem exists_nonzero_branch_coefficient (hb : b.IsNormalizedClassScaling) (i : chart_finite_index s.σ.g) (w : ValuationUnitChart s.σ.g) {m : ℕ}
    (hp : i.1.1 * (m + 1) + 2 ≤ p) (h : i.1.1 * m + w.1 = p + 1) : ∃ a, C.padic_matrix_coefficient i ⟨w, a⟩ m ≠ 0 := by
  have hb' := hb.map x.exists_surjective_residue_map_1
  have hx := C.point_core_condition.valuation_growth_of_transcendental
  have he := (b.map_abelian_variety_points x.exists_surjective_residue_map_1).coefficient_mem_power_span C.has_100 i
  have hη := hb'.power_span_le_span C.has_100 w
  rw [← C.fiber_of_bijective_sections] at he hη
  exact (C.family.adapted_coordinate_field_condition hx C.point_core_condition.valuation_condition_of_prime_window).power_span_family_bound hx
    ((b.map_abelian_variety_points x.exists_surjective_residue_map_1).curve_polynomial_of_transcendental C.has_100) hp h he (hb'.branch_polynomial_ne_zero C.has_100 i) hη

end BranchCoordinateAlgebra

end w_arith.scalar_extension_condition_1
