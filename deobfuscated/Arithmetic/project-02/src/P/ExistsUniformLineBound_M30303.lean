module
public import P.UniformBasisBound_M24525
public import P.WeightedSizeLe_M80595
public import P.ExistsFilteredPolynomial_M57791
import all P.ExistsFilteredPolynomial_M57791

@[expose] public section

noncomputable section

open Ari_102 has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module w_arith.V.EffectiveForm_1
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {s : WeightedBasisData} {φ A : Type} [CommRing A] {G : ℕ → ℕ} (hG : Num_100 G) {i b : ℕ}
include hG

theorem WeightedCoefficientTable.IsNormalizedClassScaling.exists_uniform_line_bound {u : BranchCoordinateData s A} {t : WeightedCoefficientTable s φ A} {c : WeightedLineSystem s φ}
    (hu : u.IsNormalizedClassScaling) (ht : t.IsNormalizedClassScaling c u) (exists_weighted_homogeneous_monic_relation : t.UniformBasisBound (weighted_degree_filtration_3 A) (G^[i] b)) :
    ∃ D ≤ G^[i + 5] b, ∀ (p : ℕ) [Fact p.Prime] (f : φ), ∀ η ∈ c.lines f, ∀ β : dimension_indexed_polynomial_indices s.σ.g → ℕ,
      ∃ Q ∈ FramePoleData.filtered_polynomial_submodule (prime_local_pole_data p (t.relation_generator_set c u f)) (D * (∑ l, β l + 1)),
        ∀ (x : WittCoordinatePoint p A) (C : WeierstrassLevelStructure (u.map_abelian_variety_points x.exists_surjective_residue_map_1).core),
          Algebra.trace (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮(u.map_abelian_variety_points x.exists_surjective_residue_map_1).normalized_coordinate_value C η⟯ C.K
              (∏ l, (u.map_abelian_variety_points x.exists_surjective_residue_map_1).transformed_coordinate_bound C ((t.map_abelian_variety_points x.exists_surjective_residue_map_1).scale f) η l ^ β l) =
            aeval (AdjoinSimple.gen (PrimeLocalAnalysis.padic_matrix_set_transform p) ((u.map_abelian_variety_points x.exists_surjective_residue_map_1).normalized_coordinate_value C η))
              (Q.map (Pi.evalRingHom (fun _ => PrimeLocalAnalysis.padic_matrix_set_transform p) x)) := by
  classical
  set B := G^[i + 1] b with hB
  have hB₁ : ∀ f η c k, (((t.table f η).χ c).coeff k).natDegree ≤ B := fun f η c k =>
    (weighted_size_eq_nat_degree _).symm.trans_le (WeightedRingFiltration.exp_bound_of_scale_separation (weighted_degree_filtration_3 A).map_pow_and_aeval_of_map_mul_right hG ((exists_weighted_homogeneous_monic_relation.table f η).eqn c) k)
  have hB₂ : ∀ f η γ, ((t.table f η).τ γ).natDegree ≤ B := fun f η γ =>
    hG.up ((weighted_size_eq_nat_degree _).symm.trans_le ((exists_weighted_homogeneous_monic_relation.table f η).trace γ)) (by omega)
  have hD : 1 + (B + B) ≤ G^[i + 5] b := by
    have h₂ : B + B ≤ G^[i + 2] b := hG.lev_100 (i := i + 1) le_rfl le_rfl
    have h₃ : B + B + 1 ≤ G^[i + 3] b := hG.step_succ_le_step (i := i + 2) h₂
    exact hG.up (i := i + 3) (by omega) (by omega)
  refine ⟨1 + (B + B), hD, fun p _ f η hη β => ?_⟩
  have int_109 : (t.table f η).exists_sum_mul_of_mem_gen ⊆ t.relation_generator_set c u f := fun a ha =>
    Set.mem_insert_of_mem _ (Set.mem_biUnion hη ha)
  have h_loc_16015 := ht f η hη
  have hn := s.index_degree_mul_lt η
  obtain ⟨Q, hQ, h_loc_23490⟩ := exists_adjoin_polynomial_relation ((prime_bifiltration p (t.relation_generator_set c u f)).polynomial_bifiltration 1) hn.le
    (χ := fun c => ((t.table f η).χ c).map (mapRingHom (constant_degree_atlas p)))
    (τ := fun γ => ((t.table f η).τ γ).map (constant_degree_atlas p))
    (c₀ := ((1 + (B + B) : ℕ) : ℤ)) (c₁ := ((1 + (B + B) : ℕ) : ℤ)) (by positivity)
    (fun c => by rw [coeff_map, (h_loc_16015.monic c).1, map_one])
    (fun c => natDegree_map_le.trans (h_loc_16015.monic c).2)
    (fun c k _ => by
      rw [coeff_map, coe_mapRingHom]
      exact map_mem_polynomial_bifiltration (hB₁ f η c k) (by push_cast; omega)
        fun e => int_109 (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, ⟨(e, k), rfl⟩⟩)))
    (fun γ => map_mem_polynomial_bifiltration (hB₂ f η γ) (by push_cast; omega)
      fun e => int_109 (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, ⟨e, rfl⟩⟩))) β
  have hQ' : Q ∈ ((prime_bifiltration p (t.relation_generator_set c u f)).polynomial_bifiltration 1).F ((1 + (B + B)) * (∑ l, β l + 1) : ℕ) 0 :=
    ((prime_bifiltration p (t.relation_generator_set c u f)).polynomial_bifiltration 1).mono (le_of_eq (by push_cast; ring)) le_rfl hQ
  refine ⟨Q, mem_filtered_polynomial_submodule hQ', fun x C => ?_⟩
  have exi_115 : (Pi.evalRingHom (fun _ => PrimeLocalAnalysis.padic_matrix_set_transform p) x).comp (constant_degree_atlas p) = x.exists_surjective_residue_map_1 :=
    RingHom.ext fun _ => rfl
  have hu' : (u.map_abelian_variety_points x.exists_surjective_residue_map_1).IsNormalizedClassScaling := BranchCoordinateData.IsNormalizedClassScaling.map (f := x.exists_surjective_residue_map_1) hu
  have hh := BranchCoordinateData.IsNormalizedClassScaling.local_trace_normalized_coordinates (C := C) hu' (ht.map hu x.exists_surjective_residue_map_1 f η hη)
  refine h_loc_23490 _ _ (Pi.evalRingHom _ x) _ _ (fun c' => ?_) (fun γ => ?_)
  · rw [Polynomial.map_map, mapRingHom_comp, exi_115]
    exact hh.eqn c'
  · rw [Polynomial.map_map, exi_115]
    exact hh.trace γ

end w_arith.scalar_extension_condition_1
