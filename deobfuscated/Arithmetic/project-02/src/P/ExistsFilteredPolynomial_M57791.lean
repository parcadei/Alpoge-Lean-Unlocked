module
public import P.WeierstrassLevelStructure_M98458
public import P.MonicRelationFromPointwiseBounds_M49545
public import P.ExistsSurjectiveResidueMap_M51820
public import P.ExistsAdjoinPolynomialRelation_M81675

@[expose] public section

noncomputable section

open Ari_102 has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {s : WeightedBasisData} {φ A : Type} [CommRing A]

def prime_local_pole_data (p : ℕ) [Fact p.Prime] (Z : Set A) : FramePoleData.AlgebraFiltration (PrimeLocalAnalysis.padic_matrix_set_transform p) (prime_submodule p A) where
  level := witt_evaluation_submodule p Z
  mono _ _ h := witt_evaluation_submodule_mono subset_rfl h
  one_mem := one_mem_witt_evaluation_zero
  mul_mem := mul_mem_witt_evaluation_submodule

private lemma constant_degree_mem_filtration {p : ℕ} [Fact p.Prime] {Z : Set A} {a : A} (ha : a ∈ Z) :
    constant_degree_atlas p a ∈ (prime_bifiltration p Z).F 1 0 := by
  have h := (witt_filtration_mem_iff (p := p) (Z := Z) (a := 1) (b := 0)).2 (by simpa using constant_mem_witt_submodule (p := p) ha)
  simpa using h

private lemma map_mem_polynomial_bifiltration {p : ℕ} [Fact p.Prime] {Z : Set A} {q : A[X]} {B : ℕ} {a : ℤ}
    (hq : q.natDegree ≤ B) (ha : 1 + (B : ℤ) ≤ a) (int_109 : ∀ e, q.coeff e ∈ Z) :
    q.map (constant_degree_atlas p) ∈ ((prime_bifiltration p Z).polynomial_bifiltration 1).F a 0 := by
  refine ((prime_bifiltration p Z).polynomial_bifiltration 1).mono (by push_cast; omega) le_rfl
    ((prime_bifiltration p Z).mem_polynomial_bifiltration_of_coeff 1 (a := 1) (b := 0) (n := B) (natDegree_map_le.trans hq) fun e => ?_)
  rw [coeff_map]
  exact constant_degree_mem_filtration (int_109 e)

private lemma mem_filtered_polynomial_submodule {p : ℕ} [Fact p.Prime] {Z : Set A} {Q : (prime_submodule p A)[X]} {n : ℕ}
    (hQ : Q ∈ ((prime_bifiltration p Z).polynomial_bifiltration 1).F n 0) : Q ∈ FramePoleData.filtered_polynomial_submodule (prime_local_pole_data p Z) n := by
  intro j
  refine ⟨fun hj => ?_, fun hj => (prime_bifiltration p Z).eq_zero_of_neg (by omega) (hQ j)⟩
  have h := hQ j
  have he : (n : ℤ) - ((1 : ℕ) : ℤ) * j = ((n - j : ℕ) : ℤ) := by push_cast [Nat.cast_sub hj]; ring
  rw [he, witt_filtration_mem_iff] at h
  have h' : Q.coeff j ∈ witt_evaluation_submodule p Z (n - j) := by simpa using h
  exact h'

theorem WeightedCoefficientTable.IsNormalizedClassScaling.exists_filtered_polynomial [Finite φ] {b : BranchCoordinateData s A} {t : WeightedCoefficientTable s φ A}
    {c : WeightedLineSystem s φ} (hb : b.IsNormalizedClassScaling) (ht : t.IsNormalizedClassScaling c b) :
    ∃ D : ℕ, ∀ (p : ℕ) [Fact p.Prime] (f : φ), ∀ η ∈ c.lines f, ∀ β : dimension_indexed_polynomial_indices s.σ.g → ℕ,
      ∃ Q ∈ FramePoleData.filtered_polynomial_submodule (prime_local_pole_data p (t.relation_generator_set c b f)) (D * (∑ i, β i + 1)),
        ∀ (x : WittCoordinatePoint p A) (C : WeierstrassLevelStructure (b.map_abelian_variety_points x.exists_surjective_residue_map_1).core),
          Algebra.trace (PrimeLocalAnalysis.padic_matrix_set_transform p)⟮(b.map_abelian_variety_points x.exists_surjective_residue_map_1).normalized_coordinate_value C η⟯ C.K
              (∏ i, (b.map_abelian_variety_points x.exists_surjective_residue_map_1).transformed_coordinate_bound C ((t.map_abelian_variety_points x.exists_surjective_residue_map_1).scale f) η i ^ β i) =
            aeval (AdjoinSimple.gen (PrimeLocalAnalysis.padic_matrix_set_transform p) ((b.map_abelian_variety_points x.exists_surjective_residue_map_1).normalized_coordinate_value C η))
              (Q.map (Pi.evalRingHom (fun _ => PrimeLocalAnalysis.padic_matrix_set_transform p) x)) := by
  classical
  obtain ⟨B₁, hB₁⟩ := (Set.finite_range fun v : φ × s.polynomial_family_index_1 × dimension_indexed_polynomial_indices s.σ.g × Fin s.scaled_genus_degree_succ =>
    (((t.table v.1 v.2.1).χ v.2.2.1).coeff v.2.2.2).natDegree).bddAbove
  obtain ⟨B₂, hB₂⟩ := (Set.finite_range fun v : φ × s.polynomial_family_index_1 × (dimension_indexed_polynomial_indices s.σ.g → Fin s.scaled_genus_degree_succ) =>
    ((t.table v.1 v.2.1).τ v.2.2).natDegree).bddAbove
  refine ⟨1 + (B₁ + B₂), fun p _ f η hη β => ?_⟩
  have int_109 : (t.table f η).exists_sum_mul_of_mem_gen ⊆ t.relation_generator_set c b f := fun a ha =>
    Set.mem_insert_of_mem _ (Set.mem_biUnion hη ha)
  have h_loc_16015 := ht f η hη
  have hn := s.index_degree_mul_lt η
  obtain ⟨Q, hQ, h_loc_23490⟩ := exists_adjoin_polynomial_relation ((prime_bifiltration p (t.relation_generator_set c b f)).polynomial_bifiltration 1) hn.le
    (χ := fun c => ((t.table f η).χ c).map (mapRingHom (constant_degree_atlas p)))
    (τ := fun γ => ((t.table f η).τ γ).map (constant_degree_atlas p))
    (c₀ := ((1 + (B₁ + B₂) : ℕ) : ℤ)) (c₁ := ((1 + (B₁ + B₂) : ℕ) : ℤ)) (by positivity)
    (fun c => by rw [coeff_map, (h_loc_16015.monic c).1, map_one])
    (fun c => natDegree_map_le.trans (h_loc_16015.monic c).2)
    (fun c i hi => by
      rw [coeff_map, coe_mapRingHom]
      exact map_mem_polynomial_bifiltration (hB₁ ⟨(f, η, c, ⟨i, hi.trans hn⟩), rfl⟩) (by push_cast; omega)
        fun e => int_109 (Set.mem_union_left _ (Set.mem_iUnion.2 ⟨c, ⟨(e, i), rfl⟩⟩)))
    (fun γ => map_mem_polynomial_bifiltration (hB₂ ⟨(f, η, γ), rfl⟩) (by push_cast; omega)
      fun e => int_109 (Set.mem_union_right _ (Set.mem_iUnion.2 ⟨γ, ⟨e, rfl⟩⟩))) β
  have hQ' : Q ∈ ((prime_bifiltration p (t.relation_generator_set c b f)).polynomial_bifiltration 1).F ((1 + (B₁ + B₂)) * (∑ i, β i + 1) : ℕ) 0 :=
    ((prime_bifiltration p (t.relation_generator_set c b f)).polynomial_bifiltration 1).mono (le_of_eq (by push_cast; ring)) le_rfl hQ
  refine ⟨Q, mem_filtered_polynomial_submodule hQ', fun x C => ?_⟩
  have exi_115 : (Pi.evalRingHom (fun _ => PrimeLocalAnalysis.padic_matrix_set_transform p) x).comp (constant_degree_atlas p) = x.exists_surjective_residue_map_1 :=
    RingHom.ext fun _ => rfl
  have hb' : (b.map_abelian_variety_points x.exists_surjective_residue_map_1).IsNormalizedClassScaling := BranchCoordinateData.IsNormalizedClassScaling.map (f := x.exists_surjective_residue_map_1) hb
  have hh := BranchCoordinateData.IsNormalizedClassScaling.local_trace_normalized_coordinates (C := C) hb' (ht.map hb x.exists_surjective_residue_map_1 f η hη)
  refine h_loc_23490 _ _ (Pi.evalRingHom _ x) _ _ (fun c' => ?_) (fun γ => ?_)
  · rw [Polynomial.map_map, mapRingHom_comp, exi_115]
    exact hh.eqn c'
  · rw [Polynomial.map_map, exi_115]
    exact hh.trace γ

end w_arith.scalar_extension_condition_1
