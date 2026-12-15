import Mathlib
import R.ExistsGeometricBoundOfGenerators_M88175
import R.IterateIdealSucc_M70167

namespace SchemeGeometry_7
namespace PolynomialGeometry

private def restrict_derivation_1 (k : Type*) [CommRing k] (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T] (D : Derivation k T T) :
    Derivation k S T :=
  Derivation.mk' (D.toLinearMap.comp (IsScalarTower.toAlgHom k S T).toLinearMap) (by
    intro a b
    show D (algebraMap S T (a * b)) = a • D (algebraMap S T b) + b • D (algebraMap S T a)
    rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def])

private theorem restrict_derivation_apply_1 (k : Type*) [CommRing k] (S : Type*) [CommRing S]
    (T : Type*) [CommRing T] [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T]
    (D : Derivation k T T) (s : S) :
    restrict_derivation_1 k S T D s = D (algebraMap S T s) := rfl

private def derivation_extend_codomain (k : Type*) [CommRing k] (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T] (D : Derivation k S S) :
    Derivation k S T :=
  Derivation.mk' ((IsScalarTower.toAlgHom k S T).toLinearMap.comp D.toLinearMap) (by
    intro a b
    show algebraMap S T (D (a * b)) = a • algebraMap S T (D b) + b • algebraMap S T (D a)
    rw [D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, Algebra.smul_def,
      Algebra.smul_def])

private theorem map_derivation_apply (k : Type*) [CommRing k] (S : Type*) [CommRing S]
    (T : Type*) [CommRing T] [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T]
    (D : Derivation k S S) (s : S) :
    derivation_extend_codomain k S T D s = algebraMap S T (D s) := rfl

theorem formally_etale_module_property (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]
    [Algebra (MvPolynomial ι k) S] [Algebra k S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (M : Type*) [AddCommGroup M] [Module k M] [Module S M] [IsScalarTower k S M]
    (D₁ D₂ : Derivation k S M)
    (h : ∀ i : ι, D₁ (exists_geometric_bound_of_generators k ι S i) = D₂ (exists_geometric_bound_of_generators k ι S i)) : D₁ = D₂ := by
  have key : D₁.liftKaehlerDifferential = D₂.liftKaehlerDifferential := by
    refine (kaehler_differential_basis k ι S).ext ?_
    intro i
    rw [kaehler_basis_eq_differential, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D]
    exact h i
  refine Derivation.ext fun x => ?_
  rw [← Derivation.liftKaehlerDifferential_comp_D D₁ x,
    ← Derivation.liftKaehlerDifferential_comp_D D₂ x, key]

theorem algebra_map_variable_tower (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]
    (T : Type*) [CommRing T]
    [Algebra (MvPolynomial ι k) S] [Algebra (MvPolynomial ι k) T] [Algebra S T]
    [IsScalarTower (MvPolynomial ι k) S T] (i : ι) :
    algebraMap S T (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k ι T i := by
  rw [chart_coordinate_eq_pullback, chart_coordinate_eq_pullback, ← IsScalarTower.algebraMap_apply]

theorem formally_etale_polynomial_extension_1 (k : Type*) [CommRing k] (ι : Type*) [DecidableEq ι]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial ι k) T] [IsScalarTower k (MvPolynomial ι k) T]
    [Algebra.FormallyEtale (MvPolynomial ι k) T]
    [Algebra S T] [IsScalarTower (MvPolynomial ι k) S T] [IsScalarTower k S T]
    (i : ι) (s : S) :
    coordinate_derivation_2 k ι T i (algebraMap S T s) = algebraMap S T (coordinate_derivation_2 k ι S i s) := by
  have key : restrict_derivation_1 k S T (coordinate_derivation_2 k ι T i) = derivation_extend_codomain k S T (coordinate_derivation_2 k ι S i) := by
    refine formally_etale_module_property k ι S T _ _ ?_
    intro j
    rw [restrict_derivation_apply_1, map_derivation_apply, algebra_map_variable_tower k ι S T j]
    by_cases hij : i = j
    · subst hij
      rw [generator_coordinate_equals_one, generator_coordinate_equals_one, map_one]
    · rw [coordinate_eval_ne k ι T i j hij, coordinate_eval_ne k ι S i j hij, map_zero]
  have h2 := DFunLike.congr_fun key s
  rw [restrict_derivation_apply_1, map_derivation_apply] at h2
  exact h2

theorem formally_etale_polynomial_extension (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial ι k) T] [IsScalarTower k (MvPolynomial ι k) T]
    [Algebra.FormallyEtale (MvPolynomial ι k) T]
    [Algebra S T] [IsScalarTower (MvPolynomial ι k) S T] [IsScalarTower k S T]
    (J : Ideal S) :
    Ideal.map (algebraMap S T) (relative_ideal_transform_1 k J) = relative_ideal_transform_1 k (Ideal.map (algebraMap S T) J) := by
  have exists_root_action_scalar : ∀ (D : Derivation k S S) (y : S), y ∈ J →
      algebraMap S T (D y) ∈ relative_ideal_transform_1 k (Ideal.map (algebraMap S T) J) := by
    intro D y hy
    have commuting_matrix_polynomial_relation : D ∈ Submodule.span S (Set.range (coordinate_derivation_2 k ι S)) := by
      rw [coordinate_derivations_span]
      exact Submodule.mem_top
    induction commuting_matrix_polynomial_relation using Submodule.span_induction with
    | mem D hD =>
        obtain ⟨i, rfl⟩ := hD
        rw [← formally_etale_polynomial_extension_1 k ι S T i y]
        exact derivation_mem_differential_ideal_1 k _ _ (Ideal.mem_map_of_mem _ hy)
    | zero =>
        have h0 : ((0 : Derivation k S S)) y = 0 := rfl
        rw [h0, map_zero]
        exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
        have h0 : (a + b) y = a y + b y := rfl
        rw [h0, map_add]
        exact Ideal.add_mem _ ha hb
    | smul c a _ ha =>
        have h0 : (c • a) y = c * a y := rfl
        rw [h0, map_mul]
        exact Ideal.mul_mem_left _ _ ha
  have grading_compatibility_of_conjugation : ∀ (D' : Derivation k T T) (y : S), y ∈ J →
      D' (algebraMap S T y) ∈ Ideal.map (algebraMap S T) (relative_ideal_transform_1 k J) := by
    intro D' y hy
    have commuting_matrix_polynomial_relation : D' ∈ Submodule.span T (Set.range (coordinate_derivation_2 k ι T)) := by
      rw [coordinate_derivations_span]
      exact Submodule.mem_top
    induction commuting_matrix_polynomial_relation using Submodule.span_induction with
    | mem D hD =>
        obtain ⟨i, rfl⟩ := hD
        rw [formally_etale_polynomial_extension_1 k ι S T i y]
        exact Ideal.mem_map_of_mem _
          (derivation_mem_differential_ideal_1 k J (coordinate_derivation_2 k ι S i) hy)
    | zero =>
        have h0 : ((0 : Derivation k T T)) (algebraMap S T y) = 0 := rfl
        rw [h0]
        exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
        have h0 : (a + b) (algebraMap S T y)
            = a (algebraMap S T y) + b (algebraMap S T y) := rfl
        rw [h0]
        exact Ideal.add_mem _ ha hb
    | smul c a _ ha =>
        have h0 : (c • a) (algebraMap S T y) = c * a (algebraMap S T y) := rfl
        rw [h0]
        exact Ideal.mul_mem_left _ _ ha
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap, derivative_ideal_le_iff]
    refine ⟨fun y hy => Ideal.mem_comap.mpr (ideal_le_enlargement k _ (Ideal.mem_map_of_mem _ hy)), ?_⟩
    intro D y hy
    exact Ideal.mem_comap.mpr (exists_root_action_scalar D y hy)
  · rw [derivative_ideal_le_iff]
    refine ⟨Ideal.map_mono (ideal_le_enlargement k J), ?_⟩
    intro D' z hz
    have hlo_136 : Ideal.map (algebraMap S T) J
        = Ideal.span ((algebraMap S T) '' (J : Set S)) := by
      rw [← Ideal.map_span, Ideal.span_eq]
    rw [hlo_136] at hz
    refine derivation_mem_of_span_1 D' ?_ ?_ hz
    · rw [← hlo_136]
      exact Ideal.map_mono (ideal_le_enlargement k J)
    · rintro g ⟨y, hy, rfl⟩
      exact grading_compatibility_of_conjugation D' y hy

theorem formally_etale_coordinate_property (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial ι k) T] [IsScalarTower k (MvPolynomial ι k) T]
    [Algebra.FormallyEtale (MvPolynomial ι k) T]
    [Algebra S T] [IsScalarTower (MvPolynomial ι k) S T] [IsScalarTower k S T]
    (r : ℕ) (J : Ideal S) :
    Ideal.map (algebraMap S T) (iterate_ideal_operation k r J)
      = iterate_ideal_operation k r (Ideal.map (algebraMap S T) J) := by
  induction r with
  | zero => rw [iterate_ideal_zero, iterate_ideal_zero]
  | succ r ih =>
      rw [iterate_ideal_succ, iterate_ideal_succ, ← ih]
      exact formally_etale_polynomial_extension k ι S T _

theorem formally_etale_polynomial_base_change (k : Type*) [CommRing k] (ι : Type*) (κ : Type*)
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower k (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra S T] [IsScalarTower k S T]
    (h_loc_18213 : ∀ i : ι, algebraMap S T (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k (ι ⊕ κ) T (Sum.inl i))
    (j : κ) (s : S) :
    coordinate_derivation_2 k (ι ⊕ κ) T (Sum.inr j) (algebraMap S T s) = 0 := by
  have key : restrict_derivation_1 k S T (coordinate_derivation_2 k (ι ⊕ κ) T (Sum.inr j)) = 0 := by
    refine formally_etale_module_property k ι S T _ _ ?_
    intro i
    rw [restrict_derivation_apply_1, h_loc_18213 i,
      coordinate_eval_ne k (ι ⊕ κ) T (Sum.inr j) (Sum.inl i) (by simp)]
    have h0 : ((0 : Derivation k S T)) (exists_geometric_bound_of_generators k ι S i) = 0 := rfl
    rw [h0]
  have h2 := DFunLike.congr_fun key s
  rw [restrict_derivation_apply_1] at h2
  have h0 : ((0 : Derivation k S T)) s = 0 := rfl
  rw [h0] at h2
  exact h2

theorem formally_etale_sum_variables (k : Type*) [CommRing k] (ι : Type*) (κ : Type*)
    [DecidableEq ι] [DecidableEq κ]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower k (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra S T] [IsScalarTower k S T]
    (h_loc_18213 : ∀ i : ι, algebraMap S T (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k (ι ⊕ κ) T (Sum.inl i))
    (i : ι) (s : S) :
    coordinate_derivation_2 k (ι ⊕ κ) T (Sum.inl i) (algebraMap S T s)
      = algebraMap S T (coordinate_derivation_2 k ι S i s) := by
  have key : restrict_derivation_1 k S T (coordinate_derivation_2 k (ι ⊕ κ) T (Sum.inl i))
      = derivation_extend_codomain k S T (coordinate_derivation_2 k ι S i) := by
    refine formally_etale_module_property k ι S T _ _ ?_
    intro j
    rw [restrict_derivation_apply_1, map_derivation_apply, h_loc_18213 j]
    by_cases hij : i = j
    · subst hij
      rw [generator_coordinate_equals_one, generator_coordinate_equals_one, map_one]
    · rw [coordinate_eval_ne k (ι ⊕ κ) T (Sum.inl i) (Sum.inl j) (by simpa using hij),
        coordinate_eval_ne k ι S i j hij, map_zero]
  have h2 := DFunLike.congr_fun key s
  rw [restrict_derivation_apply_1, map_derivation_apply] at h2
  exact h2

theorem finite_etale_coordinate_tower (k : Type*) [CommRing k] (ι : Type*) (κ : Type*)
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower k (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra S T] [IsScalarTower k S T]
    (h_loc_18213 : ∀ i : ι, algebraMap S T (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k (ι ⊕ κ) T (Sum.inl i))
    (J : Ideal S) :
    Ideal.map (algebraMap S T) (relative_ideal_transform_1 k J) = relative_ideal_transform_1 k (Ideal.map (algebraMap S T) J) := by
  have exists_root_action_scalar : ∀ (D : Derivation k S S) (y : S), y ∈ J →
      algebraMap S T (D y) ∈ relative_ideal_transform_1 k (Ideal.map (algebraMap S T) J) := by
    intro D y hy
    have commuting_matrix_polynomial_relation : D ∈ Submodule.span S (Set.range (coordinate_derivation_2 k ι S)) := by
      rw [coordinate_derivations_span]
      exact Submodule.mem_top
    induction commuting_matrix_polynomial_relation using Submodule.span_induction with
    | mem D hD =>
        obtain ⟨i, rfl⟩ := hD
        rw [← formally_etale_sum_variables k ι κ S T h_loc_18213 i y]
        exact derivation_mem_differential_ideal_1 k _ _ (Ideal.mem_map_of_mem _ hy)
    | zero =>
        have h0 : ((0 : Derivation k S S)) y = 0 := rfl
        rw [h0, map_zero]
        exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
        have h0 : (a + b) y = a y + b y := rfl
        rw [h0, map_add]
        exact Ideal.add_mem _ ha hb
    | smul c a _ ha =>
        have h0 : (c • a) y = c * a y := rfl
        rw [h0, map_mul]
        exact Ideal.mul_mem_left _ _ ha
  have grading_compatibility_of_conjugation : ∀ (D' : Derivation k T T) (y : S), y ∈ J →
      D' (algebraMap S T y) ∈ Ideal.map (algebraMap S T) (relative_ideal_transform_1 k J) := by
    intro D' y hy
    have commuting_matrix_polynomial_relation : D' ∈ Submodule.span T (Set.range (coordinate_derivation_2 k (ι ⊕ κ) T)) := by
      rw [coordinate_derivations_span]
      exact Submodule.mem_top
    induction commuting_matrix_polynomial_relation using Submodule.span_induction with
    | mem D hD =>
        obtain ⟨x, rfl⟩ := hD
        cases x with
        | inl i =>
            rw [formally_etale_sum_variables k ι κ S T h_loc_18213 i y]
            exact Ideal.mem_map_of_mem _
              (derivation_mem_differential_ideal_1 k J (coordinate_derivation_2 k ι S i) hy)
        | inr j =>
            rw [formally_etale_polynomial_base_change k ι κ S T h_loc_18213 j y]
            exact Submodule.zero_mem _
    | zero =>
        have h0 : ((0 : Derivation k T T)) (algebraMap S T y) = 0 := rfl
        rw [h0]
        exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
        have h0 : (a + b) (algebraMap S T y)
            = a (algebraMap S T y) + b (algebraMap S T y) := rfl
        rw [h0]
        exact Ideal.add_mem _ ha hb
    | smul c a _ ha =>
        have h0 : (c • a) (algebraMap S T y) = c * a (algebraMap S T y) := rfl
        rw [h0]
        exact Ideal.mul_mem_left _ _ ha
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap, derivative_ideal_le_iff]
    refine ⟨fun y hy => Ideal.mem_comap.mpr (ideal_le_enlargement k _ (Ideal.mem_map_of_mem _ hy)), ?_⟩
    intro D y hy
    exact Ideal.mem_comap.mpr (exists_root_action_scalar D y hy)
  · rw [derivative_ideal_le_iff]
    refine ⟨Ideal.map_mono (ideal_le_enlargement k J), ?_⟩
    intro D' z hz
    have hlo_136 : Ideal.map (algebraMap S T) J
        = Ideal.span ((algebraMap S T) '' (J : Set S)) := by
      rw [← Ideal.map_span, Ideal.span_eq]
    rw [hlo_136] at hz
    refine derivation_mem_of_span_1 D' ?_ ?_ hz
    · rw [← hlo_136]
      exact Ideal.map_mono (ideal_le_enlargement k J)
    · rintro g ⟨y, hy, rfl⟩
      exact grading_compatibility_of_conjugation D' y hy

theorem polynomial_tower_coordinates (k : Type*) [CommRing k] (ι : Type*) (κ : Type*)
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower k (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra S T] [IsScalarTower k S T]
    (h_loc_18213 : ∀ i : ι, algebraMap S T (exists_geometric_bound_of_generators k ι S i) = exists_geometric_bound_of_generators k (ι ⊕ κ) T (Sum.inl i))
    (r : ℕ) (J : Ideal S) :
    Ideal.map (algebraMap S T) (iterate_ideal_operation k r J)
      = iterate_ideal_operation k r (Ideal.map (algebraMap S T) J) := by
  induction r with
  | zero => rw [iterate_ideal_zero, iterate_ideal_zero]
  | succ r ih =>
      rw [iterate_ideal_succ, iterate_ideal_succ, ← ih]
      exact finite_etale_coordinate_tower k ι κ S T h_loc_18213 _

end PolynomialGeometry
end SchemeGeometry_7
