module
public import P.HomogeneousEvalOfCompatiblePoints_M97920
public import P.ExistsGenericEvaluation_M14739
public import P.HomogeneousAdditionBaseChange_M03936

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_hypothesis_2
open MvPolynomial HomogeneousCoefficientSystem
variable (S : SmoothHomogeneousPresentation)

def point_degree_condition (A : Set (S.G.FieldValuedPoint S.E)) (d : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (W : S.G.FieldValuedPoint L),
    S.point_specialization_condition A W → ∀ (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → L), W.BaseChangeCompatibility y → S.ω.projective_chart_condition_1 b y →
      Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y)) ≤ d

theorem exists_point_extension_data (A : Set (S.G.FieldValuedPoint S.E)) (hA : (0 : S.G.FieldValuedPoint S.E) ∈ A) :
    ∃ (d : ℕ) (L : Type) (_ : Field L) (_ : Algebra S.k L) (_ : Algebra S.E L) (_ : IsScalarTower S.k S.E L)
      (W : S.G.FieldValuedPoint L) (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → L), S.ω.projective_chart_condition_1 b y ∧ W.BaseChangeCompatibility y ∧ S.point_specialization_condition A W ∧
      (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y)) ∧ point_degree_condition S A d := by
  classical
  let P : ℕ → Prop := fun n => ∃ (L : Type) (_ : Field L) (_ : Algebra S.k L) (_ : Algebra S.E L)
    (_ : IsScalarTower S.k S.E L) (W : S.G.FieldValuedPoint L) (b : Fin (S.r + 1)) (y : Fin (S.r + 1) → L),
      S.ω.projective_chart_condition_1 b y ∧ W.BaseChangeCompatibility y ∧ S.point_specialization_condition A W ∧ (n : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y))
  have hP0 : P 0 := by
    obtain ⟨b, y, hy, hW⟩ := FieldValuedPoint.exists_compatible_coordinates S.homogeneous (0 : S.G.FieldValuedPoint S.E)
    exact ⟨S.E, inferInstance, inferInstance, inferInstance, inferInstance, 0, b, y, hy, hW,
      fun q e hq h => h 0 hA, by simp⟩
  have hle_118 : ∀ n, P n → n ≤ S.r + 1 := by
    rintro n ⟨L, _, _, _, _, W, b, y, -, -, -, hn⟩
    exact_mod_cast hn.trans (local_valuation_condition_6.trdeg_adjoin_range_le S.E y)
  have h_loc_13041 : P (Nat.findGreatest P (S.r + 1)) := Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0
  obtain ⟨L, _, _, _, _, W, b, y, hy, hW, h_le_6360, hd⟩ := h_loc_13041
  refine ⟨Nat.findGreatest P (S.r + 1), L, inferInstance, inferInstance, inferInstance, inferInstance, W, b, y, hy,
    hW, h_le_6360, hd, ?_⟩
  intro L' _ _ _ _ W' h_arg_9345 b' y' hW' hc'
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1
    ((local_valuation_condition_6.trdeg_adjoin_range_le S.E y').trans_lt Cardinal.natCast_lt_aleph0)
  rw [hm] at hlt
  have hdm : Nat.findGreatest P (S.r + 1) < m := by exact_mod_cast hlt
  have hP1 : P (Nat.findGreatest P (S.r + 1) + 1) :=
    ⟨L', inferInstance, inferInstance, inferInstance, inferInstance, W', b', y', hc', hW', h_arg_9345, by
      rw [hm]; exact_mod_cast hdm⟩
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hle_118 _ hP1) hP1

theorem specialization_of_point_condition {A : Set (S.G.FieldValuedPoint S.E)} (hA : ∀ p : S.G.FieldValuedPoint S.E, S.point_specialization_condition A p → p ∈ A) {K : Type}
    [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] {P : S.G.FieldValuedPoint K} (hP : S.point_specialization_condition A P)
    {p : S.G.FieldValuedPoint S.E} (hp : p ∈ S.binary_witt_polynomials P) : p ∈ A :=
  hA p fun q e hq h0 => hp q e hq (hP q e hq h0)

theorem specializes_const {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (p : S.G.FieldValuedPoint S.E) : p.Specialises_1 S.E (S.const L p) :=
  FieldValuedPoint.point_specialization_of_base_change (AlgHom.id S.E S.E) Function.injective_id (Algebra.ofId S.E L) p.1.rep
    (FieldValuedPoint.base_change_compatible_rep p) (S.G.base_change_compatibility_map S.homogeneous _ (FieldValuedPoint.base_change_compatible_rep p))

theorem subgroup_specialization_base_change (H : AddSubgroup (S.G.FieldValuedPoint S.E))
    (hH : ∀ p : S.G.FieldValuedPoint S.E, S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) p → p ∈ H) {d : ℕ}
    (hd : point_degree_condition S (H : Set (S.G.FieldValuedPoint S.E)) d) {K K' : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] [Field K'] [Algebra S.k K'] [Algebra S.E K'] [IsScalarTower S.k S.E K']
    {Z : S.G.FieldValuedPoint K} (int_109 : S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) Z) {b : Fin (S.r + 1)} {y : Fin (S.r + 1) → K}
    (hy : Z.BaseChangeCompatibility y) (hb : S.ω.projective_chart_condition_1 b y) (h_loc_13288 : (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y))) {η : S.G.FieldValuedPoint K'}
    (hη : S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) η) {z w c : S.G.FieldValuedPoint S.E} (hz : z ∈ S.binary_witt_polynomials Z)
    (hw : w ∈ S.binary_witt_polynomials η) (hc : c ∈ S.binary_witt_polynomials η) : z + w - c ∈ S.binary_witt_polynomials Z := by
  classical
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have hwH : w ∈ H := specialization_of_point_condition S hH hη hw
  have is_unit_of_matrix_base_change : ∀ t : S.G.FieldValuedPoint S.E, S.const S.E t = t := fun t => S.G.map_point_self S.homogeneous t
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := intermediate_field_condition_108.exists_common_field_extension S.k S.E K K'
  have hZ' : S.point_specialization_condition (H : Set (S.G.FieldValuedPoint S.E)) (Z + S.const K w) := point_specialization_translate_1 S H int_109 hwH
  have hX := point_subgroup_base_change S H i i' hi hZ' hη
  have hXZ : (S.G.map S.homogeneous (i.restrictScalars S.k) (Z + S.const K w) -
      S.G.map S.homogeneous (i'.restrictScalars S.k) η).Specialises_1 S.E Z := by
    have h1 : (Z + S.const K w).Specialises_1 S.E (Z + S.const K w) := fun _ _ _ h => h
    have h2 : η.Specialises_1 S.E (S.const K w) := FieldValuedPoint.Specialises_1.trans hw (specializes_const S w)
    have := S.G.field_point_specialization_comparison S.homogeneous i i' hi h1 h2
    rwa [add_sub_cancel_right] at this
  set X := S.G.map S.homogeneous (i.restrictScalars S.k) (Z + S.const K w) -
    S.G.map S.homogeneous (i'.restrictScalars S.k) η with h_loc_21112
  have eva_108 : X.1.rep b ≠ 0 := hXZ.local_factor_congruence (FieldValuedPoint.base_change_compatible_rep X) hy (by rw [hb.2.1]; exact one_ne_zero)
  have h_loc_22552 : X.BaseChangeCompatibility ((X.1.rep b)⁻¹ • X.1.rep) := (FieldValuedPoint.base_change_compatible_rep X).smul (inv_ne_zero eva_108)
  have h_mem_1352 : ((X.1.rep b)⁻¹ • X.1.rep) b = 1 := by simp [inv_mul_cancel₀ eva_108]
  have h_loc_14106 : S.ω.projective_chart_condition_1 b ((X.1.rep b)⁻¹ • X.1.rep) :=
    ⟨hb.1, h_mem_1352, fun j => h_loc_22552.polynomial_window_estimate S.homogeneous j⟩
  have h_loc_11117 : Z.Specialises_1 S.E X :=
    hXZ.normalized_coordinate_transcendence_bound h_loc_22552 hy h_mem_1352 hb.2.1 ((hd K₂ X hX b _ h_loc_22552 h_loc_14106).trans h_loc_13288)
  have h3 : (Z + S.const K w).Specialises_1 S.E (z + w) := by
    have := SmoothHomogeneousPresentation.IntermediateNumberFields.specialises_add_const S hz w
    rwa [is_unit_of_matrix_base_change] at this
  have h4 := S.G.field_point_specialization_comparison S.homogeneous i i' hi h3 hc
  exact h_loc_11117.trans h4

end Corollaries_1.LogCotangent_1.number_field_valuation_hypothesis_2
