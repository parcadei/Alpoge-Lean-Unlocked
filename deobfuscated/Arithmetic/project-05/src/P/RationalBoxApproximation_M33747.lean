module

public import P.ExistsEquivariantFamilyExtension_M94964

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeDistribution_3
open MetricCone Had_100 EquivariantVectorCovectorFamily

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
section Images
variable {M N : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {b : AdmissibleSubobjectAction (residue_linear_subgroup p) N}
theorem scalar_retraction_of_local_factors {d : EquivariantSubobjectMap a b} {X Y Z : EquivariantVectorCovectorFamily a} {X' Y' Z' : EquivariantVectorCovectorFamily b} (h : ScalarRetractionFamily X Y Z)
    (hX : d.PrescribedLocalFactors X X') (hY : d.PrescribedLocalFactors Y Y') (int_109 : d.PrescribedLocalFactors Z Z') : ScalarRetractionFamily X' Y' Z' := by
  have hc := (hX.local_sections_of_radial_contraction hY h.1).1
  have hb := hX.pol_100 hY h (box_scalar_retraction hc)
  exact ⟨hc, int_109.1.trans hb.1.symm, int_109.2.trans hb.2.symm⟩
theorem exists_common_bilinear_zero (d : EquivariantSubobjectMap a b) (X : EquivariantVectorCovectorFamily a) (h : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (X.f 0)) (d.adjoint_sub_eq_smul_imaginary_unit (X.h 0)) = -isi_100 (X.f 0) ^ 2) :
    d.weighted_witt_matrix_condition X := by
  refine sum_eq_zero_of_pairing_le_neg_sq ?_ ?_
  · rw [EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, norm_map_1, norm_map_1, (norm_pairing_dist_of_sum_eq_zero X.adj_100).1]
  · rw [h, EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, norm_map_1]
end Images

inductive FiniteRelationPresentation : Type
  | comb (i j : ℕ) (s t : ℚ≥0)
  | adj (i : ℕ)
  deriving Countable
instance : Nonempty FiniteRelationPresentation := ⟨.adj 0⟩
theorem exists_frequently_repeated_presentation : ∃ τ : ℕ → FiniteRelationPresentation, ∀ t m, ∃ n ≥ m, τ n = t := by
  obtain ⟨f, hf⟩ := exists_surjective_nat FiniteRelationPresentation
  refine ⟨fun n => f n.unpair.1, fun t m => ?_⟩
  obtain ⟨k, rfl⟩ := hf t
  exact ⟨k.pair m, Nat.right_le_pair k m, by simp only [Nat.unpair_pair]⟩

structure RationalBoxApproximation (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (n : ℕ) : Type 1 where
  O : ProbabilityAction K (residue_linear_subgroup p)
  G : ℕ → EquivariantVectorCovectorFamily O.a
  compat : ∀ i ≤ n, ∀ j ≤ n, theta_transformation_law (G i) (G j)
section Snoc
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {G : ℕ → EquivariantVectorCovectorFamily a} {n : ℕ} {W : EquivariantVectorCovectorFamily a}
def shifted_equivariant_family (G : ℕ → EquivariantVectorCovectorFamily a) (n : ℕ) (W : EquivariantVectorCovectorFamily a) (i : ℕ) : EquivariantVectorCovectorFamily a := if i ≤ n then G i else W
theorem extended_family_eq_of_le {i : ℕ} (h : i ≤ n) : shifted_equivariant_family G n W i = G i := ite_eq_left h
theorem extended_family_succ : shifted_equivariant_family G n W (n + 1) = W := ite_eq_right n.not_succ_le_self
theorem theta_law_extended_family (h : ∀ i ≤ n, ∀ j ≤ n, theta_transformation_law (G i) (G j)) (hW : ∀ i ≤ n, theta_transformation_law (G i) W) (i j : ℕ) :
    theta_transformation_law (shifted_equivariant_family G n W i) (shifted_equivariant_family G n W j) := by
  unfold shifted_equivariant_family
  split_ifs with hi hj hj
  exacts [h i hi j hj, hW i hi, (hW j hj).symm, W.theta_transformation_refl]
end Snoc

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
def family_step_condition {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} (G : ℕ → EquivariantVectorCovectorFamily a) (n : ℕ) : FiniteRelationPresentation → Prop
  | .comb i j s t => i ≤ n → j ≤ n → ScalarRetractionFamily ((s : ℝ≥0) • G i) ((t : ℝ≥0) • G j) (G (n + 1))
  | .adj i => i ≤ n → CompatibleThetaPair (G i) (G (n + 1))
private theorem exists_equivariant_map_with_local_factors {n : ℕ} (S : RationalBoxApproximation K p n) (W : EquivariantVectorCovectorFamily S.O.a) (hW : ∀ i ≤ n, theta_transformation_law (S.G i) W) (t : FiniteRelationPresentation)
    (h : family_step_condition (shifted_equivariant_family S.G n W) n t) :
    ∃ (T : RationalBoxApproximation K p (n + 1)) (d : EquivariantSubobjectMap S.O.a T.O.a), (∀ i ≤ n, d.PrescribedLocalFactors (S.G i) (T.G i)) ∧ family_step_condition T.G n t :=
  ⟨⟨S.O, shifted_equivariant_family S.G n W, fun i _ j _ => theta_law_extended_family S.compat hW i j⟩, (AdmissibleActionHom.exists_root_reflection_matrix _).siegel_value_le_of_polynomial_map,
    fun i hi => by simp only [extended_family_eq_of_le hi]; exact ⟨rfl, rfl⟩, h⟩
variable [IsAlgClosed K]
theorem RationalBoxApproximation.con_101 {n : ℕ} (S : RationalBoxApproximation K p n) (t : FiniteRelationPresentation) :
    ∃ (T : RationalBoxApproximation K p (n + 1)) (d : EquivariantSubobjectMap S.O.a T.O.a), (∀ i ≤ n, d.PrescribedLocalFactors (S.G i) (T.G i)) ∧ family_step_condition T.G n t := by
  have idle : ∀ i ≤ n, theta_transformation_law (S.G i) (S.G 0) := fun i hi => S.compat i hi 0 n.zero_le
  cases t with
  | comb i j s t =>
    by_cases h : i ≤ n ∧ j ≤ n
    · have hs := box_scalar_retraction ((S.compat i h.1 j h.2).smul s t)
      have left : ∀ (c : ℝ≥0), ∀ k ≤ n, ∀ l ≤ n, theta_transformation_law (c • S.G k) (S.G l) := fun c k hk l hl => by
        simpa only [EquivariantVectorCovectorFamily.one_smul_family] using (S.compat k hk l hl).smul c 1
      refine exists_equivariant_map_with_local_factors S _ (fun k hk => (hs.local_sections_of_radial_contraction (left _ i h.1 k hk) (left _ j h.2 k hk)).symm) _ fun hi hj => ?_
      rwa [extended_family_eq_of_le hi, extended_family_eq_of_le hj, extended_family_succ]
    · exact exists_equivariant_map_with_local_factors S _ idle _ fun hi hj => absurd ⟨hi, hj⟩ h
  | adj i =>
    by_cases h : i ≤ n
    · obtain ⟨O', d, G', P, operator_relations_of_anticommutation, hP, smul_polynomial_condition⟩ := exists_equivariant_family_extension S.O (fun k : Set.Iic n => S.G k)
        (fun k l => S.compat k k.2 l l.2) ⟨i, h⟩
      obtain ⟨G, hG⟩ : ∃ G : ℕ → EquivariantVectorCovectorFamily O'.a, ∀ k : Set.Iic n, G' k = G k :=
        ⟨fun k => if hk : k ≤ n then G' ⟨k, hk⟩ else P, fun k => by simp [show k.1 ≤ n from k.2]⟩
      simp only [hG] at operator_relations_of_anticommutation hP smul_polynomial_condition
      have hc : ∀ k ≤ n, ∀ l ≤ n, theta_transformation_law (G k) (G l) := fun k hk l hl =>
        ((operator_relations_of_anticommutation ⟨k, hk⟩).local_sections_of_radial_contraction (operator_relations_of_anticommutation ⟨l, hl⟩) (S.compat k hk l hl)).1
      refine ⟨⟨O', shifted_equivariant_family G n P, fun k _ l _ => theta_law_extended_family hc (fun k hk => hP ⟨k, hk⟩) k l⟩, d, fun k hk => ?_,
        fun _ => ?_⟩
      · simp only [extended_family_eq_of_le hk]
        exact operator_relations_of_anticommutation ⟨k, hk⟩
      · change CompatibleThetaPair (shifted_equivariant_family G n P i) (shifted_equivariant_family G n P (n + 1))
        rwa [extended_family_eq_of_le h, extended_family_succ]
    · exact exists_equivariant_map_with_local_factors S _ idle _ fun hi => absurd hi h

end Ari_102.PrimeLocalAnalysis.PrimeDistribution_3
