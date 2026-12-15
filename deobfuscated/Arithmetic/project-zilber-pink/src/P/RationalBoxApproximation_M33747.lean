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
  have hs := hX.pol_100 hY h (box_scalar_retraction hc)
  exact ⟨hc, int_109.1.trans hs.1.symm, int_109.2.trans hs.2.symm⟩
theorem exists_common_bilinear_zero (d : EquivariantSubobjectMap a b) (X : EquivariantVectorCovectorFamily a)
    (h : matrix_family_bilinear_form (d.adjoint_sub_eq_smul_imaginary_unit (X.f 0)) (d.adjoint_sub_eq_smul_imaginary_unit (X.h 0)) = -isi_100 (X.f 0) ^ 2) : d.weighted_witt_matrix_condition X :=
  sum_eq_zero_of_pairing_le_neg_sq (by rw [EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, norm_map_1, norm_map_1, (norm_pairing_dist_of_sum_eq_zero X.adj_100).1])
    (by rw [h, EquivariantSubobjectMap.adjoint_sub_eq_smul_imaginary_unit, norm_map_1])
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
  exact ⟨Nat.pair k m, Nat.right_le_pair k m, by simp⟩

structure RationalBoxApproximation (K : Type) [Field K] (p : ℕ) [Fact p.Prime] (n : ℕ) : Type 1 where
  O : ProbabilityAction K (residue_linear_subgroup p)
  G : ℕ → EquivariantVectorCovectorFamily O.a
  compat : ∀ i ≤ n, ∀ j ≤ n, theta_transformation_law (G i) (G j)
section Snoc
variable {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} {G : ℕ → EquivariantVectorCovectorFamily a} {n : ℕ} {W : EquivariantVectorCovectorFamily a}
def shifted_equivariant_family (G : ℕ → EquivariantVectorCovectorFamily a) (n : ℕ) (W : EquivariantVectorCovectorFamily a) (i : ℕ) : EquivariantVectorCovectorFamily a := if i ≤ n then G i else W
theorem extended_family_eq_of_le {i : ℕ} (h : i ≤ n) : shifted_equivariant_family G n W i = G i := ite_eq_left h
theorem extended_family_succ : shifted_equivariant_family G n W (n + 1) = W := ite_eq_right (Nat.not_succ_le_self n)
theorem theta_law_extended_family (h : ∀ i ≤ n, ∀ j ≤ n, theta_transformation_law (G i) (G j)) (hW : ∀ i ≤ n, theta_transformation_law (G i) W)
    (i j : ℕ) : theta_transformation_law (shifted_equivariant_family G n W i) (shifted_equivariant_family G n W j) := by
  unfold shifted_equivariant_family; split_ifs with hi hj hj
  exacts [h i hi j hj, hW i hi, (hW j hj).symm, W.theta_transformation_refl]
private theorem theta_transformation_smul_1 {X Y : EquivariantVectorCovectorFamily a} (h : theta_transformation_law X Y) (s : ℝ≥0) : theta_transformation_law (s • X) Y :=
  ⟨Y.adj_100.weighted_matrix_condition_smul_2 h.1 s, Y.adj_100.weighted_matrix_condition_smul_2 h.2.1 s, Y.adj_100.weighted_matrix_condition_smul_2 h.2.2.1 s,
    Y.adj_100.weighted_matrix_condition_smul_2 h.2.2.2 s⟩
end Snoc

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
def family_step_condition {M : Fin_101.{0} K} {a : AdmissibleSubobjectAction (residue_linear_subgroup p) M} (G : ℕ → EquivariantVectorCovectorFamily a) (n : ℕ) : FiniteRelationPresentation → Prop
  | .comb i j s t => i ≤ n → j ≤ n → ScalarRetractionFamily ((s : ℝ≥0) • G i) ((t : ℝ≥0) • G j) (G (n + 1))
  | .adj i => i ≤ n → CompatibleThetaPair (G i) (G (n + 1))
private theorem exists_equivariant_map_with_local_factors {n : ℕ} (S : RationalBoxApproximation K p n) (W : EquivariantVectorCovectorFamily S.O.a) (hW : ∀ i ≤ n, theta_transformation_law (S.G i) W)
    (t : FiniteRelationPresentation) (h : family_step_condition (shifted_equivariant_family S.G n W) n t) : ∃ (T : RationalBoxApproximation K p (n + 1)) (d : EquivariantSubobjectMap S.O.a T.O.a),
      (∀ i ≤ n, d.PrescribedLocalFactors (S.G i) (T.G i)) ∧ family_step_condition T.G n t :=
  ⟨⟨S.O, shifted_equivariant_family S.G n W, fun i _ j _ => theta_law_extended_family S.compat hW i j⟩, (AdmissibleActionHom.exists_root_reflection_matrix _).siegel_value_le_of_polynomial_map,
    fun i hi => by dsimp only; rw [extended_family_eq_of_le hi]; exact ⟨rfl, rfl⟩, h⟩
variable [IsAlgClosed K]
theorem RationalBoxApproximation.con_101 {n : ℕ} (S : RationalBoxApproximation K p n) (t : FiniteRelationPresentation) : ∃ (T : RationalBoxApproximation K p (n + 1)) (d : EquivariantSubobjectMap S.O.a T.O.a),
    (∀ i ≤ n, d.PrescribedLocalFactors (S.G i) (T.G i)) ∧ family_step_condition T.G n t := by
  cases t with
  | comb i j s t =>
    by_cases hij : i ≤ n ∧ j ≤ n
    · have hc := (S.compat i hij.1 j hij.2).smul (s : ℝ≥0) (t : ℝ≥0)
      refine exists_equivariant_map_with_local_factors S (EquivariantVectorCovectorFamily.box _ _ hc) (fun k hk => ?_) _ fun _ _ => ?_
      · exact ((box_scalar_retraction hc).local_sections_of_radial_contraction (theta_transformation_smul_1 (S.compat i hij.1 k hk) _)
          (theta_transformation_smul_1 (S.compat j hij.2 k hk) _)).symm
      · rw [extended_family_succ, extended_family_eq_of_le hij.1, extended_family_eq_of_le hij.2]; exact box_scalar_retraction hc
    · exact exists_equivariant_map_with_local_factors S (S.G 0) (fun k hk => S.compat k hk 0 n.zero_le) _
        fun hi hj => (hij ⟨hi, hj⟩).elim
  | adj i =>
    by_cases hi : i ≤ n
    · obtain ⟨O', d, G', P, hd, hP, h_mem_676⟩ := exists_equivariant_family_extension S.O (fun k : Fin (n + 1) => S.G k) (fun k l =>
        S.compat k (Nat.le_of_lt_succ k.2) l (Nat.le_of_lt_succ l.2)) ⟨i, Nat.lt_succ_of_le hi⟩
      refine ⟨⟨O', fun k => if hk : k < n + 1 then G' ⟨k, hk⟩ else P, fun k _ l _ => ?_⟩, d,
        fun k hk => ?_, fun _ => ?_⟩
      · split_ifs with hk hl hl
        exacts [((hd ⟨k, hk⟩).local_sections_of_radial_contraction (hd ⟨l, hl⟩)
          (S.compat k (Nat.le_of_lt_succ hk) l (Nat.le_of_lt_succ hl))).1, hP ⟨k, hk⟩,
          (hP ⟨l, hl⟩).symm, P.theta_transformation_refl]
      · dsimp only; rw [dite_eq_left (Nat.lt_succ_of_le hk)]
        exact hd ⟨k, Nat.lt_succ_of_le hk⟩
      · dsimp only; rw [dite_eq_left (Nat.lt_succ_of_le hi), dite_eq_right (lt_irrefl _)]
        exact h_mem_676
    · exact exists_equivariant_map_with_local_factors S (S.G 0) (fun k hk => S.compat k hk 0 n.zero_le) _ fun h => (hi h).elim

end Ari_102.PrimeLocalAnalysis.PrimeDistribution_3
