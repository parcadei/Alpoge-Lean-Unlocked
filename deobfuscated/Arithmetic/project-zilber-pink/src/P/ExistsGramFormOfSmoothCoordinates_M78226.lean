module

public import P.LocalComponentLifting_M33397
public import P.MonicPolynomialSystem_M08625
public import P.PowerSeriesSubMem_M32697

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition.MeasuredPolynomialSystem
open Fin_101 int_102

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}
  {M : Fin_101.{0} (preserves_product_and_polynomial p)} {c : ℕ}

section Values
variable {s : B → ℕ}

theorem witt_period_evaluations_separate {x x' : PolarizedPeriodData p j s → M.toint_102.W}
    (h : ∀ ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p), witt_period_evaluation ξ x = witt_period_evaluation ξ x') : x = x' :=
  sub_eq_zero.1 <| eq_zero_of_witt_evaluations_zero fun ξ => by simpa [witt_period_evaluation, smul_sub, sub_eq_zero] using h ξ

theorem witt_evaluation_map (ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) (f : M.toint_102.admissible_endomorphisms)
    (x : PolarizedPeriodData p j s → M.toint_102.W) :
    witt_period_evaluation ξ (fun I => f.1 (x I)) = f.1 (witt_period_evaluation ξ x) := by
  simp [witt_period_evaluation, map_sum]

theorem witt_period_eval_mem {S : M.Sub Unit} {x : PolarizedPeriodData p j s → M.toint_102.W} (h : ∀ I, (fun _ : Unit => x I) ∈ S.1)
    (ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) : (fun _ : Unit => witt_period_evaluation ξ x) ∈ S.1 := by
  convert S.1.sum_mem fun I (_ : I ∈ Finset.univ) =>
    S.1.smul_mem (PolynomialElimination_2.ev (preserves_product_and_polynomial p) (relation_term_degree j) ξ (MvPolynomial.monomial I.1 1)) (h I) using 1
  funext
  simp [witt_period_evaluation]

theorem polarized_coordinate_mem {ι : Type} (G : MonodromySubspaceConditions M ι) {H : Set ι} {x : PolarizedPeriodData p j s → M.toint_102.W}
    (h : ∀ ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p), (fun _ : Unit => witt_period_evaluation ξ x) ∈ (G.fg_adjoin_and_is_transcendence_basis H).1)
    (I : PolarizedPeriodData p j s) :
    (fun _ : Unit => x I) ∈ (G.fg_adjoin_and_is_transcendence_basis H).1 := by
  rw [power_series_sub_mem G]
  exact congrFun (witt_period_evaluations_separate (x := fun I => (G.thi_100 H).1 (x I)) fun ξ => by
    rw [witt_evaluation_map, (power_series_sub_mem G).1 (h ξ)]) I
end Values

section Degree
variable (w : SubobjectIntervalQuotient M j c) {s : B → ℕ}

def period_index_transform (I : PolarizedPeriodData p j s) (h : B → ℕ) : B → ℕ :=
  fun β => h β * p ^ j β + s β - PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I.1 β

theorem period_transform_apply (d : B → ℕ) (x : PolarizedPeriodData p j s → M.toint_102.W) (I : PolarizedPeriodData p j s) :
    endomorphism_matrix_action (w.coefficient_bound_of_algebraic_independence s d) x I = (w.G.thi_100 {h | period_index_transform I h = d}).1 (x I) := by
  classical
  have e : {h : B → ℕ | ∀ β, h β * p ^ j β + s β = d β + PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I.1 β} =
      {h | period_index_transform I h = d} := by
    ext h
    simp only [Set.mem_ofPred_eq, funext_iff, period_index_transform]
    exact forall_congr' fun β => by have := I.2 β; omega
  rw [endomorphism_matrix_apply, Finset.sum_eq_single I
    (fun I' _ hI => by simp [SubobjectIntervalQuotient.coefficient_bound_of_algebraic_independence, Matrix.diagonal_apply_ne _ hI.symm]) (by simp),
    SubobjectIntervalQuotient.coefficient_bound_of_algebraic_independence, Matrix.diagonal_apply_eq, e]

omit [Fintype B] [Fact p.Prime] in
theorem period_index_bounds (I : PolarizedPeriodData p j s) (h : B → ℕ) (β : B) :
    h β * p ^ j β ≤ period_index_transform I h β ∧ period_index_transform I h β ≤ h β * p ^ j β + s β := by
  have := I.2 β
  constructor <;> simp only [period_index_transform] <;> omega

variable {A : M.Sub (PolarizedPeriodData p j s)} {r : ℝ} (Z : MonicPolynomialSystem A r)

theorem representative_endomorphism_action (hA : ∀ d, A.matrix_image_submodule (w.coefficient_bound_of_algebraic_independence s d) ≤ A) :
    ∃ G : MonodromySubspaceConditions Z.N (B → ℕ), ∀ d y, Z.rep ((G.π d).1 y) = endomorphism_matrix_action (w.coefficient_bound_of_algebraic_independence s d) (Z.rep y) := by
  classical
  choose g hg using fun d => Z.op _ (hA d)
  let D := Finset.image₂ (period_index_transform (p := p) (j := j) (s := s)) Finset.univ w.G.π.support
  have h_loc_22450 I h (hh : h ∈ w.G.π.support) : period_index_transform I h ∈ D :=
    Finset.mem_image₂_of_mem (Finset.mem_univ I) hh
  have reweight_variable_family d y I : Z.rep ((g d).1 y) I = (w.G.thi_100 {h | period_index_transform I h = d}).1 (Z.rep y I) := by
    rw [hg, period_transform_apply]
  have mul d d' y I : Z.rep ((g d * g d').1 y) I =
      (w.G.thi_100 ({h | period_index_transform I h = d} ∩ {h | period_index_transform I h = d'})).1 (Z.rep y I) := by
    show Z.rep ((g d).1 ((g d').1 y)) I = _
    rw [reweight_variable_family, reweight_variable_family, frame_projection_comp_eq_intersection]
  have off d (hd : d ∉ D) : g d = 0 := Z.admissible_endomorphism_ext_1 fun y => funext fun I => by
    rw [reweight_variable_family, frame_matrix_eq_zero_of_disjoint (s := {h | period_index_transform I h = d}) _ fun h hh e => hd (e ▸ h_loc_22450 I h hh)]
    simp
  refine ⟨{ π := Finsupp.onFinset D g fun d hd => by_contra fun h => hd (off d h)
            idem := fun d => ?_, ske_100 := fun d d' hdd' => ?_, total := ?_ }, hg⟩
  · exact Z.admissible_endomorphism_ext_1 fun y => funext fun I => by
      rw [Finsupp.onFinset_apply, mul, Set.inter_self, reweight_variable_family]
  · refine Z.admissible_endomorphism_ext_1 fun y => funext fun I => ?_
    rw [Finsupp.onFinset_apply, Finsupp.onFinset_apply, mul,
      Set.eq_empty_of_forall_notMem (s := {h | period_index_transform I h = d} ∩ {h | period_index_transform I h = d'})
        fun h e => hdd' (e.1.symm.trans e.2), frame_matrix_empty]
    simp
  · rw [Finsupp.onFinset_sum _ fun _ => rfl]
    refine Z.admissible_endomorphism_ext_1 fun y => funext fun I => ?_
    have e := LinearMap.congr_fun (congrArg Subtype.val (sum_frame_fibers_eq_one w.G _ (h_loc_22450 I))) (Z.rep y I)
    simp only [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum, Finset.sum_apply,
      reweight_variable_family] at e ⊢
    simp [e]
end Degree

variable {w : SubobjectIntervalQuotient M j c} {s : B → ℕ} (C : FilteredMatrixExpansion w s) {r : ℝ} (Z : MonicPolynomialSystem C.𝕄 r)

structure WittRepresentationCompatibility (a : PeriodicTranslationRepresentation Z.N j) : Prop where
  parabolic_conjugation_integrality : ∀ d y, Z.rep ((a.G.π d).1 y) = endomorphism_matrix_action (w.coefficient_bound_of_algebraic_independence _ d) (Z.rep y)
  val : ∀ (ξ ε : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) y,
    witt_period_evaluation ξ (Z.rep ((complex_coordinate_components a.T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (witt_period_evaluation (ξ + ε) (Z.rep y))

theorem exists_gram_form_of_smooth_coordinates : ∃ T : PolynomialElimination_2.Mat_100 (relation_term_degree j) →₀ Z.N.toint_102.admissible_endomorphisms,
    (∀ J y, Z.rep ((T J).1 y) = endomorphism_matrix_action (C.τ J) (Z.rep y)) ∧
      ∀ (ξ ε : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) y,
      witt_period_evaluation ξ (Z.rep ((complex_coordinate_components T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (witt_period_evaluation (ξ + ε) (Z.rep y)) := by
  classical
  choose t ht using fun J => Z.op (C.τ J) (C.trace_span_of_paired_scalars J)
  have hT J (blo_104 : t J ≠ 0) : J ∈ C.τ.support := Finsupp.mem_support_iff.2 fun h0 =>
    blo_104 (Z.admissible_endomorphism_ext_1 fun y => by rw [ht, h0]; funext I; simp [endomorphism_matrix_apply])
  refine ⟨Finsupp.onFinset _ t hT, ht, fun ξ ε y => ?_⟩
  rw [← C.val _ (Z.rep_mem y) ξ ε, complex_coordinate_components, PolynomialElimination_2.val,
    Finsupp.onFinset_sum _ fun _ => smul_zero _]
  simp [Finsupp.sum, map_sum, ht]

theorem witt_translation_compatibility : ∃ a : PeriodicTranslationRepresentation Z.N j, WittRepresentationCompatibility C Z a := by
  obtain ⟨G, hG⟩ := representative_endomorphism_action w Z C.eventually_filtration_succ_eq
  obtain ⟨T, pol_110, polynomial_relation_iff⟩ := exists_gram_form_of_smooth_coordinates C Z
  refine ⟨⟨G, T, ⟨?_, fun ε ε' => ?_⟩, fun I d => ?_⟩, ⟨hG, polynomial_relation_iff⟩⟩
  · exact Z.admissible_endomorphism_ext_1 fun y => by rw [pol_110, C.zero _ (Z.rep_mem y)]; rfl
  · refine Z.admissible_endomorphism_ext_1 fun y => witt_period_evaluations_separate fun ξ => ?_
    change witt_period_evaluation ξ (Z.rep ((complex_coordinate_components T (ε + ε')).1 y)) = witt_period_evaluation ξ (Z.rep ((complex_coordinate_components T ε).1 ((complex_coordinate_components T ε').1 y)))
    rw [polynomial_relation_iff, polynomial_relation_iff, polynomial_relation_iff, ← add_assoc]
    conv_lhs => rw [← mul_inv_cancel_left (w.U (ξ + ε)) (w.U (ξ + ε + ε')), ← mul_assoc]
    rfl
  · refine Z.admissible_endomorphism_ext_1 fun y => ?_
    change Z.rep ((T I).1 ((G.π d).1 y)) = Z.rep ((G.π _).1 ((T I).1 y))
    simp only [pol_110, hG]
    exact C.hom _ (Z.rep_mem y) I d

end Ari_102.Pri_101.prime_power_bound_condition.MeasuredPolynomialSystem
