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

variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : Fin_101.{0} (preserves_product_and_polynomial p)} {c : ℕ}

section Values
variable {s : B → ℕ}

theorem witt_period_sub (ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) (x x' : PolarizedPeriodData p j s → M.toint_102.W) : witt_period_evaluation ξ (x - x') = witt_period_evaluation ξ x - witt_period_evaluation ξ x' := by
  simp only [witt_period_evaluation, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

theorem witt_period_evaluations_separate {x x' : PolarizedPeriodData p j s → M.toint_102.W} (h : ∀ ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p), witt_period_evaluation ξ x = witt_period_evaluation ξ x') : x = x' :=
  sub_eq_zero.1 (eq_zero_of_witt_evaluations_zero fun ξ => by rw [witt_period_sub, h, sub_self])

theorem witt_evaluation_map (ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) (f : M.toint_102.admissible_endomorphisms) (x : PolarizedPeriodData p j s → M.toint_102.W) :
    witt_period_evaluation ξ (fun I => f.1 (x I)) = f.1 (witt_period_evaluation ξ x) := by
  simp only [witt_period_evaluation, map_sum, map_smul]

theorem witt_period_eval_mem {S : M.Sub Unit} {x : PolarizedPeriodData p j s → M.toint_102.W} (h : ∀ I, (fun _ : Unit => x I) ∈ S.1)
    (ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) : (fun _ : Unit => witt_period_evaluation ξ x) ∈ S.1 := by
  have sum := S.1.sum_mem (t := Finset.univ) fun I _ =>
    S.1.smul_mem (PolynomialElimination_2.ev (preserves_product_and_polynomial p) (relation_term_degree j) ξ (MvPolynomial.monomial I.1 1)) (h I)
  exact Set.mem_of_eq_of_mem (funext fun _ => by simp only [witt_period_evaluation, Finset.sum_apply, Pi.smul_apply]) sum

theorem polarized_coordinate_mem {ι : Type} (G : MonodromySubspaceConditions M ι) {H : Set ι} {x : PolarizedPeriodData p j s → M.toint_102.W}
    (h : ∀ ξ : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p), (fun _ : Unit => witt_period_evaluation ξ x) ∈ (G.fg_adjoin_and_is_transcendence_basis H).1) (I : PolarizedPeriodData p j s) :
    (fun _ : Unit => x I) ∈ (G.fg_adjoin_and_is_transcendence_basis H).1 :=
  (power_series_sub_mem G).2 (congrFun (witt_period_evaluations_separate fun ξ => (witt_evaluation_map ξ (G.thi_100 H) x).trans ((power_series_sub_mem G).1 (h ξ))) I)
end Values

section Degree
variable (w : SubobjectIntervalQuotient M j c) {s : B → ℕ}

theorem period_component_apply_1 (d : B → ℕ) (x : PolarizedPeriodData p j s → M.toint_102.W) (I : PolarizedPeriodData p j s) : endomorphism_matrix_action (w.coefficient_bound_of_algebraic_independence s d) x I =
    (w.G.thi_100 {h | ∀ β, h β * p ^ j β + s β = d β + PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I.1 β}).1 (x I) := by
  classical
  rw [endomorphism_matrix_apply, Finset.sum_eq_single I (fun I' _ hI => ?_) fun h => absurd (Finset.mem_univ I) h]
  · rw [SubobjectIntervalQuotient.coefficient_bound_of_algebraic_independence, Matrix.diagonal_apply_eq]
  · rw [SubobjectIntervalQuotient.coefficient_bound_of_algebraic_independence, Matrix.diagonal_apply_ne _ hI.symm]
    rfl

def period_index_transform (I : PolarizedPeriodData p j s) (h : B → ℕ) : B → ℕ := fun β => h β * p ^ j β + s β - PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I.1 β

theorem period_transform_apply (d : B → ℕ) (x : PolarizedPeriodData p j s → M.toint_102.W) (I : PolarizedPeriodData p j s) :
    endomorphism_matrix_action (w.coefficient_bound_of_algebraic_independence s d) x I = (w.G.thi_100 {h | period_index_transform I h = d}).1 (x I) := by
  have sta_101 : {h : B → ℕ | ∀ β, h β * p ^ j β + s β = d β + PolynomialElimination_2.exists_ring_maps_with_nilpotent_images p I.1 β} = {h | period_index_transform I h = d} := by
    ext h
    simp only [Set.mem_ofPred_eq, period_index_transform, funext_iff]
    exact forall_congr' fun β => by have := I.2 β; omega
  rw [period_component_apply_1, sta_101]

omit [Fintype B] [Fact p.Prime] in
theorem period_index_bounds (I : PolarizedPeriodData p j s) (h : B → ℕ) (β : B) :
    h β * p ^ j β ≤ period_index_transform I h β ∧ period_index_transform I h β ≤ h β * p ^ j β + s β := by
  have := I.2 β
  simp only [period_index_transform]
  omega

variable {A : M.Sub (PolarizedPeriodData p j s)} {r : ℝ} (Z : MonicPolynomialSystem A r)

theorem representative_endomorphism_action (hA : ∀ d, A.matrix_image_submodule (w.coefficient_bound_of_algebraic_independence s d) ≤ A) :
    ∃ G : MonodromySubspaceConditions Z.N (B → ℕ), ∀ d y, Z.rep ((G.π d).1 y) = endomorphism_matrix_action (w.coefficient_bound_of_algebraic_independence s d) (Z.rep y) := by
  classical
  choose g hg using fun d => Z.op (w.coefficient_bound_of_algebraic_independence s d) (hA d)
  let D : Finset (B → ℕ) := Finset.image₂ period_index_transform (Finset.univ : Finset (PolarizedPeriodData p j s)) w.G.π.support
  have off : ∀ d, g d ≠ 0 → d ∈ D := fun d => Not.imp_symm fun hd => Z.admissible_endomorphism_ext_1 fun y => funext fun I => by
    have zero : w.G.thi_100 {h | period_index_transform I h = d} = 0 := frame_matrix_eq_zero_of_disjoint w.G fun h hh (e : period_index_transform I h = d) =>
      hd (e ▸ Finset.mem_image₂_of_mem (Finset.mem_univ I) hh)
    rw [hg, period_transform_apply, zero]
    exact (congrFun Z.rep.map_zero I).symm
  have mul : ∀ d d' y I, Z.rep ((g d * g d').1 y) I =
      (w.G.thi_100 ({h | period_index_transform I h = d} ∩ {h | period_index_transform I h = d'})).1 (Z.rep y I) := fun d d' y I => by
    rw [← frame_projection_comp_eq_intersection, ← period_transform_apply, ← period_transform_apply, ← hg, ← hg]
    rfl
  refine ⟨⟨Finsupp.onFinset D g off, fun d => Z.admissible_endomorphism_ext_1 fun y => funext fun I => ?_,
    fun d d' hd => Z.admissible_endomorphism_ext_1 fun y => funext fun I => ?_, Z.admissible_endomorphism_ext_1 fun y => funext fun I => ?_⟩, hg⟩
  · rw [Finsupp.onFinset_apply, mul, Set.inter_self, hg, period_transform_apply]
  · have empty : {h | period_index_transform I h = d} ∩ {h | period_index_transform I h = d'} = ∅ :=
      Set.eq_empty_of_forall_notMem fun h hh => hd (hh.1.symm.trans hh.2)
    rw [Finsupp.onFinset_apply, Finsupp.onFinset_apply, mul, empty, frame_matrix_empty]
    exact (congrFun Z.rep.map_zero I).symm
  · have total := sum_frame_fibers_eq_one w.G (period_index_transform I) (D := D) fun h hh => Finset.mem_image₂_of_mem (Finset.mem_univ I) hh
    rw [Finsupp.onFinset_sum _ fun _ => rfl, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum,
      Finset.sum_apply]
    simp only [hg, period_transform_apply]
    rw [← LinearMap.sum_apply, ← AddSubmonoidClass.coe_finsetSum, total]
    rfl
end Degree

variable {w : SubobjectIntervalQuotient M j c} {s : B → ℕ} (C : FilteredMatrixExpansion w s) {r : ℝ} (Z : MonicPolynomialSystem C.𝕄 r)

structure WittRepresentationCompatibility (a : PeriodicTranslationRepresentation Z.N j) : Prop where
  parabolic_conjugation_integrality : ∀ d y, Z.rep ((a.G.π d).1 y) = endomorphism_matrix_action (w.coefficient_bound_of_algebraic_independence _ d) (Z.rep y)
  val : ∀ (ξ ε : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) y,
    witt_period_evaluation ξ (Z.rep ((complex_coordinate_components a.T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (witt_period_evaluation (ξ + ε) (Z.rep y))

theorem exists_gram_form_of_smooth_coordinates : ∃ T : PolynomialElimination_2.Mat_100 (relation_term_degree j) →₀ Z.N.toint_102.admissible_endomorphisms,
    (∀ J y, Z.rep ((T J).1 y) = endomorphism_matrix_action (C.τ J) (Z.rep y)) ∧ ∀ (ξ ε : PolynomialElimination_2.WittCoordinateLift p B (preserves_product_and_polynomial p)) y,
      witt_period_evaluation ξ (Z.rep ((complex_coordinate_components T ε).1 y)) = ((w.U ξ)⁻¹ * w.U (ξ + ε)).1.1 (witt_period_evaluation (ξ + ε) (Z.rep y)) := by
  choose g hg using fun J => Z.op (C.τ J) (C.trace_span_of_paired_scalars J)
  have off : ∀ J, g J ≠ 0 → J ∈ C.τ.support := fun J => Not.imp_symm fun blo_104 => Z.admissible_endomorphism_ext_1 fun y => by
    rw [hg, Finsupp.notMem_support_iff.1 blo_104]
    exact funext fun I => by simp [endomorphism_matrix_apply]
  refine ⟨Finsupp.onFinset _ g off, hg, fun ξ ε y => ?_⟩
  rw [← C.val _ (Z.rep_mem y), complex_coordinate_components, PolynomialElimination_2.val, Finsupp.onFinset_sum _ fun _ => smul_zero _,
    AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply, map_sum, Finsupp.sum]
  refine congrArg _ (Finset.sum_congr rfl fun J _ => ?_)
  rw [← hg, ← map_smul]
  rfl

theorem witt_translation_compatibility : ∃ a : PeriodicTranslationRepresentation Z.N j, WittRepresentationCompatibility C Z a := by
  obtain ⟨G, hG⟩ := representative_endomorphism_action w Z C.eventually_filtration_succ_eq
  obtain ⟨T, hT, val⟩ := exists_gram_form_of_smooth_coordinates C Z
  refine ⟨⟨G, T, ⟨Z.admissible_endomorphism_ext_1 fun y => (hT 0 y).trans (C.zero _ (Z.rep_mem y)), fun ε ε' => ?_⟩, fun J d => ?_⟩,
    hG, val⟩
  · refine Z.admissible_endomorphism_ext_1 fun y => witt_period_evaluations_separate fun ξ => (val ξ _ y).trans (Eq.symm ?_)
    have cocycle : (w.U ξ)⁻¹ * w.U (ξ + ε) * ((w.U (ξ + ε))⁻¹ * w.U (ξ + ε + ε')) =
        (w.U ξ)⁻¹ * w.U (ξ + ε + ε') := by group
    refine (val ξ ε ((complex_coordinate_components T ε').1 y)).trans ?_
    rw [val, ← add_assoc, ← cocycle]
    rfl
  · refine Z.admissible_endomorphism_ext_1 fun y => ((hT J _).trans ?_).trans (hG _ _).symm
    rw [hG, hT]
    exact C.hom _ (Z.rep_mem y) J d

end Ari_102.Pri_101.prime_power_bound_condition.MeasuredPolynomialSystem
