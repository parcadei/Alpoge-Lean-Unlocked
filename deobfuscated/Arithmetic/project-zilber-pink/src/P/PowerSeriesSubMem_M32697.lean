module

public import P.FgAdjoinAndIsTranscendenceBasis_M32817

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition.MeasuredPolynomialSystem
open Fin_101 int_102

variable {K : Type} [Field K] {M : Fin_101.{0} K} {ι : Type} (G : MonodromySubspaceConditions M ι)

theorem frame_projection_comp_eq_intersection (s s' : Set ι) (v : M.toint_102.W) : (G.thi_100 s).1 ((G.thi_100 s').1 v) = (G.thi_100 (s ∩ s')).1 v := by
  rw [← G.frame_matrix_mul]; rfl

theorem power_series_sub_mem {s : Set ι} {v : M.toint_102.W} :
    (fun _ : Unit => v) ∈ (G.fg_adjoin_and_is_transcendence_basis s).1 ↔ (G.thi_100 s).1 v = v := by
  refine ⟨fun ⟨x, _, hx⟩ => ?_, fun h => ⟨fun _ => v, trivial, funext fun _ => h⟩⟩
  obtain rfl : (G.thi_100 s).1 (x ()) = v := congrFun hx ()
  rw [frame_projection_comp_eq_intersection, Set.inter_self]

theorem frame_coordinate_mem_1 (s : Set ι) (v : M.toint_102.W) : (fun _ : Unit => (G.thi_100 s).1 v) ∈ (G.fg_adjoin_and_is_transcendence_basis s).1 :=
  ⟨fun _ => v, trivial, rfl⟩

theorem frame_matrix_empty : G.thi_100 ∅ = 0 := by
  simp [MonodromySubspaceConditions.thi_100]

theorem mem_adjoin_of_vanishing_projections {s : Set ι} {v : M.toint_102.W} (h : ∀ i, i ∉ s → (G.π i).1 v = 0) :
    (fun _ : Unit => v) ∈ (G.fg_adjoin_and_is_transcendence_basis s).1 := by
  have h0 : (G.thi_100 sᶜ).1 v = 0 := by
    simp only [MonodromySubspaceConditions.thi_100, Finsupp.sum, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by split_ifs; exacts [h i ‹_›, rfl]
  refine (power_series_sub_mem G).2 ?_
  simpa [h0] using LinearMap.congr_fun (congrArg Subtype.val (by
    rw [← G.frame_matrix_disjoint_union disjoint_compl_right, Set.union_compl_self, G.frame_measure_univ] :
      G.thi_100 s + G.thi_100 sᶜ = 1)) v

theorem map_coordinate_mem {s s' : Set ι} {f : M.toint_102.admissible_endomorphisms}
    (hf : ∀ i ∈ s, ∀ i', i' ∉ s' → G.π i' * f * G.π i = 0) {v : M.toint_102.W}
    (wed_100 : (fun _ : Unit => v) ∈ (G.fg_adjoin_and_is_transcendence_basis s).1) : (fun _ : Unit => f.1 v) ∈ (G.fg_adjoin_and_is_transcendence_basis s').1 := by
  refine G.transform_le_of_singletons (fun i hi => ?_) ⟨fun _ => v, wed_100, rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  have hw : (G.π i).1 (x ()) = x () := by
    rw [← G.frame_matrix_singleton]; exact (power_series_sub_mem G (v := x ())).1 hx
  refine mem_adjoin_of_vanishing_projections G (v := f.1 (x ())) fun i' hi' => ?_
  rw [← hw]
  exact LinearMap.congr_fun (congrArg Subtype.val (hf i hi i' hi')) (x ())

theorem sum_frame_fibers_eq_one {δ : Type} (φ : ι → δ) {D : Finset δ} (hD : ∀ i ∈ G.π.support, φ i ∈ D) :
    ∑ d ∈ D, G.thi_100 {i | φ i = d} = 1 := by
  rw [← G.total]
  simp only [MonodromySubspaceConditions.thi_100, Finsupp.sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single_of_mem (φ i) (hD i hi)]
  exacts [if_pos rfl, fun b _ hb => if_neg fun h => hb (Eq.symm h)]

theorem frame_matrix_eq_zero_of_disjoint {s : Set ι} (h : ∀ i ∈ G.π.support, i ∉ s) : G.thi_100 s = 0 :=
  Finset.sum_eq_zero fun i hi => if_neg (h i hi)

end Ari_102.Pri_101.prime_power_bound_condition.MeasuredPolynomialSystem
