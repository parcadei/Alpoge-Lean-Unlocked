module

public import P.FgAdjoinAndIsTranscendenceBasis_M32817

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition.MeasuredPolynomialSystem
open Fin_101 int_102

variable {K : Type} [Field K] {M : Fin_101.{0} K} {ι : Type} (G : MonodromySubspaceConditions M ι)

theorem frame_projection_comp_eq_intersection (s s' : Set ι) (v : M.toint_102.W) : (G.thi_100 s).1 ((G.thi_100 s').1 v) = (G.thi_100 (s ∩ s')).1 v :=
  LinearMap.congr_fun (congrArg Subtype.val (G.frame_matrix_mul s s')) v

theorem power_series_sub_mem {s : Set ι} {v : M.toint_102.W} : (fun _ : Unit => v) ∈ (G.fg_adjoin_and_is_transcendence_basis s).1 ↔ (G.thi_100 s).1 v = v := by
  refine ⟨fun ⟨u, _, e⟩ => ?_, fun h => ⟨fun _ => v, trivial, funext fun _ => h⟩⟩
  have e : (G.thi_100 s).1 (u ()) = v := congrFun e ()
  rw [← e, frame_projection_comp_eq_intersection, Set.inter_self]

theorem frame_coordinate_mem_1 (s : Set ι) (v : M.toint_102.W) : (fun _ : Unit => (G.thi_100 s).1 v) ∈ (G.fg_adjoin_and_is_transcendence_basis s).1 :=
  ⟨fun _ => v, trivial, rfl⟩

theorem frame_matrix_empty : G.thi_100 ∅ = 0 := by simp [MonodromySubspaceConditions.thi_100]

theorem mem_adjoin_of_vanishing_projections {s : Set ι} {v : M.toint_102.W} (h : ∀ i, i ∉ s → (G.π i).1 v = 0) :
    (fun _ : Unit => v) ∈ (G.fg_adjoin_and_is_transcendence_basis s).1 := by
  have split : G.thi_100 s + G.thi_100 sᶜ = 1 := by rw [← G.frame_matrix_disjoint_union disjoint_compl_right, Set.union_compl_self, G.frame_measure_univ]
  have off : (G.thi_100 sᶜ).1 v = 0 := by
    rw [MonodromySubspaceConditions.thi_100, Finsupp.sum, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    exacts [h i hi, rfl]
  have sum : (G.thi_100 s).1 v + (G.thi_100 sᶜ).1 v = v := LinearMap.congr_fun (congrArg Subtype.val split) v
  rwa [off, add_zero, ← power_series_sub_mem] at sum

theorem map_coordinate_mem {s s' : Set ι} {f : M.toint_102.admissible_endomorphisms} (hf : ∀ i ∈ s, ∀ i', i' ∉ s' → G.π i' * f * G.π i = 0)
    {v : M.toint_102.W} (wed_100 : (fun _ : Unit => v) ∈ (G.fg_adjoin_and_is_transcendence_basis s).1) : (fun _ : Unit => f.1 v) ∈ (G.fg_adjoin_and_is_transcendence_basis s').1 := by
  refine G.transform_le_of_singletons (f := f) (fun i hi => ?_) ⟨_, wed_100, rfl⟩
  rintro _ ⟨_, ⟨u, -, rfl⟩, rfl⟩
  refine mem_adjoin_of_vanishing_projections G (v := f.1 ((G.thi_100 {i}).1 (u ()))) fun i' hi' => ?_
  rw [G.frame_matrix_singleton]
  exact LinearMap.congr_fun (congrArg Subtype.val (hf i hi i' hi')) (u ())

theorem sum_frame_fibers_eq_one {δ : Type} (φ : ι → δ) {D : Finset δ} (hD : ∀ i ∈ G.π.support, φ i ∈ D) :
    ∑ d ∈ D, G.thi_100 {i | φ i = d} = 1 := by
  classical
  rw [← G.total]
  simp only [MonodromySubspaceConditions.thi_100, Finsupp.sum, Set.mem_ofPred_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single (φ i) (fun d _ hd => ite_eq_right hd.symm) fun h => absurd (hD i hi) h, ite_eq_left rfl]

theorem frame_matrix_eq_zero_of_disjoint {s : Set ι} (h : ∀ i ∈ G.π.support, i ∉ s) : G.thi_100 s = 0 :=
  Finset.sum_eq_zero fun i hi => ite_eq_right (h i hi)

end Ari_102.Pri_101.prime_power_bound_condition.MeasuredPolynomialSystem
