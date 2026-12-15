module

public import P.FgAdjoinAndIsTranscendenceBasis_M32817
public import P.TransformSubmoduleBot_M50951

@[expose] public section

noncomputable section
namespace Ari_102.Pri_101.prime_power_bound_condition.PolynomialSupport_4
open Fin_101 int_102

variable {K : Type} [Field K] {M : Fin_101.{0} K} {ι : Type} (G : MonodromySubspaceConditions M ι)

theorem frame_matrix_empty : G.thi_100 ∅ = 0 := by simp [MonodromySubspaceConditions.thi_100]

theorem frame_mul_projection_of_mem {s : Set ι} {i : ι} (h : i ∈ s) : G.thi_100 s * G.π i = G.π i := by
  rw [← G.frame_matrix_singleton, G.frame_matrix_mul, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h)]

theorem frame_mul_projection_of_not_mem {s : Set ι} {i : ι} (h : i ∉ s) : G.thi_100 s * G.π i = 0 := by
  rw [← G.frame_matrix_singleton, G.frame_matrix_mul, Set.inter_singleton_eq_empty.2 h, frame_matrix_empty G]

theorem mul_frame_eq_of_mul_proj_eq {f g : M.toint_102.admissible_endomorphisms} {s : Set ι} (h : ∀ i ∈ s, f * G.π i = g * G.π i) :
    f * G.thi_100 s = g * G.thi_100 s := by
  simp only [MonodromySubspaceConditions.thi_100, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with hi
  · exact h i hi
  · rw [mul_zero, mul_zero]

theorem eq_zero_of_mul_projections_eq_zero {f : M.toint_102.admissible_endomorphisms} (h : ∀ i, f * G.π i = 0) : f = 0 := by
  rw [← mul_one f, ← G.frame_measure_univ, mul_frame_eq_of_mul_proj_eq G (g := 0) fun i _ => by rw [h, zero_mul], zero_mul]

section shift
variable {f : M.toint_102.admissible_endomorphisms} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) {s s' : Set ι}
include h

theorem mul_projection_eq_projected_mul (i : ι) : f * G.π i = G.π (φ i) * f * G.π i := by
  rw [← h, mul_assoc, G.idem]

theorem frame_sandwich_eq_of_maps_to (hs : ∀ i ∈ s, φ i ∈ s') : G.thi_100 s' * f * G.thi_100 s = f * G.thi_100 s :=
  mul_frame_eq_of_mul_proj_eq G fun i hi => by rw [mul_assoc, h, ← mul_assoc, frame_mul_projection_of_mem G (hs i hi)]

theorem frame_sandwich_eq_zero_of_disjoint (hs : ∀ i ∈ s, φ i ∉ s') : G.thi_100 s' * f * G.thi_100 s = 0 := by
  rw [mul_frame_eq_of_mul_proj_eq G (g := 0) fun i hi => by
    rw [mul_assoc, h, ← mul_assoc, frame_mul_projection_of_not_mem G (hs i hi), zero_mul, zero_mul], zero_mul]

theorem relation_weight_constant_on_support (hs : ∀ i ∈ s, φ i ∈ s') : (G.fg_adjoin_and_is_transcendence_basis s).transform_submodule f ≤ G.fg_adjoin_and_is_transcendence_basis s' :=
  (G.map_adjoin_le_adjoin_image (mul_projection_eq_projected_mul G h) s).trans (G.span_mono_of_nonzero_mem fun _ ⟨i, hi, e⟩ _ => e ▸ hs i hi)

end shift

def endomorphisms_mapping_between (A B : M.Sub Unit) : Submodule K M.toint_102.admissible_endomorphisms where
  carrier := {f | A.transform_submodule f ≤ B}
  add_mem' {f g} hf hg := (Sub.transform_add_le_sup f g A).trans (sup_le hf hg)
  zero_mem' := (Sub.transform_zero A).trans_le bot_le
  smul_mem' c f hf := (Sub.transform_smul_le c f A).trans hf

def weighted_coordinate_set (e' e : M.toint_102.admissible_endomorphisms) : Submodule K M.toint_102.admissible_endomorphisms where
  carrier := {f | e' * f * e = 0}
  add_mem' {f g} (hf : _ = _) (hg : _ = _) := show _ = _ by rw [mul_add, add_mul, hf, hg, add_zero]
  zero_mem' := show _ = _ by rw [mul_zero, zero_mul]
  smul_mem' c f (hf : _ = _) := show _ = _ by rw [mul_smul_comm, smul_mul_assoc, hf, smul_zero]

theorem mem_coordinate_set_iff_mul_zero {e' e f : M.toint_102.admissible_endomorphisms} : f ∈ weighted_coordinate_set e' e ↔ e' * f * e = 0 := .rfl

end Ari_102.Pri_101.prime_power_bound_condition.PolynomialSupport_4
