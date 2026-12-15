module

public import P.TensorPowerEqFamilyComparison_M69513

@[expose] public section

open Finset Filter Topology

namespace Ari_102

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def deriv_eq_sum_of_weighted_sum {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} (T : ∀ i, (∀ v, X i v) → ℚ)
    (z : ∀ v, Σ i, X i v) : ℚ :=
  ∑ i, if h : ∀ v, (z v).1 = i then T i fun v => h v ▸ (z v).2 else 0

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type}

def tensor_component (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (z : ∀ v, Σ i, W i v) : ℚ :=
  if h : ∀ v, (z v).1 = i then T i fun v => h v ▸ (z v).2 else 0

theorem weighted_deriv_eq_sum (T : ∀ i, (∀ v, W i v) → ℚ) : deriv_eq_sum_of_weighted_sum T = ∑ i, tensor_component T i := by
  funext z
  simp only [deriv_eq_sum_of_weighted_sum, tensor_component, Finset.sum_apply]

theorem sigma_extension_apply (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (x : ∀ v, W i v) :
    tensor_component T i (fun v => ⟨i, x v⟩) = T i x :=
  dite_eq_left fun _ => rfl

theorem index_eq_of_nonzero {T : ∀ i, (∀ v, W i v) → ℚ} {i : ι} {z : ∀ v, Σ i, W i v} (h : tensor_component T i z ≠ 0) (v : V) :
    (z v).1 = i := by
  by_contra wed_100
  exact h (dite_eq_right fun szp_100 => wed_100 (szp_100 v))

theorem sigma_index_eq_of_ne_zero {T : ∀ i, (∀ v, W i v) → ℚ} {i : ι} {z : ∀ v, Σ i, W i v} (h : tensor_component T i z ≠ 0)
    (v : V) : z v ∈ Set.range (Sigma.mk (β := fun i => W i v) i) := by
  obtain rfl := index_eq_of_nonzero h v
  exact ⟨(z v).2, rfl⟩

theorem dependent_family_evaluation [Nonempty V] (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (x : ∀ v, W i v) :
    deriv_eq_sum_of_weighted_sum T (fun v => ⟨i, x v⟩) = T i x := by
  rw [weighted_deriv_eq_sum, Finset.sum_apply, Fintype.sum_eq_single i, sigma_extension_apply]
  intro j hj
  by_contra eva_108
  exact hj (index_eq_of_nonzero eva_108 (Classical.arbitrary V)).symm

theorem exists_common_index_of_ne_zero {T : ∀ i, (∀ v, W i v) → ℚ} {z : ∀ v, Σ i, W i v} (h : deriv_eq_sum_of_weighted_sum T z ≠ 0) :
    ∃ (i : ι) (x : ∀ v, W i v), z = fun v => ⟨i, x v⟩ := by
  rw [weighted_deriv_eq_sum, Finset.sum_apply] at h
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  choose x hx using sigma_index_eq_of_ne_zero hi
  exact ⟨i, x, funext fun v => (hx v).symm⟩

theorem map_bilinear_columns_sigma [∀ i v, Fintype (W i v)] (A : ∀ v, X v → (Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    map_sum_bilinear_columns A (deriv_eq_sum_of_weighted_sum T) = ∑ i, map_sum_bilinear_columns (fun v x y => A v x ⟨i, y⟩) (T i) := by
  classical
  rw [weighted_deriv_eq_sum, bilinear_columns_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_bilinear_columns_comp A (fun v => Sigma.mk (β := fun i => W i v) i) (fun _ => sigma_mk_injective)
    fun _ => sigma_index_eq_of_ne_zero]
  simp only [sigma_extension_apply]

end Ari_102
