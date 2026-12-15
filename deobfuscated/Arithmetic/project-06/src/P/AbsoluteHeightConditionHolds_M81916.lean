module
public import P.Sized_M66245

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Field
open MvPolynomial

namespace coordinate_condition_of_specialization

variable {ι : Type} [Fintype ι] [DecidableEq ι] (T : Finset ι)

def jacobian_det (ρ : ι → MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  (Matrix.of fun i l : {i // i ∉ T} => pderiv l.1 (ρ i.1)).det

theorem aeval_jacobian_det {F : Type} [Field F] (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) :
    aeval x (jacobian_det T ρ) =
      (Matrix.of fun i l : {i // i ∉ T} => aeval x (pderiv l.1 (ρ i.1))).det := by
  rw [jacobian_det, AlgHom.map_det]
  rfl

theorem sum_eq_sum_complement_of_vanishing {F : Type} [Field F] (v a : ι → F) (wed_100 : ∀ l ∈ T, v l = 0) :
    ∑ l, v l * a l = ∑ l : {l // l ∉ T}, v l.1 * a l.1 := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun l => l ∈ T) fun l => v l * a l]
  simp [wed_100 _ (Subtype.prop _)]

theorem trivial_kernel_iff_jacobian_ne_zero {F : Type} [Field F] (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) :
    (∀ v : ι → F, (∀ l ∈ T, v l = 0) → (∀ i ∉ T, ∑ l, v l * aeval x (pderiv l (ρ i)) = 0) → v = 0) ↔
      aeval x (jacobian_det T ρ) ≠ 0 := by
  rw [aeval_jacobian_det]
  set M := Matrix.of fun i l : {i // i ∉ T} => aeval x (pderiv l.1 (ρ i.1)) with hM
  constructor
  · intro h dif_105
    obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr dif_105
    let v : ι → F := fun l => if hl : l ∈ T then 0 else u ⟨l, hl⟩
    have h_loc_17048 : ∀ l ∈ T, v l = 0 := fun l hl => by simp [v, hl]
    have wed_100 := h v h_loc_17048 fun i hi => by
      rw [sum_eq_sum_complement_of_vanishing T v _ h_loc_17048]
      have := congrFun hu ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, Pi.zero_apply] at this
      rw [← this]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp [v, l.2, mul_comm]
    apply hu0
    funext l
    have := congrFun wed_100 l.1
    simpa [v, l.2] using this
  · intro dif_105 v h_loc_17048 wed_100
    have hu : M.mulVec (fun l : {l // l ∉ T} => v l.1) = 0 := by
      funext i
      have := wed_100 i.1 i.2
      rw [sum_eq_sum_complement_of_vanishing T v _ h_loc_17048] at this
      simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    have hu0 := Matrix.eq_zero_of_mulVec_eq_zero dif_105 hu
    funext l
    by_cases hl : l ∈ T
    · exact h_loc_17048 l hl
    · simpa using congrFun hu0 ⟨l, hl⟩

end coordinate_condition_of_specialization

open coordinate_condition_of_specialization in
theorem absolute_height_condition_holds_3 : coordinate_condition_of_specialization := by
  intro ι K F _ _ _ T ρ w x hwx hw hx
  classical
  refine ⟨hw, (trivial_kernel_iff_jacobian_ne_zero T ρ w).mpr fun h => ?_⟩
  exact (trivial_kernel_iff_jacobian_ne_zero T ρ x).mp hx.2 (hwx _ h)

end w_arith.V.EffectiveForm_1.Field
