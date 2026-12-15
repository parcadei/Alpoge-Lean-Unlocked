import P.FinitePlaceMatrixBound_M47764

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Matrix
open scoped Classical

namespace has_full_rank
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

def additive_valuation_subring (w : FinitePlace F) : Subring F where
  carrier := {x | w x ≤ 1}
  mul_mem' {a b} ha hb := by
    change w (a * b) ≤ 1
    rw [map_mul]
    exact (mul_le_mul ha hb (by positivity) zero_le_one).trans_eq (one_mul 1)
  one_mem' := by simp
  add_mem' ha hb := (FinitePlace.add_le w _ _).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' ha := by simpa using ha

def matrix_over_valuation_subring (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F) (hM : ∀ i k, w (M i k) ≤ 1) :
    Matrix (Fin n) (Fin n) (additive_valuation_subring w) :=
  Matrix.of fun i k => ⟨M i k, hM i k⟩

lemma map_integral_matrix_2 (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i k, w (M i k) ≤ 1) : (additive_valuation_subring w).subtype.mapMatrix (matrix_over_valuation_subring w M hM) = M := by
  ext i k; rfl

lemma valuation_adjugate_le_one (w : FinitePlace F) (M : Matrix (Fin n) (Fin n) F)
    (hM : ∀ i k, w (M i k) ≤ 1) (i k : Fin n) : w (M.adjugate i k) ≤ 1 := by
  rw [← map_integral_matrix_2 w M hM, ← RingHom.map_adjugate]
  exact ((matrix_over_valuation_subring w M hM).adjugate i k).2

lemma derivation_complement_of_bracket {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : local_matrix_condition_2 w U) : U.det ≠ 0 := by
  intro h
  have := hU.2
  rw [h, map_zero] at this
  exact zero_ne_one this

lemma inv_entry_le_one {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : local_matrix_condition_2 w U) (i k : Fin n) : w (U⁻¹ i k) ≤ 1 := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, map_mul, map_inv₀,
    hU.2, inv_one, one_mul]
  exact valuation_adjugate_le_one w U hU.1 i k

lemma mul_vec_mem_finite_place_subgroup {w : FinitePlace F} {M : Matrix (Fin n) (Fin n) F}
    (hM : ∀ i k, w (M i k) ≤ 1) {y : Fin n → F} (hy : y ∈ finite_place_subgroup n w) :
    M *ᵥ y ∈ finite_place_subgroup n w := by
  intro i
  simp only [Matrix.mulVec, dotProduct]
  exact (additive_valuation_subring w).sum_mem fun j _ => (additive_valuation_subring w).mul_mem (hM i j) (hy j)

lemma mul_vec_mem_finite_place_iff {w : FinitePlace F} {U : Matrix (Fin n) (Fin n) F}
    (hU : local_matrix_condition_2 w U) {y : Fin n → F} : U *ᵥ y ∈ finite_place_subgroup n w ↔ y ∈ finite_place_subgroup n w := by
  refine ⟨fun h => ?_, mul_vec_mem_finite_place_subgroup hU.1⟩
  have := mul_vec_mem_finite_place_subgroup (inv_entry_le_one hU) h
  rwa [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (derivation_complement_of_bracket hU)),
    one_mulVec] at this

end has_full_rank

open has_full_rank in
theorem matrix_has_full_rank : has_full_rank := by
  intro F _ _ n w U B hU
  have hunit : IsUnit U.det := isUnit_iff_ne_zero.mpr (derivation_complement_of_bracket hU)
  constructor
  · have hpre : local_matrix_lattice w (U * B) = local_matrix_lattice w B := by
      ext a
      simp only [local_matrix_lattice, AddSubgroup.mem_comap, LinearMap.toAddMonoidHom_coe,
        Matrix.mulVecLin_apply, ← mulVec_mulVec]
      exact mul_vec_mem_finite_place_iff hU
    show (finite_place_subgroup n w).relIndex (local_matrix_lattice w (U * B)) = (finite_place_subgroup n w).relIndex (local_matrix_lattice w B)
    rw [hpre]
  · let f : (Fin n → F) →+ (Fin n → F) := (Matrix.mulVecLin U).toAddMonoidHom
    have hf : Function.Surjective f := fun y =>
      ⟨U⁻¹ *ᵥ y, by simp [f, mulVec_mulVec, mul_nonsing_inv _ hunit]⟩
    have hpre : local_matrix_lattice w (B * U) = (local_matrix_lattice w B).comap f := by
      ext a
      simp [local_matrix_lattice, f, mulVec_mulVec]
    have hint : finite_place_subgroup n w = (finite_place_subgroup n w).comap f := by
      ext a
      simp only [AddSubgroup.mem_comap, f, LinearMap.toAddMonoidHom_coe, Matrix.mulVecLin_apply]
      exact (mul_vec_mem_finite_place_iff hU).symm
    show (finite_place_subgroup n w).relIndex (local_matrix_lattice w (B * U)) = (finite_place_subgroup n w).relIndex (local_matrix_lattice w B)
    rw [hpre]
    conv_lhs => rw [hint]
    rw [AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self_of_surjective hf]

end w_arith.FixedDegree_1
