module

public import Mathlib

@[expose] public section

open scoped OnePoint
open Matrix
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PairedGeneratorFrames

variable {K : Type*} [Field K]

def rep : OnePoint K → Fin 2 → K
  | OnePoint.infty => ![1, 0]
  | (s : K) => ![s, 1]

@[simp] theorem rep_infinity_eq_first_basis : rep (∞ : OnePoint K) = ![1, 0] := rfl

@[simp] theorem eventually_rep_mk_eq (s : K) : rep (s : OnePoint K) = ![s, 1] := rfl

def plucker_coordinates (x y : Fin 2 → K) : K := x 0 * y 1 - x 1 * y 0

theorem plucker_eq_zero_iff_eq {s t : OnePoint K} : plucker_coordinates (rep s) (rep t) = 0 ↔ s = t := by
  cases s <;> cases t <;> simp [plucker_coordinates, sub_eq_zero]

theorem plucker_smul_left (r : K) (x y : Fin 2 → K) : plucker_coordinates (r • x) y = r * plucker_coordinates x y := by
  simp only [plucker_coordinates, Pi.smul_apply, smul_eq_mul]; ring

theorem plucker_coordinates_mul_vec (M : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 → K) :
    plucker_coordinates (M *ᵥ x) (M *ᵥ y) = M.det * plucker_coordinates x y := by
  simp [plucker_coordinates, det_fin_two]; ring

private theorem rep_ne_zero (c : OnePoint K) : rep c ≠ 0 := by
  cases c <;> simp [← List.ofFn_inj]

private theorem mul_vec_rep_ne_zero (γ : GL (Fin 2) K) (c : OnePoint K) :
    γ.val *ᵥ rep c ≠ 0 := by
  simpa [Units.smul_def, smul_eq_mulVec] using (smul_ne_zero_iff_ne γ).mpr (rep_ne_zero c)

variable [DecidableEq K]

private theorem one_point_equiv_projectivization_apply (c : OnePoint K) :
    OnePoint.equivProjectivization K c = Projectivization.mk K (rep c) (rep_ne_zero c) := by
  cases c <;> rfl

private theorem projectivization_smul_eq_mk (γ : GL (Fin 2) K) (c : OnePoint K) :
    OnePoint.equivProjectivization K (γ • c) =
      Projectivization.mk K (γ.val *ᵥ rep c) (mul_vec_rep_ne_zero γ c) := by
  rw [OnePoint.equivProjectivization_smul, one_point_equiv_projectivization_apply, Projectivization.smul_mk]
  simp [Units.smul_def, smul_eq_mulVec]

theorem exists_smul_projective_rep (γ : GL (Fin 2) K) (c : OnePoint K) :
    ∃ r : K, r ≠ 0 ∧ γ.val *ᵥ rep c = r • rep (γ • c) := by
  have h := (projectivization_smul_eq_mk γ c).symm.trans (one_point_equiv_projectivization_apply (γ • c))
  obtain ⟨r, hr⟩ := (Projectivization.mk_eq_mk_iff' _ _ _ _ _).1 h
  refine ⟨r, fun h0 => mul_vec_rep_ne_zero γ c ?_, hr.symm⟩
  rw [← hr, h0, zero_smul]

theorem projective_smul_eq_of_rep {γ : GL (Fin 2) K} {c d : OnePoint K} {r : K}
    (h : γ.val *ᵥ rep c = r • rep d) : γ • c = d := by
  apply (OnePoint.equivProjectivization K).injective
  rw [projectivization_smul_eq_mk, one_point_equiv_projectivization_apply, Projectivization.mk_eq_mk_iff']
  exact ⟨r, h.symm⟩

theorem exists_projective_triple_map {s t u : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    ∃ γ : GL (Fin 2) K, γ • (∞ : OnePoint K) = s ∧ γ • ((0 : K) : OnePoint K) = t ∧
      γ • ((1 : K) : OnePoint K) = u := by
  set x := rep s; set y := rep t
  have hw : plucker_coordinates x y ≠ 0 := fun h => h₁ (plucker_eq_zero_iff_eq.1 h)
  set a := plucker_coordinates (rep u) y / plucker_coordinates x y; set b := plucker_coordinates x (rep u) / plucker_coordinates x y
  let M : Matrix (Fin 2) (Fin 2) K := !![a * x 0, b * y 0; a * x 1, b * y 1]
  have hM : M.det ≠ 0 := by
    rw [show M.det = a * b * plucker_coordinates x y by simp [M, det_fin_two, plucker_coordinates]; ring]
    exact mul_ne_zero (mul_ne_zero (div_ne_zero (fun h => h₃ (plucker_eq_zero_iff_eq.1 h).symm) hw)
      (div_ne_zero (fun h => h₂ (plucker_eq_zero_iff_eq.1 h)) hw)) hw
  have key : ∀ i, a * x i + b * y i = rep u i := by
    intro i
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hw]
    fin_cases i <;> simp [plucker_coordinates] <;> ring
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M hM, projective_smul_eq_of_rep (r := a) ?_,
    projective_smul_eq_of_rep (r := b) ?_, projective_smul_eq_of_rep (r := 1) ?_⟩ <;>
    ext i <;> fin_cases i <;> simp [M, key]
  all_goals exact Or.inl rfl

theorem exists_ordered_coprime_sum {s t u s' t' u' : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ γ : GL (Fin 2) K, γ • s = s' ∧ γ • t = t' ∧ γ • u = u' := by
  obtain ⟨α, rfl, rfl, rfl⟩ := exists_projective_triple_map h₁ h₂ h₃
  obtain ⟨β, rfl, rfl, rfl⟩ := exists_projective_triple_map h₁' h₂' h₃'
  exact ⟨β * α⁻¹, by simp [mul_smul]⟩

end Ari_102.PrimeLocalAnalysis.PairedGeneratorFrames
