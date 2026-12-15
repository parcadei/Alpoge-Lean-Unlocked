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
  induction s using OnePoint.rec <;> induction t using OnePoint.rec <;> simp [plucker_coordinates, sub_eq_zero]

theorem plucker_smul_left (r : K) (x y : Fin 2 → K) : plucker_coordinates (r • x) y = r * plucker_coordinates x y := by
  simp only [plucker_coordinates, Pi.smul_apply, smul_eq_mul]
  ring

theorem plucker_coordinates_mul_vec (M : Matrix (Fin 2) (Fin 2) K) (x y : Fin 2 → K) :
    plucker_coordinates (M *ᵥ x) (M *ᵥ y) = M.det * plucker_coordinates x y := by
  simp only [plucker_coordinates, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]
  ring

variable [DecidableEq K]

theorem exists_smul_projective_rep (γ : GL (Fin 2) K) (c : OnePoint K) :
    ∃ r : K, r ≠ 0 ∧ γ.val *ᵥ rep c = r • rep (γ • c) := by
  have hrep : ∀ c : OnePoint K, ∃ h, OnePoint.equivProjectivization K c = Projectivization.mk K (rep c) h :=
    fun c => by
      induction c using OnePoint.rec
      · exact ⟨_, OnePoint.equivProjectivization_apply_infinity K⟩
      · exact ⟨_, OnePoint.equivProjectivization_apply_coe K _⟩
  obtain ⟨h₁, e₁⟩ := hrep c
  obtain ⟨h₂, e₂⟩ := hrep (γ • c)
  rw [OnePoint.equivProjectivization_smul, e₁, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff] at e₂
  obtain ⟨r, hr⟩ := e₂
  exact ⟨r, r.ne_zero, hr.symm⟩

theorem projective_smul_eq_of_rep {γ : GL (Fin 2) K} {c d : OnePoint K} {r : K}
    (h : γ.val *ᵥ rep c = r • rep d) : γ • c = d := by
  obtain ⟨r', hr', h'⟩ := exists_smul_projective_rep γ c
  have hw : plucker_coordinates (r' • rep (γ • c)) (rep d) = 0 := by
    rw [← h', h, plucker_smul_left]
    simp [plucker_coordinates, mul_comm]
  rw [plucker_smul_left] at hw
  exact plucker_eq_zero_iff_eq.1 ((mul_eq_zero.1 hw).resolve_left hr')

theorem exists_projective_triple_map {s t u : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u) :
    ∃ γ : GL (Fin 2) K, γ • (∞ : OnePoint K) = s ∧ γ • ((0 : K) : OnePoint K) = t ∧
      γ • ((1 : K) : OnePoint K) = u := by
  have hst : plucker_coordinates (rep s) (rep t) ≠ 0 := fun h => h₁ (plucker_eq_zero_iff_eq.1 h)
  have ha : plucker_coordinates (rep u) (rep t) ≠ 0 := fun h => h₃ (plucker_eq_zero_iff_eq.1 h).symm
  have hb : plucker_coordinates (rep s) (rep u) ≠ 0 := fun h => h₂ (plucker_eq_zero_iff_eq.1 h)
  set a := plucker_coordinates (rep u) (rep t) with ha'
  set b := plucker_coordinates (rep s) (rep u) with hb'
  let M : Matrix (Fin 2) (Fin 2) K := !![a * rep s 0, b * rep t 0; a * rep s 1, b * rep t 1]
  have dif_105 : M.det ≠ 0 := by
    have : M.det = a * b * plucker_coordinates (rep s) (rep t) := by
      simp only [M, det_fin_two_of, plucker_coordinates]
      ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero ha hb) hst
  refine ⟨GeneralLinearGroup.mkOfDetNeZero M dif_105, projective_smul_eq_of_rep (r := a) ?_,
    projective_smul_eq_of_rep (r := b) ?_, projective_smul_eq_of_rep (r := plucker_coordinates (rep s) (rep t)) ?_⟩
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct]
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct]
  · ext i
    fin_cases i <;> simp [M, mulVec, dotProduct, ha', hb', plucker_coordinates] <;> ring

theorem exists_ordered_coprime_sum {s t u s' t' u' : OnePoint K} (h₁ : s ≠ t) (h₂ : s ≠ u) (h₃ : t ≠ u)
    (h₁' : s' ≠ t') (h₂' : s' ≠ u') (h₃' : t' ≠ u') :
    ∃ γ : GL (Fin 2) K, γ • s = s' ∧ γ • t = t' ∧ γ • u = u' := by
  obtain ⟨γ, rfl, rfl, rfl⟩ := exists_projective_triple_map h₁ h₂ h₃
  obtain ⟨γ', rfl, rfl, rfl⟩ := exists_projective_triple_map h₁' h₂' h₃'
  exact ⟨γ' * γ⁻¹, by simp [mul_smul], by simp [mul_smul], by simp [mul_smul]⟩

end Ari_102.PrimeLocalAnalysis.PairedGeneratorFrames
