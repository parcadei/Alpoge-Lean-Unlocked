module
public import P.MatrixFourierTransform_M19468

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma matrix_pairing_mul (a b X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    zmod_two_by_two_matrix_pairing (a * X * b) (a * Y * b) = a.det * b.det * zmod_two_by_two_matrix_pairing X Y := by
  simp only [zmod_two_by_two_matrix_pairing, adjugate_fin_two, trace_fin_two, det_fin_two, mul_apply, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  ring

private lemma det_sandwich (a b X : Matrix (Fin 2) (Fin 2) (ZMod p)) : (a * X * b).det = a.det * b.det * X.det := by
  rw [det_mul, det_mul]; ring

private lemma matrix_pairing_adjugate (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) : zmod_two_by_two_matrix_pairing X.adjugate Y.adjugate = zmod_two_by_two_matrix_pairing X Y := by
  simp only [zmod_two_by_two_matrix_pairing, adjugate_fin_two, trace_fin_two, mul_apply, Fin.sum_univ_two,
    of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  ring

private lemma det_adjugate_1 (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : X.adjugate.det = X.det := by
  rw [det_adjugate]; simp

omit [Fact p.Prime] in
private lemma adjugate_involutive : Function.Involutive (fun X : Matrix (Fin 2) (Fin 2) (ZMod p) => X.adjugate) := by
  intro X
  ext i j
  fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two]

private lemma bijective_matrix_sandwich (a b : GL (Fin 2) (ZMod p)) :
    Function.Bijective (fun Y : Matrix (Fin 2) (Fin 2) (ZMod p) => (a : Matrix (Fin 2) (Fin 2) (ZMod p)) * Y * (b : Matrix (Fin 2) (Fin 2) (ZMod p))) := by
  refine ⟨fun Y Z h => ?_, fun Y => ⟨((a⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * Y * ((b⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)), ?_⟩⟩
  · have := congrArg (fun W => ((a⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) * W * ((b⁻¹ : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p))) h
    simpa [mul_assoc] using this
  · simp [mul_assoc]

theorem has_matrix_fourier_expansion.modular_matrix_det_comparison {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ} {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (hF : has_matrix_fourier_expansion F A c) (a b : GL (Fin 2) (ZMod p))
    (hab : (a : Matrix (Fin 2) (Fin 2) (ZMod p)).det * (b : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1) :
    has_matrix_fourier_expansion (fun X => F ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))) A (fun m X => c m ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))) := by
  intro X
  obtain ⟨h1, h2, h3⟩ := hF ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))
  refine ⟨h1, h2, fun m hm => h3 m ?_⟩
  rwa [det_sandwich, hab, one_mul]

private lemma matrix_transform_sandwich (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (a b : GL (Fin 2) (ZMod p))
    (hab : (a : Matrix (Fin 2) (Fin 2) (ZMod p)).det * (b : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrix_transform f ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p))) = matrix_transform (fun Y => f ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * Y * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))) X := by
  unfold matrix_transform
  congr 1
  refine (Fintype.sum_bijective _ (bijective_matrix_sandwich a b) _ _ fun Y => ?_).symm
  rw [matrix_pairing_mul, hab, one_mul]

private lemma matrix_transform_adjugate (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrix_transform f X.adjugate = matrix_transform (fun Y => f Y.adjugate) X := by
  unfold matrix_transform
  congr 1
  refine (Fintype.sum_bijective _ adjugate_involutive.bijective _ _ fun Y => ?_).symm
  rw [matrix_pairing_adjugate]

theorem modular_family_condition_3.modular_matrix_det_comparison {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : modular_family_condition_3 F)
    (a b : GL (Fin 2) (ZMod p)) (hab : (a : Matrix (Fin 2) (Fin 2) (ZMod p)).det * (b : Matrix (Fin 2) (Fin 2) (ZMod p)).det = 1) :
    modular_family_condition_3 (fun X => F ((a : Matrix (Fin 2) (Fin 2) (ZMod p)) * X * (b : Matrix (Fin 2) (Fin 2) (ZMod p)))) := by
  obtain ⟨⟨⟨A, c, hc⟩, hS⟩, A', d, c', hd, hc', hq⟩ := hF
  refine ⟨⟨⟨A, _, hc.modular_matrix_det_comparison a b hab⟩, fun X τ => ?_⟩, A', d, _, hd, hc'.modular_matrix_det_comparison a b hab,
    fun m X => hq m _⟩
  exact (hS _ τ).trans (matrix_transform_sandwich (fun Y => F Y τ) a b hab X)

theorem has_matrix_fourier_expansion.matrix_fourier_expansion_adjugate {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ} {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}
    (hF : has_matrix_fourier_expansion F A c) :
    has_matrix_fourier_expansion (fun X => F X.adjugate) A (fun m X => c m X.adjugate) := by
  intro X
  obtain ⟨h1, h2, h3⟩ := hF X.adjugate
  refine ⟨h1, h2, fun m hm => h3 m ?_⟩
  rwa [det_adjugate_1]

theorem modular_family_condition_3.matrix_fourier_expansion_adjugate {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : modular_family_condition_3 F) :
    modular_family_condition_3 (fun X => F X.adjugate) := by
  obtain ⟨⟨⟨A, c, hc⟩, hS⟩, A', d, c', hd, hc', hq⟩ := hF
  refine ⟨⟨⟨A, _, hc.matrix_fourier_expansion_adjugate⟩, fun X τ => ?_⟩, A', d, _, hd, hc'.matrix_fourier_expansion_adjugate,
    fun m X => hq m _⟩
  exact (hS _ τ).trans (matrix_transform_adjugate (fun Y => F Y τ) X)

end Corollaries_1
