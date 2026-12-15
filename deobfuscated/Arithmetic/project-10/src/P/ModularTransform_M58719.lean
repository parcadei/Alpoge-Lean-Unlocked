module
public import P.GaloisApproximationBound_M15497

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup Matrix.GeneralLinearGroup
open scoped MatrixGroups ModularForm

noncomputable def upper_triangular_element (a b d : ℝ) : GL (Fin 2) ℝ :=
  if h : a * d = 0 then 1 else mkOfDetNeZero !![a, b; 0, d] (by simpa [Matrix.det_fin_two] using h)

noncomputable def modular_transform (M h l : ℕ) (g : SL(2, ℤ)) (G : ℍ → ℂ) : ℍ → ℂ :=
  (∑ j ∈ Finset.range l, G ∣[(2 : ℤ)] upper_triangular_element 1 ((h * j : ℕ) : ℝ) l) +
    if l ∣ M then 0 else G ∣[(2 : ℤ)] ((g : GL (Fin 2) ℝ) * upper_triangular_element l 0 1)

def prime_residue_condition_2 : Prop :=
  (∀ (M h l : ℕ) (G : ℍ → ℂ) (c : ℕ → ℂ), l.Prime → ¬ l ∣ h →
    (∀ τ : ℍ, HasSum (fun n : ℕ => c n * Function.Periodic.qParam 1 τ ^ n) (G τ)) →
    ∀ τ : ℍ, HasSum (fun n : ℕ => (c (l * n) + if l ∣ n ∧ ¬ l ∣ M then l * c (n / l) else 0) *
      Function.Periodic.qParam 1 τ ^ n) (modular_transform M h l 1 G τ)) ∧
  ∀ (G : ℍ → ℂ) (c d : ℕ → ℂ),
    (∀ τ : ℍ, HasSum (fun n : ℕ => c n * Function.Periodic.qParam 1 τ ^ n) (G τ)) →
    (∀ τ : ℍ, HasSum (fun n : ℕ => d n * Function.Periodic.qParam 1 τ ^ n) (G τ)) → c = d

def prime_residue_bound_1 : Prop :=
  ∀ (M h l l' : ℕ), 1 ≤ M → h ^ 3 ∣ M → l.Prime → ¬ l ∣ h → l * l' ≡ 1 [MOD h] →
    ∃ g ∈ Gamma0 M, ∀ F : ℍ → ℂ, (∀ γ ∈ Gamma0 M, F ∣[(2 : ℤ)] γ = F) → ∀ j k : ℕ,
      modular_transform M h l g (F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ j *
          (modular_matrix_2 (M / h) : GL (Fin 2) ℝ) ^ k)) =
        modular_transform M h l g F ∣[(2 : ℤ)] (upperRightHom ((h : ℝ)⁻¹) ^ (j * l) *
          (modular_matrix_2 (M / h) : GL (Fin 2) ℝ) ^ (k * l'))

def prime_residue_condition_115 : Prop :=
  ∀ (M h : ℕ) [NeZero h] (f : CuspForm (Gamma0 M) 2) (a : ℕ → ℤ) (x : ZMod h), 1 ≤ M →
    has_fourier_coefficients f a → twisted_series a h x = (h : ℂ)⁻¹ • ∑ j : ZMod h,
      ZMod.stdAddChar (-(j * x)) • ((f : ℍ → ℂ) ∣[(2 : ℤ)] upperRightHom ((j.val : ℝ) / h))

def modular_prime_residue_condition : Prop :=
  prime_residue_condition_2 → prime_residue_bound_1 → prime_residue_condition_115 → curve_elimination_condition → curve_multivariate_condition

end Corollaries_1
