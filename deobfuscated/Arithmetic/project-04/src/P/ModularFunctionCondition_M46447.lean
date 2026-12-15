module
public import P.ModularTorsionCoordinate_M25666

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane

def modular_function_condition (N : ℕ) (I : AddSubgroup ℂ) (f : ℍ → ℂ) : Prop :=
  ∃ (A : ℕ) (β : ℕ → ℂ), (∀ n, β n ∈ I) ∧ fourier_expansion_condition N A f β

def complex_additive_subgroup (S : Subring ℂ) (l : ℕ) : AddSubgroup ℂ where
  carrier := {x | ∃ c ∈ S, x = l * c}
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, S.add_mem ha hb, by ring⟩
  zero_mem' := ⟨0, S.zero_mem, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, S.neg_mem ha, by ring⟩

def modular_polynomial_condition {σ : Type*} (N : ℕ) (I : AddSubgroup ℂ) (P : ℍ → MvPolynomial σ ℂ) : Prop :=
  ∀ m, modular_function_condition N I fun τ => (P τ).coeff m

noncomputable def modular_series_value (N A l r : ℕ) (c : ℕ → ℂ) (τ : ℍ) : ℂ :=
  (Function.Periodic.qParam N τ ^ A)⁻¹ * ∑' s, c (l * s + r) * Function.Periodic.qParam N τ ^ s

def parameter_matrix {R : Type*} [CommRing R] (l : ℕ) (t : R) : Matrix (Fin l) (Fin l) R :=
  Matrix.of fun s i => if (s : ℕ) = i + 1 then 1 else if (s : ℕ) = 0 ∧ (i : ℕ) + 1 = l then t else 0

def parameter_matrix_1 {R : Type*} [CommRing R] (l : ℕ) (t : R) (g : Fin l → R) :
    Matrix (Fin l) (Fin l) R :=
  ∑ r, g r • parameter_matrix l t ^ (r : ℕ)

noncomputable def modular_coordinate (k : Fin 3) (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  valuation_exponent_1 k p * modular_torsion_coordinate k p v τ

end Corollaries_1
