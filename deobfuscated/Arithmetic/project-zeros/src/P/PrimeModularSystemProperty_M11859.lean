module

public import P.LieEquationLinearCombination_M28268
public import P.DerivationEmbeddingInvariance_M21443

@[expose] public section

noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
open ExtendedRiemannHypothesis_1.PrimeReduction_3 Ari_102 Ari_102.Pri_101

theorem prime_modular_system_property : measured_prime_family_of_congruence_lines := by
  intro hL p _ _ W _ D S U lam m hU hI ok
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.indexed_lift_measure_bound hU hI ok m (Function.Embedding.refl ℕ)
  have hp : p ≠ 2 := by have := S.meromorphic_data; omega
  obtain ⟨Λ⟩ := hL p m Ω _ X hp
  exact ⟨{ Ω := Ω, X := X, φ := φ, hφ := hφ, val := hX, Λ := Λ }⟩

end ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds
