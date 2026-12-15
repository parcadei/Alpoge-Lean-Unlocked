module

public import P.PadicCoefficientPrecompEquiv_M65327

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.LieSubalgebraReduction

open ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

variable {σ : Type}

def double_root_certificate (P : σ → RootEnumerationCertificate) : σ ⊕ σ → RootEnumerationCertificate :=
  Sum.elim (scale_root_certificates_2 2 (scale_root_certificates_1 (1 / 2) P)) (scale_root_certificates_2 2 (scale_root_certificates (1 / 2) P))

def dyadic_root_family (h₀ : ℕ) (P : σ → RootEnumerationCertificate) : σ × Fin (2 ^ h₀) → RootEnumerationCertificate := fun x j k =>
  min 1 ((2 : ℝ≥0) ^ h₀ * P x.1 j k - (x.2 : ℕ))

def dyadic_root_certificates (h₀ : ℕ) (P : σ → RootEnumerationCertificate) : σ × Fin (2 ^ h₀) → RootEnumerationCertificate := fun x j k =>
  if ((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * P x.1 j k then 1 else 0

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.LieSubalgebraReduction
