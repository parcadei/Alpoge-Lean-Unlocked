module
public import P.GramFormEqQuadraticOfSum_M99851

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial IsDedekindDomain NumberField

variable {g M : ℕ}

def standard_derivation_conditions (hM : 0 < M) : Der_100 g M :=
  (fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩)

def evaluation_coordinate {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (c : Der_100 g M) :
    evaluation_field hM ρ :=
  ⟨ρ (X c) / ρ (X (standard_derivation_conditions hM)), IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩⟩

def specialized_rank_value {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) {L' K' : Type} [Field L'] [Field K']
    [Algebra L' K'] [Algebra (evaluation_field hM ρ) K'] (a : Der_100 g M → L') : K' :=
  ∑ c, algebraMap L' K' (a c) * algebraMap (evaluation_field hM ρ) K' (evaluation_coordinate hM ρ c)

def valuation_extension_data_1 {L' K' : Type} [Field L'] [NumberField L'] [Field K'] [Algebra L' K']
    {n : ℕ} (w' : HeightOneSpectrum (𝓞 L')) (u : Fin n → K') (O : ValuationSubring K') : Prop :=
  ∀ P : MvPolynomial (Fin n) L', aeval u P ∈ O ↔ ∀ d, w'.valuation L' (P.coeff d) ≤ 1

def twisted_theta_relation_ideal (L : Type) [Field L] (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (M : ℕ) (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ) :
    Ideal (MvPolynomial (Der_100 g M) L) :=
  RingHom.ker (MvPolynomial.eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp s)
    fun c z => ε c * the_102 M τ z (σ c))

def twisted_theta_evaluation {L : Type} [Field L] (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ)
    (P : MvPolynomial (Der_100 g M) L) (z : Fin g → ℂ) : ℂ :=
  MvPolynomial.eval₂ s (fun c => ε c * the_102 M τ z (σ c)) P

open Classical in
def twisted_period_evaluation {L : Type} [Field L] (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F) (k : F) (z : Fin g → ℂ) : ℂ :=
  if h : ∃ PQ : MvPolynomial (Der_100 g M) L × MvPolynomial (Der_100 g M) L,
      ρ PQ.2 ≠ 0 ∧ k = ρ PQ.1 / ρ PQ.2 then
    twisted_theta_evaluation s τ σ ε h.choose.1 z / twisted_theta_evaluation s τ σ ε h.choose.2 z
  else 0

def evaluation_field_comparison {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F} (m : AffineFunctionFieldModel L (evaluation_field hM ρ) g)
    (s : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (z : Fin g → ℂ) : ℂ :=
  twisted_period_evaluation s τ σ ε ρ ((m.coeff : evaluation_field hM ρ) : F) z *
    (Matrix.of fun j k : Fin g =>
      fderiv ℂ (twisted_period_evaluation s τ σ ε ρ ((m.coord j : evaluation_field hM ρ) : F)) z
        (Pi.single k 1)).det

end w_arith.AbelianHeights_1
