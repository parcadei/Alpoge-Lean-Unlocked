module
public import P.DifferentialExactness_M81153
public import Mathlib.RingTheory.Etale.StandardEtale

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.valuation_growth_bound
open MvPolynomial w_arith.V.EffectiveForm_1 Fintype

def exists_frobenius_derivation_on_etale_pair : Prop := ∀ (p : ℕ) [Fact p.Prime] (σ S : Type) [CommRing S] [CharP S p]
  (P : StandardEtalePair (MvPolynomial σ ℤ)) (x : P.Ring →+* S) (ξ : σ → S),
    ∃ δ, valuation_level_condition.FrobeniusDerivation p x 1 δ ∧ ∀ j, δ (algebraMap (MvPolynomial σ ℤ) P.Ring (X j)) = ξ j

def prime_factor_not_dvd_rename_succ : Prop := ∀ (k : Type) [Field k] (n : ℕ) (Δ f : MvPolynomial (Fin (n + 1)) k)
  (g : MvPolynomial (Fin n) k), Δ.IsHomogeneous Δ.totalDegree → Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0 →
    g ≠ 0 → Prime f → f ∣ Δ → ¬ f ∣ rename Fin.succ g

variable {ι α β γ K : Type} [Fintype α] [Fintype β] [Field K] [CharZero K]

def derivation_minor_term {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} (π : AuxiliaryPolynomialData s ρ w θ u v n)
    {S : Type} [Field S] (t : Fin (n + 2) → S) (y : S) (o : Option ι) : S :=
  (aeval t π.Δ)⁻¹ * (π.num o).eval₂ (aeval t).toRingHom y

def auxiliary_valuation_data {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} (π : AuxiliaryPolynomialData s ρ w θ u v n)
    {k S : Type} [Field k] [Field S] [Algebra k S] (O : ValuationSubring S) (t : Fin (n + 2) → S) (y : S)
    (f : MvPolynomial (Fin (n + 2)) k) : Prop :=
  Function.Injective (aeval (R := k) t) ∧ Prime f ∧ f ∣ map (Int.castRingHom k) π.Δ ∧
    (∀ a, aeval t a ∈ O ∧ (O.valuation (aeval t a) < 1 ↔ f ∣ a)) ∧ π.F.eval₂ (aeval t).toRingHom y = 0

def coefficient_valuation_condition_2 : Prop := number_field_valuation_bound_2 → exists_frobenius_derivation_on_etale_pair → prime_factor_not_dvd_rename_succ →
  ∀ (ι α β γ K : Type) [Fintype α] [Fintype β] [Field K] [CharZero K] (s ρ b n : ℕ) (w : ι → K) (θ : α → ι)
  (u : β → ι) (v : γ → ι) (π : AuxiliaryPolynomialData s ρ w θ u v n) (p : ℕ) [Fact p.Prime], 2 ^ s < p →
  (∃ a, w (θ a) = 1) → ∀ c : MvPolynomial ι (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p),
  (∀ (S : Type) [Field S] [Algebra (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) S] (O : ValuationSubring S) (x : ι → S) δ a,
    Specialises_1 w x → ideal_derivation_condition p (number_field_absolute_value_condition_33.witt_constraint_polynomials w) x δ → integral_coordinate_ratios_and_cross_terms p O (x ∘ θ) (fun b => δ (X (θ b))) a →
      ∀ j, ∃ i, O.valuation (aeval x c * x (v j) ^ p) ≤ O.valuation (x (u i) ^ p * x (θ a) ^ (p * ρ + b))) →
  ∀ (S : Type) [Field S] [Algebra (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) S] (O : ValuationSubring S) (t : Fin (n + 2) → S) (y : S)
    (f : MvPolynomial (Fin (n + 2)) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)), auxiliary_valuation_data π O t y f → ∀ i j a,
    aeval (derivation_minor_term π t y ∘ some) c * (derivation_minor_term π t y (some (v j)) * derivation_minor_term π t y (some (θ a))) ^ p *
      derivation_minor_term π t y (some (u i)) ^ b * derivation_minor_term π t y none ^ (p + b) ∈ O

def is_etale_polynomial_presentation {s ρ n : ℕ} {w : ι → K} {θ : α → ι} {u : β → ι} {v : γ → ι} (π : AuxiliaryPolynomialData s ρ w θ u v n)
    {k : Type} [Field k] (G : MvPolynomial (Option ι) k) (P : MvPolynomial (Option (Fin (n + 2))) k) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra k S] (t : Fin (n + 2) → S) (y : S) (D : Sˣ), aeval t π.Δ = D →
    π.F.eval₂ (aeval t).toRingHom y = 0 →
    aeval (fun o : Option _ => o.elim y t) P = π.F.derivative.eval₂ (aeval t).toRingHom y *
      aeval (fun o => D⁻¹.1 * (π.num o).eval₂ (aeval t).toRingHom y) G

def derivation_minor_etale_valuation_condition : Prop := derivative_remainder_divisibility →
  ∀ (ι α β γ K : Type) [Fintype α] [Fintype β] [Field K] [CharZero K] (s ρ n : ℕ) (w : ι → K) (θ : α → ι)
  (u : β → ι) (v : γ → ι) (π : AuxiliaryPolynomialData s ρ w θ u v n) (p : ℕ) [Fact p.Prime], 2 ^ s < p →
  ∀ G : MvPolynomial (Option ι) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p),
  (∀ (S : Type) [Field S] [Algebra (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) S] (O : ValuationSubring S) (t : Fin (n + 2) → S) (y : S)
    (f : MvPolynomial (Fin (n + 2)) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)), auxiliary_valuation_data π O t y f → aeval (derivation_minor_term π t y) G ∈ O) →
    ∃ P, is_etale_polynomial_presentation π G P

def derivation_minor_etale_valuation_hypothesis : Prop :=
  ∀ (ι α β γ K : Type) [Fintype α] [Fintype β] [Field K] [CharZero K] (s ρ n : ℕ) (w : ι → K) (θ : α → ι)
  (u : β → ι) (v : γ → ι) (π : AuxiliaryPolynomialData s ρ w θ u v n) (p : ℕ) [Fact p.Prime], 2 ^ s < p →
  ∀ (G : MvPolynomial (Option ι) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) (e : ℕ) P,
    G.IsWeightedHomogeneous (fun o => o.elim 1 fun _ => 0) e → is_etale_polynomial_presentation π G P →
    ∃ P', P'.IsWeightedHomogeneous (fun o => o.elim π.wt fun _ => 1) (e + (π.F.natDegree - 1) * π.wt) ∧
      is_etale_polynomial_presentation π G P'

end w_arith.AbelianHeights_1.GradedOperatorExpansion.valuation_growth_bound
