module

public import P.GaloisSeries_M82919
public import P.TwoLeAbsNormMaximalIdeal_M24581
public import P.MulMemOfAddWeights_M56586
public import P.IdealFactorEqPrimeFactor_M05633

@[expose] public section

namespace ExtendedRiemannHypothesis_1.FiniteModularConfigurations

open NumberField IsDedekindDomain

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem exp_galois_series_eq_ideal_series [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (c : IdealCharacterData K)
    (hc : is_compatible_ideal_character ψ c) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (galois_series (fun g => (ψ g : ℂ)) s) = c.ideal_character_series_1 s := by
  have hS := summable_prime_power_term (fun g : Gal(L/K) => (ψ g : ℂ)) hs
  have combine_arithmetic_bounds : ∀ v : HeightOneSpectrum (𝓞 K),
      ∑' j : ℕ, prime_power_term (fun g : Gal(L/K) => (ψ g : ℂ)) s (v, j) =
        -Complex.log (1 - IdealDirichletSeries.twisted_ideal_norm c s v.asIdeal) := by
    intro v
    refine Eq.trans ?_ (IdealDirichletSeries.has_sum_neg_log_one_sub
      (IdealDirichletSeries.norm_prime_ideal_term_lt_one c hs v.isPrime v.ne_bot)).tsum_eq
    refine tsum_congr fun j => ?_
    have he : -(((j : ℂ) + 1) * s) = ((j + 1 : ℕ) : ℂ) * (-s) := by
      push_cast
      ring
    rw [prime_power_term, frobenius_power_eq_character_pow ψ c hc v (j + 1) (by omega), IdealDirichletSeries.ideal_norm_term_apply,
      mul_pow, he, Complex.cpow_nat_mul]
  let e : HeightOneSpectrum (𝓞 K) ≃ {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} :=
    { toFun := fun v => ⟨v.asIdeal, v.isPrime, v.ne_bot⟩
      invFun := fun P => ⟨P.1, P.2.1, P.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [galois_series, hS.tsum_prod' (fun v => hS.prod_factor v), tsum_congr combine_arithmetic_bounds,
    ← IdealDirichletSeries.ideal_character_euler_product c hs,
    ← e.tsum_eq (fun P => -Complex.log (1 - IdealDirichletSeries.twisted_ideal_norm c s P.1))]
  rfl

end ExtendedRiemannHypothesis_1.FiniteModularConfigurations
