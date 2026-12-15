module
public import P.PrescribedLocalFactors_M01398

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real
open scoped MatrixGroups NNReal

noncomputable def period_pair_of_tau (τ : ℍ) : PeriodPair where
  ω₁ := 1
  ω₂ := τ
  indep := by
    refine LinearIndependent.pair_iff.2 fun s t h => ?_
    have h2 := congrArg Complex.im h
    have h1 := congrArg Complex.re h
    simp only [Complex.real_smul, mul_one, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      coe_re, Complex.ofReal_im, coe_im, zero_mul, sub_zero, Complex.zero_re, Complex.add_im,
      Complex.mul_im, add_zero, zero_add, Complex.zero_im, mul_eq_zero] at h1 h2
    have ht : t = 0 := by
      rcases h2 with h2 | h2
      · exact h2
      · exact absurd h2 τ.im_pos.ne'
    subst ht
    simpa using h1

noncomputable def scaled_period_vector (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  (((v 0).val : ℂ) - ((v 1).val : ℂ) * τ) / p

noncomputable def upper_half_plane_function (τ : ℍ) : ℂ := 12 * (period_pair_of_tau τ).g₂

noncomputable def upper_half_plane_function_1 (τ : ℍ) : ℂ := 216 * (period_pair_of_tau τ).g₃

noncomputable def upper_half_plane_value (τ : ℍ) : ℂ := (upper_half_plane_function τ ^ 3 - upper_half_plane_function_1 τ ^ 2) / 1728

noncomputable def modular_value_1 (τ : ℍ) : ℂ := upper_half_plane_function τ ^ 3 / upper_half_plane_value τ

noncomputable def modular_torsion_value (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  (period_pair_of_tau τ).weierstrassP (scaled_period_vector p v τ)

noncomputable def modular_torsion_coordinate (k : Fin 3) (p : ℕ) (v : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  match k with
  | 0 => upper_half_plane_function τ * upper_half_plane_function_1 τ * modular_torsion_value p v τ / upper_half_plane_value τ
  | 1 => upper_half_plane_function τ ^ 2 * modular_torsion_value p v τ ^ 2 / upper_half_plane_value τ
  | 2 => upper_half_plane_function_1 τ * modular_torsion_value p v τ ^ 3 / upper_half_plane_value τ

def valuation_exponent_1 (k : Fin 3) (p : ℕ) : ℕ := (12 * p) ^ (k.val + 1)

noncomputable def prime_complex_parameter (p : ℕ) [NeZero p] : ℂ := ZMod.stdAddChar (1 : ZMod p)

noncomputable def residue_pair_modular_value (p : ℕ) (a b : Fin 2 → ZMod p) (τ : ℍ) : ℂ :=
  (modular_torsion_value p a τ - modular_torsion_value p b τ) ^ 12 / upper_half_plane_value τ ^ 2

def modular_discriminant_surj_and_orbit_fibers : Prop :=
  (∀ z : ℂ, ∃ τ : ℍ, modular_discriminant τ = z) ∧ ∀ τ₁ τ₂ : ℍ, modular_discriminant τ₁ = modular_discriminant τ₂ ↔ ∃ g : SL(2, ℤ), g • τ₁ = τ₂

def valuation_bound_condition_7 : Prop :=
  ∀ τ₀ : ℍ, analyticOrderAt (fun z : ℂ => modular_discriminant (ofComplex z) - modular_discriminant τ₀) (τ₀ : ℂ) =
    if modular_discriminant τ₀ = 0 then 3 else if modular_discriminant τ₀ = 1728 then 2 else 1

def torsion_coordinate_polynomial_valuation_condition : Prop :=
  ∀ τ ∈ ModularGroup.fd, |log⁺ ‖modular_discriminant τ‖ - 2 * π * τ.im| ≤ 100

def modular_value_eq_discriminant : Prop := ∀ τ : ℍ, modular_value_1 τ = modular_discriminant τ

def modular_torsion_coordinate_invariance : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    modular_torsion_coordinate k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) = modular_torsion_coordinate k p v τ

def torsion_coordinate_fourier_expansion : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p), v ≠ 0 → ∃ β : ℕ → ℂ,
    (∀ n, β n ∈ prime_complex_subring p) ∧
      fourier_expansion_condition p p (fun τ => valuation_exponent_1 k p * modular_torsion_coordinate k p v τ) β

def torsion_fourier_coeff_galois_action : Prop :=
  ∀ (k : Fin 3) (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p) (s : ZMod p) (σ : ℂ ≃+* ℂ)
    (β β' : ℕ → ℂ), v ≠ 0 → s ≠ 0 → σ (prime_complex_parameter p) = prime_complex_parameter p ^ s.val →
    fourier_expansion_condition p p (fun τ => valuation_exponent_1 k p * modular_torsion_coordinate k p v τ) β →
    fourier_expansion_condition p p (fun τ => valuation_exponent_1 k p * modular_torsion_coordinate k p ![s * v 0, v 1] τ) β' →
      ∀ n, σ (β n) = β' n

def modular_torsion_square_and_cube : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (v : Fin 2 → ZMod p) (τ : ℍ),
    modular_torsion_coordinate 0 p v τ ^ 2 = (modular_discriminant τ - 1728) * modular_torsion_coordinate 1 p v τ ∧
      modular_torsion_coordinate 0 p v τ ^ 3 = modular_discriminant τ * (modular_discriminant τ - 1728) * modular_torsion_coordinate 2 p v τ

def torsion_separation_and_pair_fourier_expansions : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b : Fin 2 → ZMod p), a ≠ 0 → b ≠ 0 → a ≠ b → a ≠ -b →
    (∀ τ, modular_torsion_value p a τ ≠ modular_torsion_value p b τ) ∧ ∃ (m A : ℕ) (β β' : ℕ → ℂ),
      (∀ n, β n ∈ prime_complex_subring p ∧ β' n ∈ prime_complex_subring p) ∧
      fourier_expansion_condition p A (fun τ => p ^ m * residue_pair_modular_value p a b τ) β ∧
      fourier_expansion_condition p A (fun τ => p ^ m / residue_pair_modular_value p a b τ) β'

open Classical in
def valuation_condition : Prop :=
  ∀ (A : Subring ℂ) (ι : Type) [Fintype ι] [MulAction SL(2, ℤ) ι] (n N : ℕ) (f : ι → ℍ → ℂ), 0 < n →
    (∀ a, ∃ β : ℕ → ℂ, (∀ k, β k ∈ A) ∧ fourier_expansion_condition n N (f a) β) →
    (∀ (g : SL(2, ℤ)) a τ, f (g • a) (g • τ) = f a τ) →
    ∃ H : MvPolynomial (Option ι) (Polynomial A), ∀ τ : ℍ,
      ∏ e ∈ Finset.univ.filter (fun e : Equiv.Perm ι => ∃ g : SL(2, ℤ), ∀ a, g • a = e a),
        (MvPolynomial.X none - ∑ a, MvPolynomial.X (some a) * MvPolynomial.C (f (e a) τ)) =
      MvPolynomial.map (Polynomial.eval₂RingHom A.subtype (modular_discriminant τ)) H

def polynomial_evaluation_valuation_condition : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (μ : Finset (Matrix (Fin 2) (Fin 2) (ZMod p)))
    (M M' : Matrix (Fin 2) (Fin 2) (ZMod p)), 7 ≤ p → μ.card ≤ 6 →
    (∀ a, ∃ U ∈ μ, M.mulVec a = U.mulVec (M'.mulVec a)) → ∃ U ∈ μ, M = U * M'

def polynomial_valuation_principle : Prop :=
  ∀ (K : Type) [Field K] (v : Valuation K ℝ≥0) (μ₀ : ℕ) (e : Fin 2 → ℕ) (x₀ x : Fin 2 → K)
    (Q : Polynomial (MvPolynomial (Fin 2) K)) (y : K), (∀ k, 0 < e k) → Q.Monic →
    (∀ k, v (x₀ k) ≤ 1 ∧ v (x k) ≤ 1) →
    (∀ i (m : Fin 2 →₀ ℕ), v ((MvPolynomial.aeval (fun k => MvPolynomial.X k +
      MvPolynomial.C (x₀ k)) (Q.coeff i)).coeff m) ≤ 1) →
    (∀ i (m : Fin 2 →₀ ℕ), (MvPolynomial.aeval (fun k => MvPolynomial.X k +
      MvPolynomial.C (x₀ k)) (Q.coeff i)).coeff m ≠ 0 →
        (Q.natDegree - i) * μ₀ ≤ e 0 * m 0 + e 1 * m 1) →
    (Q.map (MvPolynomial.eval x)).eval y = 0 →
      v y ≤ (⨆ k, (v (x k - x₀ k) : ℝ≥0) ^ ((1 : ℝ) / e k)) ^ μ₀

def hecke_representative (l : ℕ) : Option (Fin l) → Matrix (Fin 2) (Fin 2) ℤ
  | none => !![(l : ℤ), 0; 0, 1]
  | some k => !![1, (k.val : ℤ); 0, (l : ℤ)]

noncomputable def hecke_translate (l : ℕ) (k : Option (Fin l)) (τ : ℍ) : ℍ :=
  ofComplex (match k with
    | none => (l : ℂ) * τ
    | some k => ((τ : ℂ) + k.val) / l)

noncomputable def torsion_coordinate_polynomial (k : Fin 3) (p l : ℕ) [NeZero p] (τ : ℍ) :
    MvPolynomial (Option (Fin 2 → ZMod p)) ℂ :=
  let Ξ : (Fin 2 → ZMod p) → ℍ → ℂ := fun a σ => valuation_exponent_1 k p * modular_torsion_coordinate k p a σ
  let s := Finset.univ.filter fun a : Fin 2 → ZMod p => a ≠ 0
  (∏ B : Option (Fin l), (MvPolynomial.X none - ∑ a ∈ s, MvPolynomial.X (some a) *
    MvPolynomial.C (Ξ (((hecke_representative l B).map ((↑) : ℤ → ZMod p)).mulVec a) (hecke_translate l B τ)))) -
  (MvPolynomial.X none - ∑ a ∈ s, MvPolynomial.X (some a) * MvPolynomial.C (Ξ a τ ^ l)) *
  (MvPolynomial.X none ^ l - ∑ a ∈ s, MvPolynomial.X (some a) ^ l *
    MvPolynomial.C (Ξ ((l : ZMod p) • a) τ))

def modular_coeff_expansion_prime_multiples : Prop :=
  ∀ (k : Fin 3) (p l : ℕ) [Fact p.Prime], l.Prime → ¬ l ∣ 6 * p →
    (∀ (g : SL(2, ℤ)) (τ : ℍ), torsion_coordinate_polynomial k p l (g • τ) =
      MvPolynomial.rename (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·))
        (torsion_coordinate_polynomial k p l τ)) ∧
    ∀ (m : Option (Fin 2 → ZMod p) →₀ ℕ) (g : SL(2, ℤ)), ∃ (A : ℕ) (β : ℕ → ℂ),
      (∀ n, ∃ c ∈ prime_complex_subring p, β n = l * c) ∧
      fourier_expansion_condition p A (fun τ => (torsion_coordinate_polynomial k p l (g • τ)).coeff m) β

def polynomial_valuation_condition_10 : Prop :=
  ∃ c : ℕ → ℤ, c 0 = 1 ∧ fourier_expansion_condition 1 1 modular_discriminant fun n => (c n : ℂ)

def modular_torsion_transformation_law : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ)) (v : Fin 2 → ZMod p) (τ : ℍ),
    modular_torsion_value p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec v) (g • τ) =
      ((g.1 1 0 : ℂ) * τ + g.1 1 1) ^ 2 * modular_torsion_value p v τ

def torsion_coordinate_polynomial_valuation_condition_1 : Prop :=
  ∀ τ : ℍ, Nat.card {g : SL(2, ℤ) // g • τ = τ} =
    2 * (if modular_discriminant τ = 0 then 3 else if modular_discriminant τ = 1728 then 2 else 1)

def torsion_expansion_initial_coefficients : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 3 ≤ p → ∃ c : ℤ, c ≠ 0 ∧ c ∣ 12 * p ∧
    ∀ (s s' : ZMod p) (β β' : ℕ → ℂ),
      fourier_expansion_condition p p (fun τ => valuation_exponent_1 0 p * modular_torsion_coordinate 0 p ![s, -1] τ) β →
      fourier_expansion_condition p p (fun τ => valuation_exponent_1 0 p * modular_torsion_coordinate 0 p ![s', -1] τ) β' →
      β 0 = β' 0 ∧ β 1 - β' 1 = c * (prime_complex_parameter p ^ s.val - prime_complex_parameter p ^ s'.val)

end Corollaries_1
