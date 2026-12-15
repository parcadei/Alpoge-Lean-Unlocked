module
public import P.FourierExpansionConjugation_M89716
public import P.ModularPolynomialCondition_M20988
public import P.ExistsAutomorphismPrimeParameterPow_M56990

@[expose] public section
namespace Corollaries_1

open UpperHalfPlane

theorem torsion_polynomial_variable_expansion (hE : torsion_coordinate_fourier_expansion) (hG : torsion_fourier_coeff_galois_action) (k : Fin 3)
    (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (mul_map_div_of_fixed : l ≠ p) :
    modular_polynomial_condition p (complex_additive_subgroup (prime_complex_subring p) l) fun τ =>
      (MvPolynomial.X none - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (modular_coordinate k p
            (((hecke_representative l none).map ((↑) : ℤ → ZMod p)).mulVec a) (hecke_translate l none τ))) -
        (MvPolynomial.X none - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (modular_coordinate k p a τ ^ l)) := by
  have h_lt_454 : 0 < p := (Fact.out : p.Prime).pos
  have h_loc_17006 : ((l : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact mul_map_div_of_fixed ((Nat.prime_dvd_prime_iff_eq Fact.out hl).mp h).symm
  obtain ⟨σ, hσ⟩ := exists_automorphism_prime_parameter_pow p l ((Nat.coprime_primes hl Fact.out).mpr mul_map_div_of_fixed)
  have hσ' : σ (prime_complex_parameter p) = prime_complex_parameter p ^ ((l : ZMod p)).val := by
    rw [hσ, ZMod.val_natCast]
    refine pow_eq_pow_mod l ?_
    rw [prime_complex_parameter, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have hmul : ∀ a : Fin 2 → ZMod p,
      ((hecke_representative l none).map ((↑) : ℤ → ZMod p)).mulVec a = ![(l : ZMod p) * a 0, a 1] := by
    intro a
    funext i
    fin_cases i <;> simp [hecke_representative, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have key : ∀ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
      modular_function_condition p (complex_additive_subgroup (prime_complex_subring p) l) fun τ =>
        modular_coordinate k p a τ ^ l -
          modular_coordinate k p ![(l : ZMod p) * a 0, a 1] (hecke_translate l none τ) := by
    intro a ha
    have ha : a ≠ 0 := (Finset.mem_filter.mp ha).2
    have ha' : ![(l : ZMod p) * a 0, a 1] ≠ 0 := by
      intro h
      apply ha
      funext i
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
      fin_cases i
      · exact (mul_eq_zero.mp h0).resolve_left h_loc_17006
      · exact h1
    obtain ⟨β, hβ, hf⟩ := hE k p a ha
    obtain ⟨β', -, hf'⟩ := hE k p _ ha'
    have hββ' : (fun n => σ (β n)) = β' :=
      funext (hG k p a (l : ZMod p) σ β β' ha h_loc_17006 hσ' hf hf')
    exact modular_function_condition.fourier_expansion_conjugation p l hl hσ hβ hf (hββ' ▸ hf')
  have H : modular_polynomial_condition p (complex_additive_subgroup (prime_complex_subring p) l) fun τ =>
      ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
        MvPolynomial.X (some a) * MvPolynomial.C (modular_coordinate k p a τ ^ l -
          modular_coordinate k p ![(l : ZMod p) * a 0, a 1] (hecke_translate l none τ)) :=
    modular_polynomial_condition.pol_100 _ fun a ha => modular_polynomial_condition.mul h_lt_454
      (fun _ hx _ hy => mul_mem_additive_subgroup hx hy) (modular_condition_variable _)
      (modular_condition_constant (key a ha))
  convert H using 1
  funext τ
  simp only [hmul, map_sub, mul_sub, Finset.sum_sub_distrib]
  ring

end Corollaries_1
