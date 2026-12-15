module
public import P.OptionEquivSymmC_M29936
public import P.HeckeTorsionCoordinateTransform_M79174
public import P.ExistsAutomorphismPrimeParameterPow_M56990
public import P.FourierExpansionShift_M57610

@[expose] public section
namespace Corollaries_1

open UpperHalfPlane

private lemma prime_parameter_pow (p : ℕ) [NeZero p] (n : ℕ) :
    prime_complex_parameter p ^ n = ZMod.stdAddChar (n : ZMod p) := by
  rw [prime_complex_parameter, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]

private lemma prime_cast_ne_zero_1 {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (mul_map_div_of_fixed : l ≠ p) :
    (l : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun h => mul_map_div_of_fixed ((Nat.prime_dvd_prime_iff_eq Fact.out hl).mp h).symm

private lemma pair_snd_mul_ne_zero {p : ℕ} [Fact p.Prime] {u : ZMod p} (hu : u ≠ 0)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) : ![a 0, u * a 1] ≠ 0 := by
  intro h
  apply ha
  have h0 : a 0 = 0 := by simpa using congrFun h 0
  have h1 : a 1 = 0 := by simpa [hu] using congrFun h 1
  funext i
  fin_cases i <;> simp [h0, h1]

theorem torsion_product_polynomial_condition (hW : modular_torsion_coordinate_invariance) (hE : torsion_coordinate_fourier_expansion)
    (hG : torsion_fourier_coeff_galois_action) (k : Fin 3) (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (mul_map_div_of_fixed : l ≠ p) :
    modular_polynomial_condition p (complex_additive_subgroup (prime_complex_subring p) l) fun τ =>
      ∏ b : Fin l, (MvPolynomial.X none -
        ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (modular_coordinate k p
            (((hecke_representative l (some b)).map ((↑) : ℤ → ZMod p)).mulVec a) (hecke_translate l (some b) τ))) -
        (MvPolynomial.X none ^ l - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) ^ l * MvPolynomial.C (modular_coordinate k p ((l : ZMod p) • a) τ)) := by
  classical
  have hu : (l : ZMod p) ≠ 0 := prime_cast_ne_zero_1 hl mul_map_div_of_fixed
  obtain ⟨e, he⟩ := hecke_torsion_coordinate_transform hW k p l hl mul_map_div_of_fixed
  obtain ⟨σ, hσ⟩ := exists_automorphism_prime_parameter_pow p l
    ((Nat.coprime_primes hl Fact.out).mpr mul_map_div_of_fixed)
  have hσ' : σ (prime_complex_parameter p) = prime_complex_parameter p ^ (l : ZMod p).val := by
    rw [hσ, prime_parameter_pow, prime_parameter_pow, ZMod.natCast_zmod_val]
  have hex : ∀ a : Fin 2 → ZMod p, ∃ β : ℕ → ℂ, a ≠ 0 → (∀ n, β n ∈ prime_complex_subring p) ∧
      fourier_expansion_condition p p (modular_coordinate k p ![a 0, (l : ZMod p) * a 1]) β := by
    intro a
    by_cases ha : a = 0
    · exact ⟨0, fun h => (h ha).elim⟩
    · obtain ⟨β, hβ, h_le_2881⟩ := hE k p _ (pair_snd_mul_ne_zero hu ha)
      exact ⟨β, fun _ => ⟨hβ, h_le_2881⟩⟩
  choose c hc using hex
  have level_ne_one : 1 ≤ l := hl.one_lt.le
  have hA : p + (l - 1) * p = l * p := by
    have hl' : l = l - 1 + 1 := by omega
    conv_rhs => rw [hl']
    ring
  let c' : (Fin 2 → ZMod p) → ℕ → ℂ := fun a n =>
    if (l - 1) * p ≤ n then c a (n - (l - 1) * p) else 0
  have hc' : ∀ a ∈ (Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0)),
      ∀ n, c' a n ∈ prime_complex_subring p := by
    intro a ha n
    have ha' : a ≠ 0 := (Finset.mem_filter.mp ha).2
    simp only [c']
    split_ifs
    · exact (hc a ha').1 _
    · exact (prime_complex_subring p).zero_mem
  have hF : ∀ a ∈ (Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0)),
      fourier_expansion_condition p (l * p) (modular_coordinate k p ![a 0, (l : ZMod p) * a 1]) (c' a) := by
    intro a ha
    have h := ((hc a (Finset.mem_filter.mp ha).2).2).fourier_expansion_shift_1 ((l - 1) * p)
    rwa [hA] at h
  have hH : ∀ a ∈ (Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0)),
      fourier_expansion_condition p (l * p) (modular_coordinate k p ((l : ZMod p) • a))
      fun n => σ (c' a n) := by
    intro a ha
    have ha' : a ≠ 0 := (Finset.mem_filter.mp ha).2
    obtain ⟨β, -, h_le_2881⟩ := hE k p ((l : ZMod p) • a) (smul_ne_zero hu ha')
    have weierstrass_root_parameters : ![(l : ZMod p) * ![a 0, (l : ZMod p) * a 1] 0, ![a 0, (l : ZMod p) * a 1] 1] =
        (l : ZMod p) • a := by
      funext i
      fin_cases i <;> simp
    have h_loc_19729 := hG k p ![a 0, (l : ZMod p) * a 1] (l : ZMod p) σ (c a) β
      (pair_snd_mul_ne_zero hu ha') hu hσ' (hc a ha').2 (by rw [weierstrass_root_parameters]; exact h_le_2881)
    have h0 : fourier_expansion_condition p p (modular_coordinate k p ((l : ZMod p) • a)) fun n => σ (c a n) := by
      simp only [h_loc_19729]
      exact h_le_2881
    have h := h0.fourier_expansion_shift_1 ((l - 1) * p)
    rw [hA] at h
    convert h using 2 with n
    simp only [c']
    split_ifs <;> simp
  have key := cyclotomic_coefficient_sum p l hl hσ _ hc' hF hH
  convert key using 3 with τ
  refine Fintype.prod_equiv e _ _ fun b => ?_
  refine congrArg (HSub.hSub _) (Finset.sum_congr rfl fun a _ => ?_)
  simp only [modular_coordinate, he]

end Corollaries_1
