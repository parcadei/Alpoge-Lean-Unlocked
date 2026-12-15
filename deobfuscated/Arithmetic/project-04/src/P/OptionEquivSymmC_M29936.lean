module
public import P.OrbitProductFourierExpansion_M18906
public import P.MapParameterMatrix_M06071
public import P.MapParameterMatrix_M77688
public import P.SumPowEqSumPowersAddPrimeMul_M22699
public import P.FourierExpansionConjugation_M89716
public import P.ModularPolynomialCondition_M20988

@[expose] public section
namespace Corollaries_1

open UpperHalfPlane MvPolynomial

private theorem option_equiv_symm_C {ι : Type*} (a : MvPolynomial ι ℂ) :
    (MvPolynomial.optionEquivLeft ℂ ι).symm (Polynomial.C a) = MvPolynomial.rename some a := by
  induction a using MvPolynomial.induction_on with
  | C x => simp [MvPolynomial.optionEquivLeft_symm_C_C]
  | add a b ha hb => rw [Polynomial.C_add, map_add, map_add, ha, hb]
  | mul_X a i ha =>
    rw [Polynomial.C_mul, map_mul, map_mul, ha, MvPolynomial.optionEquivLeft_symm_C_X,
      MvPolynomial.rename_X]

private theorem polynomial_substitution_eq_support_sum {ι κ : Type*} (Q : Polynomial (MvPolynomial κ ℤ))
    (φ : MvPolynomial κ ℤ →+* MvPolynomial ι ℂ) :
    (MvPolynomial.optionEquivLeft ℂ ι).symm (Q.map φ) =
      ∑ n ∈ Q.support, MvPolynomial.rename some (φ (Q.coeff n)) * MvPolynomial.X none ^ n := by
  conv_lhs => rw [Q.as_sum_support_C_mul_X_pow]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, map_sum, map_mul, map_pow, option_equiv_symm_C,
    MvPolynomial.optionEquivLeft_symm_X]


theorem cyclotomic_coefficient_sum {ι : Type*} (p l : ℕ) [Fact p.Prime] (hl : l.Prime)
    {σ : ℂ ≃+* ℂ} (hσ : σ (prime_complex_parameter p) = prime_complex_parameter p ^ l) (s : Finset ι) {A : ℕ}
    {F H : ι → ℍ → ℂ} {c : ι → ℕ → ℂ} (hc : ∀ i ∈ s, ∀ n, c i n ∈ prime_complex_subring p)
    (hF : ∀ i ∈ s, fourier_expansion_condition p (l * A) (F i) (c i))
    (hH : ∀ i ∈ s, fourier_expansion_condition p (l * A) (H i) fun n => σ (c i n)) :
    modular_polynomial_condition p (complex_additive_subgroup (prime_complex_subring p) l) fun τ =>
      ∏ j : Fin l, (MvPolynomial.X none - ∑ i ∈ s, MvPolynomial.X (some i) *
          MvPolynomial.C (F i (ofComplex (((τ : ℂ) + p * (j : ℕ)) / l)))) -
        (MvPolynomial.X none ^ l -
          ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (H i τ)) := by
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hlo_200 : 0 < l := hl.pos
  have hR : ∀ x ∈ prime_complex_subring p, ∀ y ∈ (prime_complex_subring p).toAddSubgroup,
      x * y ∈ (prime_complex_subring p).toAddSubgroup := fun x hx y hy => (prime_complex_subring p).mul_mem hx hy
  have hM : ∀ x ∈ prime_complex_subring p, ∀ y ∈ complex_additive_subgroup (prime_complex_subring p) l,
      x * y ∈ complex_additive_subgroup (prime_complex_subring p) l := fun x hx y hy => mul_mem_additive_subgroup hx hy
  obtain ⟨Q, hQ⟩ := charpoly_companion_eq l hl
  obtain ⟨Φ, hΦ⟩ := sum_pow_eq_sum_powers_add_prime_mul l hl s
  obtain ⟨g, hg⟩ : ∃ g : ι → ℕ → ℍ → ℂ,
      ∀ i r, g i r = if i ∈ s then modular_series_value p A l r (c i) else 0 := ⟨_, fun _ _ => rfl⟩
  have hgs : ∀ i ∈ s, ∀ r, g i r = modular_series_value p A l r (c i) := fun i hi r => by simp [hg, hi]
  have hgx : ∀ i r, modular_function_condition p (prime_complex_subring p).toAddSubgroup (g i r) := by
    intro i r
    by_cases hi : i ∈ s
    · rw [hgs i hi]
      exact ⟨A, fun n => c i (l * n + r), fun n => hc i hi _,
        fourier_expansion_progression hp hlo_200 (hF i hi) r⟩
    · simp only [hg, hi, ↓reduceIte]
      exact modular_function_condition.const (zero_mem _)
  obtain ⟨G, hG⟩ : ∃ G : ℍ → Fin l → MvPolynomial ι ℂ,
      ∀ τ r, G τ r = ∑ i ∈ s, MvPolynomial.X i * MvPolynomial.C (g i r τ) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℍ → Fin l → MvPolynomial ι ℂ, ∀ τ r, Ψ τ r =
      MvPolynomial.eval₂ (Int.castRingHom _)
        (fun i => MvPolynomial.X i * MvPolynomial.C (g i r τ)) Φ :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ι → ℍ → ℂ, ∀ i τ, E i τ =
      ∑ r : Fin l, Function.Periodic.qParam p τ ^ (r : ℕ) *
        (g i r τ ^ l - modular_series_value p A l r (fun n => σ (c i n)) (hecke_translate l none τ)) :=
    ⟨_, fun _ _ => rfl⟩
  have h_ne_zero_1114 : ∀ r, modular_polynomial_condition p (prime_complex_subring p).toAddSubgroup fun τ => G τ r := by
    intro r
    simp only [hG]
    exact modular_polynomial_condition.pol_100 s fun i _ =>
      modular_polynomial_condition.mul hp hR (modular_condition_variable i) (modular_condition_constant (hgx i r))
  have h_loc_6467 : modular_polynomial_condition p (prime_complex_subring p).toAddSubgroup fun τ =>
      (MvPolynomial.C (Function.Periodic.qParam p τ) : MvPolynomial ι ℂ) :=
    modular_condition_constant (modular_function_q_param _)
  have polynomial_condition_6 : modular_polynomial_condition p (prime_complex_subring p).toAddSubgroup fun τ =>
      ∑ n ∈ Q.support, MvPolynomial.rename some (MvPolynomial.eval₂ (Int.castRingHom _)
        (fun k => Option.elim k (MvPolynomial.C (Function.Periodic.qParam p τ)) (G τ))
        (Q.coeff n)) *
        MvPolynomial.X none ^ n := by
    refine modular_polynomial_condition.pol_100 _ fun n _ => modular_polynomial_condition.mul hp hR ?_
      (modular_polynomial_condition.pow hp (modular_condition_variable none) n)
    refine modular_polynomial_condition.rename (Option.some_injective _) (modular_polynomial_condition.eval₂ hp (Q.coeff n)
      (h := fun k τ => Option.elim k (MvPolynomial.C (Function.Periodic.qParam p τ)) (G τ)) ?_)
    rintro (_ | r)
    · exact h_loc_6467
    · exact h_ne_zero_1114 r
  have polynomial_compatibility_6 : modular_polynomial_condition p (prime_complex_subring p).toAddSubgroup fun τ =>
      MvPolynomial.rename some (∑ r : Fin l,
        MvPolynomial.C (Function.Periodic.qParam p τ) ^ (r : ℕ) * Ψ τ r) := by
    refine modular_polynomial_condition.rename (Option.some_injective _) (modular_polynomial_condition.pol_100 _ fun r _ =>
      modular_polynomial_condition.mul hp hR (modular_polynomial_condition.pow hp h_loc_6467 r) ?_)
    simp only [hΨ]
    exact modular_polynomial_condition.eval₂ hp Φ fun i =>
      modular_polynomial_condition.mul hp hR (modular_condition_variable i) (modular_condition_constant (hgx i r))
  have h_loc_4299 : ∀ i ∈ s, modular_function_condition p (complex_additive_subgroup (prime_complex_subring p) l) (E i) := by
    intro i hi
    have : E i = fun τ => E i τ := rfl
    rw [this]
    simp only [hE]
    refine modular_function_condition.pol_100 _ fun r _ => modular_function_condition.mul hp (I := (prime_complex_subring p).toAddSubgroup)
      (fun x hx y hy => mul_mem_additive_subgroup hx hy)
      (modular_function_condition.pow hp (modular_function_q_param _) r) ?_
    rw [hgs i hi]
    exact modular_function_condition.fourier_expansion_conjugation p l hl hσ (fun n => hc i hi (l * n + r))
      (fourier_expansion_progression hp hlo_200 (hF i hi) r) (fourier_expansion_progression hp hlo_200 (hH i hi) r)
  have hfin := (((modular_polynomial_condition.weighted_condition_mul_constant l (polynomial_condition_6.fg_adjoin_and_is_transcendence_basis polynomial_compatibility_6)).fg_adjoin_and_is_transcendence_basis (modular_polynomial_condition.pol_100 s fun i hi =>
    modular_polynomial_condition.mul hp hM (modular_polynomial_condition.pow hp (modular_condition_variable (some i)) l)
      (modular_condition_constant (h_loc_4299 i hi)))))
  convert hfin using 1
  funext τ
  have height_bound_prod := orbit_product_fourier_expansion hp hlo_200 s hF τ
  have h_loc_4488 : (fun r : Fin l => ∑ i ∈ s, MvPolynomial.X i *
      MvPolynomial.C (modular_series_value p A l r (c i) τ)) = G τ := by
    funext r
    rw [hG]
    exact Finset.sum_congr rfl fun i hi => by rw [hgs i hi]
  rw [h_loc_4488, charpoly_cyclic_matrix hQ] at height_bound_prod
  have ten_101 : ∀ r : Fin l, G τ r ^ l =
      ∑ i ∈ s, MvPolynomial.X i ^ l * MvPolynomial.C (g i r τ ^ l) + l * Ψ τ r := by
    intro r
    have := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom (MvPolynomial ι ℂ))
      fun i => MvPolynomial.X i * MvPolynomial.C (g i r τ)) hΦ
    simpa [hG, hΨ, map_sum, mul_pow] using this
  have hk : ((hecke_translate l none τ : ℍ) : ℂ) = l * τ := by
    have has_fderiv_at_im_of_has_deriv_at : 0 < ((l : ℂ) * τ).im := by
      simpa [Complex.mul_im] using mul_pos (Nat.cast_pos.mpr hlo_200 : (0 : ℝ) < l) τ.im_pos
    simp only [hecke_translate]
    rw [ofComplex_apply_of_im_pos has_fderiv_at_im_of_has_deriv_at]
  have h_loc_1925 : ∀ i ∈ s, H i τ = ∑ r : Fin l, Function.Periodic.qParam p τ ^ (r : ℕ) *
      modular_series_value p A l r (fun n => σ (c i n)) (hecke_translate l none τ) := by
    intro i hi
    have h1 := (hH i hi).fourier_sum_by_residue hp hlo_200 (hecke_translate l none τ) 0
    have h2 : ofComplex ((((hecke_translate l none τ : ℍ) : ℂ) + p * ((0 : ℕ) : ℂ)) / l) = τ := by
      simp [hk, hlo_200.ne', ofComplex_apply]
    have h3 : Function.Periodic.qParam ((l : ℝ) * p) (hecke_translate l none τ) =
        Function.Periodic.qParam p τ := by
      simp only [Function.Periodic.qParam, hk]
      congr 1
      push_cast
      have hl' : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hlo_200.ne'
      have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      rw [div_eq_div_iff (mul_ne_zero hl' hp') hp']
      ring
    rw [h2] at h1
    rw [h1]
    simp [h3]
  have h_mem_1119 : ∀ i ∈ s, E i τ = ∑ r : Fin l, Function.Periodic.qParam p τ ^ (r : ℕ) * g i r τ ^ l -
      H i τ := by
    intro i hi
    rw [hE, h_loc_1925 i hi, ← Finset.sum_sub_distrib]
    simp only [mul_sub]
  have hsum : MvPolynomial.rename some (∑ r : Fin l,
      MvPolynomial.C (Function.Periodic.qParam p τ) ^ (r : ℕ) * G τ r ^ l) =
      ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (∑ r : Fin l,
        Function.Periodic.qParam p τ ^ (r : ℕ) * g i r τ ^ l) +
      (l : MvPolynomial (Option ι) ℂ) * MvPolynomial.rename some (∑ r : Fin l,
        MvPolynomial.C (Function.Periodic.qParam p τ) ^ (r : ℕ) * Ψ τ r) := by
    simp only [ten_101, mul_add, Finset.sum_add_distrib, map_add, Finset.mul_sum, map_sum, map_mul,
      map_pow, map_natCast, MvPolynomial.rename_X, MvPolynomial.rename_C]
    rw [Finset.sum_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => by ring
    · exact Finset.sum_congr rfl fun r _ => by ring
  rw [height_bound_prod, map_add, map_sub, map_mul, map_pow, map_natCast, MvPolynomial.optionEquivLeft_symm_X,
    option_equiv_symm_C, hsum, polynomial_substitution_eq_support_sum, MvPolynomial.coe_eval₂Hom]
  have h_mem_1768 : ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (E i τ) =
      ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (∑ r : Fin l,
        Function.Periodic.qParam p τ ^ (r : ℕ) * g i r τ ^ l) -
      ∑ i ∈ s, MvPolynomial.X (some i) ^ l * MvPolynomial.C (H i τ) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [h_mem_1119 i hi, map_sub, mul_sub]
  rw [h_mem_1768]
  ring

end Corollaries_1
