module
public import P.TorsionProductPolynomialCondition_M30140
public import P.TorsionPolynomialVariableExpansion_M99651
public import P.ResidueActionEqMulVec_M31776

@[expose] public section
namespace Corollaries_1

open UpperHalfPlane
open scoped MatrixGroups

private theorem modular_coordinate_form_condition (hE : torsion_coordinate_fourier_expansion) (k : Fin 3) (p : ℕ) [Fact p.Prime]
    {v : Fin 2 → ZMod p} (wed_100 : v ≠ 0) :
    modular_function_condition p (prime_complex_subring p).toAddSubgroup fun τ => modular_coordinate k p v τ := by
  obtain ⟨β, hβ, h⟩ := hE k p v wed_100
  exact ⟨p, β, hβ, h⟩

private theorem prime_cast_ne_zero_of_ne {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (mul_map_div_of_fixed : l ≠ p) :
    (l : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  exact mul_map_div_of_fixed ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm

private theorem hecke_representative_mul_vec_ne_zero {p l : ℕ} [Fact p.Prime] (hl : l.Prime) (mul_map_div_of_fixed : l ≠ p)
    {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    ((hecke_representative l none).map ((↑) : ℤ → ZMod p)).mulVec a ≠ 0 := by
  intro h
  apply ha
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [hecke_representative, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  have hl' := prime_cast_ne_zero_of_ne (p := p) hl mul_map_div_of_fixed
  funext i
  fin_cases i
  · simpa [hl'] using h0
  · simpa using h1

private theorem torsion_polynomial_linear_expansion (hE : torsion_coordinate_fourier_expansion) (k : Fin 3) (p l : ℕ)
    [Fact p.Prime] (hl : l.Prime) (mul_map_div_of_fixed : l ≠ p) :
    modular_polynomial_condition p (prime_complex_subring p).toAddSubgroup fun τ =>
      MvPolynomial.X none - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) * MvPolynomial.C (modular_coordinate k p
            (((hecke_representative l none).map ((↑) : ℤ → ZMod p)).mulVec a) (hecke_translate l none τ)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine (modular_condition_variable _).fg_adjoin_and_is_transcendence_basis (modular_polynomial_condition.pol_100 _ fun a ha => ?_)
  have ha : a ≠ 0 := (Finset.mem_filter.1 ha).2
  exact modular_polynomial_condition.mul hp (fun x hx y hy => (prime_complex_subring p).mul_mem hx hy)
    (modular_condition_variable _) (modular_condition_constant ((modular_coordinate_form_condition hE k p
      (hecke_representative_mul_vec_ne_zero hl mul_map_div_of_fixed ha)).fourier_expansion_hecke_translate_none hl.pos))

private theorem torsion_polynomial_power_expansion (hE : torsion_coordinate_fourier_expansion) (k : Fin 3) (p l : ℕ)
    [Fact p.Prime] (hl : l.Prime) (mul_map_div_of_fixed : l ≠ p) :
    modular_polynomial_condition p (prime_complex_subring p).toAddSubgroup fun τ =>
      MvPolynomial.X none ^ l - ∑ a ∈ Finset.univ.filter (fun a : Fin 2 → ZMod p => a ≠ 0),
          MvPolynomial.X (some a) ^ l * MvPolynomial.C (modular_coordinate k p ((l : ZMod p) • a) τ) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  refine ((modular_condition_variable _).pow hp l).fg_adjoin_and_is_transcendence_basis (modular_polynomial_condition.pol_100 _ fun a ha => ?_)
  have ha : a ≠ 0 := (Finset.mem_filter.1 ha).2
  exact modular_polynomial_condition.mul hp (fun x hx y hy => (prime_complex_subring p).mul_mem hx hy)
    ((modular_condition_variable _).pow hp l)
    (modular_condition_constant (modular_coordinate_form_condition hE k p
      (smul_ne_zero (prime_cast_ne_zero_of_ne hl mul_map_div_of_fixed) ha)))

private theorem torsion_coordinate_polynomial_modularity (hW : modular_torsion_coordinate_invariance) (hE : torsion_coordinate_fourier_expansion) (hG : torsion_fourier_coeff_galois_action)
    (k : Fin 3) (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (mul_map_div_of_fixed : l ≠ p) :
    modular_polynomial_condition p (complex_additive_subgroup (prime_complex_subring p) l) fun τ => torsion_coordinate_polynomial k p l τ := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hI : ∀ x ∈ prime_complex_subring p, ∀ y ∈ complex_additive_subgroup (prime_complex_subring p) l,
      x * y ∈ complex_additive_subgroup (prime_complex_subring p) l := fun x hx y hy => mul_mem_additive_subgroup hx hy
  have key := ((torsion_polynomial_variable_expansion hE hG k p l hl mul_map_div_of_fixed).mul' hp hI
    (torsion_polynomial_power_expansion hE k p l hl mul_map_div_of_fixed)).add
    ((torsion_polynomial_linear_expansion hE k p l hl mul_map_div_of_fixed).mul hp hI
      (torsion_product_polynomial_condition hW hE hG k p l hl mul_map_div_of_fixed))
  convert key using 2 with τ
  simp only [torsion_coordinate_polynomial, Fintype.prod_option, modular_coordinate]
  ring

theorem valuation_condition_of_polynomial_bounds (hW : modular_torsion_coordinate_invariance) (hE : torsion_coordinate_fourier_expansion) (hG : torsion_fourier_coeff_galois_action) :
    modular_coeff_expansion_prime_multiples := by
  intro k p l _ hl h_le_5368
  have mul_map_div_of_fixed : l ≠ p := by
    rintro rfl
    exact h_le_5368 (dvd_mul_left l 6)
  refine ⟨torsion_coordinate_polynomial_smul hW k p l hl, fun m g => ?_⟩
  have dif_105 : (g.1.map ((↑) : ℤ → ZMod p)).det ≠ 0 := by
    rw [show (g.1.map ((↑) : ℤ → ZMod p)).det = 1 from
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p)) g).2]
    exact one_ne_zero
  have hinj : Function.Injective
      (Option.map ((g.1.map ((↑) : ℤ → ZMod p)).mulVec ·)) :=
    Option.map_injective (Matrix.mulVec_injective_of_det_ne_zero dif_105)
  have h := (torsion_coordinate_polynomial_modularity hW hE hG k p l hl mul_map_div_of_fixed).rename hinj m
  obtain ⟨A, β, hβ, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := h
  refine ⟨A, β, fun n => hβ n, ?_⟩
  simpa only [torsion_coordinate_polynomial_smul hW k p l hl] using parabolic_lie_automorphism_exp_of_nilpotent_ad

end Corollaries_1
