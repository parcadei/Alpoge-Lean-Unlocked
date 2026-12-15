module
public import P.DetMapIntCastReal_M53426
public import P.ExistsAlgClosedValuationExtension_M45464

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups Manifold

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {N₀ m₀ : ℕ} {c : prime_residue_space_2 p}
  {F : residue_ring_mod_nat p → residue_ring_mod_nat p → ℍ → ℂ} {ψ : residue_ring_mod_nat p}

private lemma coprime_of_cast_ne_zero {x : ℤ} (hx : (x : ZMod p) ≠ 0) :
    IsCoprime x p := by
  have hp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd] at hx
  exact ((hp.irreducible.coprime_iff_not_dvd).mpr hx).symm

private lemma exists_coprime_congruent_lift {x : ℤ} (hx : IsCoprime x p) (y : ℤ) :
    ∃ y' : ℤ, (y' : ZMod p) = y ∧ IsCoprime x y' := by
  obtain ⟨u, v, h⟩ := hx
  refine ⟨y + (1 - y) * v * p, by simp, (1 - y) * u, 1, ?_⟩
  linear_combination (1 - y) * h

private lemma exists_bezout_ratio {x y : ZMod p} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ x₀ y₀ : ℤ, (x₀ : ZMod p) = x ∧ (y₀ : ZMod p) = y ∧ IsCoprime x₀ y₀ := by
  rcases h with hx | hy
  · obtain ⟨y₀, hy₀, co_mul_vec_eq_map_of_real_mul_vec⟩ := exists_coprime_congruent_lift
      (coprime_of_cast_ne_zero (p := p) (x := (x.val : ℤ))
        (by rwa [Int.cast_natCast, ZMod.natCast_zmod_val])) (y.val : ℤ)
    refine ⟨x.val, y₀, by rw [Int.cast_natCast, ZMod.natCast_zmod_val], ?_, co_mul_vec_eq_map_of_real_mul_vec⟩
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at hy₀
  · obtain ⟨x₀, hx₀, co_mul_vec_eq_map_of_real_mul_vec⟩ := exists_coprime_congruent_lift
      (coprime_of_cast_ne_zero (p := p) (x := (y.val : ℤ))
        (by rwa [Int.cast_natCast, ZMod.natCast_zmod_val])) (x.val : ℤ)
    refine ⟨x₀, y.val, ?_, by rw [Int.cast_natCast, ZMod.natCast_zmod_val], co_mul_vec_eq_map_of_real_mul_vec.symm⟩
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at hx₀

private lemma exists_integral_special_linear_lift {M : residue_ring_mod_nat p} (hM : M.det = 1) :
    ∃ g : SL(2, ℤ), g.1.map ((↑) : ℤ → ZMod p) = M := by
  have height_bihomogeneous_le : M 1 0 ≠ 0 ∨ M 1 1 ≠ 0 := by
    by_contra h
    push Not at h
    rw [det_fin_two, h.1, h.2] at hM
    simp at hM
  obtain ⟨c₀, d₀, hc, hd, co_mul_vec_eq_map_of_real_mul_vec⟩ := exists_bezout_ratio height_bihomogeneous_le
  obtain ⟨g₀, -, hg₀⟩ := ModularGroup.bottom_row_surj (R := ℤ)
    (show ![c₀, d₀] ∈ {cd : Fin 2 → ℤ | IsCoprime (cd 0) (cd 1)} from co_mul_vec_eq_map_of_real_mul_vec)
  have hlo_156 : g₀.1 1 0 = c₀ := congrFun hg₀ 0
  have h_loc_5274 : g₀.1 1 1 = d₀ := congrFun hg₀ 1
  have hN : g₀.1 0 0 * g₀.1 1 1 - g₀.1 0 1 * g₀.1 1 0 = 1 := by
    have := g₀.2
    rwa [det_fin_two] at this
  rw [hlo_156, h_loc_5274] at hN
  have hN' : ((g₀.1 0 0 : ℤ) : ZMod p) * M 1 1 - ((g₀.1 0 1 : ℤ) : ZMod p) * M 1 0 = 1 := by
    rw [← hc, ← hd]
    exact_mod_cast congrArg (Int.cast : ℤ → ZMod p) hN
  rw [det_fin_two] at hM
  set x : ZMod p := M 0 1 * ((g₀.1 0 0 : ℤ) : ZMod p) - M 0 0 * ((g₀.1 0 1 : ℤ) : ZMod p) with hx
  let T : SL(2, ℤ) := ⟨!![1, (x.val : ℤ); 0, 1], by simp [det_fin_two]⟩
  refine ⟨T * g₀, ?_⟩
  rw [show (T * g₀).1 = T.1 * g₀.1 from rfl]
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [T, hlo_156, h_loc_5274, hc, hd, ZMod.intCast_cast, ZMod.cast_id']
  · linear_combination (-((g₀.1 0 0 : ℤ) : ZMod p)) * hM + M 0 0 * hN'
  · linear_combination (-((g₀.1 0 1 : ℤ) : ZMod p)) * hM + M 0 1 * hN'

private lemma prime_residue_adjugate (a : ℤ) (b : ZMod p) (d : ℤ) :
    (prime_residue_element a b d : residue_ring_mod_nat p).adjugate = prime_residue_element d (-b) a := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [prime_residue_element, adjugate_fin_two]

private lemma paired_residue_integer_identity (ψ : residue_ring_mod_nat p) :
    residue_pair_coefficient 0 c ψ m₀ N₀ = 2 * p * N₀ - paired_residue_value c ψ m₀ N₀ - p * residue_integer_value c ψ m₀ := by
  simp only [residue_pair_coefficient, paired_residue_value]
  ring

private lemma residue_value_mul_left
    (hL : ∀ (g h : SL(2, ZMod p)) m X, c (g.1 * ψ * h.1) m (g.1 * X * h.1) = c ψ m X)
    {M : residue_ring_mod_nat p} (hM : M.det = 1) : residue_integer_value c (M * ψ) m₀ = residue_integer_value c ψ m₀ := by
  simp only [residue_integer_value]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have := hL ⟨M, hM⟩ 1 (-((p * k : ℕ) : ℤ) ^ 2) 0
  simpa using this

private lemma residue_value_adjugate (hA : ∀ m X, c ψ.adjugate m X.adjugate = c ψ m X) :
    residue_integer_value c ψ.adjugate m₀ = residue_integer_value c ψ m₀ := by
  simp only [residue_integer_value]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  have := hA (-((p * k : ℕ) : ℤ) ^ 2) 0
  rwa [adjugate_zero] at this

private lemma residue_index_adjugate (ψ : residue_ring_mod_nat p) : prime_residue_index ψ.adjugate = prime_residue_index ψ := by
  simp [prime_residue_index, adjugate_fin_two]

private lemma residue_component_adjugate (hA : ∀ m X, c ψ.adjugate m X.adjugate = c ψ m X) :
    residue_component_value 1 c ψ m₀ = residue_component_value 0 c ψ.adjugate m₀ := by
  simp only [residue_component_value, residue_character_sum, ite_true, ite_false,
    one_ne_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  calc ∑ b : ZMod p, (x : ℤ) * c ψ (-((y : ℤ) * x)) (prime_residue_element (y : ℤ) b (x : ℤ))
      = ∑ b : ZMod p, (x : ℤ) * c ψ.adjugate (-((x : ℤ) * y)) (prime_residue_element (x : ℤ) (-b) (y : ℤ)) :=
        Finset.sum_congr rfl fun b _ => by rw [← prime_residue_adjugate, hA, mul_comm (y : ℤ)]
    _ = ∑ b : ZMod p, (x : ℤ) * c ψ.adjugate (-((x : ℤ) * y)) (prime_residue_element (x : ℤ) b (y : ℤ)) :=
        Fintype.sum_equiv (Equiv.neg _) _ _ fun b => rfl

private lemma pair_coeff_one_eq_adjugate (hA : ∀ m X, c ψ.adjugate m X.adjugate = c ψ m X) :
    residue_pair_coefficient 1 c ψ m₀ N₀ = residue_pair_coefficient 0 c ψ.adjugate m₀ N₀ := by
  simp only [residue_pair_coefficient]
  rw [residue_component_adjugate hA, residue_index_adjugate, residue_value_adjugate hA]

theorem modular_expansion_condition_1.residue_pair_coefficient_congr (hF : matrix_fourier_inversion_and_hyperplane_sum) (H : modular_expansion_condition_1 t N₀ m₀ c F) (hp : 1000 ≤ p)
    (ht : t ≠ 0) {ψ ψ' : residue_ring_mod_nat p} (hψ : ψ.det = t) (hψ' : ψ'.det = t) (k k' : Fin 2) :
    residue_pair_coefficient k c ψ m₀ N₀ = residue_pair_coefficient k' c ψ' m₀ N₀ := by
  obtain ⟨-, -, -, -, -, -, -, hL, -, -⟩ := H.2.2 ψ hψ
  have hunit : IsUnit ψ.det := by rw [hψ]; exact ht.isUnit
  have P0 : ∀ φ : residue_ring_mod_nat p, φ.det = t → residue_pair_coefficient 0 c φ m₀ N₀ = residue_pair_coefficient 0 c ψ m₀ N₀ := by
    intro φ hφ
    have hM : (φ * ψ⁻¹).det = 1 := by
      have h1 : (φ * ψ⁻¹).det * ψ.det = 1 * ψ.det := by
        rw [← det_mul, nonsing_inv_mul_cancel_right ψ φ hunit, hφ, hψ, one_mul]
      exact mul_right_cancel₀ (hψ ▸ ht) h1
    obtain ⟨g, hg⟩ := exists_integral_special_linear_lift hM
    have hφ' : φ = g.1.map ((↑) : ℤ → ZMod p) * ψ := by
      rw [hg]
      exact (nonsing_inv_mul_cancel_right ψ φ hunit).symm
    rw [paired_residue_integer_identity, paired_residue_integer_identity, hφ', H.paired_residue_value_invariant hF hp ht hψ g, hg,
      residue_value_mul_left hL hM]
  have P : ∀ (j : Fin 2) (φ : residue_ring_mod_nat p), φ.det = t →
      residue_pair_coefficient j c φ m₀ N₀ = residue_pair_coefficient 0 c ψ m₀ N₀ := by
    intro j φ hφ
    fin_cases j
    · exact P0 φ hφ
    · obtain ⟨-, -, -, -, -, -, -, -, hA, -⟩ := H.2.2 φ hφ
      rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, pair_coeff_one_eq_adjugate hA]
      exact P0 _ (by simp [det_adjugate, hφ])
  rw [P k ψ hψ, P k' ψ' hψ']

end Corollaries_1
