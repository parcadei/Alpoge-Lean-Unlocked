module
public import P.ModularFunctionCondition_M46447

@[expose] public section
namespace Corollaries_1

open UpperHalfPlane

private theorem prime_mul_mod_injective {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (mul_map_div_of_fixed : l ≠ p) :
    Function.Injective fun j : Fin l => (⟨p * j % l, Nat.mod_lt _ hl.pos⟩ : Fin l) := by
  intro i j h
  have h' : p * (i : ℕ) ≡ p * j [MOD l] := congrArg Fin.val h
  have hc : Nat.gcd l p = 1 := (Nat.coprime_primes hl hp).2 mul_map_div_of_fixed
  have h'' := Nat.ModEq.cancel_left_of_coprime hc h'
  exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using h'')

theorem hecke_torsion_coordinate_transform (hW : modular_torsion_coordinate_invariance) (k : Fin 3) (p l : ℕ) [Fact p.Prime]
    (hl : l.Prime) (mul_map_div_of_fixed : l ≠ p) :
    ∃ e : Fin l ≃ Fin l, ∀ (b : Fin l) (a : Fin 2 → ZMod p) (τ : ℍ),
      modular_torsion_coordinate k p (((hecke_representative l (some b)).map ((↑) : ℤ → ZMod p)).mulVec a)
          (hecke_translate l (some b) τ) =
        modular_torsion_coordinate k p ![a 0, (l : ZMod p) * a 1] (ofComplex (((τ : ℂ) + p * (e b : ℕ)) / l)) := by
  have hp : p.Prime := Fact.out
  let f : Fin l → Fin l := fun j => ⟨p * j % l, Nat.mod_lt _ hl.pos⟩
  have hf : Function.Bijective f := Finite.injective_iff_bijective.1 (prime_mul_mod_injective hp hl mul_map_div_of_fixed)
  refine ⟨(Equiv.ofBijective f hf).symm, fun b a τ => ?_⟩
  set j := (Equiv.ofBijective f hf).symm b
  have h_loc_7991 : p * (j : ℕ) % l = b := congrArg Fin.val ((Equiv.ofBijective f hf).apply_symm_apply b)
  set m : ℕ := p * (j : ℕ) / l
  have height_ratio_le : p * (j : ℕ) = l * m + b := by rw [← h_loc_7991]; exact (Nat.div_add_mod _ _).symm
  have hlo_102 : ((-(m : ℤ) : ℤ) : ZMod p) * (l : ZMod p) = ((b : ℕ) : ZMod p) := by
    have h := congrArg (Nat.cast : ℕ → ZMod p) height_ratio_le
    push_cast at h
    rw [ZMod.natCast_self, zero_mul] at h
    push_cast
    linear_combination h
  have hlo_200 : (0 : ℝ) < l := by exact_mod_cast hl.pos
  have has_fderiv_at_im_of_has_deriv_at : 0 < (((τ : ℂ) + p * (j : ℕ)) / l).im := by
    have h : (((τ : ℂ) + p * (j : ℕ)) / l).im = τ.im / l := by simp [Complex.div_natCast_im]
    rw [h]
    exact div_pos τ.im_pos hlo_200
  rw [← hW k p (ModularGroup.T ^ (-(m : ℤ))) ![a 0, (l : ZMod p) * a 1]
    (ofComplex (((τ : ℂ) + p * (j : ℕ)) / l))]
  congr 1
  · ext i
    simp only [ModularGroup.coe_T_zpow]
    fin_cases i
    · simp [hecke_representative, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      push_cast at hlo_102
      linear_combination (-a 1) * hlo_102
    · simp [hecke_representative, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · apply UpperHalfPlane.ext
    have h_cont_127 : 0 < (((τ : ℂ) + (b : ℕ)) / l).im := by
      have h : (((τ : ℂ) + (b : ℕ)) / l).im = τ.im / l := by simp [Complex.div_natCast_im]
      rw [h]
      exact div_pos τ.im_pos hlo_200
    have h_loc_14973 : (p : ℂ) * (j : ℕ) = l * m + (b : ℕ) := by exact_mod_cast height_ratio_le
    have h_loc_11375 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
    rw [ModularGroup.coe_T_zpow_smul_eq, hecke_translate]
    simp only [ofComplex_apply_of_im_pos has_fderiv_at_im_of_has_deriv_at, ofComplex_apply_of_im_pos h_cont_127, UpperHalfPlane.coe_mk]
    push_cast
    field_simp
    linear_combination -h_loc_14973

end Corollaries_1
