import P.SubOneSmallOfEighthPowSmall_M40889

noncomputable section
namespace w_arith.ValueGroupArithmetic
open Classical w_arith.PolyValuations w_arith.BaseValGeom

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (v : Valuation F Γ)

theorem wronskian_three_term_identity_1 (c : Fin 4 → F) (k l m : Fin 4) :
    c m * exi_101 D c k l = c k * exi_101 D c m l + c l * exi_101 D c k m := by
  simp only [exi_101]; ring

theorem wronskian_value_symm (c : Fin 4 → F) (k l : Fin 4) : v (exi_101 D c k l) = v (exi_101 D c l k) := by
  have : exi_101 D c k l = -exi_101 D c l k := by simp only [exi_101]; ring
  rw [this, Valuation.map_neg]

theorem weighted_minor_identity [CharZero F] (c : Fin 4 → F) (e : c 0 ^ 8 + c 3 ^ 8 = c 1 ^ 8 + c 2 ^ 8) :
    c 2 ^ 7 * exi_101 D c 2 3 = c 0 ^ 7 * exi_101 D c 0 3 - c 1 ^ 7 * exi_101 D c 1 3 := by
  have hD : D (c 0 ^ 8 + c 3 ^ 8) = D (c 1 ^ 8 + c 2 ^ 8) := by rw [e]
  simp only [map_add, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul] at hD
  push_cast at hD
  have h_loc_9582 : (8 : F) ≠ 0 := by exact_mod_cast (by norm_num : (8 : ℕ) ≠ 0)
  have h' : c 0 ^ 7 * D (c 0) + c 3 ^ 7 * D (c 3) = c 1 ^ 7 * D (c 1) + c 2 ^ 7 * D (c 2) := by
    apply mul_left_cancel₀ h_loc_9582
    linear_combination hD
  simp only [exi_101]
  linear_combination -(D (c 3)) * e + c 3 * h'

def coefficient_valuation_2 (c : Fin 4 → F) : Γ := Finset.univ.sup fun q : Fin 4 × Fin 4 => v (exi_101 D c q.1 q.2)

theorem valuation_minor_le_1 (c : Fin 4 → F) (k l : Fin 4) : v (exi_101 D c k l) ≤ coefficient_valuation_2 D v c :=
  Finset.le_sup (f := fun q : Fin 4 × Fin 4 => v (exi_101 D c q.1 q.2)) (Finset.mem_univ (k, l))

theorem exists_pair_attaining_valuation (c : Fin 4 → F) : ∃ k l, v (exi_101 D c k l) = coefficient_valuation_2 D v c := by
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    (fun q : Fin 4 × Fin 4 => v (exi_101 D c q.1 q.2))
  exact ⟨q.1, q.2, hq.symm⟩

theorem normalized_pair_value_eq (c : Fin 4 → F) : f670928 D v c = coefficient_valuation_2 D v c / n746359 v c ^ 2 := rfl

end
end w_arith.ValueGroupArithmetic
