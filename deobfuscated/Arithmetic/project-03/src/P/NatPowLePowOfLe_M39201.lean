module
public import P.ExistsValuationAdaptedCoordinates_M25699

@[expose] public section

namespace w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1

theorem nat_pow_le_pow_of_le {X X' b b' : ℕ} (hX : 1 ≤ X) (h_loc_12064 : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  (Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left h_loc_12064 b')

theorem projective_point_field_condition.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : projective_point_field_condition X b P) (hX : 1 ≤ X)
    (h_loc_12064 : X ≤ X') (hb : b ≤ b') : projective_point_field_condition X' b' P :=
  ⟨h.1.trans hb, h.2.trans (nat_pow_le_pow_of_le hX h_loc_12064 hb)⟩

theorem bounded_integral_polynomial.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : bounded_integral_polynomial X b q) (hX : 1 ≤ X) (h_loc_12064 : X ≤ X') (hb : b ≤ b') : bounded_integral_polynomial X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX h_loc_12064 hb⟩

def RationalShadowApproximation.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : RationalShadowApproximation X b s r a) (hX : 1 ≤ X) (h_loc_12064 : X ≤ X')
    (hb : b ≤ b') : RationalShadowApproximation X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (nat_pow_le_pow_of_le hX h_loc_12064 hb),
    fun i j => (S.inv.2.2.2 i j).trans (nat_pow_le_pow_of_le hX h_loc_12064 hb)⟩
  scale := S.scale
  scale_ne_zero_and_abs_le := ⟨S.scale_ne_zero_and_abs_le.1, S.scale_ne_zero_and_abs_le.2.trans (nat_pow_le_pow_of_le hX h_loc_12064 hb)⟩
  eqn := S.eqn
  equation_spec := fun i => ⟨(S.equation_spec i).1, (S.equation_spec i).2.1.mono hX h_loc_12064 hb, (S.equation_spec i).2.2⟩

theorem dedekind_norm_condition_holds_2 : shadow_and_coordinate_bounds_mono :=
  ⟨fun _ _ _ _ _ _ _ _ S hX h_loc_12064 hb => ⟨S.mono (by omega) h_loc_12064 hb, rfl⟩,
    fun _ _ _ _ _ _ hX h_loc_12064 hκ ⟨H, h0, hs, he⟩ => ⟨H, h0, hs.mono (by omega) h_loc_12064 hκ, he⟩⟩

end w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1
