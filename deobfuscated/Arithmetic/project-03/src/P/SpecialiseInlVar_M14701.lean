module
public import P.SmallPolynomialMatrixLift_M96245

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.ExplicitInequalities_1

open MvPolynomial

variable {c ι B : Type} [CommRing B]

private theorem specialise_rename_inr (w : ι → B) (P : MvPolynomial ι ℤ) :
    specialise_1 c w (rename Sum.inr P) = C (aeval w P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [specialise_1]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, hp, rename_X, map_mul]; simp [specialise_1]

private theorem specialise_inl_var (w : ι → B) (a : c) :
    specialise_1 c w (X (Sum.inl a)) = X a := by
  simp [specialise_1]

theorem polynomial_family_theorem : pow_mul_specialization_lift := by
  intro c ι B _ N w hw F
  induction F using MvPolynomial.induction_on with
  | C b =>
    obtain ⟨k, P, hP⟩ := hw b
    refine ⟨k, rename Sum.inr P, ?_⟩
    rw [specialise_rename_inr, ← hP, map_mul, map_pow, map_natCast]
  | add F G hF hG =>
    obtain ⟨k, P, hP⟩ := hF
    obtain ⟨l, Q, hQ⟩ := hG
    refine ⟨k + l, N ^ l * P + N ^ k * Q, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, map_natCast, ← hP, ← hQ]
    ring
  | mul_X F a hF =>
    obtain ⟨k, P, hP⟩ := hF
    refine ⟨k, P * X (Sum.inl a), ?_⟩
    rw [map_mul, specialise_inl_var, ← hP, mul_assoc]

end w_arith.AbelianHeights_1.ExplicitInequalities_1
