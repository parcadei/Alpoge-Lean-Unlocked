module
public import P.HomogeneousVanishingPoint_M60411

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

theorem finsupp_algebra_condition : polynomial_coefficient_condition_53 := by
  intro B S _ _ _ g e
  refine ⟨fun a => (e.coord a).compDer (KaehlerDifferential.D B S), fun v => ?_, ?_, ?_⟩
  · exact (e.sum_repr _).symm
  · intro a m u v he b
    have h := congrArg (e.coord b) he
    simp only [Module.Basis.coord_apply, Module.Basis.repr_self, map_sum, map_smul,
      smul_eq_mul] at h
    change ∑ i, u i * e.repr (KaehlerDifferential.D B S (v i)) b = _
    rw [← h, Finsupp.single_apply]
  · intro s hs a v wed_100
    induction wed_100 using Algebra.adjoin_induction with
    | mem v wed_100 => exact hs v wed_100 a
    | algebraMap r => simp
    | add x y _ _ hx hy => simpa using add_mem hx hy
    | mul x y hx' hy' hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

end w_arith.AbelianHeights_1.valuation_level_condition
