module

public import P.AckermannIntermediateFieldBound_M60054

@[expose] public section

namespace Corollaries_1.WeierstrassArithmetic_3

private theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem weierstrass_height_bound_primrec_1 : Primrec₂ degree_weierstrass_height_bound :=
  primrec_pow.comp
    (Primrec.nat_mul.comp (Primrec.const 2)
      (primrec_pow.comp (Primrec.const 27) (Primrec.nat_mul.comp Primrec.fst Primrec.snd)))
    Primrec.fst

private theorem primrec_eight_mul_sq : Primrec₂ polynomial_complexity :=
  Primrec.nat_mul.comp Primrec.fst
    (primrec_pow.comp
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd) (Primrec.const 1))
      (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)))

private theorem weierstrass_parameter_primrec : Primrec scaled_thirteenth_power_bound :=
  Primrec.nat_mul.comp (Primrec.const _) (primrec_pow.comp Primrec.id (Primrec.const 13))

theorem computable_pair_holds : computable_pair := by
  refine ⟨weierstrass_parameter_primrec.to_comp, fun A hA => ?_⟩
  have hI : Computable (affine_weierstrass_degree_bound A) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 43)
        (hA.comp Computable.id (Computable.const 3599)))
      (Computable.const 3800)
  have hH : Computable₂ (ackermann_intermediate_field_bound A) :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp (Computable.const 85) Computable.snd)
      (Primrec.nat_mul.to_comp.comp (hI.comp Computable.fst)
        (Primrec.nat_add.to_comp.comp Computable.snd (Computable.const 1)))
  have hC : Computable₂ (degree_genus_bound A) :=
    weierstrass_height_bound_primrec_1.to_comp.comp Computable.fst hH
  exact ⟨hI, hH, hC, primrec_eight_mul_sq.to_comp.comp Computable.fst hC⟩

end Corollaries_1.WeierstrassArithmetic_3
