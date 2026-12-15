module
public import P.LocalizedPolynomialAdjoinRoot_M80466

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

theorem prime_ring_theorem : polynomial_degree_condition_89 := by
  intro p _ B A K _ _ _ _ _ π h hh hB
  let φ : A →+* K := (frobenius K p).comp π
  let : Module A K := Module.compHom K φ
  let : Module B K := Module.compHom K (φ.comp (algebraMap B A))
  have : IsScalarTower B A K := ⟨fun b a x => by
    change φ (b • a) * x = φ (algebraMap B A b) * (φ a * x)
    rw [Algebra.smul_def, map_mul, mul_assoc]⟩
  have log_height_add_le_of_finrank_le : ∀ a b, h (a + b) = h a + h b := fun a b => by simp [hh.map_add]
  have hmul : ∀ a b, h (a * b) = φ a * h b + φ b * h a := fun a b => by
    simp [φ, frobenius_def, hh.map_mul]
  let L : A →ₗ[B] K :=
    { toFun := h
      map_add' := log_height_add_le_of_finrank_le
      map_smul' := fun b a => by
        change h (b • a) = φ (algebraMap B A b) * h a
        rw [Algebra.smul_def, hmul, hB, mul_zero, add_zero] }
  let D : Derivation B A K := Derivation.mk' L hmul
  refine ⟨D.liftKaehlerDifferential.toAddMonoidHom, fun a ω => ?_, fun a => ?_⟩
  · change D.liftKaehlerDifferential (a • ω) = _
    rw [map_smul]
    change φ a * _ = _
    simp [φ, frobenius_def]
  · exact D.liftKaehlerDifferential_comp_D a

end w_arith.AbelianHeights_1.valuation_level_condition
