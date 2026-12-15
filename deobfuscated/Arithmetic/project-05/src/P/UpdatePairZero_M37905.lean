module
public import P.UniformGrowthOfHeightAndSpecialization_M66073

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1.IntermediateFieldArithmetic_2
open w_arith.V.SchemeSetting_1

section arithmetic_dedekind_polynomial_condition
variable {L : Type} [Field L] [Algebra ℚ L]

theorem derivation_eq_zero_of_algebraic_2 [CharZero L] {ι : Type} (δ : Derivation ℚ L (Ω[L⁄ℚ])) {z : ι → L}
    (hz : ∀ i, δ (z i) = 0) {y : L} (hy : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range z)) y) : δ y = 0 := by
  set F := IntermediateField.adjoin ℚ (Set.range z)
  have hF : ∀ c : F, δ (c : L) = 0 := fun ⟨c, hc⟩ => by
    induction hc using IntermediateField.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact hz i
    | algebraMap q => exact δ.map_algebraMap q
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | inv x _ hx => rw [Derivation.leibniz_inv, hx, smul_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  have key : ∀ p : Polynomial F,
      δ (Polynomial.aeval y p) = Polynomial.aeval y (Polynomial.derivative p) • δ y := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.derivative_add, map_add, add_smul]
    | monomial n c =>
      rw [Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow,
        IntermediateField.algebraMap_apply, hF c, Polynomial.derivative_monomial,
        Polynomial.aeval_monomial, smul_zero, add_zero, map_mul, map_natCast,
        IntermediateField.algebraMap_apply, ← Nat.cast_smul_eq_nsmul L, smul_smul, smul_smul]
  have h := key (minpoly F y)
  rw [minpoly.aeval, map_zero] at h
  exact (smul_eq_zero.1 h.symm).resolve_left
    ((minpoly.irreducible hy.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval F y))

theorem kaehler_differential_expansion [CharZero L] (x y : L) (D₁ D₂ : Derivation ℚ L L)
    (hd : D₁ x = 1 ∧ D₁ y = 0 ∧ D₂ x = 0 ∧ D₂ y = 1)
    (halg : ∀ z : L, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range ![x, y])) z) (z : L) :
    KaehlerDifferential.D ℚ L z =
      D₁ z • KaehlerDifferential.D ℚ L x + D₂ z • KaehlerDifferential.D ℚ L y := by
  let δ : Derivation ℚ L (Ω[L⁄ℚ]) := KaehlerDifferential.D ℚ L -
    (LinearMap.toSpanSingleton L _ (KaehlerDifferential.D ℚ L x)).compDer D₁ -
    (LinearMap.toSpanSingleton L _ (KaehlerDifferential.D ℚ L y)).compDer D₂
  have hδ : ∀ w, δ w = KaehlerDifferential.D ℚ L w -
      (D₁ w • KaehlerDifferential.D ℚ L x + D₂ w • KaehlerDifferential.D ℚ L y) := fun w => by
    simp [δ, Derivation.coe_comp, sub_sub]
  have h0 : ∀ i, δ (![x, y] i) = 0 := fun i => by
    fin_cases i <;> simp [hδ, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2]
  exact sub_eq_zero.1 ((hδ z).symm.trans (derivation_eq_zero_of_algebraic_2 δ h0 (halg z)))

end arithmetic_dedekind_polynomial_condition

private theorem update_pair_zero {M : Type} (u v w : M) : Function.update ![u, v] 0 w = ![w, v] := by
  ext i; fin_cases i <;> rfl

private theorem update_pair_one {M : Type} (u v w : M) : Function.update ![u, v] 1 w = ![u, w] := by
  ext i; fin_cases i <;> rfl

section Alternating
variable {R M N : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

theorem alternating_pair_change_basis (g : M [⋀^Fin 2]→ₗ[R] N) (P Q : M) (a b c d : R) :
    g ![a • P + b • Q, c • P + d • Q] = (a * d - b * c) • g ![P, Q] := by
  have h_loc_19207 : ∀ u u' v, g ![u + u', v] = g ![u, v] + g ![u', v] := fun u u' v => by
    rw [← update_pair_zero u v (u + u'), g.map_update_add, update_pair_zero, update_pair_zero]
  have h_loc_14490 : ∀ u v v', g ![u, v + v'] = g ![u, v] + g ![u, v'] := fun u v v' => by
    rw [← update_pair_one u v (v + v'), g.map_update_add, update_pair_one, update_pair_one]
  have smul₀ : ∀ (r : R) u v, g ![r • u, v] = r • g ![u, v] := fun r u v => by
    rw [← update_pair_zero u v (r • u), g.map_update_smul, update_pair_zero]
  have smul₁ : ∀ (r : R) u v, g ![u, r • v] = r • g ![u, v] := fun r u v => by
    rw [← update_pair_one u v (r • v), g.map_update_smul, update_pair_one]
  have sta_101 : ∀ u, g ![u, u] = 0 := fun u => g.map_eq_zero_of_eq ![u, u] (i := 0) (j := 1) rfl (by decide)
  have swap : g ![Q, P] = -g ![P, Q] := by
    have := g.map_swap ![P, Q] (i := 0) (j := 1) (by decide)
    rw [← this]
    congr 1
    ext i; fin_cases i <;> rfl
  rw [h_loc_19207, h_loc_14490, h_loc_14490, smul₀, smul₀, smul₀, smul₀, smul₁, smul₁, smul₁, smul₁, sta_101, sta_101, swap]
  module

end Alternating

section Wedge
variable {L : Type} [Field L] [Algebra ℚ L] [CharZero L]

theorem wedge_differential_pair_eq_det (x y : L) (D₁ D₂ : Derivation ℚ L L) (hd : D₁ x = 1 ∧ D₁ y = 0 ∧ D₂ x = 0 ∧ D₂ y = 1)
    (halg : ∀ z : L, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range ![x, y])) z) (u v : L) :
    wedgeD_1 ℚ 2 ![u, v] = (D₁ u * D₂ v - D₂ u * D₁ v) • wedgeD_1 ℚ 2 ![x, y] := by
  have hw : ∀ a b : L, wedgeD_1 ℚ 2 ![a, b] =
      exteriorPower.ιMulti L 2 ![KaehlerDifferential.D ℚ L a, KaehlerDifferential.D ℚ L b] := fun a b => by
    unfold wedgeD_1
    congr 1
    ext i; fin_cases i <;> rfl
  rw [hw, hw, kaehler_differential_expansion x y D₁ D₂ hd halg u, kaehler_differential_expansion x y D₁ D₂ hd halg v, alternating_pair_change_basis]

def derivation_wedge_pairing (D₁ D₂ : Derivation ℚ L L) : ⋀[L]^2 (Ω[L⁄ℚ]) →ₗ[L] L :=
  exteriorPower.alternatingMapLinearEquiv (Matrix.detRowAlternating.compLinearMap
    (LinearMap.pi ![D₁.liftKaehlerDifferential, D₂.liftKaehlerDifferential]))

theorem eval_wedge_eq_jacobian (D₁ D₂ : Derivation ℚ L L) (u v : L) :
    derivation_wedge_pairing D₁ D₂ (wedgeD_1 ℚ 2 ![u, v]) = D₁ u * D₂ v - D₂ u * D₁ v := by
  unfold derivation_wedge_pairing wedgeD_1
  rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, AlternatingMap.compLinearMap_apply]
  show Matrix.det (Matrix.of fun i => (LinearMap.pi ![D₁.liftKaehlerDifferential, D₂.liftKaehlerDifferential])
    ((KaehlerDifferential.D ℚ L) (![u, v] i))) = _
  rw [Matrix.det_fin_two]
  simp [Derivation.liftKaehlerDifferential_comp_D]

theorem tensor_power_wedge_ne_zero (x y : L) (D₁ D₂ : Derivation ℚ L L)
    (hd : D₁ x = 1 ∧ D₁ y = 0 ∧ D₂ x = 0 ∧ D₂ y = 1) (m : ℕ) (c : L) (hc : c ≠ 0) :
    c • (PiTensorProduct.tprod L fun _ : Fin m => wedgeD_1 ℚ 2 ![x, y] : PluriForm_1 ℚ L 2 m) ≠ 0 := by
  intro h
  have := congrArg (PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra L (Fin m) L).compLinearMap
    fun _ => derivation_wedge_pairing D₁ D₂)) h
  rw [map_smul, PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, map_zero] at this
  simp only [eval_wedge_eq_jacobian, hd.1, hd.2.1, hd.2.2.1, hd.2.2.2, mul_one, mul_zero, sub_zero,
    Finset.prod_const_one, smul_eq_mul] at this
  exact hc this

theorem tprod_const_smul {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (m : ℕ) (j : R) (W : M) :
    (PiTensorProduct.tprod R fun _ : Fin m => j • W) = j ^ m • PiTensorProduct.tprod R fun _ : Fin m => W := by
  rw [show (fun _ : Fin m => j • W) = fun i => (fun _ => j) i • (fun _ => W) i from rfl,
    MultilinearMap.map_smul_univ]
  simp

end Wedge

end w_arith.Deduction_1.RationalValues_1.IntermediateFieldArithmetic_2
