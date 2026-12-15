module
public import P.WeierstrassPeriodData_M22421
import P.CombinedArithmeticConditions_M53852
import P.InvariantFourierFamilyOfValuation_M20448

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

private abbrev prime_coordinate_space (p : ℕ) : Type := {v : Fin 2 → ZMod p // v ≠ 0}

private theorem modular_action_ne_zero {p : ℕ} (g : SL(2, ℤ)) {v : Fin 2 → ZMod p} (wed_100 : v ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec v ≠ 0 := by
  intro h
  apply wed_100
  have dif_105 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    have := (Int.castRingHom (ZMod p)).map_det g.1
    rw [g.2, map_one] at this
    exact this.symm
  calc v = ((g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p)).mulVec v := by
        rw [Matrix.adjugate_mul, dif_105, one_smul, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

private noncomputable instance prime_coordinate_space.modular_group_residue_action (p : ℕ) :
    MulAction SL(2, ℤ) (prime_coordinate_space p) where
  smul g a := ⟨(g.1.map ((↑) : ℤ → ZMod p)).mulVec a.1, modular_action_ne_zero g a.2⟩
  one_smul a := by
    refine Subtype.ext ?_
    change ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec a.1 = a.1
    simp
  mul_smul g h a := by
    refine Subtype.ext ?_
    change ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec a.1 =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec a.1)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    congr 1
    exact Matrix.map_mul (f := Int.castRingHom (ZMod p))

private theorem is_algebraic_of_eval_root {z : ℂ} {P : Polynomial ℂ} (hP : P.Monic)
    (hc : ∀ i, P.coeff i ∈ (algebraicClosure ℚ ℂ).toSubfield) (hz : P.eval z = 0) :
    IsAlgebraic ℚ z := by
  have hl : P ∈ Polynomial.lifts (algebraMap (algebraicClosure ℚ ℂ) ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨_, hc n⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hP
  have hi : IsIntegral (algebraicClosure ℚ ℂ) z := ⟨q, hqm, by rw [← Polynomial.eval_map, hq, hz]⟩
  exact (isIntegral_trans _ hi).isAlgebraic

variable {p : ℕ} [Fact p.Prime]

theorem parameter_is_algebraic : IsAlgebraic ℚ (prime_complex_parameter p) := by
  refine IsAlgebraic.of_pow (Fact.out : p.Prime).pos ?_
  rw [prime_complex_parameter, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
    AddChar.map_zero_eq_one]
  exact isAlgebraic_one

private theorem prime_subring_mem_algebraic_closure {x : ℂ} (hx : x ∈ prime_complex_subring p) :
    x ∈ (algebraicClosure ℚ ℂ).toSubfield := by
  have hle : prime_complex_subring p ≤ (algebraicClosure ℚ ℂ).toSubalgebra.toSubring := by
    rw [prime_complex_subring, Subring.closure_le, Set.singleton_subset_iff]
    exact mem_algebraicClosure_iff.2 (parameter_is_algebraic (p := p))
  exact hle hx

theorem algebraic_modular_torsion_coordinate (k : Fin 3) (v : Fin 2 → ZMod p) {τ : ℍ}
    (h : IsAlgebraic ℚ (modular_discriminant τ)) : IsAlgebraic ℚ (modular_torsion_coordinate k p v τ) := by
  classical
  by_cases wed_100 : v = 0
  · rw [wed_100, modular_torsion_coordinate_zero_1]
    exact isAlgebraic_zero
  let f : prime_coordinate_space p → ℍ → ℂ := fun w σ => (valuation_exponent_1 k p : ℂ) * modular_torsion_coordinate k p w.1 σ
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ w : prime_coordinate_space p, ∃ β : ℕ → ℂ, (∀ n, β n ∈ prime_complex_subring p) ∧
      fourier_expansion_condition p p (f w) β := fun w => prime_residue_properties.2.2.1 k p w.1 w.2
  have hinv : ∀ (g : SL(2, ℤ)) w σ, f (g • w) (g • σ) = f w σ := by
    intro g w σ
    change (valuation_exponent_1 k p : ℂ) *
      modular_torsion_coordinate k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec w.1) (g • σ) = _
    rw [prime_residue_properties.2.1 k p g w.1 σ]
  obtain ⟨P, h_loc_542, hPc, hPe⟩ := invariant_fourier_family_of_valuation valuation_condition_holds f p parabolic_lie_automorphism_exp_of_nilpotent_ad hinv
    (algebraicClosure ℚ ℂ).toSubfield (fun x hx => prime_subring_mem_algebraic_closure hx) τ
    (mem_algebraicClosure_iff.2 h) ⟨v, wed_100⟩
  have hm : (valuation_exponent_1 k p : ℂ) * modular_torsion_coordinate k p v τ ∈ algebraicClosure ℚ ℂ :=
    mem_algebraicClosure_iff.2 (is_algebraic_of_eval_root h_loc_542 hPc hPe)
  have eva_108 : (valuation_exponent_1 k p : ℂ) ≠ 0 := by
    simp [valuation_exponent_1, (Fact.out : p.Prime).ne_zero]
  rw [← inv_mul_cancel_left₀ eva_108 (modular_torsion_coordinate k p v τ)]
  exact mem_algebraicClosure_iff.1 (mul_mem (inv_mem (natCast_mem _ _)) hm)

end Corollaries_1.SubspaceDegree
