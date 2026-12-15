module
public import P.CurveOfInvariants_M50496

public section

namespace Corollaries_1.zilber_pink_conjecture_1.WeierstrassPlaces

open AbcStatement_1 Module NumberField

namespace period_point_is_torsion

lemma map_curve_of_invariants {K : Type} [Field K] (f : K →+* ℂ) (c₄ c₆ : K) :
    (curve_of_invariants c₄ c₆).map f = curve_of_invariants (f c₄) (f c₆) := by
  simp [curve_of_invariants, WeierstrassCurve.map, map_ofNat f 27, map_ofNat f 54]

lemma map_nonsingular_point {K : Type} [Field K] [DecidableEq K] [DecidableEq ℂ] (f : K →+* ℂ) (W : WeierstrassCurve K)
    (W' : WeierstrassCurve ℂ) (hW : W.map f = W') {x y : K} (h : W.toAffine.Nonsingular x y)
    (h' : W'.toAffine.Nonsingular (f x) (f y)) (n : ℕ)
    (hn : n • (.some _ _ h' : W'.toAffine.Point) = 0) :
    n • (.some x y h : W.toAffine.Point) = 0 := by
  subst hW
  let := f.toAlgebra
  have e :=
    map_nsmul (WeierstrassCurve.Affine.Point.map (W' := W) (F := K) (Algebra.ofId K ℂ)) n
      (WeierstrassCurve.Affine.Point.some x y h : (W.baseChange K).toAffine.Point)
  exact WeierstrassCurve.Affine.Point.map_injective (W' := W) (F := K) (Algebra.ofId K ℂ)
    (e.trans hn)

lemma torsion_of_lifted_coordinates {K : Type} [Field K] [DecidableEq K] [DecidableEq ℂ] (f : K →+* ℂ) (c₄ c₆ x y : K)
    (C₄ C₆ X Y : ℂ) (h₄ : f c₄ = C₄) (h₆ : f c₆ = C₆) (hx : f x = X) (hy : f y = Y) (n : ℕ)
    (hC : ∃ h, n • (.some X Y h : (curve_of_invariants C₄ C₆).toAffine.Point) = 0) :
    ∃ h : (curve_of_invariants c₄ c₆).toAffine.Nonsingular x y,
      n • (.some x y h : (curve_of_invariants c₄ c₆).toAffine.Point) = 0 := by
  subst h₄ h₆ hx hy
  obtain ⟨h', hn⟩ := hC
  have h : (curve_of_invariants c₄ c₆).toAffine.Nonsingular x y := by
    rw [← WeierstrassCurve.Affine.map_nonsingular (W := (curve_of_invariants c₄ c₆).toAffine) f.injective]
    rwa [WeierstrassCurve.Affine.map, map_curve_of_invariants]
  exact ⟨h, map_nonsingular_point f _ _ (map_curve_of_invariants f c₄ c₆) h h' n hn⟩

lemma twice_prime_mul_period_mem_lattice {p : ℕ} [NeZero p] (Λ : PeriodPair) (h : Fin 2 → ZMod 2)
    (a : Fin 2 → ZMod p) : ((2 * p : ℕ) : ℂ) * torsion_period_value Λ h a ∈ Λ.lattice := by
  rw [PeriodPair.mem_lattice]
  refine ⟨p * (h 0).val + 2 * (a 0).val, p * (h 1).val + 2 * (a 1).val, ?_⟩
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  simp only [torsion_period_value, scaled_period_vector]
  push_cast
  field_simp
  ring

end period_point_is_torsion

open period_point_is_torsion in
theorem torsion_of_period_point : period_point_is_torsion := by
  intro hW p _ L _ j Λ A _ hL
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨hdisc, -, ⟨u, v, hu, wed_100⟩, x, y, hxy, -⟩ := hL
  let S : Set Algebraic_1 :=
    Set.range (fun q : (Fin 2 → ZMod 2) × (Fin 2 → ZMod p) => x q.1 q.2) ∪
      Set.range (fun q : (Fin 2 → ZMod 2) × (Fin 2 → ZMod p) => y q.1 q.2)
  have hS : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  have : Finite S := hS.to_subtype
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin fun z _ => Algebra.IsIntegral.isIntegral z
  let M : IntermediateField ℚ Algebraic_1 := L ⊔ IntermediateField.adjoin ℚ S
  have : FiniteDimensional ℚ M := IntermediateField.finiteDimensional_sup _ _
  have : NumberField M := ⟨⟩
  have h_loc_23854 : L ≤ M := le_sup_left
  have hSM : ∀ z ∈ S, z ∈ M := fun z hz => le_sup_right (a := L) (IntermediateField.subset_adjoin ℚ S hz)
  let f : M →+* ℂ := (algebraicClosure ℚ ℂ).val.toRingHom.comp M.val.toRingHom
  have hf : ∀ z : M, f z = ((z : Algebraic_1) : ℂ) := fun _ => rfl
  let c₄ : M := IntermediateField.inclusion h_loc_23854 u / 108
  let c₆ : M := IntermediateField.inclusion h_loc_23854 v / 216
  have h₄ : f c₄ = Λ.g₂ / 108 := by
    simp only [c₄, map_div₀, map_ofNat]
    rw [hf]; exact congrArg (· / 108) hu
  have h₆ : f c₆ = Λ.g₃ / 216 := by
    simp only [c₆, map_div₀, map_ofNat]
    rw [hf]; exact congrArg (· / 216) wed_100
  refine ⟨M, inferInstance, c₄, c₆, h_loc_23854, h₄, h₆, fun h a hz => ?_⟩
  let xM : M := ⟨x h a, hSM _ (Or.inl ⟨(h, a), rfl⟩)⟩
  let weighted_irreducibility_bounds : M := ⟨y h a, hSM _ (Or.inr ⟨(h, a), rfl⟩)⟩ / 2
  have hx : f xM = Λ.weierstrassP (torsion_period_value Λ h a) := (hxy h a).1
  have hy : f weighted_irreducibility_bounds = Λ.derivWeierstrassP (torsion_period_value Λ h a) / 2 := by
    simp only [weighted_irreducibility_bounds, map_div₀, map_ofNat]
    exact congrArg (· / 2) (hxy h a).2
  have h_le_2929 : Λ.g₂ ^ 3 - 27 * Λ.g₃ ^ 2 ≠ 0 := by rw [hdisc]; norm_num
  obtain ⟨hP, hn⟩ := torsion_of_lifted_coordinates f c₄ c₆ xM weighted_irreducibility_bounds _ _ _ _ h₄ h₆ hx hy (2 * p)
    (hW Λ _ (2 * p) h_le_2929 hz (twice_prime_mul_period_mem_lattice Λ h a))
  exact ⟨xM, weighted_irreducibility_bounds, hP, hx, hy, hn⟩

end Corollaries_1.zilber_pink_conjecture_1.WeierstrassPlaces
