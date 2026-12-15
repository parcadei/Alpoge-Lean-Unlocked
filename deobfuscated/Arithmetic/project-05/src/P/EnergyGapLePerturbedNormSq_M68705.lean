module
public import P.NumberFieldCoordinateConditions_M89084

@[expose] public section

noncomputable section
namespace w_arith.Deduction_1.RationalValues_1
open IntermediateField KaehlerDifferential

namespace Lift

variable {K : Type} [Field K] [CharZero K]

theorem transcendence_basis_reduction : Algebra.FormallyEtale K (AlgebraicClosure K) :=
  Algebra.FormallyEtale.of_isSeparable ..

def exists_countable_compatible_extension (D : Derivation ℚ K K) : Derivation ℚ (AlgebraicClosure K) (AlgebraicClosure K) :=
  haveI := transcendence_basis_reduction (K := K)
  ((((Algebra.linearMap K (AlgebraicClosure K)).compDer D).liftKaehlerDifferential.liftBaseChange
      (AlgebraicClosure K)) ∘ₗ
    (tensorKaehlerEquivOfFormallyEtale ℚ K (AlgebraicClosure K)).symm.toLinearMap).compDer
    (KaehlerDifferential.D ℚ (AlgebraicClosure K))

theorem extension_algebra_map (D : Derivation ℚ K K) (z : K) :
    exists_countable_compatible_extension D (algebraMap K (AlgebraicClosure K) z) = algebraMap K (AlgebraicClosure K) (D z) := by
  have := transcendence_basis_reduction (K := K)
  simp [exists_countable_compatible_extension, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

omit [CharZero K] in
theorem exists_valuation_subring_comap_1 (O : ValuationSubring K) :
    ∃ O' : ValuationSubring (AlgebraicClosure K), O'.comap (algebraMap K _) = O := by
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing
    ((algebraMap K (AlgebraicClosure K)).comp O.subtype)
  refine ⟨A, le_antisymm (fun x hx => ?_) fun x hx => hA ⟨x, hx⟩⟩
  by_contra h_loc_13692
  have hx0 : x ≠ 0 := fun h => h_loc_13692 (h ▸ O.zero_mem)
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left h_loc_13692
  obtain ⟨v, wed_100⟩ := (hloc.map_nonunit (⟨x⁻¹, hinv⟩ : O) (IsUnit.of_mul_eq_one
    (⟨algebraMap K _ x, hx⟩ : A) (Subtype.ext (by simp [hx0])))).exists_right_inv
  have hv' : v.1 = x := by
    have := congrArg Subtype.val wed_100
    simp only [MulMemClass.coe_mul, OneMemClass.coe_one] at this
    exact ((inv_mul_eq_one₀ hx0).1 this).symm
  exact h_loc_13692 (hv' ▸ v.2)

theorem is_algebraic_over_adjoin_transcendence_basis (P : GaloisEquivariantPlaneData K) (z : AlgebraicClosure K) :
    IsAlgebraic ℚ⟮algebraMap K (AlgebraicClosure K) P.x,
      algebraMap K (AlgebraicClosure K) P.y⟯ z := by
  let F := ℚ⟮P.x, P.y⟯
  let φ := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
  have : Algebra.IsAlgebraic F K := ⟨P.is_algebraic_of_is_integral_adjoin⟩
  have : Algebra.IsAlgebraic F (AlgebraicClosure K) := Algebra.IsAlgebraic.trans F K _
  obtain ⟨p, hp, hpz⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F) z
  have hmem : ∀ a : F, φ a ∈ ℚ⟮φ P.x, φ P.y⟯ := by
    intro a
    have h : F.map φ = ℚ⟮φ P.x, φ P.y⟯ := by
      rw [IntermediateField.adjoin_map, Set.image_insert_eq, Set.image_singleton]
    exact h ▸ ⟨a, a.2, rfl⟩
  let g : F →+* ℚ⟮φ P.x, φ P.y⟯ := (φ.toRingHom.comp F.val.toRingHom).codRestrict _ hmem
  refine ⟨p.map g, (Polynomial.map_ne_zero_iff g.injective).2 hp, ?_⟩
  exact (Polynomial.eval₂_map g _ z).trans hpz

def energy_gap_le_perturbed_norm_sq (P : GaloisEquivariantPlaneData K) : GaloisEquivariantPlaneData (AlgebraicClosure K) where
  x := algebraMap K _ P.x
  y := algebraMap K _ P.y
  D₁ := exists_countable_compatible_extension P.D₁
  D₂ := exists_countable_compatible_extension P.D₂
  independent := by
    convert P.independent.map' (f := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K))
      (algebraMap K (AlgebraicClosure K)).injective using 1
    ext i; fin_cases i <;> rfl
  is_algebraic_of_is_integral_adjoin := is_algebraic_over_adjoin_transcendence_basis P
  dual := by
    obtain ⟨h1, h2, h3, h4⟩ := P.dual
    simp [extension_algebra_map, h1, h2, h3, h4]

end Lift

open Lift in
theorem lift : Lift := by
  intro K _ _ P O
  obtain ⟨O', h_loc_12522⟩ := exists_valuation_subring_comap_1 O
  exact ⟨energy_gap_le_perturbed_norm_sq P, O', rfl, rfl, h_loc_12522, fun z => ⟨extension_algebra_map _ z, extension_algebra_map _ z⟩⟩

end w_arith.Deduction_1.RationalValues_1
