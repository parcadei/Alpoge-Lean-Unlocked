import P.ValuationPatchCover_M49207

open scoped ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module

variable {A : DenseRationalPlaceSystem} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : PrimeLocalModels A F}
namespace IntegralBasisLocalModel

theorem local_integral_basis_consequence (h : IntegralBasisLocalModel (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (X Y : (B.pl ℓ).T.toint_102.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y := by
  set P := h.pow ℓ
  have hd : ((Fintype.card (Fin (finrank ℚ F)) : ℕ) : ℝ≥0∞) ≠ 0 := by
    simpa using (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have key := P.rel (B.op ℓ t X) (B.op ℓ t Y)
  rw [h.e_op, h.e_op] at key
  have base := P.rel X Y
  have hle := (A.pl ℓ).T.rel_map_le (exists_lift_of_reduction ω t) (P.e ι X) (P.e ι Y)
  rw [← key, ← base] at hle
  exact (ENNReal.mul_le_mul_iff_right hd (ENNReal.natCast_ne_top _)).1 hle

theorem integral_basis_local_bound (h : IntegralBasisLocalModel (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (s : ℝ) {X : (B.pl ℓ).T.toint_102.Sub ι} (hX : X ∈ (B.pl ℓ).T.C ι) :
    B.op ℓ t ((B.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic s X) = (B.pl ℓ).T.exists_uniform_valuation_bound_of_is_algebraic s (B.op ℓ t X) := by
  set P := h.pow ℓ
  apply (P.e κ).injective
  rw [h.e_op, P.exists_uniform_valuation_bound_of_is_algebraic, P.exists_uniform_valuation_bound_of_is_algebraic, h.e_op, ← polynomial_matrix_compatibility.map_end_pow_apply (t := exists_lift_of_reduction ω t) (hX := (P.mem X).1 hX)]

end IntegralBasisLocalModel

end w_arith.AllDegreesForm_1
