module
public import P.ShortWeierstrassForm_M43139

@[expose] public section

namespace Corollaries_1

open IsDedekindDomain NumberField WeierstrassCurve Module

open Classical in
structure WeierstrassPrimeData {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F))
    (P : HeightOneSpectrum (𝓞 L)) (u : L) (W : WeierstrassCurve L)
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) (ρ : Option (ZMod p) → F) : Prop where
  five_le_of_matrix_bound : 5 ≤ p
  good : ShortWeierstrassForm (P.valuation L) W
  injective : Function.Injective e
  finite_place_order_algebra_map : ∀ r : F, finite_place_order P (algebraMap F L r) = Nat.card (prime_stabilizer_1 F P) * finite_place_order v r
  ratio : ∀ c, algebraMap F L (ρ c) = torsion_point_invariant W p (e (projective_representative_1 p c))
  sum_identity : ∑ c, finite_place_order v (ρ c) = -12 * finite_place_order v (p : F)
  finite_place_order_le : ∀ c, finite_place_order v (ρ c) ≤ 0
  finite_place_order_pos_of_valuation_lt_one_1 : 0 < finite_place_order v (p : F)
  scalar : ∀ σ ∈ prime_stabilizer_1 F P, σ u = u →
    ∃ c : ZMod p, c ≠ 0 ∧ ∀ a, σ ((e a).xRep 0) = (e (c • a)).xRep 0
  card_le : Nat.card (prime_stabilizer_1 F P) ≤
    12 * Nat.card ↥(prime_stabilizer_1 F P ⊓ MulAction.stabilizer (L ≃ₐ[F] L) u)

end Corollaries_1
