module
public import P.IsScalarMatrix_M39924
public import P.SymplecticValuationWeierstrassBound_M62728

@[expose] public section

namespace Corollaries_1.SubspaceDegree


open AbcStatement_1 IsDedekindDomain NumberField
open scoped NNReal

private lemma prime_ideal_index_pos {M M' : Type} [Field M] [NumberField M] [Field M']
    [NumberField M'] [Algebra M M'] (w' : HeightOneSpectrum (𝓞 M')) :
    0 < prime_ideal_index_1 (F := M) w' :=
  w'.asIdeal.ramificationIdx_pos (𝓞 M)

theorem exists_valuation_over_prime {M M' : Type} [Field M] [NumberField M] [Field M']
    [NumberField M'] [Algebra M M'] (κ' : M' →+* ℂ) (w : HeightOneSpectrum (𝓞 M))
    (w' : HeightOneSpectrum (𝓞 M')) (hw : prime_lies_over w' w) :
    ∃ v' : Valuation κ'.fieldRange ℝ≥0,
      extends_prime_valuation (κ'.comp (algebraMap M M')) w κ'.fieldRange
        (fun x => ⟨algebraMap M M' x, rfl⟩) v' ∧
      ∀ y : M', y ≠ 0 → v' ⟨κ' y, y, rfl⟩ =
        (2 : ℝ≥0) ^ (-(finite_place_order w' y : ℝ) / prime_ideal_index_1 (F := M) w') := by
  have he : 0 < prime_ideal_index_1 (F := M) w' := prime_ideal_index_pos w'
  set e := prime_ideal_index_1 (F := M) w' with h_arg_13085
  have hr : (1 : ℝ≥0) < 2 ^ ((e : ℝ)⁻¹) :=
    NNReal.one_lt_rpow (by norm_num) (by positivity)
  let v₀ : Valuation M' ℝ≥0 := (w'.valuation M').map
    (WithZeroMulInt.toNNReal (zero_lt_one.trans hr).ne')
    (WithZeroMulInt.toNNReal_strictMono hr).monotone
  let v' : Valuation κ'.fieldRange ℝ≥0 :=
    v₀.comap (κ'.rangeRestrictFieldEquiv.symm : κ'.fieldRange →+* M')
  have key : ∀ y : M', y ≠ 0 → v' ⟨κ' y, y, rfl⟩ =
      (2 : ℝ≥0) ^ (-(finite_place_order w' y : ℝ) / e) := by
    intro y hy
    have hsymm : κ'.rangeRestrictFieldEquiv.symm ⟨κ' y, y, rfl⟩ = y := by
      rw [RingEquiv.symm_apply_eq]
      exact Subtype.ext rfl
    have wed_100 : w'.valuation M' y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
    simp only [v', v₀, Valuation.comap_apply, RingHom.coe_coe, hsymm, Valuation.map_apply]
    rw [WithZeroMulInt.toNNReal_neg_apply _ wed_100, WithZero.toAdd_unzero_eq_log wed_100,
      ← NNReal.rpow_intCast, ← NNReal.rpow_mul]
    congr 1
    simp only [finite_place_order, Int.cast_neg, neg_neg]
    field_simp
  refine ⟨v', fun x hx => ?_, key⟩
  have hx' : algebraMap M M' x ≠ 0 := (map_ne_zero _).2 hx
  change v' ⟨κ' (algebraMap M M' x), algebraMap M M' x, rfl⟩ = _
  rw [key _ hx', finite_place_order_map hw, ← h_arg_13085, ← NNReal.rpow_intCast]
  congr 1
  push_cast
  field_simp

theorem prime_lies_over_tower {L M M' : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Field M'] [NumberField M'] [Algebra L M] [Algebra M M'] [Algebra L M'] [IsScalarTower L M M']
    (w : HeightOneSpectrum (𝓞 L)) (w'' : HeightOneSpectrum (𝓞 M)) (w' : HeightOneSpectrum (𝓞 M'))
    (h₁ : prime_lies_over w' w'') (h₂ : prime_lies_over w'' w) :
    prime_ideal_index_1 (F := L) w' = prime_ideal_index_1 (F := M) w' * prime_ideal_index_1 (F := L) w'' := by
  have : w'.asIdeal.LiesOver w''.asIdeal := ⟨h₁.symm⟩
  rw [prime_ideal_index_1, prime_ideal_index_1, prime_ideal_index_1, mul_comm]
  exact Ideal.ramificationIdx_tower (R := 𝓞 L) w''.asIdeal w'.asIdeal

end Corollaries_1.SubspaceDegree
