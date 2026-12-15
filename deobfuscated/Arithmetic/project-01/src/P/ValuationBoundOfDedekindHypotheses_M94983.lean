import P.BihomogeneousAtlasHypotheses_M32477
import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M19154
set_option autoImplicit false

namespace ProjectiveVarieties_1.D
open UniformBounds_1 in
theorem AdjointGeneratingTriple.le {K R : Type} [Field K] [Field R] [Algebra K R] {n : ℕ} {D : Fin n → Derivation K R R} {V V' : ValuationSubring R} {ρ ρ' : R} (n' : ρ' ≠ 0)
    (d : ∀ w, ∃ c, V'.valuation w = V'.valuation (algebraMap K R c)) (exi_138 : ∀ f : R, ∃ m > 0, ∃ g ≠ 0, PairedRepresentationBounds D m (fun O => (ht ![f] O)⁻¹) g)
    (h : ∀ m g, PairedRepresentationBounds D m (fun _ => 1) g → (V.valuation g ≤ V.valuation ρ ^ m ↔ V'.valuation g ≤ V'.valuation ρ' ^ m)) : V ≤ V' := fun f hf => by
  obtain ⟨m, -, g, symmetric_shear_conjugation, b⟩ := exi_138 f
  obtain ⟨c, e⟩ := d (ρ' ^ m / g)
  replace e := e.symm
  rw [map_div₀, eq_div_iff (V'.valuation.ne_zero_iff.2 symmetric_shear_conjugation), ← map_mul, map_pow] at e
  have r : ∀ a, (∀ O : ValuationSubring R, O.valuation a ≤ ht ![f] O) → PairedRepresentationBounds D m (fun _ => 1) (a * (algebraMap K R c * g)) := fun a l O o =>
    ((b O o).smul (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o.2 c)))).smul (mul_inv_le_one_of_le₀ (l O) zero_le)
  have r1 := r 1 fun O => (map_one O.valuation).trans_le (one_le_height _ _)
  rw [one_mul] at r1
  have := (h m _ (r f fun O => log_height_le_of_comparison ![f] O 0)).1 ((map_mul _ _ _).trans_le ((mul_le_of_le_one_left' ((V.valuation_le_one_iff f).2 hf)).trans ((h m _ r1).2 e.le)))
  rw [map_mul, e] at this
  exact (V'.valuation_le_one_iff f).1 ((mul_le_iff_le_one_left (pow_pos (V'.valuation.pos_iff.2 n') m)).1 this)

theorem valuation_bound_of_dedekind_hypotheses : DedekindValuationHypotheses → valuation_extension_uniqueness := fun o n K R _ _ _ _ O V z D f gt k => by
  obtain ⟨ρ, tendsto_inv_pow_at_top_zero, a, b⟩ := (k true).2.1
  obtain ⟨ρ', lie_representation_of_not_dvd, a', b'⟩ := (k false).2.1
  have exists_invariant_of_bounded_degree : ∀ i, ∀ c ∈ O, algebraMap K R c ∈ V i := fun i c m => (k i).1.ge m
  have h : ∀ m q, UniformBounds_1.PairedRepresentationBounds D m (fun _ => 1) q → ((V true).valuation q ≤ (V true).valuation ρ ^ m ↔ (V false).valuation q ≤ (V false).valuation ρ' ^ m) := fun m q r =>
    ⟨fun l => (b m q r l _ (exists_invariant_of_bounded_degree false)).elim fun u k => k.2.trans ((one_mul _).trans_le (pow_le_pow_left' (a' u k.1) m)),
      fun l => (b' m q r l _ (exists_invariant_of_bounded_degree true)).elim fun u k => k.2.trans ((one_mul _).trans_le (pow_le_pow_left' (a u k.1) m))⟩
  have exi_138 := fun y : R => (o.exi_138 K R gt.1 _ z D f _ ![y]).1 gt
  exact le_antisymm (AdjointGeneratingTriple.le lie_representation_of_not_dvd (k false).2.2 exi_138 h) (AdjointGeneratingTriple.le tendsto_inv_pow_at_top_zero (k true).2.2 exi_138 fun m q r => (h m q r).symm)
end ProjectiveVarieties_1.D
