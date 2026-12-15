module
public import P.UltrafilterGaloisBounds_M67883

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.AdelicMeasure_5
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_quotient_ker_of_frobenius_fixed (p : PadicComplexValuation L) (h : ∀ a : 𝓞 L, p.1.ι a = p.1.ι a ^ (p.1.P : ℕ)) :
    Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = (p.1.P : ℕ) := by
  classical
  obtain ⟨⟨P, ι⟩, _⟩ := p
  dsimp only at h ⊢
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  rw [Nat.card_congr (RingHom.quotientKerEquivRange ι).toEquiv]
  set f : Polynomial (prime_field_alg_closure P) := Polynomial.X ^ (P : ℕ) - Polynomial.X with hf
  have eq_zero_of_rat_mul_integral : f ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero (prime_field_alg_closure P) P.2.one_lt
  have hsub : (ι.range : Set (prime_field_alg_closure P)) ⊆ (f.roots.toFinset : Set (prime_field_alg_closure P)) := by
    rintro _ ⟨a, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots eq_zero_of_rat_mul_integral, Polynomial.IsRoot.def, hf]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
    exact (h a).symm
  have hfin : (ι.range : Set (prime_field_alg_closure P)).Finite := (Finset.finite_toSet _).subset hsub
  apply le_antisymm
  · calc Nat.card ι.range = Nat.card (ι.range : Set (prime_field_alg_closure P)) := rfl
      _ ≤ Nat.card (f.roots.toFinset : Set (prime_field_alg_closure P)) := Nat.card_mono (Finset.finite_toSet _) hsub
      _ = f.roots.toFinset.card := Nat.card_coe_set_eq _ |>.trans (Set.ncard_coe_finset _)
      _ ≤ Multiset.card f.roots := Multiset.toFinset_card_le _
      _ ≤ f.natDegree := Polynomial.card_roots' f
      _ = P := FiniteField.X_pow_card_sub_X_natDegree_eq (prime_field_alg_closure P) P.2.one_lt
  · have hinj : Function.Injective (ZMod.castHom (dvd_refl (P : ℕ)) (prime_field_alg_closure P)) :=
      (ZMod.castHom _ _).injective
    have hrange : Set.range (ZMod.castHom (dvd_refl (P : ℕ)) (prime_field_alg_closure P)) ⊆ (ι.range : Set (prime_field_alg_closure P)) := by
      rintro _ ⟨n, rfl⟩
      refine ⟨((n.val : ℕ) : 𝓞 L), ?_⟩
      rw [map_natCast, ZMod.castHom_apply, ZMod.natCast_val]
    calc (P : ℕ) = Nat.card (ZMod (P : ℕ)) := (Nat.card_zmod _).symm
      _ = Nat.card (Set.range (ZMod.castHom (dvd_refl (P : ℕ)) (prime_field_alg_closure P))) :=
        (Nat.card_range_of_injective hinj).symm
      _ ≤ Nat.card (ι.range : Set (prime_field_alg_closure P)) := Nat.card_mono hfin hrange

end com_125.Field.Quantitative_1.subspace_bound_condition.AdelicMeasure_5
