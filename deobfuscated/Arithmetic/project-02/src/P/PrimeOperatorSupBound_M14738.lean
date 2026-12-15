import P.NumberFieldMeasureHypothesis_M92620

open scoped ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
open Ari_102 NumberField w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets w_arith.AllDegreesForm_1.EquivariantRadialContraction

namespace is_unramified_prime

theorem to_real_le_add_three {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞) (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he

theorem prime_operator_sup_bound {A₀ : DenseRationalPlaceSystem} {F : Type} [Field F] [NumberField F] (B : PrimeLocalModels A₀ F)
    (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U V : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.disjoint_average_norm_dist_bounds ℓ U) (B.disjoint_average_norm_dist_bounds ℓ V ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (MatrixSubspaces_1.rel_antitone_right_1 _ _ le_sup_right)
  rw [B.scalar_test_bound ℓ a U ha]
  exact ENNReal.ofReal_ne_top

end is_unramified_prime

open is_unramified_prime in
theorem unramified_of_measure_condition : number_field_measure_hypothesis → is_unramified_prime := by
  intro h A ℓ a U U' V ha hU hU'
  unfold PrimeLocalModels.prime_submodule_distance PrimeLocalModels.prime_local_discrepancy
  exact to_real_le_add_three (FinitePrimeBounds_1.rel_le_add_rel_sup _ _ _ _)
    (prime_operator_sup_bound A.B ℓ ha U V) (prime_operator_sup_bound A.B ℓ ha U' V) ((h A U U' hU hU').1 ℓ)

end w_arith.AllDegreesForm_1.EquivariantRadialContraction.CompleteStrictRank
