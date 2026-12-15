import P.DifferentialWeierstrassCoordinates_M32608
import P.ExistsAlgClosedValuationExtension_M69629
import P.DistLeOfRareResidueError_M82773
import P.ExistsGeometricBoundOfGenerators_M74454

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.ValuationFiltration_1
open MvPolynomial Filter ValuedFieldExtensions_6
open ValuedFieldExtensions_3.DifferentialGeneratingSystem (InseparableResidueComparison RationalSymplecticTransport derivation_residue_set LocalAutomorphismCompatibility)
open ValuedFieldExtensions_3.valuation_tuple_relation (BoundedProductRing CompatibleLieCongruences CompatibleValuationFamily)
open ValuedFieldExtensions_3.valuation_tuple_relation.ValuedSubspaces_1

theorem hom {k K : Type} [Field k] [IsAlgClosed k] [Field K] (f : k →+* K) :
    ∃ (O : ValuationSubring K) (φ : k →+* O) (ξ : O →+* k), (∀ c, (φ c : K) = f c) ∧ ∀ c, ξ (φ c) = c := by
  let e : k ≃+* f.range := RingEquiv.ofBijective f.rangeRestrict ⟨f.rangeRestrict.injective, f.rangeRestrict_surjective⟩
  obtain ⟨O, h, ξ, h1, -⟩ := exists_residue_map f.range e.symm.toRingHom
  refine ⟨O, f.codRestrict O.toSubring fun c => h ⟨c, rfl⟩, ξ, fun _ => rfl, fun c => ?_⟩
  exact (h1 (e c)).trans (e.symm_apply_apply c)

theorem eventually_coordinate_valuation_bound {k : Type} [Field k] [CharZero k] [IsAlgClosed k] (W : CompatibleLieCongruences k) (r : CompatibleValuationFamily W) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ InseparableResidueComparison) (n : ℕ → ℕ) (T : ℕ → (Σ a, Fin (n a)) → k)
    (h : ∀ a, ∀ᶠ p in U, sup_coordinate_valuation (W k p) (fun i => T p ⟨a, i⟩) = 1) : ∃ T' : (Σ a, Fin (n a)) → k, (∀ a, ∃ i, T' ⟨a, i⟩ ≠ 0) ∧
    ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [BoundedProductRing k Ω] (P : MvPolynomial (Σ a, Fin (n a)) Ω) (d : ℕ →₀ ℕ),
      P.IsWeightedHomogeneous (fun v => Finsupp.single v.1 1) d →
      (∀ᶠ p in U, (W Ω p).valuation (P.eval (algebraMap k Ω ∘ T p)) < 1) → P.eval (algebraMap k Ω ∘ T') = 0 := by
  haveI : BoundedProductRing k k := ⟨⟨∅, Subsingleton.elim _ _⟩, fun a _ => (⊥ : IntermediateField k k).algebraMap_mem a⟩
  have hm : ∀ c, ∀ᶠ p in U, c ∈ W k p := fun c => (r.mem k c).filter_mono hU
  have hT : ∀ v, ∀ᶠ p in U, T p v ∈ W k p := fun v => (h v.1).mono fun p e =>
    ((W k p).valuation_le_one_iff _).1 (le_of_le_of_eq
      (Finset.le_sup (f := fun i => (W k p).valuation (T p ⟨v.1, i⟩)) (Finset.mem_univ v.2)) e)
  obtain ⟨I, pr, hI⟩ := pol_102 (W k) U T hm hT
  obtain ⟨O, φ, ξ, h1, h2⟩ := hom ((algebraMap _ I.ResidueField).comp (C : k →+* MvPolynomial (Σ a, Fin (n a)) k))
  obtain ⟨T', t0, t1⟩ := exists_alg_closed_valuation_extension (algebraMap _ I.ResidueField) O φ ξ h1 h2 fun a => by
    by_contra g
    have g1 : ∀ i : Fin (n a), ∀ᶠ p in U, (W k p).valuation (T p ⟨a, i⟩) < 1 := fun i => by
      have := (hI _).1 (Ideal.algebraMap_residueField_eq_zero.1 (not_not.1 (not_exists.1 g i)))
      simpa only [eval_X] using this
    obtain ⟨p, p1, p2⟩ := ((eventually_all.2 g1).and (h a)).exists
    exact ((Finset.sup_lt_iff (bot_le.trans_lt zero_lt_one)).2 fun i _ => p1 i).ne p2
  refine ⟨T', t0, fun Ω _ _ _ P d hP wed_100 => ?_⟩
  obtain ⟨m, g, Q, li, hQ, ev⟩ := split (k := k) _ d P hP
  rw [ev]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [t1 (Q i) d (hQ i) (Ideal.algebraMap_residueField_eq_zero.2 ((hI _).2 ?_)), zero_smul]
  filter_upwards [wed_100, (r.map k Ω (Algebra.ofId k Ω)).filter_mono hU, (r.ind k Ω (Fin m) g li).filter_mono hU,
    eventually_all.2 fun j => eval_mem_weight_filtration (W k) U T hm hT (Q j)] with p a1 a2 a3 le_one_sub_inv_mul
  obtain ⟨β, hβ⟩ := exists_compatible_residue_map (algebraMap k Ω) a2
  letI : LocalAutomorphismCompatibility (W k p) (W Ω p) := ⟨β, hβ⟩
  have z := (derivation_residue_eq_zero_iff_valuation_lt_one (((W Ω p).valuation_le_one_iff _).1 a1.le)).2 a1
  rw [ev, residue_sum_smul_3 g a3 _ _ fun j _ => le_one_sub_inv_mul j] at z
  exact (derivation_residue_eq_zero_iff_valuation_lt_one (le_one_sub_inv_mul i)).1
    (linearIndependent_iff'.1 a3 Finset.univ (fun j => derivation_residue_set (W k p) (eval (T p) (Q j))) z i (Finset.mem_univ i))

theorem analytic_pullback_of_unit_mul : UniformBounds_1.polynomial_method_condition_1 := fun W r U hU n T h => eventually_coordinate_valuation_bound W r U hU n T h

end UniformBounds_1.ValuationFiltration_1
