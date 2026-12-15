import P.IntegralValuationPresentation_M93984
import P.IsIntegralOfPrimeLocalTests_M61036

set_option autoImplicit false

open MvPolynomial Set IntermediateField NumberField IsDedekindDomain ProjectiveVarieties_1.BirationalCase_1

namespace ProjectiveVarieties_1.B
open prime_finset_condition_6
theorem prime_finset_condition_6.exists_multiple_of_eigenvalue_mem (o : ArithmeticAtlasHypotheses) (exists_ring_maps_with_nilpotent_images : intermediate_field_family_finiteness) (sl : automorphism_eq_of_ratio_constraints) {N n d : ℕ} {K Ω R : Type} [Field K] [NumberField K] [Field Ω] [Field R] [Algebra K Ω] [IsAlgClosure K Ω] [Algebra Ω R]
    [Algebra K R] [IsScalarTower K Ω R] (S : Finset (HeightOneSpectrum (𝓞 K))) : ∃ s : Finset (Ideal (is_polynomial_map N K)), ∀ I, (PointTransferHypotheses n d S I ∧ ∃ (x : Fin N → R) (l : Fin N),
      IsFunctionField_1 (I.map (map (algebraMap K Ω))) x ∧ x l = 1) → ∃ J ∈ s, Birational_1 K I J := by
  refine by_contra fun c => c ⟨∅, fun I₀ ⟨g₀, x₀, l₀, h₀, e₀⟩ => (c ?_).elim⟩
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : Finite (R ≃ₐ[Ω] R) := o.polynomial_result Ω R (o.sub K Ω R _ (adjoin K (range x₀)).val ((exi_145 h₀ e₀ rfl).elim (g₀.2.2.1 _)) ((congrArg FG (auxiliary_quartic_bounds h₀.2)).mp (fg_adjoin_of_finite (finite_range x₀))) ⟨fun w =>
    isAlgebraic_algebraMap (⟨w, adjoin.mono Ω _ _ Subtype.range_coe.ge ((sum_vanishes_iff_on_uniqueness_sets h₀).ge trivial)⟩ : adjoin Ω (range (adjoin K (range x₀)).val))⟩)
  refine local_orbit_comparison (q := fun I W => ∃ (x : Fin N → R) (l : Fin N), IsFunctionField_1 (I.map (map (algebraMap K Ω))) x ∧ x l = 1 ∧ W = adjoin K (range x))
    (exists_ring_maps_with_nilpotent_images K Ω R {((Nat.card (R ≃ₐ[Ω] R) * ∏ w ∈ S, Ideal.absNorm w.asIdeal : ℕ) : K)⁻¹} {W | ∃ I, PointTransferHypotheses n d S I ∧ ∃ (x : Fin N → R) (l : Fin N),
      IsFunctionField_1 (I.map (map (algebraMap K Ω))) x ∧ x l = 1 ∧ W = adjoin K (range x)} (o.smooth_hypersurface_condition K (fg_of_noetherian ⊤)) (finite_singleton _) this ?_ ?_)
    (fun I ⟨g, x, l, h, e⟩ => ⟨_, ⟨I, g, x, l, h, e, rfl⟩, x, l, h, e, rfl⟩) fun W J _ ⟨x, l, h, e, w⟩ => ⟨{J}, fun I _ ⟨x', l', h', e', w'⟩ => ⟨J, Finset.mem_singleton_self J, ?_⟩⟩
  · rintro _ ⟨I, -, x, l, h, e, rfl⟩
    obtain ⟨y, v⟩ := exi_145 h e rfl
    exact ⟨(congrArg FG (auxiliary_quartic_bounds v.2)).mp (fg_adjoin_of_finite (finite_range y)), exists_iterate_stable_prime_subset h e, sum_vanishes_iff_on_uniqueness_sets h⟩
  · rintro _ ⟨I, g, x, l, h, e, rfl⟩ _ ⟨I', g', x', l', h', e', rfl⟩ O σ α β t i a u v
    exact sl N n d K Ω R S I I' x x' O σ α β g g' h h' (exists_adjoin_coeffs_of_valuation_cover O (mul_ne_zero Nat.card_pos.ne' (Finset.prod_ne_zero_iff.2 fun w _ => mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot)) (t _ rfl)) i a
      fun i j => ⟨u _ (div_mem (subset_adjoin K _ ⟨i, rfl⟩) (subset_adjoin K _ ⟨j, rfl⟩)), v _ (div_mem (subset_adjoin K _ ⟨i, rfl⟩) (subset_adjoin K _ ⟨j, rfl⟩))⟩
  obtain ⟨y, v⟩ := exi_145 h e w
  obtain ⟨y', v'⟩ := exi_145 h' e' w'
  have k : ∀ I : Ideal (is_polynomial_map N K), I.map (map (algebraMap K K)) = I := fun I => (congrArg (Ideal.map · I) (RingHom.ext MvPolynomial.map_id)).trans I.map_id
  exact ⟨W, inferInstance, inferInstance, y', y, (k I).symm ▸ v', (k J).symm ▸ v⟩

theorem shafarevich_of_geometric_reduction : ArithmeticAtlasHypotheses → finite_fiber_dedekind_condition → dedekind_field_condition_8 → intermediate_field_family_finiteness → automorphism_eq_of_ratio_constraints → BirationalCase_1.GeometricReductionHypotheses → BirationalCase_1.shafarevich_finiteness_3 := by
  intro o _ _ exists_ring_maps_with_nilpotent_images sl ge N n d K _ _ S
  obtain ⟨T, h⟩ := ge N n d K S
  refine local_orbit_comparison T.finite_toSet h ?_
  rintro J I₀ - ⟨R, _, _, -, z, -, v⟩
  let _ : Algebra K R := ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R := .of_algebraMap_eq' rfl
  refine (prime_finset_condition_6.exists_multiple_of_eigenvalue_mem (N := N) (n := n) (d := d) (Ω := AlgebraicClosure K) (R := R) o exists_ring_maps_with_nilpotent_images sl S).imp fun s u I g ⟨R', _, _, x, z', a, v'⟩ => u I ⟨g, ?_⟩
  obtain ⟨φ⟩ := symplectic_similitude_product_transport v' v
  obtain ⟨P, p, q, -⟩ := g.1.integral _ (algebraMap K (AlgebraicClosure K))
  obtain ⟨l, m⟩ := not_forall.1 (mt (q 1).2 ((Ideal.ne_top_iff_one P).1 p.ne_top))
  obtain ⟨b, e⟩ := isi_100 (l := l) a fun y => m ⟨1, by rw [pow_one, mul_one, a.1 _ 1 (isHomogeneous_X _ l), aeval_X, y]⟩
  exact ⟨_, l, trdeg_of_independent_coordinate_polynomials φ b e⟩
end ProjectiveVarieties_1.B
