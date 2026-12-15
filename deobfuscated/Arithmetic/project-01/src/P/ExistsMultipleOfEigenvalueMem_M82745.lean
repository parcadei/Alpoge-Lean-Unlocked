import P.BihomogeneousAtlasHypotheses_M32477
import P.IsIntegralOfPrimeLocalTests_M61036
set_option autoImplicit false

open MvPolynomial Set IntermediateField ProjectiveVarieties_1.BirationalCase_1

namespace ProjectiveVarieties_1.D
open ProjectiveVarieties_1.B ProjectiveVarieties_1.B.prime_finset_condition_6
theorem prime_local_pairing_lower_bounds.exists_multiple_of_eigenvalue_mem (o : DedekindValuationHypotheses) (sl : automorphism_uniqueness_of_fixed_ratios) {N n d : ℕ} {K Ω R : Type} [Field K] [CharZero K] [Field Ω] [Field R] [Algebra K Ω] [IsAlgClosure K Ω] [Algebra Ω R]
    [Algebra K R] [IsScalarTower K Ω R] (S : Finset K) (fg : (⊤ : IntermediateField ℚ K).FG) : ∃ s : Finset (Ideal (is_polynomial_map N K)), ∀ I, (IntermediateFieldValuations_4.PointTransferHypotheses n d S I ∧ ∃ (x : Fin N → R) (l : Fin N),
      IsFunctionField_1 (I.map (map (algebraMap K Ω))) x ∧ x l = 1) → ∃ J ∈ s, Birational_1 K I J := by
  refine by_contra fun c => c ⟨∅, fun I₀ ⟨g₀, x₀, l₀, h₀, e₀⟩ => (c ?_).elim⟩
  have := IsAlgClosure.isAlgClosed K (K := Ω)
  have := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  have : Finite (R ≃ₐ[Ω] R) := o.polynomial_result Ω R (o.sub K Ω R _ (adjoin K (range x₀)).val ((exi_145 h₀ e₀ rfl).elim (g₀.2.2.1 _)) ((congrArg FG (auxiliary_quartic_bounds h₀.2)).mp (fg_adjoin_of_finite (finite_range x₀))) ⟨fun w =>
    isAlgebraic_algebraMap (⟨w, adjoin.mono Ω _ _ Subtype.range_coe.ge ((sum_vanishes_iff_on_uniqueness_sets h₀).ge trivial)⟩ : adjoin Ω (range (adjoin K (range x₀)).val))⟩)
  refine local_orbit_comparison (q := fun I W => ∃ (x : Fin N → R) (l : Fin N), IsFunctionField_1 (I.map (map (algebraMap K Ω))) x ∧ x l = 1 ∧ W = adjoin K (range x))
    (o.natural_valuation_spec K Ω R (insert ((Nat.card (R ≃ₐ[Ω] R) : ℕ) : K)⁻¹ S) {W | ∃ I, IntermediateFieldValuations_4.PointTransferHypotheses n d S I ∧ ∃ (x : Fin N → R) (l : Fin N),
      IsFunctionField_1 (I.map (map (algebraMap K Ω))) x ∧ x l = 1 ∧ W = adjoin K (range x)} (o.smooth_hypersurface_condition K fg) (S.finite_toSet.insert _) this ?_ ?_)
    (fun I ⟨g, x, l, h, e⟩ => ⟨_, ⟨I, g, x, l, h, e, rfl⟩, x, l, h, e, rfl⟩) fun W J _ ⟨x, l, h, e, w⟩ => ⟨{J}, fun I _ ⟨x', l', h', e', w'⟩ => ⟨J, Finset.mem_singleton_self J, ?_⟩⟩
  · rintro _ ⟨I, -, x, l, h, e, rfl⟩
    obtain ⟨y, v⟩ := exi_145 h e rfl
    exact ⟨(congrArg FG (auxiliary_quartic_bounds v.2)).mp (fg_adjoin_of_finite (finite_range y)), exists_iterate_stable_prime_subset h e, sum_vanishes_iff_on_uniqueness_sets h⟩
  · rintro _ ⟨I, g, x, l, h, e, rfl⟩ _ ⟨I', g', x', l', h', e', rfl⟩ O σ α β t i a u v
    exact sl N n d K Ω R S I I' x x' O σ α β g g' h h' (fun y m => t y (.inr m)) (exists_adjoin_coeffs_of_valuation_cover O Nat.card_pos.ne' (t _ (.inl rfl))) i a
      fun i j => ⟨u _ (div_mem (subset_adjoin K _ ⟨i, rfl⟩) (subset_adjoin K _ ⟨j, rfl⟩)), v _ (div_mem (subset_adjoin K _ ⟨i, rfl⟩) (subset_adjoin K _ ⟨j, rfl⟩))⟩
  obtain ⟨y, v⟩ := exi_145 h e w
  obtain ⟨y', v'⟩ := exi_145 h' e' w'
  have k : ∀ I : Ideal (is_polynomial_map N K), I.map (map (algebraMap K K)) = I := fun I => (congrArg (Ideal.map · I) (RingHom.ext MvPolynomial.map_id)).trans I.map_id
  exact ⟨W, inferInstance, inferInstance, y', y, (k I).symm ▸ v', (k J).symm ▸ v⟩

theorem projective_valuation_of_polynomial_bound : DedekindValuationHypotheses → finite_ideal_relation_cover → polynomial_size_arithmetic_bound_1 → automorphism_uniqueness_of_fixed_ratios → IntermediateFieldValuations_4.projective_valuation_matrix_condition := by
  intro o pb co sl N n d K _ _ S fg
  obtain ⟨c, hc⟩ := pb N n d K S fg
  obtain ⟨T, h⟩ := local_orbit_comparison (r := Birational_1 (AlgebraicClosure K)) c.finite_toSet hc fun χ _ _ _ =>
    (co N n K χ {I | ideal_polynomial_relation I χ} fun _ u => u).imp fun _ u I _ v => (u I v).imp fun _ w => ⟨w.1, w.2.2⟩
  refine local_orbit_comparison T.finite_toSet h ?_
  rintro J I₀ - ⟨R, _, _, -, z, -, v⟩
  let _ : Algebra K R := ((algebraMap (AlgebraicClosure K) R).comp (algebraMap K _)).toAlgebra
  have : IsScalarTower K (AlgebraicClosure K) R := .of_algebraMap_eq' rfl
  refine (prime_local_pairing_lower_bounds.exists_multiple_of_eigenvalue_mem (N := N) (n := n) (d := d) (Ω := AlgebraicClosure K) (R := R) o sl S fg).imp fun s u I g ⟨R', _, _, x, z', a, v'⟩ => u I ⟨g, ?_⟩
  obtain ⟨φ⟩ := symplectic_similitude_product_transport v' v
  obtain ⟨P, p, q, -⟩ := g.1.integral _ (algebraMap K (AlgebraicClosure K))
  obtain ⟨l, m⟩ := not_forall.1 (mt (q 1).2 ((Ideal.ne_top_iff_one P).1 p.ne_top))
  obtain ⟨b, e⟩ := isi_100 (l := l) a fun y => m ⟨1, by rw [pow_one, mul_one, a.1 _ 1 (isHomogeneous_X _ l), aeval_X, y]⟩
  exact ⟨_, l, trdeg_of_independent_coordinate_polynomials φ b e⟩
end ProjectiveVarieties_1.D
