import P.EncardGeOfShortVector_M94952
import P.PrimeBoundHolds_M69859
import P.ExistsEquivariantCoordinateAlgebra_M73855
import P.ActionTrivialOfFixesTorsion_M27904
import P.ExistsNonzeroGenericPoint_M37638
import P.IntegralOfDerivationValuationBounds_M80050

open int_106 PairedCoreHypotheses DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace finite_place_sum.ControlledFiberMap

variable {K F M M' : Equ_100} {A : Abe_100 K} {B : Abe_100 F} {e : Alg_100 →+* ℂ} {ε : ℚ → Alg_100} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ BoundedCoefficientFamily A e}
  {j' : V (Fin g') →+ BoundedCoefficientFamily B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A} {π' : auxiliary_index_type (Fin g') →+ PairedCoreHypotheses.TranslatedThresholdFamily B}

theorem torsion_uniformization [NumberField K] (A : Abe_100 K) (hε : ∀ t, e (ε t) = ex t) (h : PairedCoreHypotheses.dim A = g) :
    ∃ (M : Equ_100) (_ : NumberField M) (X : Ab M e ε (Fin g)) (π : _), TorsionUniformization_1 A X π := by
  obtain ⟨Ω, j, t⟩ := exists_transcendental_element_1 A e h
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := PairedCoreHypotheses.WittCoordinateLift.map A (i := algebraMap K Alg_100) e rfl
  have inj : Function.Injective io := PairedCoreHypotheses.point_map_injective A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : BoundedCoefficientFamily A e} (q : n • y = 0) : ∃ P, io P = y :=
    PairedCoreHypotheses.exists_lift_of_torsion (PairedCoreHypotheses.field_condition_of_nat_condition encard_ge_of_short_vector) rfl z q
  have tor : ∀ {n} {a : auxiliary_index_type (Fin g)}, n • a ∈ NondegenerateAdjointRepresentation _ → (m * n) • j (chain_of_injective_reindexing a) = 0 := fun ha => by
    rw [← map_nsmul, mul_smul]
    exact k₂ _ (mem_branched_fiber_iff.2 ha)
  choose π₀ hπ using fun a : auxiliary_index_type (Fin g) => show ∃ y, io y = j (index_to_vector g a) by
    obtain ⟨n, n0, hn⟩ := IntegralPolynomials_4.exists_local_integral_of_valuation_mem a
    exact alg (mul_ne_zero m0 n0) (tor hn)
  let π : auxiliary_index_type (Fin g) →+ PairedCoreHypotheses.TranslatedThresholdFamily A := AddMonoidHom.mk' π₀ fun a b => inj (by simp only [map_add, hπ])
  replace hπ : ∀ a, io (π a) = j (chain_of_injective_reindexing a) := hπ
  have fx (σ : int_106.bou_100 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : int_106.bou_100 (e '' K) →* Module.End ℤ (BoundedCoefficientFamily A e) :=
    { toFun σ := (exists_alg_equiv_of_fixed_values A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => PairedCoreHypotheses.WittCoordinateLift.ext (by
        change PairedCoreHypotheses.specMap_1 (RingHom.id ℂ) ≫ P.derivation_compatibility_of_realizations = _
        simp [PairedCoreHypotheses.specMap_1])
      map_mul' σ τ := LinearMap.ext fun P => PairedCoreHypotheses.WittCoordinateLift.ext (by
        change PairedCoreHypotheses.specMap_1 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.derivation_compatibility_of_realizations =
          PairedCoreHypotheses.specMap_1 (σ.1 : ℂ →+* ℂ) ≫ PairedCoreHypotheses.specMap_1 (τ.1 : ℂ →+* ℂ) ≫ P.derivation_compatibility_of_realizations
        simp [PairedCoreHypotheses.specMap_1]) }
  have admissible_polynomial_family_estimate (σ : int_106.bou_100 (e '' K)) (ν : compatible_group_actions K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := PairedCoreHypotheses.WittCoordinateLift.ext (by
    change PairedCoreHypotheses.specMap_1 (σ.1 : ℂ →+* ℂ) ≫ PairedCoreHypotheses.specMap_1 e ≫ _ =
      PairedCoreHypotheses.specMap_1 e ≫ PairedCoreHypotheses.specMap_1 (ν.1 : Alg_100 →+* Alg_100) ≫ _
    rw [← Category.assoc, ← Category.assoc, PairedCoreHypotheses.exists_dvd_of_box_dimension.spec_map_comp_2, PairedCoreHypotheses.exists_dvd_of_box_dimension.spec_map_comp_2]
    congr 2
    exact RingHom.ext q)
  obtain ⟨c, E, θ, M, _, Φ, le, c0, dyadic_quadratic_valuation_bound, lc, hΦ⟩ := J.EquivariantPeriodMap.exists_equivariant_coordinate_algebra (φ := φ) ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.exists_theta_mem_mul_with_smul_identity _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := PairedCoreHypotheses.exists_nonzero_generic_point P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := exists_compatible_action_of_fixes e (fx σ)
      rw [admissible_polynomial_family_estimate σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.height_bound_of_local_estimates (fx σ)⟩
  obtain rfl : E = ε := funext fun r => e.injective ((dyadic_quadratic_valuation_bound.ex r).trans (hε r).symm)
  have exists_independent_descent (γ : compatible_group_actions M) (σ : compatible_group_actions K) (q : σ.1 = γ.1) (a a' : auxiliary_index_type (Fin g)) (k : σ • π a = π a') :
      Φ γ a = a' := by
    obtain ⟨τ, hτ⟩ := exists_complex_aut_extension e γ.1
    refine hΦ γ ⟨τ, ?_⟩ hτ a a' ?_
    · rintro _ ⟨z, w, rfl⟩
      rw [hτ, γ.2 z (le w)]
    · rw [← hπ, ← hπ, admissible_polynomial_family_estimate _ σ (fun z => by rw [q]; exact hτ z), k]
  obtain ⟨m', hm⟩ := prime_bound_holds_2 K A
  refine ⟨M, inferInstance, ⟨θ, Φ, Ω, c, J.action_trivial_of_fixes_torsion dyadic_quadratic_valuation_bound c0 lc ⟨max m' (max m 2), ?_⟩, dyadic_quadratic_valuation_bound⟩, π, le,
    ⟨fun a ha => ?_, m, m0, fun l hl => inj ?_⟩, fun y hy => ?_, exists_independent_descent, j, t, hπ⟩
  · rintro γ ⟨l, _, ι, l1, exists_square_decomposition_of_quartic⟩ i y hy
    simp only [max_lt_iff] at l1
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    refine exists_independent_descent γ (exists_residue_specialization le γ) rfl a a (PairedCoreHypotheses.WittCoordinateLift.ext (hm l ι l1.1 (m * 2 ^ i) (Nat.Coprime.symm
      ((Fact.out : l.Prime).coprime_iff_not_dvd.2 fun q => ?_)) γ.1 ?_ exists_square_decomposition_of_quartic (π a).hom ?_))
    · rcases (Fact.out : l.Prime).dvd_mul.1 q with q | q
      exacts [l1.2.1.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero m0) q),
        l1.2.2.not_ge (Nat.le_of_dvd two_pos ((Fact.out : l.Prime).dvd_of_dvd_pow q))]
    · rintro _ ⟨z, rfl⟩
      exact γ.2 _ (le z.2)
    · refine congrArg PairedCoreHypotheses.WittCoordinateLift.hom (inj (a₁ := (m * 2 ^ i) • π a) (a₂ := 0) ?_)
      rw [map_nsmul, hπ, tor ((QuotientAddGroup.eq_zero_iff (2 ^ i • a)).1 hy), map_zero]
  · exact mem_branched_fiber_iff_1.1 (k₁ ((hπ a).symm.trans ((congrArg io ha).trans (map_zero io))))
  · rw [map_nsmul, map_nsmul, hπ, ← mul_one m, tor ((one_smul ℕ l).symm ▸ hl), map_zero]
  · obtain ⟨N, is_compatible_lie_extension, hy⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 hy
    obtain ⟨x, e₁⟩ := t.exists_theta_mem_mul_with_smul_identity (io y)
    obtain ⟨a, rfl⟩ := exists_preimage_of_multiple_mem is_compatible_lie_extension.ne' (x := x) (k₁ (by
      rw [AddMonoidHom.mem_ker, map_nsmul, e₁, ← map_nsmul, hy, map_zero]))
    exact ⟨a, inj ((hπ a).trans e₁)⟩

end finite_place_sum.ControlledFiberMap

end
