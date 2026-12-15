import P.ModelLiftingPrinciples_M83199
import P.CoeffMemRing_M42369
import P.ExistsScalarModKerSq_M45558
import P.BasisEqOutsideExceptionalSet_M66558

noncomputable section

open scoped LaurentSeries TensorProduct

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.global_abs_value_bound.IntegralMvPolynomial_1
open Genus_1 Genus_1.OppositeUnipotentFactorization PolynomialHomogenization_1 Genus_1.OppositeUnipotentFactorization.DifferentialIntegration.geometrically_integrally_closed.IndependentGenerators

private theorem cone_condition_of_prime_windows {R : Type} [CommRing R] {g : ℕ} {D : FixedPairDecomposition R g} (hD : D.theta_value_entry_nonvanishing) {L : Type}
    [Field L] (ψ : D.ring →+* L) :
    ∃ χ : (D.map (ψ.comp (algebraMap R D.ring))).ring →ₐ[L] L,
      ∀ x : D.ring, χ (map_abelian_variety_points D (ψ.comp (algebraMap R D.ring)) x) = ψ x := by
  set ρ : R →+* L := ψ.comp (algebraMap R D.ring) with hρ
  let _ : Algebra R L := ρ.toAlgebra
  let _ : Algebra R (D.map ρ).ring := ((algebraMap L (D.map ρ).ring).comp ρ).toAlgebra
  have : IsScalarTower R L (D.map ρ).ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : D.ring →ₐ[R] (D.map ρ).ring :=
    { map_abelian_variety_points D ρ with
      commutes' := fun r => by
        apply Subtype.ext
        show (algebraMap R R⸨X⸩ r).map ρ = algebraMap L L⸨X⸩ (ρ r)
        rw [algebra_map_eq_single_zero_3, BaseChange.map_single_1, algebra_map_eq_single_zero_3] }
  let e₀ : L ⊗[R] D.ring →ₐ[L] (D.map ρ).ring :=
    Algebra.TensorProduct.lift (Algebra.ofId L _) φ fun _ _ => Commute.all _ _
  let derivation_pairing := Algebra.TensorProduct.basis L (exists_integer_basis_of_coeff_bound hD)
  have wed_100 : ∀ i, e₀ (derivation_pairing i) = ⟨(D.map ρ).f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ := fun i => by
    rw [Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul, basis_eq_outside_exceptional_set]
    rfl
  have hli : LinearIndependent L fun i => e₀ (derivation_pairing i) := by
    have h := normalized_gap_basis_linear_independent (BaseChange.normalized_gap_basis_map ρ hD)
    have heq : (fun i : {l : ℕ // l ∉ D.card_mul_error_le} => e₀ (derivation_pairing i)) = nongap_ring_element (D.map ρ) :=
      funext fun i => by rw [wed_100]; rfl
    rw [heq]
    exact h
  have hinj : Function.Injective e₀ := by
    have heq : e₀.toLinearMap = (Finsupp.linearCombination L fun i => e₀ (derivation_pairing i)) ∘ₗ derivation_pairing.repr.toLinearMap :=
      derivation_pairing.ext fun i => by simp
    have h2 : Function.Injective ((Finsupp.linearCombination L fun i => e₀ (derivation_pairing i)) ∘ₗ derivation_pairing.repr.toLinearMap) :=
      (show Function.Injective (Finsupp.linearCombination L fun i => e₀ (derivation_pairing i)) from hli).comp
        derivation_pairing.repr.injective
    rw [← heq] at h2
    exact h2
  have hsurj : Function.Surjective e₀ := by
    intro w
    have hle : (D.map ρ).ring ≤ e₀.range.map (D.map ρ).ring.val := by
      apply Algebra.adjoin_le
      rintro _ ⟨j, rfl⟩
      exact ⟨φ ⟨D.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩,
        ⟨1 ⊗ₜ ⟨D.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, by simp [e₀]⟩, rfl⟩
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hle w.2
    exact ⟨t, Subtype.ext ht⟩
  let e := AlgEquiv.ofBijective e₀ ⟨hinj, hsurj⟩
  let h_loc_22140 : D.ring →ₐ[R] L := { ψ with commutes' := fun _ => rfl }
  let μ : L ⊗[R] D.ring →ₐ[L] L := Algebra.TensorProduct.lift (Algebra.ofId L L) h_loc_22140 fun _ _ => Commute.all _ _
  refine ⟨μ.comp e.symm.toAlgHom, fun x => ?_⟩
  have hx : map_abelian_variety_points D ρ x = e (1 ⊗ₜ x) := by
    show map_abelian_variety_points D ρ x = e₀ (1 ⊗ₜ x)
    simp [e₀, φ]
  rw [AlgHom.comp_apply, hx]
  simp [μ, h_loc_22140]

private theorem map_aeval_bivariate {R A L : Type} [CommRing R] [CommRing A] [Algebra R A] [CommRing L]
    (ψ : A →+* L) (v : Fin 2 → A) (Q : MvPolynomial (Fin 2) R) :
    ψ (MvPolynomial.aeval v Q) = MvPolynomial.eval (ψ ∘ v) (MvPolynomial.map (ψ.comp (algebraMap R A)) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

private theorem normalized_gap_basis_bound (hC : CoreHypotheses) {R : Type} [CommRing R] {g : ℕ} {D : FixedPairDecomposition R g}
    (hD : D.theta_value_entry_nonvanishing) (hg : 0 < g) (hs : IsUnit (small g : R)) (hdisc : D.pair_decomposition_condition fun _ : Unit => (1 : R))
    (F : (Fin (4 * g + 1) → Fin ((4 * g + 2) ^ 4 + 1)) → (Fin (4 * g) → Fin ((4 * g + 2) ^ 4 + 1)) →
      MvPolynomial (Fin 2) R)
    (hF : ∀ t u, matrix_local_bound (4 * g + 1) (4 * g) (pair_decomposition_series D t) (homogeneous_polynomial_window_estimate D u) (F t u))
    {L : Type} [Field L] [IsAlgClosed L] (ψ : D.ring →+* L) :
    ∃ t u, ψ (MvPolynomial.aeval ![(⟨pair_decomposition_series D t, pair_series_mem t⟩ : D.ring), ⟨homogeneous_polynomial_window_estimate D u, polynomial_window_mem_ring u⟩]
        (MvPolynomial.pderiv 1 (F t u))) ≠ 0 := by
  have hunit : ∀ k : ℕ, 0 < k → k ≤ (4 * g + 2) ^ 4 → IsUnit (k : R) := by
    intro k hk h_loc_21313
    obtain ⟨c, hc⟩ := Nat.dvd_factorial hk h_loc_21313
    have h : IsUnit ((small g : ℕ) : R) := hs
    rw [small, hc, Nat.cast_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have h_loc_11898 : 4 * g + 1 ≤ (4 * g + 2) ^ 4 := by
    have : 4 * g + 2 ≤ (4 * g + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
    omega
  have h_loc_4797 : ∀ i j : Fin ((4 * g + 2) ^ 4 + 1), ((i : ℕ) : L) = ((j : ℕ) : L) → i = j := by
    have key : ∀ i j : Fin ((4 * g + 2) ^ 4 + 1), (i : ℕ) < j → ((i : ℕ) : L) ≠ ((j : ℕ) : L) := by
      intro i j hij heq
      have h2 : IsUnit ((ψ.comp (algebraMap R D.ring)) ((j - i : ℕ) : R)) :=
        (hunit (j - i) (by omega) (by omega)).map _
      rw [map_natCast, Nat.cast_sub hij.le, heq, sub_self] at h2
      exact not_isUnit_zero h2
    intro i j hij
    rcases lt_trichotomy (i : ℕ) j with h | h | h
    · exact absurd hij (key i j h)
    · exact Fin.ext h
    · exact absurd hij.symm (key j i h)
  have hF' : ∀ t u, matrix_local_bound (4 * g + 1) (4 * g) (pair_decomposition_series (D.map (ψ.comp (algebraMap R D.ring))) t)
      (homogeneous_polynomial_window_estimate (D.map (ψ.comp (algebraMap R D.ring))) u)
      (MvPolynomial.map (ψ.comp (algebraMap R D.ring)) (F t u)) := fun t u => by
    rw [← map_pair_decomposition_series, ← map_homogeneous_window]
    exact matrix_local_bound_map _ (hF t u)
  have hnorm : IsIntegrallyClosed (D.map (ψ.comp (algebraMap R D.ring))).ring :=
    (hdisc L (ψ.comp (algebraMap R D.ring))).1 ⟨(), by simp⟩
  rw [IntegralPolynomialValues.finite_grid_interpolation hC.valuation_polynomial_spec hC.integral_ideal_eq
    (BaseChange.normalized_gap_basis_map _ hD) hg h_loc_4797 h_loc_11898 _ hF'] at hnorm
  obtain ⟨χ, hχ⟩ := cone_condition_of_prime_windows hD ψ
  obtain ⟨t, u, htu⟩ := hnorm χ
  refine ⟨t, u, ?_⟩
  have hy : χ ⟨pair_decomposition_series (D.map (ψ.comp (algebraMap R D.ring))) t, pair_series_mem t⟩ = ψ ⟨pair_decomposition_series D t, pair_series_mem t⟩ := by
    rw [← hχ]
    congr 1
    exact Subtype.ext (map_pair_decomposition_series _ D t).symm
  have hz : χ ⟨homogeneous_polynomial_window_estimate (D.map (ψ.comp (algebraMap R D.ring))) u, polynomial_window_mem_ring u⟩ = ψ ⟨homogeneous_polynomial_window_estimate D u, polynomial_window_mem_ring u⟩ := by
    rw [← hχ]
    congr 1
    exact Subtype.ext (map_homogeneous_window _ D u).symm
  rw [hy, hz, MvPolynomial.pderiv_map] at htu
  have wed_100 : ![ψ ⟨pair_decomposition_series D t, pair_series_mem t⟩, ψ ⟨homogeneous_polynomial_window_estimate D u, polynomial_window_mem_ring u⟩] =
      ψ ∘ ![(⟨pair_decomposition_series D t, pair_series_mem t⟩ : D.ring), ⟨homogeneous_polynomial_window_estimate D u, polynomial_window_mem_ring u⟩] := by
    funext i
    fin_cases i <;> rfl
  rwa [wed_100, ← map_aeval_bivariate] at htu

theorem independent_derivation_frame (hC : CoreHypotheses) {R : Type} [CommRing R] {g : ℕ} {D : FixedPairDecomposition R g}
    (hD : D.theta_value_entry_nonvanishing) (hg : 0 < g) (hs : IsUnit (small g : R)) (hdisc : D.pair_decomposition_condition fun _ : Unit => (1 : R))
    (F : (Fin (4 * g + 1) → Fin ((4 * g + 2) ^ 4 + 1)) → (Fin (4 * g) → Fin ((4 * g + 2) ^ 4 + 1)) →
      MvPolynomial (Fin 2) R)
    (hF : ∀ t u, matrix_local_bound (4 * g + 1) (4 * g) (pair_decomposition_series D t) (homogeneous_polynomial_window_estimate D u) (F t u)) :
    Ideal.span (Set.range fun l : (Fin (4 * g + 1) → Fin ((4 * g + 2) ^ 4 + 1)) ×
        (Fin (4 * g) → Fin ((4 * g + 2) ^ 4 + 1)) =>
      MvPolynomial.aeval ![(⟨pair_decomposition_series D l.1, pair_series_mem l.1⟩ : D.ring), ⟨homogeneous_polynomial_window_estimate D l.2, polynomial_window_mem_ring l.2⟩]
        (MvPolynomial.pderiv 1 (F l.1 l.2))) = ⊤ := by
  by_contra htop
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ htop
  let _ : Field (D.ring ⧸ m) := Ideal.Quotient.field m
  obtain ⟨t, u, htu⟩ := normalized_gap_basis_bound hC hD hg hs hdisc F hF
    ((algebraMap (D.ring ⧸ m) (AlgebraicClosure (D.ring ⧸ m))).comp (Ideal.Quotient.mk m))
  apply htu
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ⟨(t, u), rfl⟩)),
    map_zero]

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.global_abs_value_bound.IntegralMvPolynomial_1
