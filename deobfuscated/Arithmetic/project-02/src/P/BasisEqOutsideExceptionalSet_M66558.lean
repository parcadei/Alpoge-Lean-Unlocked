import P.TorusApproximationOfLinearMaps_M81413
import P.LaurentConditionOfNotMem_M70609

noncomputable section

open scoped LaurentSeries TensorProduct

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.DifferentialIntegration.geometrically_integrally_closed.IndependentGenerators

open w_arith.PolynomialLinearAlgebra_1.Genus_1

variable {R : Type} [CommRing R] {g : ℕ}

def nongap_ring_element (C : FixedPairDecomposition R g) (l : {l : ℕ // l ∉ C.card_mul_error_le}) : C.ring :=
  ⟨C.f l, Algebra.subset_adjoin ⟨l, rfl⟩⟩

private theorem coe_laurent_smul {A : Subalgebra R R⸨X⸩} (c : R) (y : A) : (c • y).1 = c • y.1 := by
  rw [Subalgebra.coe_smul, Algebra.smul_def, algebra_map_eq_single_zero_3, HahnSeries.single_zero_mul_eq_smul]

theorem normalized_gap_basis_linear_independent {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) : LinearIndependent R (nongap_ring_element C) := by
  rw [linearIndependent_iff']
  intro s c hs i hi
  have h := congrArg (fun y : C.ring => y.1.coeff (-(i.1 : ℤ))) hs
  simp only [AddSubmonoidClass.coe_finsetSum, coe_laurent_smul, HahnSeries.coeff_sum, HahnSeries.coeff_smul,
    smul_eq_mul, ZeroMemClass.coe_zero, HahnSeries.coeff_zero, nongap_ring_element] at h
  rw [Finset.sum_eq_single i ?_ (fun h => absurd hi h), hC.exists_optimal_coeff_minor i.1 i.2 i.1 i.2] at h
  · simpa using h
  · intro j _ hji
    have eva_108 : i.1 ≠ j.1 := fun h => hji (Subtype.ext h.symm)
    rw [hC.exists_optimal_coeff_minor j.1 j.2 i.1 i.2]
    simp [eva_108]

theorem gap_basis_spans {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) :
    (⊤ : Submodule R C.ring) ≤ Submodule.span R (Set.range (nongap_ring_element C)) := by
  classical
  intro y _
  let S := (OppositeUnipotentFactorization.DifferentialIntegration.absolute_polynomial_bound.weighted_norm_specialization_condition.finite_nonpositive_support y.1).toFinset
  let w : ℕ → C.ring := fun l => if h : l ∈ C.card_mul_error_le then 0 else y.1.coeff (-(l : ℤ)) • nongap_ring_element C ⟨l, h⟩
  have hw : ∀ l, w l ∈ Submodule.span R (Set.range (nongap_ring_element C)) := fun l => by
    by_cases h : l ∈ C.card_mul_error_le
    · simp only [w, h, ↓reduceDIte]; exact zero_mem _
    · simp only [w, h, ↓reduceDIte]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have hw' : ∀ l, (w l).1 = y.1.coeff (-(l : ℤ)) • C.f l := fun l => by
    by_cases h : l ∈ C.card_mul_error_le
    · simp only [w, h, ↓reduceDIte, ZeroMemClass.coe_zero, hC.zero l h, smul_zero]
    · simp only [w, h, ↓reduceDIte, coe_laurent_smul, nongap_ring_element]
  have hy : y.1 = ∑ l ∈ S, y.1.coeff (-(l : ℤ)) • C.f l := by
    conv_lhs => rw [(OppositeUnipotentFactorization.DifferentialIntegration.absolute_polynomial_bound.weighted_norm_specialization_condition.mem_prime_valuation_subring_iff C hC y.1).1 y.2]
    refine finsum_eq_sum_of_support_subset _ fun l hl => ?_
    simp only [Set.Finite.coe_toFinset, Set.mem_ofPred_eq, S]
    intro h0
    exact hl (by simp [h0])
  have hz : (∑ l ∈ S, w l) = y := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum, hy]
    exact Finset.sum_congr rfl fun l _ => hw' l)
  rw [← hz]
  exact Submodule.sum_mem _ fun l _ => hw l

def exists_integer_basis_of_coeff_bound {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) : Module.Basis {l : ℕ // l ∉ C.card_mul_error_le} R C.ring :=
  Module.Basis.mk (normalized_gap_basis_linear_independent hC) (gap_basis_spans hC)

theorem basis_eq_outside_exceptional_set {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (l : {l : ℕ // l ∉ C.card_mul_error_le}) :
    exists_integer_basis_of_coeff_bound hC l = nongap_ring_element C l := by
  simp [exists_integer_basis_of_coeff_bound]

def map_abelian_variety_points (C : FixedPairDecomposition R g) {L : Type} [CommRing L] (ρ : R →+* L) : C.ring →+* (C.map ρ).ring :=
  ((w_arith.PolynomialLinearAlgebra_1.Genus_1.BaseChange.laurent_scalar_extension ρ).comp (C.ring.val : C.ring →+* R⸨X⸩)).codRestrict
    (C.map ρ).ring fun y => w_arith.PolynomialLinearAlgebra_1.Genus_1.BaseChange.map_mem_decomposition_ring ρ y.2

theorem formally_smooth_map {R : Type} [CommRing R] {g : ℕ} (C : FixedPairDecomposition R g)
    (hC : C.theta_value_entry_nonvanishing) [Algebra.FormallySmooth R C.ring] {L : Type} [Field L] (ρ : R →+* L) :
    Algebra.FormallySmooth L (C.map ρ).ring := by
  let _ : Algebra R L := ρ.toAlgebra
  let _ : Algebra R (C.map ρ).ring := ((algebraMap L (C.map ρ).ring).comp ρ).toAlgebra
  have : IsScalarTower R L (C.map ρ).ring := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : C.ring →ₐ[R] (C.map ρ).ring :=
    { map_abelian_variety_points C ρ with
      commutes' := fun r => by
        apply Subtype.ext
        show (algebraMap R R⸨X⸩ r).map ρ = algebraMap L L⸨X⸩ (ρ r)
        rw [algebra_map_eq_single_zero_3, w_arith.PolynomialLinearAlgebra_1.Genus_1.BaseChange.map_single_1, algebra_map_eq_single_zero_3] }
  let e₀ : L ⊗[R] C.ring →ₐ[L] (C.map ρ).ring :=
    Algebra.TensorProduct.lift (Algebra.ofId L _) φ fun _ _ => Commute.all _ _
  let derivation_pairing := Algebra.TensorProduct.basis L (exists_integer_basis_of_coeff_bound hC)
  have wed_100 : ∀ i, e₀ (derivation_pairing i) = ⟨(C.map ρ).f i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ := fun i => by
    rw [Algebra.TensorProduct.basis_apply, Algebra.TensorProduct.lift_tmul, map_one, one_mul, basis_eq_outside_exceptional_set]
    rfl
  have hli : LinearIndependent L fun i => e₀ (derivation_pairing i) := by
    have h := normalized_gap_basis_linear_independent (w_arith.PolynomialLinearAlgebra_1.Genus_1.BaseChange.normalized_gap_basis_map ρ hC)
    have heq : (fun i : {l : ℕ // l ∉ C.card_mul_error_le} => e₀ (derivation_pairing i)) = nongap_ring_element (C.map ρ) :=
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
    have hle : (C.map ρ).ring ≤ e₀.range.map (C.map ρ).ring.val := by
      apply Algebra.adjoin_le
      rintro _ ⟨j, rfl⟩
      exact ⟨φ ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩,
        ⟨1 ⊗ₜ ⟨C.f j, Algebra.subset_adjoin ⟨j, rfl⟩⟩, by simp [e₀]⟩, rfl⟩
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hle w.2
    exact ⟨t, Subtype.ext ht⟩
  exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofBijective e₀ ⟨hinj, hsurj⟩)

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.DifferentialIntegration.geometrically_integrally_closed.IndependentGenerators
