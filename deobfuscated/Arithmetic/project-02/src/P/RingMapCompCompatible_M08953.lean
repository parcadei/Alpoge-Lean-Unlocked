import P.LaurentSeriesSmulEqMul_M45309
import P.ModelLiftingPrinciples_M40155

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.PowerSeriesIntegralModel

open OppositeUnipotentFactorization (CoreHypotheses)
open BoxMeasureSpace (analytic_differentiation_condition analytic_splitting_after_power_substitution)
open OppositeUnipotentFactorization (CoreHypotheses)
open BoxMeasureSpace (analytic_differentiation_condition analytic_splitting_after_power_substitution)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace integral_cell_reduction

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}

theorem coeff_map_laurent_series (ρ : R →+* R') (y : R⸨X⸩) (n : ℤ) : (y.map ρ).coeff n = ρ (y.coeff n) := rfl

theorem ring_map_comp_compatible (C : FixedPairDecomposition R g) (ρ : R →+* R') (ρ' : R' →+* R'') :
    (C.map ρ).map ρ' = C.map (ρ'.comp ρ) := rfl

theorem witt_lift_map_id (C : FixedPairDecomposition R g) : C.map (RingHom.id R) = C := rfl

theorem map_mul' (ρ : R →+* R') (x y : R⸨X⸩) : (x * y).map ρ = x.map ρ * y.map ρ :=
  HahnSeries.map_mul (ρ : R →ₙ+* R')

theorem map_mem_span_range_3 (C : FixedPairDecomposition R g) (ρ : R →+* R') {y : R⸨X⸩}
    (hy : y ∈ Submodule.span R (Set.range C.f)) :
    y.map ρ ∈ Submodule.span R' (Set.range (C.map ρ).f) := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero =>
    have h : (0 : R⸨X⸩).map ρ = 0 := by ext n; simp
    rw [h]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have h : (x + y).map ρ = x.map ρ + y.map ρ := by ext n; simp
    rw [h]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    have h : (a • x).map ρ = ρ a • x.map ρ := by ext n; simp
    rw [h]; exact Submodule.smul_mem _ _ hx

theorem normalized_gap_basis_map {C : FixedPairDecomposition R g} (hC : C.theta_value_entry_nonvanishing) (ρ : R →+* R') : (C.map ρ).theta_value_entry_nonvanishing where
  card := hC.card
  range := hC.range
  one := by
    show (C.f 0).map ρ = 1
    rw [hC.one]; ext n
    rw [coeff_map_laurent_series, HahnSeries.coeff_one, HahnSeries.coeff_one]
    split_ifs <;> simp
  zero j hj := by
    show (C.f j).map ρ = 0
    rw [hC.zero j hj]; ext n; simp
  exists_optimal_coeff_minor j hj i hi := by
    show ρ ((C.f j).coeff _) = _
    rw [hC.exists_optimal_coeff_minor j hj i hi]; split_ifs <;> simp
  mul i j := by
    show (C.f i).map ρ * (C.f j).map ρ ∈ _
    rw [← map_mul']
    exact map_mem_span_range_3 C ρ (hC.mul i j)

theorem symplectic_images_and_unit [Subsingleton R] (C : FixedPairDecomposition R g) : C.RelatedMatrixImages ∧ IsUnit C.exists_section_derivative_matrix :=
  ⟨⟨HahnSeries.ext (funext fun _ => Subsingleton.elim _ _), fun _ _ _ => Subsingleton.elim _ _⟩,
    isUnit_of_subsingleton _⟩

theorem pair_decomposition_map (cells : CoreHypotheses) (hg : 0 < g) (ρ : R →+* R') (C : FixedPairDecomposition R g) {ι : Type}
    (C' : ι → FixedPairDecomposition R g) (hs : IsUnit (small g : R)) (hC : C.theta_value_entry_nonvanishing) (exists_bounded_automorphy_factor_1 : C.pair_decomposition_compatibility C') :
    (C.map ρ).pair_decomposition_compatibility fun a => (C' a).map ρ := by
  refine ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩
  · obtain ⟨b, hb⟩ := exists_bounded_automorphy_factor_1.1 a
    have hSt := (cells.finite_set_bound_12 R g C hg hs hC).1 _ b (C' a) hb.1
    have h_loc_15263 : (C.map ρ).pair_decomposition_compatibility_1 (C' a).card_mul_error_le (ρ ∘ b) ((C' a).map ρ) := hSt.2.2 R' ρ
    refine ⟨ρ ∘ b, h_loc_15263, ?_⟩
    by_cases hR' : Nontrivial R'
    · have : Nontrivial R := ρ.domain_nontrivial
      obtain ⟨P, m, hP⟩ := cells.multivariate_polynomial_condition_82 R g C (C' a).card_mul_error_le hg hs hC
      have h1 := (hP R (RingHom.id R) b).1 ⟨C' a, by rw [witt_lift_map_id]; exact hb⟩
      obtain ⟨C'', hC''⟩ : ∃ C'', (C.map ρ).pair_decomposition_compatible_1 (C' a).card_mul_error_le (ρ ∘ b) C'' := by
        refine (hP R' ρ (ρ ∘ b)).2 ⟨?_, fun i => ?_⟩
        · have h := h1.1.map ρ
          rwa [MvPolynomial.eval₂_comp_left, RingHom.comp_id] at h
        · have h := congrArg ρ (h1.2 i)
          rwa [MvPolynomial.eval₂_comp_left, RingHom.comp_id, map_zero] at h
      have hs' : IsUnit (small g : R') := by simpa using hs.map ρ
      have he := ((cells.finite_set_bound_12 R' g (C.map ρ) hg hs' (normalized_gap_basis_map hC ρ)).1 _ _ _
        hC''.1).2.1 _ h_loc_15263
      show ((C' a).map ρ).RelatedMatrixImages ∧ IsUnit ((C' a).map ρ).exists_section_derivative_matrix
      rw [he]; exact hC''.2
    · have : Subsingleton R' := not_nontrivial_iff_subsingleton.mp hR'
      exact symplectic_images_and_unit _
  · rw [ring_map_comp_compatible] at hD
    obtain ⟨a, rfl⟩ := exists_bounded_automorphy_factor_1.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, rfl⟩

theorem exists_field_descent_map (cells : CoreHypotheses) (hg : 0 < g) {K : Type} [Field K] [CharZero K] (C : FixedPairDecomposition K g)
    (hC : C.theta_value_entry_nonvanishing) (P : (K →+* K) → Prop)
    (hP : ∀ (L : Type) [Field L] [Algebra K L], FiniteDimensional K L →
      ∃ τ : L →+* K, P (τ.comp (algebraMap K L))) :
    ∃ τ : K →+* K, P τ ∧ ∃ (r : ℕ) (C' : Fin r → FixedPairDecomposition K g), (C.map τ).pair_decomposition_compatibility C' := by
  have hs : IsUnit (small g : K) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have : FaithfulSMul K (AlgebraicClosure K) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr
      (algebraMap K (AlgebraicClosure K)).injective
  obtain ⟨T, hT⟩ := cells.finset_ring_eq K (AlgebraicClosure K) g C hg hs hC
  let L := IntermediateField.adjoin K (T : Set (AlgebraicClosure K))
  have hfd : FiniteDimensional K L :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨r, C'', hC''⟩ := hT L.toSubalgebra (IntermediateField.subset_adjoin _ _)
  obtain ⟨τ, hτ⟩ := hP L hfd
  let i : L.toSubalgebra →+* L :=
    { toFun := fun x => ⟨x.1, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hs' : IsUnit (small g : L.toSubalgebra) := by simpa using hs.map (algebraMap K L.toSubalgebra)
  have h := pair_decomposition_map cells hg (τ.comp i) _ C'' hs' (normalized_gap_basis_map hC _) hC''
  rw [ring_map_comp_compatible] at h
  exact ⟨τ.comp (algebraMap K L), hτ, r, _, h⟩

end integral_cell_reduction

theorem integral_cell_reduction : reduction_hypothesis_1 := by
  intro cells analytic_fin_spec g hg
  refine ⟨fun R R' ι _ _ ρ C C' hs hC exists_bounded_automorphy_factor_1 => integral_cell_reduction.pair_decomposition_map cells hg ρ C C' hs hC exists_bounded_automorphy_factor_1,
    fun G C hC => ?_⟩
  obtain ⟨τ, ⟨N, hN, hτ⟩, r, C', h⟩ := integral_cell_reduction.exists_field_descent_map cells hg C hC
    (fun τ => ∃ N > 0, G.SubobjectReindexing N τ) fun L _ _ hfd => by
      obtain ⟨N, hN, τ, hτ⟩ := analytic_fin_spec G L hfd
      exact ⟨τ, N, hN, hτ⟩
  exact ⟨N, hN, τ, r, C', hτ, h⟩

end w_arith.PolynomialLinearAlgebra_1.Genus_1.PowerSeriesIntegralModel
