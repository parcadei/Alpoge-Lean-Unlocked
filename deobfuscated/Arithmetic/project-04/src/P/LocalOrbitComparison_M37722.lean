import P.IterateGrowthBounds_M33989
import P.PowMulMemOfSpanMulLe_M80735
import P.DistLeOfRareResidueError_M95360
import P.IsIntegralOfPrimeLocalTests_M05169

set_option autoImplicit false
noncomputable section
namespace UniformPoints_1.ValuationExtension_7.W
open IntermediateField Set UniformBounds_1 UniformPoints_1.W
open ValuedFieldExtensions_6 (Over)
open scoped Classical
variable {k F K σ : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] [IsScalarTower k F K]
theorem over_comap_1 {O : ValuationSubring K} (o : Over k O) : Over k (O.comap (algebraMap F K)) := fun c =>
  show algebraMap F K (algebraMap k F c) ∈ O from IsScalarTower.algebraMap_apply k F K c ▸ o c
omit [Field k] [Algebra k F] [Algebra k K] [IsScalarTower k F K] in
theorem exists_base_element_valuation_lt_one [Algebra.IsAlgebraic F K] (O : ValuationSubring K) {x : K} (n : x ≠ 0) (h : O.valuation x < 1) : ∃ π ≠ (0 : F), O.valuation (algebraMap F K π) < 1 := by
  by_contra! q
  have all : ∀ c, algebraMap F K c ∈ O := fun c => by
    rcases eq_or_ne c 0 with rfl | c0
    · rw [map_zero]; exact O.zero_mem
    · have := q _ (inv_ne_zero c0)
      rw [map_inv₀, map_inv₀, one_le_inv₀ ((Valuation.pos_iff _).2 ((map_ne_zero _).2 c0))] at this
      exact (O.valuation_le_one_iff _).1 this
  obtain ⟨p, m, e⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := F) x⁻¹).isIntegral
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := K) (x := x⁻¹)).1
    ⟨p.map ((algebraMap F K).codRestrict O all), m.map _, by rw [Polynomial.eval₂_map]; exact e⟩
  have : O.valuation x⁻¹ ≤ 1 := (O.valuation_le_one_iff _).2 (hy ▸ y.2)
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 n)] at this
  exact this.not_gt h
theorem generic_point_degree_comparison [Fintype σ] [DecidableEq σ] [Algebra.IsAlgebraic F K] {A : Finset F} {O : ValuationSubring K} (h : has_bounded_polynomial_representation k σ (A.image (algebraMap F K)) O) :
    has_bounded_polynomial_representation k σ A (O.comap (algebraMap F K)) := by
  obtain ⟨m, u, i, d, hu⟩ := h
  obtain ⟨π, z, p⟩ := exists_base_element_valuation_lt_one (F := F) O (d.1.1.ne_zero i) d.2.1
  have : ∀ l, ∃ w, (l ≠ i → w ∈ A) ∧ algebraMap F K w = Function.update u i (algebraMap F K π) l := fun l => by
    rcases eq_or_ne l i with rfl | n
    · exact ⟨π, fun q => absurd rfl q, by rw [Function.update_self]⟩
    · obtain ⟨w, a, b⟩ := Finset.mem_image.1 (hu l n)
      exact ⟨w, fun _ => a, by rw [Function.update_of_ne n, b]⟩
  choose w tez_100 twm_100 using this
  have d' := ValuedPolynomialExtensions_1.valuation_of_transcendence_basis d ((map_ne_zero _).2 z) p
  rw [← funext twm_100] at d'
  refine ⟨fun b q => m _ (Finset.mem_image_of_mem _ q), w, i, ⟨.of_comp (IsScalarTower.toAlgHom k F K) (algebraMap F K).injective d'.1,
    (DedekindValuations_3.ideal_tuple_condition.power_series_map_of_derivations O _).lt_one_iff_lt_one.2 d'.2.1, fun P a b => (DedekindValuations_3.ideal_tuple_condition.power_series_map_of_derivations O _).eq_one_iff_eq_one.2 ?_⟩, tez_100⟩
  rw [Valuation.comap_apply, ← MvPolynomial.aeval_algebraMap_apply]
  exact d'.2.2 P a b
theorem local_orbit_comparison (exists_homogeneous_of_bounded_polynomial : UniformBounds_1.dehomogenization_coeff_spec_1) (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (height_pair_one : UniformPoints_1.W.valuation_restriction_condition_6) (iterated_ratio_analytic_criterion : UniformPoints_1.W.stabilizer_index_and_conjugate_bounds) (differential_valuation_family_of_cone : UniformPoints_1.W.valued_intermediate_field_condition_for_iterates) : UniformPoints_1.W.matrix_growth_condition_1 := by
  intro k F K _ _ _ _ _ _ _ _ fin n T₀ Ξ T commuting_span_involution_bound un O o
  obtain ⟨A, β, h, sub, mem, matrix_reduction_of_auxiliary_bounds⟩ := commuting_span_involution_bound _ (over_comap_1 o)
  obtain ⟨D, f, hD⟩ := matrix_reduction_of_auxiliary_bounds.aev_100
  have fg : extension_valuation_condition k K := extension_valuation_condition.trans f.fg (fg_top F K)
  obtain ⟨D', f', -⟩ := (exists_homogeneous_of_bounded_polynomial k K fg (Fin n) _ f.tb.algebraMap_comp).1
  have cm : ∀ a x, D' a (algebraMap F K x) = algebraMap F K (D a x) := RestrictedValuations.power_series_map_of_derivations (F := k) (IsScalarTower.toAlgHom k F K) f.tb f.dual f'.dual
  have im : ∀ {b}, b ∈ A → algebraMap F K b ∈ A.image (algebraMap F K) := Finset.mem_image_of_mem _
  have up : ∀ {a}, GeneratedFunctionAlgebra k A a → GeneratedFunctionAlgebra k (A.image (algebraMap F K)) (algebraMap F K a) := fun q O o m => q _ (over_comap_1 o) fun b c => m _ (im c)
  have u1 : ∀ O : ValuationSubring K, Over k O → (∀ b ∈ A.image (algebraMap F K), b ∈ O) → O.valuation (algebraMap F K β) = 1 →
      ∀ τ ∈ T₀ ∪ range h, O.valuation (algebraMap F K τ) = 1 := fun O o m e τ t =>
    (DedekindValuations_3.ideal_tuple_condition.power_series_map_of_derivations O _).eq_one_iff_eq_one.1 (matrix_reduction_of_auxiliary_bounds.unit _ (over_comap_1 o) (fun b c => m _ (im c)) ((DedekindValuations_3.ideal_tuple_condition.power_series_map_of_derivations O _).eq_one_iff_eq_one.2 e) τ t)
  have eta_100 : ∀ i, GeneratedFunctionAlgebra k (A.image (algebraMap F K)) (algebraMap F K (h i) * D' i (algebraMap F K β) / algebraMap F K β) := fun i => by
    rw [cm, ← map_mul, ← map_div₀]
    exact up (hD i).1
  refine ⟨A.image (algebraMap F K), algebraMap F K β, algebraMap F K ∘ h, by rw [Finset.coe_image]; exact image_mono sub, Finset.forall_mem_image.2 mem,
    ⟨im matrix_reduction_of_auxiliary_bounds.mem.1, (map_ne_zero _).2 matrix_reduction_of_auxiliary_bounds.mem.2.1, fun i => im (matrix_reduction_of_auxiliary_bounds.mem.2.2 i)⟩, fun O o m e τ t => ?_, D', f', fun i => ⟨eta_100 i, fun a ha => ?_⟩⟩
  · rcases t with t | ⟨i, rfl⟩
    · exact (un O o fun τ t => u1 O o m e τ (.inl t)).2 τ t
    · exact u1 O o m e _ (.inr ⟨i, rfl⟩)
  refine height_pair_one k K fg (Fin n) _ D' f' _ ⟨fun x => ?_⟩ _ fun O pa => ?_
  · exact (f'.tb.isAlgebraic_field.1 x).tower_top_of_subalgebra_le (A := (adjoin k (range (algebraMap F K ∘ h))).toSubalgebra) (B := (adjoin k _).toSubalgebra)
      (adjoin.mono k _ _ (range_subset_iff.2 fun i => im (matrix_reduction_of_auxiliary_bounds.mem.2.2 i)))
  have o : Over k O := let ⟨u, i, d, _⟩ := pa.2; (dvd_of_frequently_pow_dvd k K fg (Fin n) O u i d).1.2
  rcases ((O.valuation_le_one_iff _).2 (pa.1 _ (im matrix_reduction_of_auxiliary_bounds.mem.1))).lt_or_eq with e | e
  · refine (O.valuation_le_one_iff _).1 (((iterated_ratio_analytic_criterion k K fg (Fin n) _ O (algebraMap F K (h i) • D' i) pa).2 _ ((map_ne_zero _).2 matrix_reduction_of_auxiliary_bounds.mem.2.1) e
      (Finset.forall_mem_image.2 fun b c => ?_) (eta_100 i O o pa.1) a).trans ((O.valuation_le_one_iff _).2 (ha O o pa.1)))
    rw [Derivation.smul_apply, smul_eq_mul, cm, ← map_mul]
    exact up ((hD i).2 b fun _ _ m => m b c) O o pa.1
  · obtain ⟨-, D₁, f₁, valuation_specialization_of_integral_generator⟩ := ((differential_valuation_family_of_cone k F f.fg (Fin n) h D f T₀ A β matrix_reduction_of_auxiliary_bounds).2 _ (generic_point_degree_comparison pa)).1 ((DedekindValuations_3.ideal_tuple_condition.power_series_map_of_derivations O _).eq_one_iff_eq_one.2 e)
    obtain rfl := (exists_homogeneous_of_bounded_polynomial k F f.fg (Fin n) h f.tb).1.unique f f₁
    refine O.mul_mem _ _ (pa.1 _ (im (matrix_reduction_of_auxiliary_bounds.mem.2.2 i))) ((un O o fun τ t => u1 O o pa.1 e τ (.inl t)).1 ((D' i).restrictScalars ℤ) ?_ a trivial (ha O o pa.1))
    rintro _ ⟨x, rfl⟩ m
    exact (cm i x).symm ▸ valuation_specialization_of_integral_generator i x trivial m
end UniformPoints_1.ValuationExtension_7.W
