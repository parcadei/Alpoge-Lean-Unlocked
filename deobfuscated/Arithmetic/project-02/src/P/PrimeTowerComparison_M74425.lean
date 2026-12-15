module
public import P.ExistsSeqLiftWithAlgebraicExtension_M54927
public import P.SmulMemOfValuationLeOne_M65908
public import P.InfinitePlaceApplyNatCast_M20018
public import P.LogAbsDiscrNonneg_M08139
public import P.SpanPowersEqTop_M02081

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1

open NumberField IsDedekindDomain AbcStatement_1 Module

theorem LocalFieldTower.prime_tower_comparison {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L]
    [Algebra F K] [Algebra F k] [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L]
    [IsScalarTower F k L] {l : HeightOneSpectrum (𝓞 F)} (r : LocalFieldTower K k L l) {x : K} {n : ℕ} {c : F}
    (hc : l.valuation F c ≤ 1) {h : K} (hh : h ∈ r.dis_101 x n) : c • h ∈ r.dis_101 x n := by
  have hh' : r.reduction.NormalizedSectionMembership F x r.coord n h := hh
  show r.reduction.NormalizedSectionMembership F x r.coord n (c • h)
  refine ⟨Submodule.smul_mem _ c hh'.mem_sections, ?_⟩
  rw [smul_div_assoc, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
  exact mul_mem ((r.liesOver c).2 hc) hh'.mem

private theorem span_basis_coe {F K ι : Type} [Field F] [Field K] [Algebra F K] {V : Submodule F K}
    (e : Basis ι F V) : Submodule.span F (Set.range fun a => (e a : K)) = V := by
  have h : (Set.range fun a => (e a : K)) = V.subtype '' Set.range e := by
    rw [← Set.range_comp]
    rfl
  rw [h, Submodule.span_image, e.span_eq, Submodule.map_top, Submodule.range_subtype]

private theorem number_field_tower_prime_bound {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L]
    [Algebra F K] [Algebra F k] [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L]
    [IsScalarTower F k L] {l : HeightOneSpectrum (𝓞 F)} (r : LocalFieldTower K k L l) {x : K} {n : ℕ}
    {ι : Type} [Fintype ι] {u : ι → K} (hu : Submodule.span F (Set.range u) = exists_polynomial_of_independent_ratios F k L x n)
    (hiff : ∀ c : ι → F, r.reduction.NormalizedSectionMembership F x r.coord n (∑ a, c a • u a) ↔
      ∀ a, algebraMap F L (c a) ∈ r.reduction.W) :
    integral_span_submodule l u = r.dis_101 x n := by
  ext h
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact (hiff c).2 fun a => (r.liesOver (c a)).2 (hc a)
  · intro hh
    have hh' : r.reduction.NormalizedSectionMembership F x r.coord n h := hh
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (hu ▸ hh'.mem_sections)
    exact ⟨c, fun a => (r.liesOver (c a)).1 ((hiff c).1 hh' a), rfl⟩

theorem algebraic_closure_tower_bound {g d : ℕ} (hg : 2 ≤ g) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (K L : Type) [Field K] [Field L] [Algebra F K] [Algebra F L] [Algebra K L]
    [Algebra (AlgebraicClosure F) L] [IsScalarTower F K L] [IsScalarTower F (AlgebraicClosure F) L]
    [Algebra.IsPushout F K (AlgebraicClosure F) L] [has_bounded_polynomial_representation.V.Mie_100 (AlgebraicClosure F) L]
    (hgen : has_bounded_polynomial_representation.V.prime_matrix_condition_of_siegel_geometry (AlgebraicClosure F) L = g) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ l ∉ S, prime_field_compatibility K (AlgebraicClosure F) L l) :
    ∃ (x : K) (hx : Transcendental F x) (r : ∀ l ∉ S, LocalFieldTower K (AlgebraicClosure F) L l) (J : ℝ)
      (e : Fin (dimension_degree_bound g d) → K),
      (ApproximateRootTranslations.mk F K L hd hgen x hx S r).PrescribedLocalNorms J e := by
  classical
  obtain ⟨x, hx⟩ := exists_transcendental_element F K (AlgebraicClosure F) L
  have hg' : 2 ≤ has_bounded_polynomial_representation.V.prime_matrix_condition_of_siegel_geometry (AlgebraicClosure F) L := hgen ▸ hg
  have := finite_dimensional_power_space (AlgebraicClosure F) L hx 4
  have hr : finrank F (exists_polynomial_of_independent_ratios F (AlgebraicClosure F) L x 4) = 7 * (g - 1) := by
    rw [ratio_space_dimension (AlgebraicClosure F) L hx (by norm_num) hg', hgen]
  let b := Module.finBasisOfFinrankEq F _ hr
  let b' : Fin (7 * (g - 1)) → K := fun a => (b a : K)
  have h_loc_1319 : Submodule.span F (Set.range b') = exists_polynomial_of_independent_ratios F (AlgebraicClosure F) L x 4 := span_basis_coe b
  have h_linIndep_35 : LinearIndependent F b' := by
    have h := b.linearIndependent.map' (exists_polynomial_of_independent_ratios F (AlgebraicClosure F) L x 4).subtype (Submodule.ker_subtype _)
    exact h
  have exists_normalized_moment_derivative : IntermediateFieldArithmetic.rat_func_derivation F x x = 1 := (algebraMap K L).injective (by
    rw [map_rat_func_derivation (AlgebraicClosure F) L hx,
      IntermediateFieldArithmetic.rat_func_derivation_self_1 (algebra_map_condition_of_transcendental (AlgebraicClosure F) L hx), map_one])
  obtain ⟨T, hT⟩ := exists_model_outside_finite_set (AlgebraicClosure F) L hx (I := Unit)
    (κ := fun _ => Fin (7 * (g - 1))) (u := fun _ => b') fun _ => h_linIndep_35
  have key : ∀ l (hl : l ∉ S), ∃ (r : LocalFieldTower K (AlgebraicClosure F) L l) (u : Fin (7 * (g - 1)) → K),
      Submodule.span F (Set.range u) = exists_polynomial_of_independent_ratios F (AlgebraicClosure F) L x 4 ∧
      integral_span_submodule l u = r.dis_101 x 4 ∧ (l ∉ T → u = b') := by
    intro l hl
    by_cases h_loc_4601 : l ∈ T
    · obtain ⟨analytic_growth_bound_of_local_estimates, ArithmeticCompatibility, _, _, _, _, _, R, h_loc_24063, hlo_168⟩ := hS l hl
      obtain ⟨z, hz⟩ := hlo_168.exists_separating_integral_element
      obtain ⟨e, -, he⟩ := hlo_168.exists_residue_independent_ratios hx hz 4
      let r : LocalFieldTower K (AlgebraicClosure F) L l := ⟨analytic_growth_bound_of_local_estimates, ArithmeticCompatibility, R, h_loc_24063, hlo_168, z, hz⟩
      let σ := finCongr hr
      have hlo_136 : Submodule.span F (Set.range fun a => (e (σ.symm a) : K)) =
          exists_polynomial_of_independent_ratios F (AlgebraicClosure F) L x 4 := by
        refine Eq.trans ?_ (span_basis_coe e)
        congr 1
        exact σ.symm.surjective.range_comp fun a => (e a : K)
      refine ⟨r, _, hlo_136, number_field_tower_prime_bound r hlo_136 fun c => ?_, fun h => absurd h_loc_4601 h⟩
      have hs : ∑ a, c a • (e (σ.symm a) : K) = ∑ a, (c ∘ σ) a • (e a : K) := by
        rw [← Equiv.sum_comp σ]
        simp only [Function.comp_apply, Equiv.symm_apply_apply]
      rw [hs]
      refine (he (c ∘ σ)).trans ⟨fun h a => ?_, fun h a => h (σ a)⟩
      simpa using h (σ.symm a)
    · obtain ⟨analytic_growth_bound_of_local_estimates, ArithmeticCompatibility, _, _, _, _, _, R, h_loc_24063, hlo_168, hprim, h_loc_2977⟩ := hT l h_loc_4601
      let r : LocalFieldTower K (AlgebraicClosure F) L l := ⟨analytic_growth_bound_of_local_estimates, ArithmeticCompatibility, R, h_loc_24063, hlo_168, x, hprim⟩
      have h1 : ∀ a, b' a / IntermediateFieldArithmetic.rat_func_derivation F x x ^ 4 = b' a := fun a => by rw [exists_normalized_moment_derivative, one_pow, div_one]
      have ho : R.ResidueIndependentFamily fun a => algebraMap K L (b' a / IntermediateFieldArithmetic.rat_func_derivation F x x ^ 4) := by
        simpa only [h1] using h_loc_2977 ()
      exact ⟨r, b', h_loc_1319, number_field_tower_prime_bound r h_loc_1319
        (ResidueFieldSpecialization.ResidueIndependentFamily.normalized_sum_mem_iff (fun a => (b a).2) ho), fun _ => rfl⟩
  choose r u hu hloc h_loc_23 using key
  let U : HeightOneSpectrum (𝓞 F) → Fin (7 * (g - 1)) → K := fun l => if hl : l ∈ S then b' else u l hl
  have hUS : ∀ l ∈ S, U l = b' := fun l hl => by simp [U, hl]
  have hU : ∀ l (hl : l ∉ S), U l = u l hl := fun l hl => by simp [U, hl]
  obtain ⟨e, he, h_le_2620⟩ := local_frames_of_equal_span hd b' h_linIndep_35 U (fun l => by
      by_cases h : l ∈ S
      · rw [hUS l h]
      · rw [hU l h, hu l h, h_loc_1319]) T (fun l hl => by
      by_cases h : l ∈ S
      · rw [hUS l h]
      · rw [hU l h, h_loc_23 l h hl])
  obtain ⟨J, blo_104⟩ := exists_integral_structure_bound (F := F) (m := 8 * g - 8) e
  refine ⟨x, hx, r, J, e, ⟨⟨he.trans h_loc_1319, blo_104⟩, fun l hl => ?_⟩⟩
  exact (h_le_2620 l).trans (by rw [hU l hl, hloc l hl])

end w_arith.scalar_extension_condition_1
