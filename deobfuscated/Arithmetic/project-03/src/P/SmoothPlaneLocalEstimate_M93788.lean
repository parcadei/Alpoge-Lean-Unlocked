module
public import P.FiniteSetWithZeroAndFinset_M97651
public import P.AevalAevalMapAlgebraMap_M21692
public import P.NormalizedSectionMembership_M83127
public import P.WeightedHomogeneousPairRule_M33921

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

theorem ApproximateRootTranslations.polynomial_ring_condition_at_good_place {g d c : ℕ} {X : ApproximateRootTranslations g d} (hX : X.dedekind_uniform_bound c)
    {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S) : polynomial_ring_condition (X.place l hl).constant_field c := by
  intro i hi hic h0
  have com_102 : ∀ a : X.F, a ≠ 0 → l.valuation X.F a = 1 → (X.place l hl).reduction.induced_real_valuation (algebraMap X.F X.L a) = 1 := by
    intro a ha wed_100
    have hmem : algebraMap X.F X.L a ∈ (X.place l hl).reduction.W := ((X.place l hl).liesOver a).2 wed_100.le
    have hinv : algebraMap X.F X.L a⁻¹ ∈ (X.place l hl).reduction.W :=
      ((X.place l hl).liesOver a⁻¹).2 (by rw [map_inv₀, wed_100, inv_one])
    have hu : IsUnit (⟨algebraMap X.F X.L a, hmem⟩ : (X.place l hl).reduction.W) :=
      isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by simp; exact mul_inv_cancel₀ ((_root_.map_ne_zero _).2 ha))⟩
    exact ((X.place l hl).reduction.W.valuation_eq_one_iff _).1 hu
  have wed_100 : l.valuation X.F (i : X.F) = 1 := by
    have := (HeightOneSpectrum.valuation_eq_one_iff_notMem (K := X.F) (v := l)).2 (hX l hl i hi hic)
    simpa using this
  have h1 := com_102 (i : X.F) (Nat.cast_ne_zero.2 hi.ne') wed_100
  rw [map_natCast, ← ResidueFieldSpecialization.residue_ne_zero_iff_valuation_one] at h1
  apply h1
  have hn : (X.place l hl).reduction.exists_surjective_residue_map_1 (i : X.L) = i := by
    have h := (X.place l hl).reduction.residue_factorization_eq_coordinate_hom (i : (X.place l hl).reduction.W)
    rw [map_natCast] at h
    simpa using h
  rw [hn, ← map_natCast (algebraMap (X.place l hl).constant_field (X.place l hl).carrier_1), h0, map_zero]

theorem ApproximateRootTranslations.smooth_plane_local_estimate {g d : ℕ} {X : ApproximateRootTranslations g d} {J : ℝ}
    {e : Fin (dimension_degree_bound g d) → X.K} (he : X.PrescribedLocalNorms J e) {l : HeightOneSpectrum (𝓞 X.F)} (hl : l ∉ X.S)
    {la : FiniteSetWithZeroAndFinset g d} {minpoly_estimate : (X.place l hl).constant_field[X][Y]}
    (hG : SmoothPlanePresentation (((4 : ℕ) : ℤ) • relative_derivation_at (X.place l hl).constant_field
      ((X.place l hl).reduction.exists_surjective_residue_map_1 (algebraMap X.K X.L (X.place l hl).coord)))
      (monomial_triple (fun a => (X.place l hl).reduction.exists_surjective_residue_map_1
        (algebraMap X.K X.L (e a / rat_func_derivation X.F X.x (X.place l hl).coord ^ 4))) la) minpoly_estimate) :
    ∃ G, X.labelled_polynomial_condition e la G := by
  classical
  have hx := X.transcendental
  have hz := (X.place l hl).isPrimitive
  have hlo_168 := (X.place l hl).good.point_transfer_of_ordered_family_iso
  obtain ⟨sp, commuting_matrix_polynomial_relation⟩ := hlo_168.exists_specialization_place
  have hD : rat_func_derivation X.F X.x (X.place l hl).coord ≠ 0 := ResidueFieldSpecialization.SeparatingIntegralElement.derivation_ne_zero_of_separating_element hx hz
  have h_loc_2874 : ∀ a, e a ∈ X.exists_etale_factorization_1 4 := fun a => he.span_eq ▸ Submodule.subset_span ⟨a, rfl⟩
  have hme_113 : ∀ a, e a ∈ X.dis_101 l hl 4 := fun a => by
    rw [← he.valuation_eq_outside_set l hl]
    exact ⟨Pi.single a 1, fun b => by by_cases h : b = a <;> simp [h], by
      simp [Pi.single_apply]⟩
  have h_le_6316 : ∀ a, algebraMap X.K X.L (e a / rat_func_derivation X.F X.x (X.place l hl).coord ^ 4) ∈
      (X.place l hl).reduction.W := fun a =>
    (show (X.place l hl).reduction.NormalizedSectionMembership X.F X.x (X.place l hl).coord 4 (e a) from hme_113 a).mem
  have h_mem_104 : ∀ i, monomial_triple e la i ∈ X.exists_etale_factorization_1 4 := fun i => by
    simp only [monomial_triple, labelled_family_value]
    exact Submodule.sum_mem _ fun a _ => by rw [← nsmul_eq_mul]; exact nsmul_mem (h_loc_2874 a) _
  set s : Fin 3 → X.K := fun i => monomial_triple e la i / rat_func_derivation X.F X.x (X.place l hl).coord ^ 4 with hs
  have h_loc_10311 : ∀ i, algebraMap X.K X.L (s i) =
      labelled_family_value (fun a => algebraMap X.K X.L (e a / rat_func_derivation X.F X.x (X.place l hl).coord ^ 4)) (la i) := fun i => by
    simp only [hs, monomial_triple, labelled_family_value, Finset.sum_div, mul_div_assoc, map_sum, map_mul, map_natCast]
  have h_ne_zero_245 : ∀ i, algebraMap X.K X.L (s i) ∈ (X.place l hl).reduction.W := fun i => by
    rw [h_loc_10311]; exact (ResidueFieldSpecialization.labelled_family_value_specialization h_le_6316 _).1
  have hsL : ∀ i, algebraMap X.K X.L (s i) ∈
      galois_double_theta_translate (((4 : ℕ) : ℤ) • relative_derivation_at X.exists_seq_lift_with_algebraic_extension (algebraMap X.K X.L (X.place l hl).coord)) := fun i =>
    (ResidueFieldSpecialization.independent_ratio_mem_iff (k := X.exists_seq_lift_with_algebraic_extension) (L := X.L) hx
      (ResidueFieldSpecialization.SeparatingIntegralElement.transcendental_of_separating X.F hz) (n := 4)).2 (h_mem_104 i)
  have hres : (fun i => (X.place l hl).reduction.exists_surjective_residue_map_1 (algebraMap X.K X.L (s i))) =
      monomial_triple (fun a => (X.place l hl).reduction.exists_surjective_residue_map_1
        (algebraMap X.K X.L (e a / rat_func_derivation X.F X.x (X.place l hl).coord ^ 4))) la := funext fun i => by
    rw [h_loc_10311, (ResidueFieldSpecialization.labelled_family_value_specialization h_le_6316 _).2]
    rfl
  have hA : (((4 : ℕ) : ℤ) • relative_derivation_at X.exists_seq_lift_with_algebraic_extension (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp =
      ((4 : ℕ) : ℤ) • relative_derivation_at (X.place l hl).constant_field
        ((X.place l hl).reduction.exists_surjective_residue_map_1 (algebraMap X.K X.L (X.place l hl).coord)) := by
    rw [Finsupp.mapDomain_smul, commuting_matrix_polynomial_relation.specialize_principal_divisor hlo_168 hz]
  have hc : SmoothPlanePresentation ((((4 : ℕ) : ℤ) • relative_derivation_at X.exists_seq_lift_with_algebraic_extension (algebraMap X.K X.L (X.place l hl).coord)).mapDomain sp)
      (fun i => (X.place l hl).reduction.exists_surjective_residue_map_1 (algebraMap X.K X.L (s i))) minpoly_estimate := by
    rw [hA, hres]
    exact hG
  obtain ⟨G₀, hG₀, -⟩ := commuting_matrix_polynomial_relation.smooth_plane_presentation_reduction X.F hsL h_ne_zero_245 hc
  have hxs := algebra_map_condition_of_transcendental X.exists_seq_lift_with_algebraic_extension X.L hx
  have hw : algebraMap X.K X.L (rat_func_derivation X.F X.x (X.place l hl).coord) ≠ 0 :=
    (_root_.map_ne_zero _).2 hD
  obtain ⟨hm, -, -⟩ := hG₀.weighted_homogeneous_pair_rule (pow_ne_zero 4 hw)
  have height_ratio_le : ((4 : ℕ) : ℤ) • relative_derivation_at X.exists_seq_lift_with_algebraic_extension (algebraMap X.K X.L (X.place l hl).coord) -
      exists_monic_division_degree_bound X.exists_seq_lift_with_algebraic_extension (algebraMap X.K X.L (rat_func_derivation X.F X.x (X.place l hl).coord) ^ 4) = X.polarization_single_add_sub := by
    rw [ApproximateRootTranslations.polarization_single_add_sub, relative_derivation_change hxs hz.isSeparating, ← map_rat_func_derivation X.exists_seq_lift_with_algebraic_extension X.L hx,
      ← zpow_natCast, divisor_pow_1]
    simp only [smul_add, Nat.cast_ofNat]
    abel
  have h_loc_24996 : (fun j => algebraMap X.K X.L (s j) * algebraMap X.K X.L (rat_func_derivation X.F X.x (X.place l hl).coord) ^ 4) =
      monomial_triple (fun a => algebraMap X.K X.L (e a)) la := funext fun j => by
    rw [← ApproximateRootTranslations.algebra_map_monomial_triple, hs, ← map_pow (algebraMap X.K X.L), ← map_mul (algebraMap X.K X.L),
      div_mul_cancel₀ _ (pow_ne_zero 4 hD)]
  rw [height_ratio_le, h_loc_24996] at hm
  obtain ⟨G, -, hG'⟩ := ApproximateRootTranslations.exists_labelled_polynomial hm
  exact ⟨G, hG'⟩

end w_arith.scalar_extension_condition_1
