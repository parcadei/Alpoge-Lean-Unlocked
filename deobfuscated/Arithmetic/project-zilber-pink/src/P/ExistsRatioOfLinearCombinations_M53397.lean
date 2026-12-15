module
public import P.ExistsSubstitutionDifference_M31310
public import P.DerivativePermutationIff_M23106
public import P.EtaleCompRingEquiv_M26263
public import P.IntegrallyClosedOfEtale_M89517

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

abbrev frame_matrix_1 (M : ℕ) (f : Frame g M) : rational_polynomial_subalgebra g M :=
  ⟨frame_index M f, frame_index_mem_subalgebra M f⟩

abbrev derivation_rank_polynomial (M : ℕ) (a : Der_100 g M) : rational_polynomial_subalgebra g M :=
  ⟨theta_constant M a, derivation_matrix_mem M a⟩

private def integer_matrix_to_field (g M : ℕ) : rational_polynomial_subalgebra g M →ₐ[ℚ] relative_polynomial g :=
  (IsScalarTower.toAlgHom ℚ (polynomial_index_space_1 g) (relative_polynomial g)).comp (rational_polynomial_subalgebra g M).val

private theorem integer_matrix_to_field_eq_algebra_map (r : rational_polynomial_subalgebra g M) :
    integer_matrix_to_field g M r = algebraMap (polynomial_index_space_1 g) (relative_polynomial g) r.1 := rfl

private theorem integer_matrix_map_injective_1 (g M : ℕ) : Function.Injective (integer_matrix_to_field g M) :=
  (IsFractionRing.injective (polynomial_index_space_1 g) (relative_polynomial g)).comp Subtype.val_injective

private theorem integer_matrix_mem_relative_subalgebra (r : rational_polynomial_subalgebra g M) : integer_matrix_to_field g M r ∈ relative_polynomial_subalgebra g M :=
  ⟨r.1, r.2, rfl⟩

private theorem etale_comp_ring_equiv {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    {f : R →+* S} (hf : f.Etale) (e : S ≃+* T) : (e.toRingHom.comp f).Etale := by
  algebraize [f, e.toRingHom.comp f]
  exact Algebra.Etale.of_equiv (AlgEquiv.ofRingEquiv (f := e) fun _ ↦ rfl)

private theorem exists_finite_subalgebra_generators (hfin : field_level_condition g M) :
    ∃ s : Set (rational_polynomial_subalgebra g M), s.Finite ∧ Algebra.adjoin ℚ s = ⊤ := by
  obtain ⟨s, hs⟩ := hfin
  refine ⟨Subtype.val ⁻¹' (s : Set (polynomial_index_space_1 g)) ∪ Set.range (derivation_rank_polynomial M), ?_, ?_⟩
  · exact (s.finite_toSet.preimage Subtype.val_injective.injOn).union (Set.finite_range _)
  refine eq_top_iff.mpr fun r _ ↦ ?_
  have hr : r.1 ∈ (Algebra.adjoin ℚ (Subtype.val ⁻¹' (s : Set (polynomial_index_space_1 g)) ∪
      Set.range (derivation_rank_polynomial M))).map (rational_polynomial_subalgebra g M).val := by
    rw [← Algebra.adjoin_image]
    have hmem : r.1 ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (theta_constant (g := g) M)))
        (s : Set (polynomial_index_space_1 g)) := by
      have h := r.2
      rw [← SetLike.mem_coe, hs] at h
      exact h
    suffices h : ∀ z ∈ Submodule.span (Algebra.adjoin ℚ (Set.range (theta_constant (g := g) M)))
        (s : Set (polynomial_index_space_1 g)), z ∈ Algebra.adjoin ℚ (Subtype.val '' (Subtype.val ⁻¹' (s : Set (polynomial_index_space_1 g)) ∪
          Set.range (derivation_rank_polynomial M))) from h _ hmem
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      have hyR : y ∈ rational_polynomial_subalgebra g M := by
        rw [← SetLike.mem_coe, hs]
        exact Submodule.subset_span hy
      exact Algebra.subset_adjoin ⟨⟨y, hyR⟩, Or.inl hy, rfl⟩
    | zero => exact zero_mem _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | smul a y _ hy =>
      rw [Algebra.smul_def]
      refine mul_mem (Algebra.adjoin_mono ?_ a.2) hy
      rintro _ ⟨c, rfl⟩
      exact ⟨derivation_rank_polynomial M c, Or.inr ⟨c, rfl⟩, rfl⟩
  obtain ⟨r', hr', he⟩ := hr
  obtain rfl : r' = r := Subtype.ext he
  exact hr'

private theorem integer_matrix_to_field_zero : integer_matrix_to_field g M 0 = 0 := map_zero (integer_matrix_to_field g M)

private theorem integer_matrix_to_field_add (a b : rational_polynomial_subalgebra g M) : integer_matrix_to_field g M (a + b) = integer_matrix_to_field g M a + integer_matrix_to_field g M b :=
  map_add (integer_matrix_to_field g M) a b

private theorem integer_matrix_to_field_mul (a b : rational_polynomial_subalgebra g M) : integer_matrix_to_field g M (a * b) = integer_matrix_to_field g M a * integer_matrix_to_field g M b :=
  map_mul (integer_matrix_to_field g M) a b

private theorem integer_matrix_map_pow (a : rational_polynomial_subalgebra g M) (k : ℕ) : integer_matrix_to_field g M (a ^ k) = integer_matrix_to_field g M a ^ k :=
  map_pow (integer_matrix_to_field g M) a k

private theorem etale_of_subsingleton_target {P S : Type*} [CommRing P] [CommRing S] [Subsingleton S] (φ : P →+* S) :
    φ.Etale := by
  let : Algebra P S := φ.toAlgebra
  have : IsLocalization.Away (0 : P) S :=
    IsLocalization.Away.mk 0 (isUnit_of_subsingleton _) (fun _ ↦ ⟨0, 0, Subsingleton.elim _ _⟩)
      (fun _ _ _ ↦ ⟨1, by simp⟩)
  exact Algebra.Etale.of_isLocalizationAway (0 : P)

private theorem etale_localization_evaluation_1 {R ι : Type*} [CommRing R] [Algebra ℚ R] {u t : R} (hu : IsUnit u)
    (x : ι → R)
    (h : (aeval fun i ↦ algebraMap R (Localization.Away (u * t)) (x i) :
      MvPolynomial ι ℚ →ₐ[ℚ] Localization.Away (u * t)).toRingHom.Etale) :
    (aeval fun i ↦ algebraMap R (Localization.Away t) (x i) :
      MvPolynomial ι ℚ →ₐ[ℚ] Localization.Away t).toRingHom.Etale := by
  have : IsLocalization.Away (u * t) (Localization.Away t) :=
    IsLocalization.Away.of_associated (r := t) ⟨hu.unit, by rw [IsUnit.unit_spec, mul_comm]⟩
  let e₀ := IsLocalization.algEquiv (Submonoid.powers (u * t)) (Localization.Away (u * t)) (Localization.Away t)
  let e := e₀.restrictScalars ℚ
  have hcomp : e.toAlgHom.comp (aeval fun i ↦ algebraMap R (Localization.Away (u * t)) (x i)) =
      aeval fun i ↦ algebraMap R (Localization.Away t) (x i) :=
    MvPolynomial.algHom_ext fun i ↦ by
      rw [AlgHom.comp_apply, aeval_X, aeval_X]
      exact e₀.commutes (x i)
  rw [← hcomp]
  exact etale_comp_ring_equiv h e.toRingEquiv

private theorem field_image_mem_adjoin {s : Set (rational_polynomial_subalgebra g M)} (h_arg_3899 : Algebra.adjoin ℚ s = ⊤)
    (t' : relative_polynomial g) (c : rational_polynomial_subalgebra g M) :
    integer_matrix_to_field g M c ∈ Algebra.adjoin ℚ (insert t' (integer_matrix_to_field g M '' s)) := by
  refine Algebra.adjoin_mono (Set.subset_insert _ _) ?_
  rw [Algebra.adjoin_image, h_arg_3899]
  exact ⟨c, Algebra.mem_top, rfl⟩

private theorem relative_derivation_frame_matrix (f : Frame g M) :
    (Matrix.of fun a j ↦ relative_derivation (g := g) a (integer_matrix_to_field g M (derivation_rank_polynomial M (f j)))).det =
      integer_matrix_to_field g M (frame_matrix_1 M f) :=
  combine_indices_algebra_map fun j ↦ theta_constant M (f j)

private theorem derivation_matrix_update_col {s : Set (rational_polynomial_subalgebra g M)} (h_arg_3899 : Algebra.adjoin ℚ s = ⊤)
    (t' : relative_polynomial g) (f : Frame g M) (y : rational_polynomial_subalgebra g M) (i : polynomial_grid g) :
    ((Matrix.of fun a j ↦ relative_derivation (g := g) a (integer_matrix_to_field g M (derivation_rank_polynomial M (f j)))).updateCol i
      fun a ↦ relative_derivation a (integer_matrix_to_field g M y)).det ∈ Algebra.adjoin ℚ (insert t' (integer_matrix_to_field g M '' s)) := by
  have h_loc_21243 : (Matrix.of fun a j ↦ relative_derivation (g := g) a
      (integer_matrix_to_field g M (derivation_rank_polynomial M (f j)))).updateCol i (fun a ↦ relative_derivation a (integer_matrix_to_field g M y)) =
      Matrix.of fun a j ↦ relative_derivation a (algebraMap (polynomial_index_space_1 g) (relative_polynomial g)
        (Function.update (fun s ↦ theta_constant M (f s)) i y.1 j)) := by
    ext a j
    simp only [Matrix.updateCol_apply, Matrix.of_apply, Function.update_apply]
    split_ifs <;> rfl
  rw [h_loc_21243, combine_indices_algebra_map]
  exact field_image_mem_adjoin h_arg_3899 t' ⟨_, theta_update_mem_subalgebra y.2 f i⟩

private theorem exists_nonzero_frame_scalar (hfin : field_level_condition g M) (trace_bound_of_entry_bounds : level_algebraic_relation_condition g M)
    (f : Frame g M) (h0 : frame_index M f ≠ 0) :
    ∃ a : ℚ, a ≠ 0 ∧ (aeval (fun i ↦ algebraMap (rational_polynomial_subalgebra g M)
      (Localization.Away (algebraMap ℚ (rational_polynomial_subalgebra g M) a * frame_matrix_1 M f)) (derivation_rank_polynomial M (f i))) :
        MvPolynomial (polynomial_grid g) ℚ →ₐ[ℚ] _).toRingHom.Etale := by
  have eva_108 : integer_matrix_to_field g M (frame_matrix_1 M f) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (polynomial_index_space_1 g) (relative_polynomial g))).mpr h0
  obtain ⟨s, hsfin, h_arg_3899⟩ := exists_finite_subalgebra_generators hfin
  exact CoordinateRings.scalar_tower_algebra_extension (A := ℚ) (K := ℚ) (H := relative_polynomial g) (integer_matrix_to_field g M)
    (integer_matrix_map_injective_1 g M) s hsfin h_arg_3899 (frame_matrix_1 M f) (integer_matrix_to_field g M (frame_matrix_1 M f))⁻¹
    (mul_inv_cancel₀ eva_108) (fun i ↦ derivation_rank_polynomial M (f i)) (fun i ↦ relative_derivation i)
    (integer_matrix_to_field g M (frame_matrix_1 M f))⁻¹ (Algebra.subset_adjoin (Set.mem_insert _ _))
    (by rw [relative_derivation_frame_matrix]; exact inv_mul_cancel₀ eva_108) (fun y _ i ↦ derivation_matrix_update_col h_arg_3899 _ f y i) trace_bound_of_entry_bounds

theorem frame_localization_map (hfin : field_level_condition g M) (trace_bound_of_entry_bounds : level_algebraic_relation_condition g M) (f : Frame g M) :
    (aeval (fun i => algebraMap (rational_polynomial_subalgebra g M) (Localization.Away (frame_matrix_1 M f)) (derivation_rank_polynomial M (f i))) :
      MvPolynomial (polynomial_grid g) ℚ →ₐ[ℚ] Localization.Away (frame_matrix_1 M f)).toRingHom.Etale := by
  by_cases h0 : frame_index M f = 0
  · have ht : frame_matrix_1 M f = 0 := Subtype.ext h0
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (frame_matrix_1 M f))
      (frame_matrix_1 M f)
    have h1 : algebraMap (rational_polynomial_subalgebra g M) (Localization.Away (frame_matrix_1 M f)) (frame_matrix_1 M f) = 0 :=
      (congrArg (algebraMap (rational_polynomial_subalgebra g M) (Localization.Away (frame_matrix_1 M f))) ht).trans (map_zero _)
    rw [h1, isUnit_zero_iff] at hu
    have := subsingleton_of_zero_eq_one hu
    exact etale_of_subsingleton_target _
  obtain ⟨a, ha, het⟩ := exists_nonzero_frame_scalar hfin trace_bound_of_entry_bounds f h0
  exact etale_localization_evaluation_1 ((IsUnit.mk0 a ha).map _) _ het

private theorem integral_fraction_localization {R K : Type*} [CommRing R] [IsDomain R] [Field K]
    [Algebra R K] (hinj : Function.Injective (algebraMap R K)) {t : R} (ht : t ≠ 0)
    [IsIntegrallyClosed (Localization.Away t)] {p q : R}
    (hx : IsIntegral R (algebraMap R K p / algebraMap R K q)) :
    ∃ (k : ℕ) (c : R), algebraMap R K c = algebraMap R K p / algebraMap R K q * algebraMap R K t ^ k := by
  classical
  have : IsDomain (Localization.Away t) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ht)
  have hunit : ∀ y : Submonoid.powers t, IsUnit (algebraMap R K y) := by
    rintro ⟨y, hy⟩
    obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp hy
    exact IsUnit.mk0 _ (by rw [map_pow]; exact pow_ne_zero k ((map_ne_zero_iff _ hinj).mpr ht))
  let l : Localization.Away t →+* K := IsLocalization.lift hunit
  have hl : ∀ r, l (algebraMap R _ r) = algebraMap R K r := IsLocalization.lift_eq hunit
  have h_inj_169 : Function.Injective l := by
    refine (injective_iff_map_eq_zero l).mpr fun z hz ↦ ?_
    obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.mk'_surjective (Submonoid.powers t) z
    change IsLocalization.mk' _ c s = z at hcs
    subst hcs
    have h := (IsLocalization.lift_mk'_spec hunit c 0 s).mp hz
    rw [mul_zero] at h
    have hc : c = 0 := hinj (by rw [h, map_zero])
    rw [hc, IsLocalization.mk'_zero]
  let : Algebra (Localization.Away t) K := l.toAlgebra
  have : IsScalarTower R (Localization.Away t) K := IsScalarTower.of_algebraMap_eq fun r ↦ (hl r).symm
  let L := IsFractionRing.liftAlgHom (R := Localization.Away t) (K := FractionRing (Localization.Away t))
    (g := Algebra.ofId (Localization.Away t) K) h_inj_169
  set x' : FractionRing (Localization.Away t) :=
    algebraMap _ _ (algebraMap R (Localization.Away t) p) / algebraMap _ _ (algebraMap R (Localization.Away t) q)
    with hx'
  have hL : ∀ z : Localization.Away t, L (algebraMap _ (FractionRing (Localization.Away t)) z) = l z :=
    fun z ↦ IsFractionRing.lift_algebraMap h_inj_169 z
  have h_le_2899 : L x' = algebraMap R K p / algebraMap R K q := by
    rw [hx', map_div₀, hL, hL]
    exact congrArg₂ (· / ·) (hl p) (hl q)
  have hxA : IsIntegral (Localization.Away t) (algebraMap R K p / algebraMap R K q) := hx.tower_top
  rw [← h_le_2899] at hxA
  have h_loc_16798 : IsIntegral (Localization.Away t) x' := (isIntegral_algHom_iff L L.toRingHom.injective).mp hxA
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (K := FractionRing (Localization.Away t))).mp h_loc_16798
  obtain ⟨⟨c, s⟩, hcs⟩ := IsLocalization.mk'_surjective (Submonoid.powers t) y
  change IsLocalization.mk' _ c s = y at hcs
  subst hcs
  obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).mp s.2
  refine ⟨k, c, ?_⟩
  have h_loc_8379 : l (IsLocalization.mk' (Localization.Away t) c s) = algebraMap R K p / algebraMap R K q := by
    rw [← h_le_2899, ← hy, hL]
  have h := (IsLocalization.lift_mk'_spec hunit c _ s).mp h_loc_8379
  rw [← hk, map_pow] at h
  rw [h, mul_comm]

private theorem integrally_closed_frame_localization (hfin : field_level_condition g M) (trace_bound_of_entry_bounds : level_algebraic_relation_condition g M)
    (f : Frame g M) (h0 : frame_index M f ≠ 0) : IsIntegrallyClosed (Localization.Away (frame_matrix_1 M f)) := by
  have exc_101 : frame_matrix_1 M f ≠ 0 := fun h ↦ h0 (congrArg Subtype.val h)
  have : IsDomain (Localization.Away (frame_matrix_1 M f)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors exc_101)
  let : Algebra (MvPolynomial (polynomial_grid g) ℚ) (Localization.Away (frame_matrix_1 M f)) :=
    (aeval (fun i ↦ algebraMap (rational_polynomial_subalgebra g M) (Localization.Away (frame_matrix_1 M f))
      (derivation_rank_polynomial M (f i))) : MvPolynomial (polynomial_grid g) ℚ →ₐ[ℚ] _).toRingHom.toAlgebra
  have : Algebra.Etale (MvPolynomial (polynomial_grid g) ℚ) (Localization.Away (frame_matrix_1 M f)) :=
    frame_localization_map hfin trace_bound_of_entry_bounds f
  exact w_arith.AnalyticHypotheses.integrally_closed_of_etale (P := MvPolynomial (polynomial_grid g) ℚ)

private theorem exists_ratio_of_linear_combinations {x : relative_polynomial g} (hx : x ∈ level_function_field g M) :
    ∃ p q : rational_polynomial_subalgebra g M, x = integer_matrix_to_field g M p / integer_matrix_to_field g M q := by
  rw [level_function_field, Subfield.mem_closure_iff] at hx
  obtain ⟨p, hp, q, hq, rfl⟩ := hx
  rw [← Subalgebra.coe_toSubring, Subring.closure_eq] at hp hq
  obtain ⟨p', hp', rfl⟩ := hp
  obtain ⟨q', hq', rfl⟩ := hq
  exact ⟨⟨p', hp'⟩, ⟨q', hq'⟩, rfl⟩

private theorem integral_over_rational_subalgebra {x : relative_polynomial g} (hxi : IsIntegral (relative_polynomial_subalgebra g M) x) :
    IsIntegral (rational_polynomial_subalgebra g M) x := by
  let e : rational_polynomial_subalgebra g M ≃ₐ[ℚ] relative_polynomial_subalgebra g M := Subalgebra.equivMapOfInjective (rational_polynomial_subalgebra g M)
    (IsScalarTower.toAlgHom ℚ (polynomial_index_space_1 g) (relative_polynomial g)) (IsFractionRing.injective (polynomial_index_space_1 g) (relative_polynomial g))
  have hcomp : (algebraMap (rational_polynomial_subalgebra g M) (relative_polynomial g)).comp e.symm.toRingHom =
      (RingHom.id (relative_polynomial g)).comp (algebraMap (relative_polynomial_subalgebra g M) (relative_polynomial g)) := by
    ext s
    exact congrArg Subtype.val (e.apply_symm_apply s)
  exact IsIntegral.map_of_comp_eq _ _ hcomp hxi

private theorem frame_power_clears_denominators (hfin : field_level_condition g M) (trace_bound_of_entry_bounds : level_algebraic_relation_condition g M)
    (f : Frame g M) {x : relative_polynomial g} (hx : x ∈ level_function_field g M) (hxi : IsIntegral (relative_polynomial_subalgebra g M) x) :
    ∃ k : ℕ, x * integer_matrix_to_field g M (frame_matrix_1 M f) ^ k ∈ relative_polynomial_subalgebra g M := by
  by_cases h0 : frame_index M f = 0
  · refine ⟨1, ?_⟩
    have h1 : integer_matrix_to_field g M (frame_matrix_1 M f) = 0 := by
      rw [integer_matrix_to_field_eq_algebra_map]
      exact (congrArg _ h0).trans (map_zero _)
    rw [h1, pow_one, mul_zero]
    exact zero_mem _
  have exc_101 : frame_matrix_1 M f ≠ 0 := fun h ↦ h0 (congrArg Subtype.val h)
  have := integrally_closed_frame_localization hfin trace_bound_of_entry_bounds f h0
  obtain ⟨p, q, rfl⟩ := exists_ratio_of_linear_combinations hx
  obtain ⟨k, c, hc⟩ := integral_fraction_localization (K := relative_polynomial g) (integer_matrix_map_injective_1 g M) exc_101
    (integral_over_rational_subalgebra hxi)
  refine ⟨k, ?_⟩
  have hc' : integer_matrix_to_field g M c = integer_matrix_to_field g M p / integer_matrix_to_field g M q * integer_matrix_to_field g M (frame_matrix_1 M f) ^ k := hc
  rw [← hc']
  exact integer_matrix_mem_relative_subalgebra c

theorem integral_element_multiple_mem (hfin : field_level_condition g M) (trace_bound_of_entry_bounds : level_algebraic_relation_condition g M)
    (h_loc_1568 : rank_parameter_condition g M) {n : (Der_100 g 2 → Der_100 g M) → ℤ}
    (hn : ∀ σ, n σ ≠ 0 → derivation_index_compatibility σ) {x : relative_polynomial g} (hx : x ∈ level_function_field g M)
    (hxi : IsIntegral (relative_polynomial_subalgebra g M) x) :
    ∃ m : ℕ, x * algebraMap (polynomial_index_space_1 g) (relative_polynomial g) (polynomial_index_of_multiplicities M n) ^ m ∈ relative_polynomial_subalgebra g M := by
  classical
  let J : Ideal (rational_polynomial_subalgebra g M) :=
    { carrier := {r | x * integer_matrix_to_field g M r ∈ relative_polynomial_subalgebra g M}
      add_mem' := fun {a b} ha hb ↦ by
        change x * integer_matrix_to_field g M (a + b) ∈ relative_polynomial_subalgebra g M
        rw [integer_matrix_to_field_add, mul_add]
        exact add_mem ha hb
      zero_mem' := by
        change x * integer_matrix_to_field g M 0 ∈ relative_polynomial_subalgebra g M
        rw [integer_matrix_to_field_zero, mul_zero]
        exact zero_mem _
      smul_mem' := fun c r hr ↦ by
        change x * integer_matrix_to_field g M (c * r) ∈ relative_polynomial_subalgebra g M
        rw [integer_matrix_to_field_mul, mul_left_comm]
        exact mul_mem (integer_matrix_mem_relative_subalgebra c) hr }
  have hW : ∀ f, frame_matrix_1 M f ∈ J.radical := fun f ↦ by
    obtain ⟨k, hk⟩ := frame_power_clears_denominators hfin trace_bound_of_entry_bounds f hx hxi
    refine ⟨k, ?_⟩
    change x * integer_matrix_to_field g M (frame_matrix_1 M f ^ k) ∈ relative_polynomial_subalgebra g M
    rwa [integer_matrix_map_pow]
  have hlo_136 : Ideal.span (Set.range fun f : Frame g M => frame_matrix_1 M f) ≤ J.radical :=
    Ideal.span_le.mpr (by rintro _ ⟨f, rfl⟩; exact hW f)
  have hT : ∀ σ, derivation_index_compatibility σ → rank_reindex_matrix M σ ∈ J.radical := fun σ hσ ↦ by
    have h := Ideal.radical_mono hlo_136 (h_loc_1568.1 σ hσ).1
    rwa [Ideal.radical_idem] at h
  have hsum : (⟨polynomial_index_of_multiplicities M n, multiplicity_polynomial_mem_subalgebra M n⟩ : rational_polynomial_subalgebra g M) =
      ∑ σ, (n σ : rational_polynomial_subalgebra g M) * rank_reindex_matrix M σ := by
    apply Subtype.ext
    simp [polynomial_index_of_multiplicities]
  have hch : (⟨polynomial_index_of_multiplicities M n, multiplicity_polynomial_mem_subalgebra M n⟩ : rational_polynomial_subalgebra g M) ∈ J.radical := by
    rw [hsum]
    refine Ideal.sum_mem _ fun σ _ ↦ ?_
    by_cases h : n σ = 0
    · simp [h]
    · exact Ideal.mul_mem_left _ _ (hT σ (hn σ h))
  obtain ⟨m, hm⟩ := hch
  refine ⟨m, ?_⟩
  have h : x * integer_matrix_to_field g M (⟨polynomial_index_of_multiplicities M n, multiplicity_polynomial_mem_subalgebra M n⟩ ^ m) ∈ relative_polynomial_subalgebra g M := hm
  rwa [integer_matrix_map_pow] at h

end w_arith.AbelianHeights_1
