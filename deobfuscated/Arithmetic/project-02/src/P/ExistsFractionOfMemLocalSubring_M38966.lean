import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical
open IntermediateField.algebraAdjoinAdjoin

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F]

private theorem is_dedekind_domain_integral_closure {x : F} (hx : Transcendental k x)
    [FiniteDimensional (IntermediateField.adjoin k {x}) F] :
    IsDedekindDomain (integralClosure (Algebra.adjoin k {x}) F) := by
  have : CharZero k := IsCurveFunctionField.field_identity_eq (k := k) (F := F)
  have : IsPrincipalIdealRing (Algebra.adjoin k {x}) :=
    IsPrincipalIdealRing.of_surjective (Polynomial.algEquivOfTranscendental k x hx).toRingHom
      (Polynomial.algEquivOfTranscendental k x hx).surjective
  have : CharZero (IntermediateField.adjoin k {x}) :=
    charZero_of_injective_algebraMap (algebraMap k (IntermediateField.adjoin k {x})).injective
  exact integralClosure.isDedekindDomain (Algebra.adjoin k {x}) (IntermediateField.adjoin k {x}) F

private theorem exists_fraction_of_mem_local_subring {A : Subring F} (p : Ideal A) [p.IsPrime]
    {b : F} (hb : b ∈ (LocalSubring.ofPrime A p).toSubring) :
    ∃ g s : A, s ∉ p ∧ b = (g : F) * (s : F)⁻¹ := by
  obtain ⟨z, rfl⟩ := hb
  obtain ⟨⟨g, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
  refine ⟨g, s, s.2, ?_⟩
  simp [IsLocalization.lift_mk', IsUnit.coe_liftRight]


private theorem exists_local_integral_representation (hI : integral_closure_iff_place_condition) (hX : nonconstant_transcendental_and_finite_extension)
    (hM : intermediate_field_polynomial_condition_52) (hA : place_level_closed_under_add) (hC : place_order_of_nonzero_constant_eq_zero) (hR : intermediate_field_polynomial_principle) (hV : intermediate_polynomial_condition_4)
    (P : Place_1 k F) {x : F} (hnc : ∀ c : k, x ≠ algebraMap k F c) (hxP : P.finrank_le_sum_local_contributions 0 x)
    {f : F} (hf : f ∈ P.R) :
    ∃ g ∈ integralClosure (Algebra.adjoin k {x}) F, ∃ h ∈ integralClosure (Algebra.adjoin k {x}) F,
      h ≠ 0 ∧ h⁻¹ ∈ P.R ∧ f = g * h⁻¹ := by
  obtain ⟨hx, hfin⟩ := hX k F x hnc
  have := hfin
  have h_loc_9556 := is_dedekind_domain_integral_closure (k := k) hx
  have h_loc_6525 : IsFractionRing (integralClosure (Algebra.adjoin k {x}) F) F :=
    integralClosure.isFractionRing_of_finite_extension (A := Algebra.adjoin k {x})
      (IntermediateField.adjoin k {x}) F
  have projective_scalar_extension : ∀ g ∈ integralClosure (Algebra.adjoin k {x}) F, g ∈ P.R := fun g hg =>
    (hR k F P g).2 (((hI k F x g hnc).1 hg) P hxP)
  let BoundedProjectionData : Subring F := (integralClosure (Algebra.adjoin k {x}) F).toSubring
  have : IsDedekindDomain BoundedProjectionData := h_loc_9556
  have : IsFractionRing BoundedProjectionData F := h_loc_6525
  let ψ : BoundedProjectionData →+* P.R := (BoundedProjectionData.subtype).codRestrict P.R (fun g => projective_scalar_extension g.1 g.2)
  let p : Ideal BoundedProjectionData := (IsLocalRing.maximalIdeal P.R).comap ψ
  have hinv : ∀ g : BoundedProjectionData, g ∉ p → (g : F)⁻¹ ∈ P.R := by
    intro g hg
    have hu : IsUnit (ψ g) := by
      by_contra h
      exact hg ((IsLocalRing.mem_maximalIdeal _).2 h)
    obtain ⟨v, wed_100⟩ := isUnit_iff_exists_inv.mp hu
    have hv' : (g : F) * (v : F) = 1 := congrArg Subtype.val wed_100
    rw [inv_eq_of_mul_eq_one_right hv']
    exact v.2
  have hpne : p ≠ ⊥ := by
    set y : F := x - algebraMap k F (P.val x) with hy
    have h_loc_14410 : y ∈ BoundedProjectionData := (hI k F x y hnc).2 fun Q hQ => Q.local_bound_sub hM hA hQ (Q.constant_regular_at_place hC _)
    have hy0 : y ≠ 0 := fun h => hnc (P.val x) (sub_eq_zero.mp h)
    have hy1 : 1 ≤ P.valuation_pow_degree_le_of_total_degree_le y := (P.filtration_iff_le_valuation hy0).1 (P.sub_residue_mem_next hV hxP)
    intro hbot
    have hyp : (⟨y, h_loc_14410⟩ : BoundedProjectionData) ∉ p := by
      rw [hbot, Ideal.mem_bot]
      exact fun h => hy0 (congrArg Subtype.val h)
    have hyi := hinv _ hyp
    have h_lt_458 : (y⁻¹ : F) ≠ 0 := inv_ne_zero hy0
    have h1 := hM k F P y y⁻¹ hy0 h_lt_458
    rw [mul_inv_cancel₀ hy0, P.neighborhood_condition_prod hM] at h1
    have h2 : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le y⁻¹ := (P.filtration_iff_le_valuation h_lt_458).1 ((hR k F P _).1 hyi)
    omega
  let B := LocalSubring.ofPrime BoundedProjectionData p
  have h_loc_5072 : IsDiscreteValuationRing B.toSubring :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain BoundedProjectionData hpne B.toSubring
  by_cases eq_zero_of_rat_mul_integral : f = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp, by simp [eq_zero_of_rat_mul_integral]⟩
  obtain ⟨symmetric_shear_conjugation, h0, log_height_linear_family, hfe⟩ := IsFractionRing.div_surjective (A := BoundedProjectionData) f
  have h_loc_1622 : (h0 : F) ≠ 0 := fun h => nonZeroDivisors.coe_ne_zero ⟨h0, log_height_linear_family⟩ (Subtype.ext h)
  have h_loc_7854 : f = (symmetric_shear_conjugation : F) / (h0 : F) := hfe.symm
  have h_ne_zero_260 : (symmetric_shear_conjugation : F) ≠ 0 := fun h => eq_zero_of_rat_mul_integral (by rw [h_loc_7854, h, zero_div])
  have hle := LocalSubring.le_ofPrime BoundedProjectionData p
  obtain ⟨c, hc | hc⟩ := ValuationRing.cond (⟨symmetric_shear_conjugation, hle symmetric_shear_conjugation.2⟩ : B.toSubring) ⟨h0, hle h0.2⟩
  ·
    have hc' : (symmetric_shear_conjugation : F) * (c : F) = h0 := congrArg Subtype.val hc
    obtain ⟨g', s', hs', hcs⟩ := exists_fraction_of_mem_local_subring p c.2
    have hcf : (c : F) = f⁻¹ := by
      rw [h_loc_7854, inv_div]; field_simp; linear_combination hc'
    have h_loc_14425 : (g' : F) ≠ 0 := by
      intro h; rw [h, zero_mul, hcf] at hcs; exact inv_ne_zero eq_zero_of_rat_mul_integral hcs
    have h_ne_zero_1008 : (s' : F) ≠ 0 := fun h => hs' (by
      have : s' = 0 := Subtype.ext h
      rw [this]; exact p.zero_mem)
    have hfg : f = (s' : F) * (g' : F)⁻¹ := by
      rw [← inv_inv f, ← hcf, hcs, mul_inv, inv_inv, mul_comm]
    by_cases h_arg_4764 : g' ∈ p
    · exfalso
      apply hs'
      have : ψ s' = ⟨f, hf⟩ * ψ g' := by
        apply Subtype.ext
        change (s' : F) = f * (g' : F)
        rw [hfg]; field_simp
      change ψ s' ∈ IsLocalRing.maximalIdeal P.R
      rw [this]
      exact Ideal.mul_mem_left _ _ h_arg_4764
    · exact ⟨s', s'.2, g', g'.2, h_loc_14425, hinv g' h_arg_4764, hfg⟩
  ·
    have hc' : (h0 : F) * (c : F) = symmetric_shear_conjugation := congrArg Subtype.val hc
    obtain ⟨g', s', hs', hcs⟩ := exists_fraction_of_mem_local_subring p c.2
    have hcf : (c : F) = f := by
      rw [h_loc_7854]; field_simp; linear_combination hc'
    have h_ne_zero_1008 : (s' : F) ≠ 0 := fun h => hs' (by
      have : s' = 0 := Subtype.ext h
      rw [this]; exact p.zero_mem)
    exact ⟨g', g'.2, s', s'.2, h_ne_zero_1008, hinv s' hs', by rw [← hcf, hcs]⟩

private theorem exists_integral_closure_generators (hX : nonconstant_transcendental_and_finite_extension) {x : F}
    (hnc : ∀ c : k, x ≠ algebraMap k F c) :
    ∃ s : Finset F, (∀ g ∈ s, g ∈ integralClosure (Algebra.adjoin k {x}) F) ∧
      ∀ g ∈ integralClosure (Algebra.adjoin k {x}) F, g ∈ Algebra.adjoin k (insert x (s : Set F)) := by
  obtain ⟨hx, hfin⟩ := hX k F x hnc
  have := hfin
  have : CharZero k := IsCurveFunctionField.field_identity_eq (k := k) (F := F)
  have : IsPrincipalIdealRing (Algebra.adjoin k {x}) :=
    IsPrincipalIdealRing.of_surjective (Polynomial.algEquivOfTranscendental k x hx).toRingHom
      (Polynomial.algEquivOfTranscendental k x hx).surjective
  have : CharZero (IntermediateField.adjoin k {x}) :=
    charZero_of_injective_algebraMap (algebraMap k (IntermediateField.adjoin k {x})).injective
  have h_finite_78 : Module.Finite (Algebra.adjoin k {x}) (integralClosure (Algebra.adjoin k {x}) F) :=
    IsIntegralClosure.finite (Algebra.adjoin k {x}) (IntermediateField.adjoin k {x}) F _
  obtain ⟨t, ht⟩ := h_finite_78.fg_top
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro g hg
    obtain ⟨g', -, rfl⟩ := Finset.mem_image.mp hg
    exact g'.2
  · intro g hg
    have hmem : (⟨g, hg⟩ : integralClosure (Algebra.adjoin k {x}) F) ∈
        Submodule.span (Algebra.adjoin k {x}) (t : Set _) := by
      rw [ht]; trivial
    refine Submodule.span_induction
      (p := fun (y : integralClosure (Algebra.adjoin k {x}) F) _ => (y : F) ∈ Algebra.adjoin k (insert x ((t.image Subtype.val : Finset F) : Set F)))
      ?_ ?_ ?_ ?_ hmem
    · intro y hy
      apply Algebra.subset_adjoin
      apply Set.mem_insert_of_mem
      simp only [Finset.coe_image]
      exact ⟨y, hy, rfl⟩
    · simp
    · intro y z _ _ hy hz
      simpa using add_mem hy hz
    · intro r y _ hy
      change (r : F) * (y : F) ∈ _
      exact mul_mem (Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert _ _)) r.2) hy

theorem integral_closure_valuation_property : intermediate_field_valuation_condition_15 := by
  intro hI hX _ hM hA hC hR hV _ k F _ _ _ _ P a b hab
  obtain ⟨x0, hx0, -⟩ := IsCurveFunctionField.group_scheme_of_fiber_conditions (k := k) (F := F)
  have h_loc_23926 : ∀ c : k, x0 ≠ algebraMap k F c := fun c h => hx0 (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨x, hnc, hxP⟩ : ∃ x : F, (∀ c : k, x ≠ algebraMap k F c) ∧ P.finrank_le_sum_local_contributions 0 x := by
    rcases P.R.mem_or_inv_mem x0 with h | h
    · exact ⟨x0, h_loc_23926, (hR k F P x0).1 h⟩
    · refine ⟨x0⁻¹, fun c hc => ?_, (hR k F P _).1 h⟩
      apply h_loc_23926 c⁻¹
      rw [map_inv₀, ← hc, inv_inv]
  obtain ⟨s, hsC, hCs⟩ := exists_integral_closure_generators hX hnc
  set c0 : ℤ := (((insert x s).sup fun y => (-(P.valuation_pow_degree_le_of_total_degree_le (a y))).toNat : ℕ) : ℤ) with h_arg_4609
  have hc0 : 0 ≤ c0 := Int.natCast_nonneg _
  have hgen : ∀ y ∈ insert x s, P.finrank_le_sum_local_contributions (-c0) (a y) := by
    intro y hy
    by_cases h0 : a y = 0
    · exact Or.inl h0
    · right
      have h1 := Finset.le_sup (f := fun y => (-(P.valuation_pow_degree_le_of_total_degree_le (a y))).toNat) hy
      have h2 : (-(P.valuation_pow_degree_le_of_total_degree_le (a y))) ≤ ((-(P.valuation_pow_degree_le_of_total_degree_le (a y))).toNat : ℤ) := Int.self_le_toNat _
      have h3 : (((-(P.valuation_pow_degree_le_of_total_degree_le (a y))).toNat : ℕ) : ℤ) ≤ c0 := by rw [h_arg_4609]; exact_mod_cast h1
      omega
  let T : Subalgebra k F :=
    { carrier := {g | P.finrank_le_sum_local_contributions 0 g ∧ P.finrank_le_sum_local_contributions (-c0) (a g)}
      mul_mem' := by
        rintro g h ⟨hg0, hg1⟩ ⟨log_height_linear_family, h_le_3732⟩
        refine ⟨by simpa using P.place_bound_const_mul hM hg0 log_height_linear_family, ?_⟩
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        refine hA k F P _ _ _ ?_ ?_
        · simpa using P.place_bound_const_mul hM hg0 h_le_3732
        · simpa using P.place_bound_const_mul hM log_height_linear_family hg1
      add_mem' := by
        rintro g h ⟨hg0, hg1⟩ ⟨log_height_linear_family, h_le_3732⟩
        exact ⟨hA k F P _ _ _ hg0 log_height_linear_family, by rw [map_add]; exact hA k F P _ _ _ hg1 h_le_3732⟩
      algebraMap_mem' := by
        intro c
        refine ⟨P.constant_regular_at_place hC c, ?_⟩
        show P.finrank_le_sum_local_contributions (-c0) (a (algebraMap k F c))
        rw [hab c]
        exact P.place_order_antitone (by omega) (P.constant_regular_at_place hC (b c)) }
  have hadj : Algebra.adjoin k (insert x (s : Set F)) ≤ T := by
    rw [Algebra.adjoin_le_iff]
    intro y hy
    refine ⟨?_, hgen y (by simpa using hy)⟩
    rcases hy with rfl | hy
    · exact hxP
    · exact (hI k F x y hnc).1 (hsC y hy) P hxP
  have h_le_3236 : ∀ g ∈ integralClosure (Algebra.adjoin k {x}) F, P.finrank_le_sum_local_contributions (-c0) (a g) :=
    fun g hg => (hadj (hCs g hg)).2
  refine ⟨c0, fun f hf => ?_⟩
  obtain ⟨g, hg, h, hh, log_height_linear_family, hhi, rfl⟩ :=
    exists_local_integral_representation hI hX hM hA hC hR hV P hnc hxP ((hR k F P f).2 hf)
  have hlo_102 : a (g * h⁻¹) = (a g - g * h⁻¹ * a h) * h⁻¹ := by
    have h1 : a (g * h⁻¹ * h) = a g := by rw [inv_mul_cancel_right₀ log_height_linear_family]
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
    have h2 : h * a (g * h⁻¹) = a g - g * h⁻¹ * a h := by linear_combination h1
    calc a (g * h⁻¹) = h⁻¹ * (h * a (g * h⁻¹)) := by rw [← mul_assoc, inv_mul_cancel₀ log_height_linear_family, one_mul]
      _ = (a g - g * h⁻¹ * a h) * h⁻¹ := by rw [h2, mul_comm]
  rw [hlo_102]
  have h_loc_4268 : P.finrank_le_sum_local_contributions 0 h⁻¹ := (hR k F P _).1 hhi
  simpa using P.place_bound_const_mul hM (P.local_bound_sub hM hA (h_le_3236 g hg) (by simpa using P.place_bound_const_mul hM hf (h_le_3236 h hh))) h_loc_4268

end w_arith.IntermediateFieldIndependence_2
