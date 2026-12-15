module
public import P.GrowthDualityHypotheses_M48503
public import P.ExistsCountableCompatibleExtension_M38419
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.growth_duality_local_valuation_bound
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem aeval_map_int_cast_1 {E K ι : Type} [CommRing E] [CommRing K] [Algebra E K] (v : ι → K)
    (p : MvPolynomial ι ℤ) : aeval v (MvPolynomial.map (algebraMap ℤ E) p) = aeval v p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, map_X, aeval_X]

theorem exists_padic_polynomial_transform {E Ω ι κ ν : Type} [Field E] [IsAlgClosed E] [Field Ω] [Algebra E Ω] [Finite ν]
    (W : ι → Ω) (x : ι → E) (hWx : is_specialization_over E W x) (a b : κ → MvPolynomial ι ℤ) (w : κ → Ω)
    (hb : ∀ j, aeval x (b j) ≠ 0) (hw : ∀ j, aeval W (b j) * w j = aeval W (a j)) (η : ν → Ω)
    (R : ν → Polynomial (MvPolynomial κ ℤ)) (hR : ∀ l, (R l).eval₂ (aeval w).toRingHom (η l) = 0)
    (hlead : ∀ l, aeval (fun j => aeval x (a j) / aeval x (b j)) (R l).leadingCoeff ≠ 0) :
    ∃ (A : Subalgebra E Ω) (φ : A →ₐ[E] E) (hW : ∀ i, W i ∈ A) (hw' : ∀ j, w j ∈ A) (hη : ∀ l, η l ∈ A),
      (∀ i, φ ⟨W i, hW i⟩ = x i) ∧ (∀ j, φ ⟨w j, hw' j⟩ = aeval x (a j) / aeval x (b j)) ∧
      ∀ l, (R l).eval₂ (aeval fun j => φ ⟨w j, hw' j⟩).toRingHom (φ ⟨η l, hη l⟩) = 0 := by
  classical
  let witt_period_evaluation : MvPolynomial ι E →ₐ[E] E := aeval x
  let witt_polynomial_eval : MvPolynomial ι E →ₐ[E] Ω := aeval W
  let P : Ideal (MvPolynomial ι E) := RingHom.ker witt_period_evaluation.toRingHom
  haveI : P.IsPrime := RingHom.ker_isPrime _
  have hxu : ∀ s : P.primeCompl, IsUnit (witt_period_evaluation s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 h)
  have h_le_4685 : ∀ s : P.primeCompl, IsUnit (witt_polynomial_eval s) := fun s => Ne.isUnit fun h => s.2 (RingHom.mem_ker.2 (hWx _ h))
  let Lp := Localization.AtPrime P
  let has_lift : Lp →ₐ[E] Ω := IsLocalization.liftAlgHom h_le_4685
  let lx : Lp →ₐ[E] E := IsLocalization.liftAlgHom hxu
  have h_le_8808 : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : Ω),
      has_lift (IsLocalization.mk' Lp t s) = v ↔ witt_polynomial_eval t = witt_polynomial_eval s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  have h_le_2154 : ∀ (t : MvPolynomial ι E) (s : P.primeCompl) (v : E),
      lx (IsLocalization.mk' Lp t s) = v ↔ witt_period_evaluation t = witt_period_evaluation s * v := fun t s v => IsLocalization.lift_mk'_spec _ _ _ _
  let arithmetic_compatibility_of_three_comparisons : Subalgebra E Ω := has_lift.range
  let rr : Lp →+* arithmetic_compatibility_of_three_comparisons := (has_lift.rangeRestrict : Lp →+* arithmetic_compatibility_of_three_comparisons)
  have h_loc_5812 : Function.Surjective rr := has_lift.rangeRestrict_surjective
  let h_loc_20124 : Lp →+* E := lx
  have exists_det_difference_representation : RingHom.ker rr ≤ RingHom.ker h_loc_20124 := by
    intro z hz
    rw [RingHom.mem_ker] at hz ⊢
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
    have h0 : has_lift (IsLocalization.mk' Lp t s) = 0 := by
      have := congrArg Subtype.val hz
      exact this
    rw [h_le_8808, mul_zero] at h0
    exact (h_le_2154 t s 0).2 (by rw [mul_zero]; exact hWx _ h0)
  let h_loc_19915 : arithmetic_compatibility_of_three_comparisons →+* E := rr.liftOfSurjective h_loc_5812 ⟨h_loc_20124, exists_det_difference_representation⟩
  have h_mem_219 : ∀ z, h_loc_19915 (rr z) = lx z := fun z => rr.liftOfSurjective_comp_apply h_loc_5812 ⟨h_loc_20124, exists_det_difference_representation⟩ z
  have hunit : ∀ z : arithmetic_compatibility_of_three_comparisons, h_loc_19915 z ≠ 0 → IsUnit z := by
    intro z hz
    obtain ⟨y, rfl⟩ := h_loc_5812 z
    obtain ⟨⟨t, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl y
    rw [h_mem_219] at hz
    have ht : t ∈ P.primeCompl := fun ht =>
      hz ((h_le_2154 t s 0).2 (by rw [mul_zero]; exact RingHom.mem_ker.1 ht))
    exact ((IsLocalization.AtPrime.isUnit_mk'_iff Lp P t s).2 ht).map rr
  have h_loc_6245 : ∀ p, (rr (algebraMap _ Lp p) : Ω) = witt_polynomial_eval p := fun p => IsLocalization.lift_eq _ _
  have h_loc_12496 : ∀ p, h_loc_19915 (rr (algebraMap _ Lp p)) = witt_period_evaluation p := fun p => (h_mem_219 _).trans (IsLocalization.lift_eq _ _)
  have h_le_4639 : ∀ j, MvPolynomial.map (algebraMap ℤ E) (b j) ∈ P.primeCompl := fun j h =>
    hb j (by rw [← aeval_map_int_cast_1 (E := E)]; exact RingHom.mem_ker.1 h)
  let h_loc_24325 : κ → arithmetic_compatibility_of_three_comparisons := fun j => rr (IsLocalization.mk' Lp (MvPolynomial.map (algebraMap ℤ E) (a j)) ⟨_, h_le_4639 j⟩)
  have h_loc_11357 : ∀ j, (h_loc_24325 j : Ω) = w j := fun j => by
    show has_lift _ = w j
    rw [h_le_8808]
    show aeval W (MvPolynomial.map (algebraMap ℤ E) (a j)) = aeval W (MvPolynomial.map (algebraMap ℤ E) (b j)) * w j
    rw [aeval_map_int_cast_1, aeval_map_int_cast_1]
    exact (hw j).symm
  have h_loc_6226 : ∀ j, h_loc_19915 (h_loc_24325 j) = aeval x (a j) / aeval x (b j) := fun j => by
    rw [h_mem_219, h_le_2154]
    have := hb j
    show aeval x (MvPolynomial.map (algebraMap ℤ E) (a j)) = aeval x (MvPolynomial.map (algebraMap ℤ E) (b j)) * _
    rw [aeval_map_int_cast_1, aeval_map_int_cast_1]
    field_simp
  let witt_subring : ι → arithmetic_compatibility_of_three_comparisons := fun i => rr (algebraMap (MvPolynomial ι E) Lp (X i))
  have analytic_compatibility_1 : ∀ i, (witt_subring i : Ω) = W i := fun i => (h_loc_6245 _).trans (by simp [witt_polynomial_eval])
  have h_loc_10883 : ∀ i, h_loc_19915 (witt_subring i) = x i := fun i => (h_loc_12496 _).trans (by simp [witt_period_evaluation])
  let ρ : MvPolynomial κ ℤ →+* arithmetic_compatibility_of_three_comparisons := (aeval h_loc_24325 : MvPolynomial κ ℤ →ₐ[ℤ] arithmetic_compatibility_of_three_comparisons).toRingHom
  have hρ : (algebraMap arithmetic_compatibility_of_three_comparisons Ω).comp ρ = (aeval w).toRingHom :=
    MvPolynomial.ringHom_ext (fun n => by simp [ρ]) (fun j => by simp [ρ, h_loc_11357])
  have h_loc_3382 : h_loc_19915.comp ρ = (aeval fun j => aeval x (a j) / aeval x (b j)).toRingHom :=
    MvPolynomial.ringHom_ext (fun n => by simp [ρ]) (fun j => by simp [ρ, h_loc_6226])
  have hint : ∀ l, IsIntegral arithmetic_compatibility_of_three_comparisons (η l) := by
    intro l
    have hu0 : h_loc_19915 (ρ (R l).leadingCoeff) ≠ 0 := by
      rw [← RingHom.comp_apply, h_loc_3382]; exact hlead l
    obtain ⟨u, hu⟩ := hunit _ hu0
    have eva_108 : ρ (R l).leadingCoeff ≠ 0 := fun h => hu0 (by rw [h, map_zero])
    have hlc : ((R l).map ρ).leadingCoeff = ρ (R l).leadingCoeff :=
      Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ρ eva_108
    refine ⟨Polynomial.C (↑u⁻¹ : arithmetic_compatibility_of_three_comparisons) * (R l).map ρ,
      Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [hlc, ← hu, Units.inv_mul]), ?_⟩
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_map, hρ, hR l, mul_zero]
  let S' : Subalgebra arithmetic_compatibility_of_three_comparisons Ω := Algebra.adjoin arithmetic_compatibility_of_three_comparisons (Set.range η)
  have hS' : ∀ y : S', IsIntegral arithmetic_compatibility_of_three_comparisons (y : Ω) := fun y =>
    (mem_integralClosure_iff arithmetic_compatibility_of_three_comparisons Ω).1 (Algebra.adjoin_le (Set.range_subset_iff.2 fun l =>
      (mem_integralClosure_iff arithmetic_compatibility_of_three_comparisons Ω).2 (hint l)) y.2)
  obtain ⟨ψ, hψ, -⟩ := Corollaries_1.LogCotangent_1.integral_specialization.exists_countable_compatible_extension (R := arithmetic_compatibility_of_three_comparisons) (S := S') (F := Ω) (L := E)
    (fun _ _ h => Subtype.ext h) S'.val 1 one_ne_zero (fun y => ⟨0, by simpa using hS' y⟩) h_loc_19915 (by simp)
  let A : Subalgebra E Ω := S'.restrictScalars E
  have hcomm : ∀ e : E, ψ (algebraMap arithmetic_compatibility_of_three_comparisons S' (algebraMap E arithmetic_compatibility_of_three_comparisons e)) = e := fun e => by
    rw [← RingHom.comp_apply, hψ]
    have : algebraMap E arithmetic_compatibility_of_three_comparisons e = rr (algebraMap _ Lp (C e)) := Subtype.ext (by rw [h_loc_6245]; simp [witt_polynomial_eval])
    rw [this, h_loc_12496]
    simp [witt_period_evaluation]
  let f : A →+* S' := RingHom.codRestrict (A.val : A →+* Ω) S' fun z => (Subalgebra.mem_restrictScalars E).1 z.2
  have hf : ∀ z : A, (f z : Ω) = z := fun z => rfl
  have h_loc_24499 : ∀ e : E, (ψ.comp f) (algebraMap E A e) = e := fun e => by
    have h : f (algebraMap E A e) = algebraMap arithmetic_compatibility_of_three_comparisons S' (algebraMap E arithmetic_compatibility_of_three_comparisons e) := Subtype.ext (by
      rw [hf, Subalgebra.coe_algebraMap, Subalgebra.coe_algebraMap]
      exact (IsScalarTower.algebraMap_apply E arithmetic_compatibility_of_three_comparisons Ω e))
    rw [RingHom.comp_apply, h]
    exact hcomm e
  obtain ⟨φ, hφψ⟩ : ∃ φ : A →ₐ[E] E, ∀ (v : Ω) (h : v ∈ A), φ ⟨v, h⟩ = ψ ⟨v, h⟩ :=
    ⟨{ toRingHom := ψ.comp f, commutes' := h_loc_24499 }, fun v h => rfl⟩
  have hRS : ∀ r : arithmetic_compatibility_of_three_comparisons, (r : Ω) ∈ A := fun r => (Subalgebra.mem_restrictScalars E).2 (S'.algebraMap_mem r)
  have h_le_6360 : ∀ i, W i ∈ A := fun i => by rw [← analytic_compatibility_1 i]; exact hRS _
  have h_lt_62 : ∀ j, w j ∈ A := fun j => by rw [← h_loc_11357 j]; exact hRS _
  have h_loc_9023 : ∀ l, η l ∈ A := fun l => (Subalgebra.mem_restrictScalars E).2 (Algebra.subset_adjoin ⟨l, rfl⟩)
  have com_102 : ∀ (v : Ω) (r : arithmetic_compatibility_of_three_comparisons), (r : Ω) = v → ∀ h : v ∈ A, φ ⟨v, h⟩ = h_loc_19915 r := by
    rintro v r rfl h
    have e : (⟨r, h⟩ : S') = algebraMap arithmetic_compatibility_of_three_comparisons S' r := Subtype.ext (Subalgebra.coe_algebraMap S' r).symm
    exact (hφψ _ h).trans ((congrArg ψ e).trans (RingHom.congr_fun hψ r))
  have hφw : (fun j => φ ⟨w j, h_lt_62 j⟩) = fun j => aeval x (a j) / aeval x (b j) :=
    funext fun j => by rw [com_102 (w j) (h_loc_24325 j) (h_loc_11357 j) (h_lt_62 j), h_loc_6226 j]
  refine ⟨A, φ, h_le_6360, h_lt_62, h_loc_9023, fun i => by rw [com_102 (W i) (witt_subring i) (analytic_compatibility_1 i) (h_le_6360 i), h_loc_10883 i],
    fun j => by rw [com_102 (w j) (h_loc_24325 j) (h_loc_11357 j) (h_lt_62 j), h_loc_6226 j], fun l => ?_⟩
  rw [hφw, hφψ]
  let ρ' : MvPolynomial κ ℤ →+* S' := (algebraMap arithmetic_compatibility_of_three_comparisons S').comp ρ
  have h_loc_15598 : ∀ p, (ρ' p : Ω) = aeval w p := fun p => by
    rw [RingHom.comp_apply, Subalgebra.coe_algebraMap]
    exact RingHom.congr_fun hρ p
  have h0 : (R l).eval₂ ρ' ⟨η l, h_loc_9023 l⟩ = 0 := by
    apply Subtype.ext
    have h1 := Polynomial.hom_eval₂ (R l) ρ' S'.val.toRingHom ⟨η l, h_loc_9023 l⟩
    have hc : S'.val.toRingHom.comp ρ' = (aeval w).toRingHom := RingHom.ext fun p => h_loc_15598 p
    rw [hc] at h1
    exact h1.trans (hR l)
  have h2 := Polynomial.hom_eval₂ (R l) ρ' ψ ⟨η l, h_loc_9023 l⟩
  have hc : ψ.comp ρ' = (aeval fun j => aeval x (a j) / aeval x (b j)).toRingHom :=
    RingHom.ext fun p => by
      have h3 := RingHom.congr_fun hψ (ρ p)
      have h4 := RingHom.congr_fun h_loc_3382 p
      rw [RingHom.comp_apply] at h3 h4
      rw [RingHom.comp_apply, ← h4, ← h3]
      rfl
  rw [h0, map_zero, hc] at h2
  exact h2.symm

private def paired_exponent {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) : κ ⊕ κ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (Sum.elim (fun j => m j) fun j => d - m j)

private theorem paired_exponent_inl {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) : paired_exponent d m (Sum.inl j) = m j :=
  rfl

private theorem paired_exponent_inr {κ : Type} [Fintype κ] (d : ℕ) (m : κ →₀ ℕ) (j : κ) :
    paired_exponent d m (Sum.inr j) = d - m j :=
  rfl

private theorem paired_exponent_injective {κ : Type} [Fintype κ] (d : ℕ) : Function.Injective (paired_exponent (κ := κ) d) :=
  fun m m' h => Finsupp.ext fun j => by simpa [paired_exponent_inl] using congrArg (fun s => s (Sum.inl j)) h

private def exists_homogeneous_substitution {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) : MvPolynomial (κ ⊕ κ) ℤ :=
  ∑ m ∈ f.support, monomial (paired_exponent d m) (f.coeff m)

private theorem coeff_paired_exponent {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) (m : κ →₀ ℕ) :
    (exists_homogeneous_substitution d f).coeff (paired_exponent d m) = f.coeff m := by
  classical
  simp only [exists_homogeneous_substitution, coeff_sum, coeff_monomial, (paired_exponent_injective d).eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.1 h).symm

private theorem support_homogeneous_substitution_subset_image {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) :
    ∀ s ∈ (exists_homogeneous_substitution d f).support, ∃ m ∈ f.support, paired_exponent d m = s := by
  classical
  intro s hs
  obtain ⟨m, hm, hs'⟩ := Finset.mem_biUnion.1 (support_sum hs)
  exact ⟨m, hm, (Finset.mem_singleton.1 (support_monomial_subset hs')).symm⟩

private theorem nat_abs_coeff_homogeneous_substitution_le {κ : Type} [Fintype κ] (d : ℕ) (f : MvPolynomial κ ℤ) :
    ∑ s ∈ (exists_homogeneous_substitution d f).support, ((exists_homogeneous_substitution d f).coeff s).natAbs ≤ ∑ m ∈ f.support, (f.coeff m).natAbs := by
  calc ∑ s ∈ (exists_homogeneous_substitution d f).support, ((exists_homogeneous_substitution d f).coeff s).natAbs
      ≤ ∑ s ∈ f.support.image (paired_exponent d), ((exists_homogeneous_substitution d f).coeff s).natAbs :=
        Finset.sum_le_sum_of_subset fun s hs => by
          obtain ⟨m, hm, rfl⟩ := support_homogeneous_substitution_subset_image d f s hs
          exact Finset.mem_image.2 ⟨m, hm, rfl⟩
    _ = ∑ m ∈ f.support, (f.coeff m).natAbs := by
        rw [Finset.sum_image fun m _ m' _ h => paired_exponent_injective d h]
        simp only [coeff_paired_exponent]

private theorem exponent_le_of_total_degree {κ : Type} [Fintype κ] {d : ℕ} {f : MvPolynomial κ ℤ} (hf : f.totalDegree ≤ d)
    {m : κ →₀ ℕ} (hm : m ∈ f.support) : ∑ j, m j ≤ d := by
  have h := (le_totalDegree hm).trans hf
  rwa [Finsupp.sum_fintype _ _ fun _ => rfl] at h

private theorem total_degree_homogeneous_substitution_le {κ : Type} [Fintype κ] {d : ℕ} {f : MvPolynomial κ ℤ} (hf : f.totalDegree ≤ d) :
    (exists_homogeneous_substitution d f).totalDegree ≤ d + Fintype.card κ * d := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => (totalDegree_monomial_le _ _).trans ?_)
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type]
  simp only [id, paired_exponent_inl, paired_exponent_inr]
  refine Nat.add_le_add (exponent_le_of_total_degree hf hm) ?_
  calc ∑ j, (d - m j) ≤ ∑ _j : κ, d := Finset.sum_le_sum fun j _ => Nat.sub_le _ _
    _ = Fintype.card κ * d := by simp

private theorem aeval_homogeneous_substitution_1 {κ F : Type} [Fintype κ] [CommRing F] {d : ℕ} {f : MvPolynomial κ ℤ}
    (hf : f.totalDegree ≤ d) (A B u : κ → F) (hAB : ∀ j, A j = B j * u j) :
    aeval (Sum.elim A B) (exists_homogeneous_substitution d f) = (∏ j, B j ^ d) * aeval u f := by
  conv_rhs => rw [f.as_sum]
  rw [exists_homogeneous_substitution, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have h_le_2117 : ∀ j, m j ≤ d := fun j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans (exponent_le_of_total_degree hf hm)
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type]
  simp only [paired_exponent_inl, paired_exponent_inr, Sum.elim_inl, Sum.elim_inr, hAB]
  have : (∏ j, (B j * u j) ^ m j) * ∏ j, B j ^ (d - m j) = (∏ j, B j ^ d) * ∏ j, u j ^ m j := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (h_le_2117 j)]
  rw [this]
  ring

theorem aeval_ne_zero_of_bounded_ratio_specialization {E Ω ι κ : Type} [Field E] [Field Ω] [Algebra E Ω] [Fintype κ] {G : ℕ → ℕ} (hG : Num_100 G)
    {M g' g'' : ℕ} (hM : G (g' + g'' + Fintype.card κ) ≤ M) (W : ι → Ω) (x : ι → E)
    (h_loc_3318 : ∀ h : MvPolynomial ι ℤ, Bounded_1 M h → aeval W h ≠ 0 → aeval x h ≠ 0) (a b : κ → MvPolynomial ι ℤ)
    (hab : ∀ j, Bounded_1 g' (a j) ∧ Bounded_1 g' (b j)) (w : κ → Ω) (hb : ∀ j, aeval W (b j) ≠ 0)
    (hw : ∀ j, aeval W (b j) * w j = aeval W (a j)) (f : MvPolynomial κ ℤ) (hf : Bounded_1 g'' f)
    (hfw : aeval w f ≠ 0) : aeval (fun j => aeval x (a j) / aeval x (b j)) f ≠ 0 := by
  classical
  set c := Fintype.card κ
  set B := g' + g'' + c
  have h1 : B ≤ (B + 2) ^ B := by
    rcases Nat.eq_zero_or_pos B with h | h
    · rw [h]; exact Nat.zero_le _
    · exact (Nat.le_add_right B 2).trans (Nat.le_self_pow (by omega) _)
  have ten_101 : (B + 2) ^ (B + 2) = (B + 2) ^ B * ((B + 2) * (B + 2)) := by rw [pow_add, sq]
  have h_le_2943 : (B + 2) ^ (B + 2) ≤ M := (hG.2 B).trans hM
  have key : (g'' + c * g'') + (g'' + c * g'') * g' ≤ M := by
    refine le_trans ?_ h_le_2943
    rw [ten_101]
    calc (g'' + c * g'') + (g'' + c * g'') * g' = g'' * ((1 + c) * (1 + g')) := by ring
      _ ≤ B * ((B + 2) * (B + 2)) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      _ ≤ (B + 2) ^ B * ((B + 2) * (B + 2)) := Nat.mul_le_mul h1 le_rfl
  have h_le_8841 : g' ≤ M := le_trans (by omega) (h1.trans ((Nat.pow_le_pow_right (by omega) (by omega)).trans h_le_2943))
  have hbx : ∀ j, aeval x (b j) ≠ 0 := fun j =>
    h_loc_3318 (b j) ((bombieri_lang_height_conjecture_holds_1 ι ι g' M (b j) (b j)).1 h_le_8841 (hab j).2) (hb j)
  have hF : Bounded_1 (g'' + c * g'') (exists_homogeneous_substitution g'' f) :=
    ⟨total_degree_homogeneous_substitution_le hf.1, (nat_abs_coeff_homogeneous_substitution_le g'' f).trans
      (hf.2.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)))⟩
  have hsum : ∀ n, Bounded_1 g' (Sum.elim a b n) := Sum.rec (fun j => (hab j).1) (fun j => (hab j).2)
  have hH := (bombieri_lang_height_conjecture_holds_1 (κ ⊕ κ) ι (g'' + c * g'') g' (exists_homogeneous_substitution g'' f) (exists_homogeneous_substitution g'' f)).2.2.2.2.2.2.2.2.2.2.2.1
    hF (Sum.elim a b) hsum
  have hcomp : ∀ {F : Type} [CommRing F] (v : ι → F), aeval v (aeval (Sum.elim a b) (exists_homogeneous_substitution g'' f)) =
      aeval (Sum.elim (fun j => aeval v (a j)) fun j => aeval v (b j)) (exists_homogeneous_substitution g'' f) := by
    intro F _ v
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have e : (fun n => aeval v (Sum.elim a b n)) = Sum.elim (fun j => aeval v (a j)) fun j => aeval v (b j) :=
      funext fun n => by cases n <;> rfl
    rw [e]
  have h_le_6042 : aeval W (aeval (Sum.elim a b) (exists_homogeneous_substitution g'' f)) ≠ 0 := by
    rw [hcomp, aeval_homogeneous_substitution_1 hf.1 _ _ w fun j => (hw j).symm]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hb j)) hfw
  have hxH := h_loc_3318 _ ((bombieri_lang_height_conjecture_holds_1 ι ι _ M (aeval (Sum.elim a b) (exists_homogeneous_substitution g'' f)) (aeval (Sum.elim a b) (exists_homogeneous_substitution g'' f))).1 key hH) h_le_6042
  rw [hcomp, aeval_homogeneous_substitution_1 hf.1 _ _ (fun j => aeval x (a j) / aeval x (b j)) fun j => by
    have := hbx j; field_simp] at hxH
  exact right_ne_zero_of_mul hxH

end Corollaries_1.LogCotangent_1.growth_duality_local_valuation_bound
