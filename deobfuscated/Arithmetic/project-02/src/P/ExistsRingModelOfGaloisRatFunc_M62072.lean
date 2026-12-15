import P.Closed_M25736

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.Scheme

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 SmoothCurve_1 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct


namespace global_height_condition_holds_2

theorem mem_nonunits_iff_1 {E : Type*} [Field E] (O : ValuationSubring E) (x : E) :
    x ∈ O.nonunits ↔ x = 0 ∨ x⁻¹ ∉ O := by
  have := O.inv_mem_nonunits_iff (x := x⁻¹)
  rwa [inv_inv, inv_eq_zero] at this

theorem inv_mem_of_not_mem_nonunits {E : Type*} [Field E] (O : ValuationSubring E) {x : E}
    (hx : x ∉ O.nonunits) : x⁻¹ ∈ O := by
  rw [mem_nonunits_iff_1] at hx
  simp only [not_or, not_not] at hx
  exact hx.2

theorem is_integral_div_pow_of_chart {A E : Type*} [CommRing A] [Field E] [Algebra A E] (O : ValuationSubring E)
    (hA : ∀ a : A, algebraMap A E a ∈ O) {z : E} (hz : IsIntegral A z) : z ∈ O := by
  let f : A →+* O := (algebraMap A E).codRestrict O.toSubring hA
  have hf : (algebraMap O E).comp f = algebraMap A E := by ext; rfl
  obtain ⟨p, hp, hpz⟩ := hz
  have : IsIntegral O z := ⟨p.map f, hp.map f, by rw [Polynomial.eval₂_map, hf]; exact hpz⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp this
  exact y.2

theorem span_powers_inter_inverse {R S : Type*} [CommRing R] [Field S] [Algebra R S] {x y : S}
    (hx : x ≠ 0) (M M' : ℕ) (hM' : 0 < M')
    (hp : y ∈ Submodule.span R ((x ^ ·) '' (Finset.range M : Set ℕ)))
    (hq : y ∈ Submodule.span R ((x⁻¹ ^ ·) '' (Finset.range M' : Set ℕ))) : IsIntegral R y := by
  set N : Submodule R S := Submodule.span R ((x ^ ·) '' (Finset.range (M + M') : Set ℕ))
  have key : ∀ j < M + M', y * x ^ j ∈ N := by
    intro j hj
    by_cases h_loc_12511 : j < M'
    · refine Submodule.span_induction (p := fun z _ => z * x ^ j ∈ N) ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨i, hi, rfl⟩
        simp only [Finset.coe_range, Set.mem_Iio] at hi
        rw [← pow_add]
        exact Submodule.subset_span ⟨i + j, by simp; omega, rfl⟩
      · simp
      · intro a b _ _ ha hb; rw [add_mul]; exact N.add_mem ha hb
      · intro r a _ ha; rw [smul_mul_assoc]; exact N.smul_mem r ha
    · refine Submodule.span_induction (p := fun z _ => z * x ^ j ∈ N) ?_ ?_ ?_ ?_ hq
      · rintro _ ⟨i, hi, rfl⟩
        simp only [Finset.coe_range, Set.mem_Iio] at hi
        have : x⁻¹ ^ i * x ^ j = x ^ (j - i) := by
          rw [pow_sub₀ _ hx (by omega), inv_pow, mul_comm]
        rw [this]
        exact Submodule.subset_span ⟨j - i, by simp; omega, rfl⟩
      · simp
      · intro a b _ _ ha hb; rw [add_mul]; exact N.add_mem ha hb
      · intro r a _ ha; rw [smul_mul_assoc]; exact N.smul_mem r ha
  have hN : ∀ n ∈ N, y • n ∈ N := by
    intro n hn
    refine Submodule.span_induction (p := fun z _ => y • z ∈ N) ?_ ?_ ?_ ?_ hn
    · rintro _ ⟨j, hj, rfl⟩
      simp only [Finset.coe_range, Set.mem_Iio] at hj
      rw [smul_eq_mul]; exact key j hj
    · simp
    · intro a b _ _ ha hb; rw [smul_add]; exact N.add_mem ha hb
    · intro r a _ ha; rw [smul_comm]; exact N.smul_mem r ha
  refine isIntegral_of_smul_mem_submodule N ?_ ?_ y hN
  · intro h
    have h1 : (1 : S) ∈ N := Submodule.subset_span ⟨0, by simp; omega, by simp⟩
    rw [h, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  · exact Submodule.fg_span ((Finset.range _).finite_toSet.image _)

theorem sum_smul_mem_1 {F E : Type*} [Field F] [Field E] [Algebra F E] (A : ValuationSubring F)
    [Algebra A E] [IsScalarTower A F E] (s : Finset ℕ) (a : ℕ → F) (g : ℕ → E) (S : Set E)
    (ha : ∀ i ∈ s, a i ∈ A) (hg : ∀ i ∈ s, g i ∈ S) :
    ∑ i ∈ s, a i • g i ∈ Submodule.span A S := by
  refine Submodule.sum_mem _ fun i hi => ?_
  have : a i • g i = (⟨a i, ha i hi⟩ : A) • g i := by
    rw [← algebraMap_smul F (⟨a i, ha i hi⟩ : A) (g i)]; rfl
  rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span (hg i hi))

theorem jacobian_minor_criterion_1 {F E : Type*} [Field F] [Field E] [Algebra F E] (A : ValuationSubring F)
    [Algebra A E] [IsScalarTower A F E] (O : ValuationSubring E)
    (hO : ∀ c : F, algebraMap F E c ∈ O ↔ c ∈ A) {x : E} (h_loc_13692 : x ∈ O) (hx0 : x ≠ 0)
    (halg : IsAlgebraic F x) :
    ∃ s t : E, IsIntegral A s ∧ IsIntegral A t ∧ s ∉ O.nonunits ∧ t = s * x := by
  have hlt : ∀ c : F, A.valuation c < 1 → O.valuation (algebraMap F E c) < 1 := by
    intro c hc
    rw [← ValuationSubring.mem_nonunits_iff, mem_nonunits_iff_1]
    rw [← ValuationSubring.mem_nonunits_iff, mem_nonunits_iff_1] at hc
    rcases hc with rfl | hc
    · simp
    · right; rw [← map_inv₀, hO]; exact hc
  have bounded_field_representation_one : ∀ c : F, A.valuation c = 1 → O.valuation (algebraMap F E c) = 1 := by
    intro c hc
    have h1 : c ∈ A := (A.valuation_le_one_iff c).mp hc.le
    have h2 : c ∉ A.nonunits := by
      rw [ValuationSubring.mem_nonunits_iff, hc]; exact lt_irrefl 1
    rw [mem_nonunits_iff_1] at h2
    simp only [not_or, not_not] at h2
    apply le_antisymm ((O.valuation_le_one_iff _).mpr ((hO c).mpr h1))
    have : algebraMap F E c ∉ O.nonunits := by
      rw [mem_nonunits_iff_1]; simp only [not_or, not_not]
      exact ⟨by simpa using h2.1, by rw [← map_inv₀, hO]; exact h2.2⟩
    rw [ValuationSubring.mem_nonunits_iff, not_lt] at this
    exact this
  obtain ⟨f, eq_zero_of_rat_mul_integral, hfx⟩ := halg
  set n := f.natDegree
  have hsum : ∑ i ∈ Finset.range (n + 1), f.coeff i • x ^ i = 0 := by
    rw [Polynomial.aeval_eq_sum_range] at hfx; exact hfx
  obtain ⟨k, hk, h_arg_5432⟩ := Finset.exists_max_image (Finset.range (n + 1))
    (fun i => A.valuation (f.coeff i)) ⟨n, by simp⟩
  have h_loc_24255 : f.coeff k ≠ 0 := by
    intro h
    have := h_arg_5432 n (by simp)
    simp only [h, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact eq_zero_of_rat_mul_integral (Polynomial.leadingCoeff_eq_zero.mp this)
  set d : ℕ → F := fun i => f.coeff i / f.coeff k with hd
  have h_le_4336 : ∀ i ∈ Finset.range (n + 1), A.valuation (d i) ≤ 1 := by
    intro i hi
    simp only [hd, map_div₀]
    exact div_le_one_of_le₀ (h_arg_5432 i hi) zero_le
  have hdk : d k = 1 := div_self h_loc_24255
  have h_loc_1273 : ∑ i ∈ Finset.range (n + 1), d i • x ^ i = 0 := by
    have : ∑ i ∈ Finset.range (n + 1), d i • x ^ i =
        (f.coeff k)⁻¹ • ∑ i ∈ Finset.range (n + 1), f.coeff i • x ^ i := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul]; congr 1; simp only [hd]; ring
    rw [this, hsum, smul_zero]
  set T := (Finset.range (n + 1)).filter (fun i => A.valuation (d i) = 1)
  have h_mem_1543 : k ∈ T := Finset.mem_filter.mpr ⟨hk, by rw [hdk, map_one]⟩
  set r := T.max' ⟨k, h_mem_1543⟩
  have h_mem_771 : r ∈ T := T.max'_mem _
  have hrn : r ≤ n := by
    have := (Finset.mem_filter.mp h_mem_771).1; simp only [Finset.mem_range] at this; omega
  have hdr : A.valuation (d r) = 1 := (Finset.mem_filter.mp h_mem_771).2
  have hgt : ∀ i ∈ Finset.range (n + 1), r < i → A.valuation (d i) < 1 := by
    intro i hi hri
    refine lt_of_le_of_ne (h_le_4336 i hi) fun h => ?_
    have := T.le_max' i (Finset.mem_filter.mpr ⟨hi, h⟩)
    omega
  have h_le_1245 : ∀ i ∈ Finset.range (n + 1), d i ∈ A := fun i hi =>
    (A.valuation_le_one_iff _).mp (h_le_4336 i hi)
  set u := ∑ j ∈ Finset.range (n + 1 - r), d (r + j) • x ^ j with hu
  have hsplit : ∑ i ∈ Finset.range r, d i • x ^ i + x ^ r * u = 0 := by
    rw [← h_loc_1273, ← Finset.sum_range_add_sum_Ico _ (by omega : r ≤ n + 1),
      Finset.sum_Ico_eq_sum_range, hu, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, pow_add]
  have hxr : x ^ r ≠ 0 := pow_ne_zero _ hx0
  have ten_101 : ∀ i ≤ r, x ^ r * x⁻¹ ^ (r - i) = x ^ i := by
    intro i hi
    have : x ^ r = x ^ i * x ^ (r - i) := by rw [← pow_add, Nat.add_sub_cancel' hi]
    rw [this, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx0, one_pow, mul_one]
  have hu' : u = ∑ i ∈ Finset.range r, (-d i) • x⁻¹ ^ (r - i) := by
    apply mul_left_cancel₀ hxr
    have : x ^ r * u = -∑ i ∈ Finset.range r, d i • x ^ i := by linear_combination hsplit
    rw [this, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_smul_comm, ten_101 i (by simp only [Finset.mem_range] at hi; omega), neg_smul]
  have hw1 : x * u = ∑ j ∈ Finset.range (n + 1 - r), d (r + j) • x ^ (j + 1) := by
    rw [hu, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, pow_succ']
  have exists_norm_reduction : x * u = ∑ i ∈ Finset.range r, (-d i) • x⁻¹ ^ (r - 1 - i) := by
    rw [hu', Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    have : r - i = (r - 1 - i) + 1 := by omega
    rw [mul_smul_comm, this, pow_succ, mul_comm x, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
  have h_loc_5435 : ∀ i ∈ Finset.range r, -d i ∈ A := fun i hi =>
    A.neg_mem _ (h_le_1245 i (by simp only [Finset.mem_range] at hi ⊢; omega))
  refine ⟨u, x * u, ?_, ?_, ?_, mul_comm _ _⟩
  · refine span_powers_inter_inverse hx0 (n + 1 - r) (r + 1) (by omega) ?_ ?_
    · exact sum_smul_mem_1 A _ _ _ _ (fun j hj => h_le_1245 _ (by
        simp only [Finset.mem_range] at hj ⊢; omega)) (fun j hj => ⟨j, hj, rfl⟩)
    · rw [hu']
      exact sum_smul_mem_1 A _ _ _ _ h_loc_5435 (fun i hi => ⟨r - i, by
        simp only [Finset.coe_range, Set.mem_Iio]; omega, rfl⟩)
  · refine span_powers_inter_inverse hx0 (n + 2 - r) (r + 1) (by omega) ?_ ?_
    · rw [hw1]
      exact sum_smul_mem_1 A _ _ _ _ (fun j hj => h_le_1245 _ (by
        simp only [Finset.mem_range] at hj ⊢; omega)) (fun j hj => ⟨j + 1, by
        simp only [Finset.coe_range, Set.mem_Iio]; simp only [Finset.mem_range] at hj; omega,
        rfl⟩)
    · rw [exists_norm_reduction]
      exact sum_smul_mem_1 A _ _ _ _ h_loc_5435 (fun i hi => ⟨r - 1 - i, by
        simp only [Finset.coe_range, Set.mem_Iio]; omega, rfl⟩)
  · rw [ValuationSubring.mem_nonunits_iff, not_lt]
    have hnr : n + 1 - r = (n - r) + 1 := by omega
    have h_mem_588 : O.valuation (∑ j ∈ Finset.range (n - r), d (r + (j + 1)) • x ^ (j + 1)) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun j hj => ?_
      simp only [Finset.mem_range] at hj
      rw [Algebra.smul_def, map_mul]
      calc O.valuation (algebraMap F E (d (r + (j + 1)))) * O.valuation (x ^ (j + 1))
          ≤ O.valuation (algebraMap F E (d (r + (j + 1)))) :=
            mul_le_of_le_one_right' ((O.valuation_le_one_iff _).mpr (O.pow_mem h_loc_13692 _))
        _ < 1 := hlt _ (hgt _ (by simp only [Finset.mem_range]; omega) (by omega))
    have h_loc_15793 : O.valuation (d (r + 0) • x ^ 0) = 1 := by
      rw [pow_zero, Algebra.smul_def, mul_one, add_zero]; exact bounded_field_representation_one _ hdr
    rw [hu, hnr, Finset.sum_range_succ',
      Valuation.map_add_eq_of_lt_right _ (h_mem_588.trans_eq h_loc_15793.symm), h_loc_15793]

theorem transfer {F E : Type*} [Field F] [Field E] [Algebra F E] [Algebra.IsAlgebraic F E]
    (A : ValuationSubring F) [Algebra A E] [IsScalarTower A F E] (O O' : ValuationSubring E)
    (hO : ∀ c : F, algebraMap F E c ∈ O ↔ c ∈ A) (h_loc_12522 : ∀ c : F, algebraMap F E c ∈ O' ↔ c ∈ A)
    (σ : E ≃ₐ[F] E) (hσ : ∀ b : E, IsIntegral A b → (b ∈ O'.nonunits ↔ σ b ∈ O.nonunits)) :
    ∀ y ∈ O', σ y ∈ O := by
  have h_loc_7295 : ∀ a : A, algebraMap A E a ∈ O := fun a => by
    rw [IsScalarTower.algebraMap_apply A F E, hO]; exact a.2
  intro y hy
  by_cases hy0 : y = 0
  · simp [hy0]
  obtain ⟨s, t, hs, ht, finite_family_of_valuation_bound, rfl⟩ := jacobian_minor_criterion_1 A O' h_loc_12522 hy hy0 (Algebra.IsAlgebraic.isAlgebraic y)
  have hs' : IsIntegral A (σ s) := hs.map (σ.toAlgHom.restrictScalars A)
  have ht' : IsIntegral A (σ (s * y)) := ht.map (σ.toAlgHom.restrictScalars A)
  have h_loc_7349 : σ s ∉ O.nonunits := (hσ s hs).not.mp finite_family_of_valuation_bound
  have hs0 : σ s ≠ 0 := fun h => h_loc_7349 (by rw [h, mem_nonunits_iff_1]; exact Or.inl rfl)
  have : σ y = σ (s * y) * (σ s)⁻¹ := by rw [map_mul]; field_simp
  rw [this]
  exact O.mul_mem _ _ (is_integral_div_pow_of_chart O h_loc_7295 ht') (inv_mem_of_not_mem_nonunits O h_loc_7349)

theorem conj {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [IsGalois F E] (finite_witnesses_for_derivation_defect_drop analytic_subfield_condition : ValuationSubring E)
    (h : ∀ c : F, algebraMap F E c ∈ finite_witnesses_for_derivation_defect_drop ↔ algebraMap F E c ∈ analytic_subfield_condition) :
    ∃ σ : E ≃ₐ[F] E, ∀ y, y ∈ analytic_subfield_condition ↔ σ y ∈ finite_witnesses_for_derivation_defect_drop := by
  let A : ValuationSubring F := finite_witnesses_for_derivation_defect_drop.comap (algebraMap F E)
  let _ : Algebra A E := ((algebraMap F E).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h1 : ∀ c : F, algebraMap F E c ∈ finite_witnesses_for_derivation_defect_drop ↔ c ∈ A := fun c => Iff.rfl
  have h2 : ∀ c : F, algebraMap F E c ∈ analytic_subfield_condition ↔ c ∈ A := fun c => (h c).symm.trans (h1 c)
  let B := integralClosure A E
  have : IsFractionRing B E := IsIntegralClosure.isFractionRing_of_finite_extension A F E B
  let G := B ≃ₐ[A] B
  have : Algebra.IsInvariant A B G := Algebra.isInvariant_of_isGalois' A F E B
  have : Finite G := Finite.of_equiv _ (galRestrict A F E B).toEquiv
  have hmem : ∀ (O : ValuationSubring E), (∀ c : F, algebraMap F E c ∈ O ↔ c ∈ A) →
      ∀ b : B, algebraMap B E b ∈ O := fun O hO b =>
    is_integral_div_pow_of_chart O (fun a => by rw [IsScalarTower.algebraMap_apply A F E, hO]; exact a.2) b.2
  let P : ∀ (O : ValuationSubring E), (∀ c : F, algebraMap F E c ∈ O ↔ c ∈ A) → Ideal B :=
    fun O hO => Ideal.comap ((algebraMap B E).codRestrict O.toSubring (hmem O hO))
      (IsLocalRing.maximalIdeal O)
  have hP : ∀ (O : ValuationSubring E) (hO : ∀ c : F, algebraMap F E c ∈ O ↔ c ∈ A) (b : B),
      b ∈ P O hO ↔ (b : E) ∈ O.nonunits := by
    intro O hO b
    simp only [P, Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff,
      ValuationSubring.mem_nonunits_iff]
    rfl
  have h_loc_6260 : ∀ O : ValuationSubring E, (∀ c : F, algebraMap F E c ∈ O ↔ c ∈ A) →
      ∀ c : F, (algebraMap F E c ∈ O.nonunits ↔ c = 0 ∨ c⁻¹ ∉ A) := by
    intro O hO c
    rw [mem_nonunits_iff_1, ← map_inv₀, hO, map_eq_zero]
  have h_loc_14332 : (P finite_witnesses_for_derivation_defect_drop h1).under A = (P analytic_subfield_condition h2).under A := by
    ext a
    simp only [Ideal.under, Ideal.mem_comap, hP]
    exact (h_loc_6260 finite_witnesses_for_derivation_defect_drop h1 a).trans (h_loc_6260 analytic_subfield_condition h2 a).symm
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A B G (P finite_witnesses_for_derivation_defect_drop h1) (P analytic_subfield_condition h2) h_loc_14332
  let σ : E ≃ₐ[F] E := (galRestrict A F E B).symm g⁻¹
  have h_loc_12568 : galRestrict A F E B σ = g⁻¹ := (galRestrict A F E B).apply_symm_apply _
  have hσ : ∀ b : E, IsIntegral A b → (b ∈ analytic_subfield_condition.nonunits ↔ σ b ∈ finite_witnesses_for_derivation_defect_drop.nonunits) := by
    intro b hb
    let b' : B := ⟨b, hb⟩
    have spe_100 : ((g⁻¹ • b' : B) : E) = σ b := by
      have := algebraMap_galRestrict_apply A σ b'
      rw [h_loc_12568] at this
      exact this
    rw [← spe_100, ← hP finite_witnesses_for_derivation_defect_drop h1, ← Ideal.mem_pointwise_smul_iff_inv_smul_mem, ← hg]
    exact (hP analytic_subfield_condition h2 b').symm
  refine ⟨σ, fun y => ⟨transfer A finite_witnesses_for_derivation_defect_drop analytic_subfield_condition h1 h2 σ hσ y, fun hy => ?_⟩⟩
  have hσ' : ∀ b : E, IsIntegral A b → (b ∈ finite_witnesses_for_derivation_defect_drop.nonunits ↔ σ.symm b ∈ analytic_subfield_condition.nonunits) := by
    intro b hb
    have := hσ (σ.symm b) (hb.map (σ.symm.toAlgHom.restrictScalars A))
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  have := transfer A analytic_subfield_condition finite_witnesses_for_derivation_defect_drop h2 h1 σ.symm hσ' (σ y) hy
  rwa [AlgEquiv.symm_apply_apply] at this

theorem mem_subfield_of_contains_generators {K : Type} [Field K] [Algebra base_field K] (K' : Subfield K)
    (hadj : adjoin base_field (K' : Set K) = ⊤) (S : Subfield K) (h1 : K' ≤ S)
    (h2 : ∀ a : base_field, algebraMap base_field K a ∈ S) (x : K) : x ∈ S := by
  have : adjoin base_field (K' : Set K) ≤ S.toIntermediateField h2 :=
    IntermediateField.adjoin_le_iff.mpr h1
  rw [hadj] at this
  exact this IntermediateField.mem_top

theorem minpoly_map_splits {K : Type} [Field K] [CharZero K] [Algebra base_field K] (a : base_field) :
    ((minpoly ℚ a).map (algebraMap ℚ K)).Splits := by
  have h : ((minpoly ℚ a).map (algebraMap ℚ base_field)).Splits := IsAlgClosed.splits _
  have := h.map (algebraMap base_field K)
  rwa [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at this

theorem algebra_map_mem_minpoly_root_set {K : Type} [Field K] [CharZero K] [Algebra base_field K] (K' : Subfield K)
    (a : base_field) :
    algebraMap base_field K a ∈ ((minpoly ℚ a).map (algebraMap ℚ K')).rootSet K := by
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  rw [Polynomial.mem_rootSet]
  refine ⟨Polynomial.map_ne_zero (minpoly.ne_zero hint), ?_⟩
  rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]

theorem galois_of_adjoin_eq_top (K : Type) [Field K] [CharZero K] [Algebra base_field K] (K' : Subfield K)
    (hadj : adjoin base_field (K' : Set K) = ⊤) : IsGalois K' K := by
  let t : base_field → IntermediateField K' K := fun a =>
    IntermediateField.adjoin K' (((minpoly ℚ a).map (algebraMap ℚ K')).rootSet K)
  have h_loc_18939 : ∀ a : base_field, (((minpoly ℚ a).map (algebraMap ℚ K')).map (algebraMap K' K)).Splits := by
    intro a
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    exact minpoly_map_splits a
  have hn : ∀ a, Normal K' (t a) := fun a => by
    have := IntermediateField.adjoin_rootSet_isSplittingField (h_loc_18939 a)
    exact Normal.of_isSplittingField ((minpoly ℚ a).map (algebraMap ℚ K'))
  have hN : Normal K' (⨆ a, t a : IntermediateField K' K) := IntermediateField.normal_iSup K' K t
  have htop : (⨆ a, t a : IntermediateField K' K) = ⊤ := by
    rw [eq_top_iff]; intro x _
    refine mem_subfield_of_contains_generators K' hadj (⨆ a, t a).toSubfield ?_ ?_ x
    · intro y hy
      exact (⨆ a, t a).algebraMap_mem ⟨y, hy⟩
    · intro a
      exact le_iSup t a (IntermediateField.subset_adjoin _ _ (algebra_map_mem_minpoly_root_set K' a))
  rw [htop] at hN
  have : Normal K' K := Normal.of_algEquiv IntermediateField.topEquiv
  have : Algebra.IsSeparable K' K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact IsGalois.mk

def intermediate_field_place_condition_4 (Q : IntermediateField ℚ base_field) : Prop := FiniteDimensional ℚ Q ∧ Normal ℚ Q

theorem exists_ring_model_of_galois_rat_func (a : base_field) : ∃ Q, intermediate_field_place_condition_4 Q ∧ a ∈ Q := by
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have hs : ((minpoly ℚ a).map (algebraMap ℚ base_field)).Splits := IsAlgClosed.splits _
  have := IntermediateField.adjoin_rootSet_isSplittingField hs
  refine ⟨IntermediateField.adjoin ℚ ((minpoly ℚ a).rootSet base_field),
    ⟨Polynomial.IsSplittingField.finiteDimensional _ (minpoly ℚ a),
    Normal.of_isSplittingField (minpoly ℚ a)⟩, IntermediateField.subset_adjoin _ _ ?_⟩
  rw [Polynomial.mem_rootSet]
  exact ⟨minpoly.ne_zero hint, minpoly.aeval ℚ a⟩

theorem norm_condition_sup {has_maximal_galois_displacement weighted_value_condition : IntermediateField ℚ base_field} (h1 : intermediate_field_place_condition_4 has_maximal_galois_displacement) (h2 : intermediate_field_place_condition_4 weighted_value_condition) :
    intermediate_field_place_condition_4 (has_maximal_galois_displacement ⊔ weighted_value_condition) := by
  obtain ⟨_, _⟩ := h1
  obtain ⟨_, _⟩ := h2
  exact ⟨inferInstance, inferInstance⟩

def exists_ball_differentiable_scaled_chart (v : AbsoluteValue base_field ℝ) (wed_100 : IsNonarchimedean v) : ValuationSubring base_field where
  carrier := {a | v a ≤ 1}
  mul_mem' {a b} ha hb := by
    show v (a * b) ≤ 1
    rw [map_mul]
    calc v a * v b ≤ 1 * 1 := mul_le_mul ha hb (v.nonneg b) zero_le_one
      _ = 1 := one_mul 1
  one_mem' := by simp
  add_mem' {a b} ha hb := (wed_100 a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha
  mem_or_inv_mem' a := by
    by_cases h : v a ≤ 1
    · exact Or.inl h
    · right
      show v a⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

theorem mem_place_ideal_iff (v : AbsoluteValue base_field ℝ) (wed_100 : IsNonarchimedean v) (a : base_field) :
    a ∈ exists_ball_differentiable_scaled_chart v wed_100 ↔ v a ≤ 1 := Iff.rfl

theorem lie_word_functional_of_index_bounds (K : Type) [Field K] [CharZero K] [Algebra base_field K] (K' : Subfield K)
    [IsGalois K' K] (v : AbsoluteValue base_field ℝ) (wed_100 : IsNonarchimedean v) (vanish_of_mul_vec_eq_zero : ValuationSubring K)
    (hV0 : ∀ a : base_field, algebraMap base_field K a ∈ K' → (algebraMap base_field K a ∈ vanish_of_mul_vec_eq_zero ↔ v a ≤ 1))
    (Q : IntermediateField ℚ base_field) (hQ : intermediate_field_place_condition_4 Q) :
    ∃ ρ : K ≃ₐ[K'] K, ∀ a ∈ Q, (v a ≤ 1 ↔ ρ (algebraMap base_field K a) ∈ vanish_of_mul_vec_eq_zero) := by
  obtain ⟨_, _⟩ := hQ
  let h_loc_24988 : base_field →ₐ[ℚ] K := IsScalarTower.toAlgHom ℚ base_field K
  let E : IntermediateField ℚ K := Q.map h_loc_24988
  let eqv : Q ≃ₐ[ℚ] E := Q.equivMap h_loc_24988
  have : FiniteDimensional ℚ E := LinearEquiv.finiteDimensional eqv.toLinearEquiv
  have : Normal ℚ E := Normal.of_algEquiv eqv
  let res : (K ≃ₐ[K'] K) →* (E ≃ₐ[ℚ] E) :=
    (AlgEquiv.restrictNormalHom E).comp (AlgEquiv.restrictScalarsHom ℚ)
  have hres : ∀ ρ (y : E), ((res ρ y : E) : K) = ρ y := fun ρ y =>
    AlgEquiv.restrictNormal_commutes (ρ.restrictScalars ℚ) E y
  let H := res.range
  let constraint_indicator_product : IntermediateField ℚ E := IntermediateField.fixedField H
  have dimension_eq : ∀ x : constraint_indicator_product, ((x : E) : K) ∈ K' := by
    intro x
    have hfix : ∀ ρ : K ≃ₐ[K'] K, ρ ((x : E) : K) = ((x : E) : K) := by
      intro ρ
      rw [← hres]
      congr 1
      exact (IntermediateField.mem_fixedField_iff H _).mp x.2 (res ρ) ⟨ρ, rfl⟩
    have := (InfiniteGalois.mem_bot_iff_fixed ((x : E) : K)).mpr hfix
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp this
    rw [← hy]; exact y.2
  have : Algebra.IsSeparable ℚ E := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : IsGalois ℚ E := IsGalois.mk
  have : IsGalois constraint_indicator_product E := IsGalois.tower_top_of_isGalois ℚ constraint_indicator_product E
  have : FiniteDimensional constraint_indicator_product E := Module.Finite.right ℚ constraint_indicator_product E
  let complex_auxiliary_function_1 : E →+* base_field := Q.val.toRingHom.comp eqv.symm.toRingEquiv.toRingHom
  have h_loc_117 : ∀ y : E, algebraMap base_field K (complex_auxiliary_function_1 y) = y := by
    intro y
    obtain ⟨z, rfl⟩ := eqv.surjective y
    have h1 : complex_auxiliary_function_1 (eqv z) = (z : base_field) := by
      show ((eqv.symm (eqv z) : Q) : base_field) = z
      rw [AlgEquiv.symm_apply_apply]
    rw [h1]; rfl
  let finite_witnesses_for_derivation_defect_drop : ValuationSubring E := vanish_of_mul_vec_eq_zero.comap (algebraMap E K)
  let analytic_subfield_condition : ValuationSubring E := (exists_ball_differentiable_scaled_chart v wed_100).comap complex_auxiliary_function_1
  have hconj : ∀ c : constraint_indicator_product, algebraMap constraint_indicator_product E c ∈ finite_witnesses_for_derivation_defect_drop ↔ algebraMap constraint_indicator_product E c ∈ analytic_subfield_condition := by
    intro c
    show ((c : E) : K) ∈ vanish_of_mul_vec_eq_zero ↔ complex_auxiliary_function_1 c ∈ exists_ball_differentiable_scaled_chart v wed_100
    rw [mem_place_ideal_iff, ← hV0 _ (by rw [h_loc_117]; exact dimension_eq c), h_loc_117]
  obtain ⟨τ, hτ⟩ := conj finite_witnesses_for_derivation_defect_drop analytic_subfield_condition hconj
  let τ' := (IntermediateField.fixingSubgroupEquiv constraint_indicator_product).symm τ
  have hτ' : ∀ y, (τ'.1 y) = τ y := fun y => by
    have : IntermediateField.fixingSubgroupEquiv constraint_indicator_product τ' = τ := MulEquiv.apply_symm_apply _ _
    rw [← this]; rfl
  have hH : τ'.1 ∈ H := (IntermediateField.fixingSubgroup_fixedField H).le τ'.2
  obtain ⟨ρ, hρ⟩ := hH
  refine ⟨ρ, fun a ha => ?_⟩
  let y : E := ⟨algebraMap base_field K a, ⟨a, ha, rfl⟩⟩
  have hy : complex_auxiliary_function_1 y = a := (algebraMap base_field K).injective (by rw [h_loc_117])
  have h2 : y ∈ analytic_subfield_condition ↔ v a ≤ 1 := by
    show complex_auxiliary_function_1 y ∈ exists_ball_differentiable_scaled_chart v wed_100 ↔ _
    rw [hy, mem_place_ideal_iff]
  have h3 : ρ (algebraMap base_field K a) = ((τ y : E) : K) := by
    rw [← hτ', ← hρ, hres]
  rw [← h2, hτ y, h3]
  rfl

theorem mem_of_mem_nonunits {E : Type*} [Field E] (O : ValuationSubring E) {x : E}
    (h : x ∈ O.nonunits) : x ∈ O :=
  (O.valuation_le_one_iff x).mp ((O.mem_nonunits_iff.mp h).le)

theorem add_mem_nonunits {E : Type*} [Field E] (O : ValuationSubring E) {x y : E}
    (hx : x ∈ O.nonunits) (hy : y ∈ O.nonunits) : x + y ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at *
  exact O.valuation.map_add_lt hx hy

theorem mul_mem_nonunits_1 {E : Type*} [Field E] (O : ValuationSubring E) {u x : E}
    (hu : u ∈ O) (hx : x ∈ O.nonunits) : u * x ∈ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff] at *
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff u).mpr hu)) hx

theorem zero_mem_nonunits_1 {E : Type*} [Field E] (O : ValuationSubring E) : (0 : E) ∈ O.nonunits := by
  rw [mem_nonunits_iff_1]; exact Or.inl rfl

theorem one_not_mem_nonunits_1 {E : Type*} [Field E] (O : ValuationSubring E) : (1 : E) ∉ O.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff, map_one]; exact lt_irrefl 1

theorem exists_valuation_subring_separating {K : Type*} [Field K] (U : Subring K) (N : Set K) (h_loc_17169 : ∀ x ∈ N, x ∈ U)
    (h0 : (0 : K) ∈ N) (log_height_add_le_of_finrank_le : ∀ x ∈ N, ∀ y ∈ N, x + y ∈ N)
    (hmul : ∀ u ∈ U, ∀ x ∈ N, u * x ∈ N) (h1 : (1 : K) ∉ N) :
    ∃ V : ValuationSubring K, U ≤ V.toSubring ∧ ∀ x ∈ N, x ∈ V.nonunits := by
  let J : Ideal U :=
    { carrier := {x | (x : K) ∈ N}
      add_mem' := fun {a b} ha hb => log_height_add_le_of_finrank_le _ ha _ hb
      zero_mem' := h0
      smul_mem' := fun c x hx => hmul _ c.2 _ hx }
  have blo_104 : J ≠ ⊤ := fun h => h1 (by
    have : (1 : U) ∈ J := h ▸ Submodule.mem_top
    exact this)
  obtain ⟨V, hUV, hV⟩ := Ideal.image_subset_nonunits_valuationSubring J blo_104
  exact ⟨V, hUV, fun x hx => hV ⟨⟨x, h_loc_17169 x hx⟩, hx, rfl⟩⟩

theorem map_mem_valuation_subring_iff {F K : Type*} [Field F] [Field K] (φ : F →+* K) (W : ValuationSubring F)
    (V : ValuationSubring K) (h1 : ∀ w ∈ W, φ w ∈ V) (h2 : ∀ w ∈ W.nonunits, φ w ∈ V.nonunits)
    (f : F) : φ f ∈ V ↔ f ∈ W := by
  refine ⟨fun hf => ?_, h1 f⟩
  by_contra h_mem_1994
  have eq_zero_of_rat_mul_integral : f ≠ 0 := fun h => h_mem_1994 (h ▸ W.zero_mem)
  have : f⁻¹ ∈ W.nonunits := W.inv_mem_nonunits_iff.mpr (Or.inr h_mem_1994)
  have h3 := h2 _ this
  rw [map_inv₀, V.inv_mem_nonunits_iff] at h3
  rcases h3 with h3 | h3
  · exact eq_zero_of_rat_mul_integral ((map_eq_zero φ).mp h3)
  · exact h3 hf

theorem valuation_lt_one_of_nonunit_1 (v : AbsoluteValue base_field ℝ) (wed_100 : IsNonarchimedean v) {a : base_field}
    (h : a ∈ (exists_ball_differentiable_scaled_chart v wed_100).nonunits) : v a < 1 := by
  rw [mem_nonunits_iff_1, mem_place_ideal_iff] at h
  rcases h with rfl | h
  · simp
  · have ha : a ≠ 0 := fun h0 => h (by simp [h0])
    rw [map_inv₀, not_le] at h
    exact (one_lt_inv₀ (v.pos ha)).mp h

end global_height_condition_holds_2

theorem global_height_condition_holds_2 : global_height_condition := by
  intro K _ _ K' W v hadj wed_100 hW
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap base_field K).injective
  have : IsGalois K' K := global_height_condition_holds_2.galois_of_adjoin_eq_top K K' hadj
  obtain ⟨vanish_of_mul_vec_eq_zero, h_arg_9545, h_arg_178⟩ := global_height_condition_holds_2.exists_valuation_subring_separating (W.toSubring.map K'.subtype)
    (K'.subtype '' W.nonunits)
    (by rintro _ ⟨w, hw, rfl⟩; exact ⟨w, global_height_condition_holds_2.mem_of_mem_nonunits W hw, rfl⟩)
    ⟨0, global_height_condition_holds_2.zero_mem_nonunits_1 W, map_zero _⟩
    (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨a + b, global_height_condition_holds_2.add_mem_nonunits W ha hb, map_add _ _ _⟩)
    (by
      rintro _ ⟨u, hu, rfl⟩ _ ⟨b, hb, rfl⟩
      exact ⟨u * b, global_height_condition_holds_2.mul_mem_nonunits_1 W hu hb, map_mul _ _ _⟩)
    (by
      rintro ⟨w, hw, hw1⟩
      have : w = 1 := K'.subtype_injective (by rw [hw1, map_one])
      exact global_height_condition_holds_2.one_not_mem_nonunits_1 W (this ▸ hw))
  have h_loc_5782 : ∀ f : K', (f : K) ∈ vanish_of_mul_vec_eq_zero ↔ f ∈ W :=
    global_height_condition_holds_2.map_mem_valuation_subring_iff K'.subtype W vanish_of_mul_vec_eq_zero (fun w hw => h_arg_9545 ⟨w, hw, rfl⟩)
      (fun w hw => h_arg_178 _ ⟨w, hw, rfl⟩)
  have hV0 : ∀ a : base_field, algebraMap base_field K a ∈ K' → (algebraMap base_field K a ∈ vanish_of_mul_vec_eq_zero ↔ v a ≤ 1) :=
    fun a h => (h_loc_5782 ⟨_, h⟩).trans (hW a h)
  let Num_100 : IntermediateField ℚ base_field → (K ≃ₐ[K'] K) → Prop := fun Q ρ =>
    ∀ a ∈ Q, (v a ≤ 1 ↔ ρ (algebraMap base_field K a) ∈ vanish_of_mul_vec_eq_zero)
  let valued_derivation_condition_1 : (K → Prop) → K → Prop := fun P x =>
    ∃ Q, global_height_condition_holds_2.intermediate_field_place_condition_4 Q ∧ ∀ ρ, Num_100 Q ρ → P (ρ x)
  have two : ∀ (scaled_corrections_mem_valuation_subring BinaryPolynomial_1 finite_place_chordal_distance_properties : K → Prop) (x y z : K), valued_derivation_condition_1 scaled_corrections_mem_valuation_subring x → valued_derivation_condition_1 BinaryPolynomial_1 y →
      (∀ ρ : K ≃ₐ[K'] K, scaled_corrections_mem_valuation_subring (ρ x) → BinaryPolynomial_1 (ρ y) → finite_place_chordal_distance_properties (ρ z)) → valued_derivation_condition_1 finite_place_chordal_distance_properties z := by
    rintro scaled_corrections_mem_valuation_subring BinaryPolynomial_1 finite_place_chordal_distance_properties x y z ⟨has_maximal_galois_displacement, h_loc_3705, h1⟩ ⟨weighted_value_condition, h_le_3344, h2⟩ h
    exact ⟨has_maximal_galois_displacement ⊔ weighted_value_condition, global_height_condition_holds_2.norm_condition_sup h_loc_3705 h_le_3344, fun ρ hρ =>
      h ρ (h1 ρ fun a ha => hρ a (le_sup_left (a := has_maximal_galois_displacement) ha))
        (h2 ρ fun a ha => hρ a (le_sup_right (a := has_maximal_galois_displacement) ha))⟩
  have one : ∀ (P : K → Prop) (z : K), (∀ ρ : K ≃ₐ[K'] K, P (ρ z)) → valued_derivation_condition_1 P z := by
    intro P z h
    obtain ⟨Q, hQ, -⟩ := global_height_condition_holds_2.exists_ring_model_of_galois_rat_func 0
    exact ⟨Q, hQ, fun ρ _ => h ρ⟩
  let U : Subring K :=
    { carrier := {x | valued_derivation_condition_1 (· ∈ vanish_of_mul_vec_eq_zero) x}
      mul_mem' := fun {x y} hx hy => two _ _ _ x y (x * y) hx hy fun ρ h1 h2 => by
        rw [map_mul]; exact vanish_of_mul_vec_eq_zero.mul_mem _ _ h1 h2
      one_mem' := one _ _ fun ρ => by rw [map_one]; exact vanish_of_mul_vec_eq_zero.one_mem
      add_mem' := fun {x y} hx hy => two _ _ _ x y (x + y) hx hy fun ρ h1 h2 => by
        rw [map_add]; exact vanish_of_mul_vec_eq_zero.add_mem _ _ h1 h2
      zero_mem' := one _ _ fun ρ => by rw [map_zero]; exact vanish_of_mul_vec_eq_zero.zero_mem
      neg_mem' := fun {x} hx => two _ _ _ x x (-x) hx hx fun ρ h1 _ => by
        rw [map_neg]; exact vanish_of_mul_vec_eq_zero.neg_mem _ h1 }
  let N : Set K := {x | valued_derivation_condition_1 (· ∈ vanish_of_mul_vec_eq_zero.nonunits) x}
  obtain ⟨V, hUV, h_loc_19944⟩ := global_height_condition_holds_2.exists_valuation_subring_separating U N
    (fun x ⟨Q, hQ, h⟩ => ⟨Q, hQ, fun ρ hρ => global_height_condition_holds_2.mem_of_mem_nonunits vanish_of_mul_vec_eq_zero (h ρ hρ)⟩)
    (one _ _ fun ρ => by rw [map_zero]; exact global_height_condition_holds_2.zero_mem_nonunits_1 vanish_of_mul_vec_eq_zero)
    (fun x hx y hy => two _ _ _ x y (x + y) hx hy fun ρ h1 h2 => by
      rw [map_add]; exact global_height_condition_holds_2.add_mem_nonunits vanish_of_mul_vec_eq_zero h1 h2)
    (fun u hu x hx => two _ _ _ u x (u * x) hu hx fun ρ h1 h2 => by
      rw [map_mul]; exact global_height_condition_holds_2.mul_mem_nonunits_1 vanish_of_mul_vec_eq_zero h1 h2)
    (by
      rintro ⟨Q, hQ, h⟩
      obtain ⟨ρ, hρ⟩ := global_height_condition_holds_2.lie_word_functional_of_index_bounds K K' v wed_100 vanish_of_mul_vec_eq_zero hV0 Q hQ
      have := h ρ hρ
      rw [map_one] at this
      exact global_height_condition_holds_2.one_not_mem_nonunits_1 vanish_of_mul_vec_eq_zero this)
  have hWU : ∀ w ∈ W, ((w : K') : K) ∈ U := fun w hw => one _ _ fun ρ => by
    have : ρ (w : K) = w := ρ.commutes w
    rw [this]; exact h_arg_9545 ⟨w, hw, rfl⟩
  have h_loc_14161 : ∀ w ∈ W.nonunits, ((w : K') : K) ∈ N := fun w hw => one _ _ fun ρ => by
    have : ρ (w : K) = w := ρ.commutes w
    rw [this]; exact h_arg_178 _ ⟨w, hw, rfl⟩
  have h_loc_13073 : ∀ a : base_field, v a ≤ 1 → algebraMap base_field K a ∈ U := fun a ha => by
    obtain ⟨Q, hQ, h_loc_11852⟩ := global_height_condition_holds_2.exists_ring_model_of_galois_rat_func a
    exact ⟨Q, hQ, fun ρ hρ => (hρ a h_loc_11852).mp ha⟩
  have h_loc_25142 : ∀ a : base_field, v a < 1 → algebraMap base_field K a ∈ N := fun a ha => by
    obtain ⟨Q, hQ, h_loc_11852⟩ := global_height_condition_holds_2.exists_ring_model_of_galois_rat_func a
    refine ⟨Q, hQ, fun ρ hρ => ?_⟩
    show ρ (algebraMap base_field K a) ∈ vanish_of_mul_vec_eq_zero.nonunits
    by_cases ha0 : a = 0
    · rw [ha0, map_zero, map_zero]; exact global_height_condition_holds_2.zero_mem_nonunits_1 vanish_of_mul_vec_eq_zero
    rw [global_height_condition_holds_2.mem_nonunits_iff_1]
    right
    rw [← map_inv₀, ← map_inv₀]
    intro combine_arithmetic_bounds
    have h1 := (hρ a⁻¹ (Q.inv_mem h_loc_11852)).mpr combine_arithmetic_bounds
    rw [map_inv₀] at h1
    have h2 : 1 < (v a)⁻¹ := (one_lt_inv₀ (v.pos ha0)).mpr ha
    linarith
  refine ⟨V, fun a => ?_, fun f => ?_⟩
  · exact (global_height_condition_holds_2.map_mem_valuation_subring_iff (algebraMap base_field K) (global_height_condition_holds_2.exists_ball_differentiable_scaled_chart v wed_100) V
      (fun w hw => hUV (h_loc_13073 w hw))
      (fun w hw => h_loc_19944 _ (h_loc_25142 w (global_height_condition_holds_2.valuation_lt_one_of_nonunit_1 v wed_100 hw))) a).trans
      (global_height_condition_holds_2.mem_place_ideal_iff v wed_100 a)
  · exact global_height_condition_holds_2.map_mem_valuation_subring_iff K'.subtype W V (fun w hw => hUV (hWU w hw))
      (fun w hw => h_loc_19944 _ (h_loc_14161 w hw)) f

end w_arith.ValuedFieldExtensions_5.Scheme
