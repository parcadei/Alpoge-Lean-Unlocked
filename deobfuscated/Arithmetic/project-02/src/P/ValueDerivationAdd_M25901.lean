import P.ModelLiftingPrinciples_M30599

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance.SubmoduleAbsoluteValue

open w_arith.PolynomialLinearAlgebra_1 w_arith.PolynomialLinearAlgebra_1.Genus_1 w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility

private theorem finite_support_negative_coeff_mul {R : Type} [CommRing R] (p : ℕ → R) (y : R⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l).Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  have hc : y.coeff (-(l : ℤ)) ≠ 0 := left_ne_zero_of_mul hl
  have ho := HahnSeries.order_le_of_coeff_ne_zero hc
  simp only [Set.mem_Iic]
  omega

private theorem value_derivation_add {R : Type} [CommRing R] (p : ℕ → R) (y z : R⸨X⸩) :
    value_1 p (y + z) = value_1 p y + value_1 p z := by
  unfold value_1
  simp only [HahnSeries.coeff_add, add_mul]
  exact finsum_add_distrib (finite_support_negative_coeff_mul p y) (finite_support_negative_coeff_mul p z)

private theorem value_smul_of_weighted_homogeneous {R : Type} [CommRing R] (p : ℕ → R) (c : R) (y : R⸨X⸩) :
    value_1 p (c • y) = c * value_1 p y := by
  unfold value_1
  rw [mul_finsum' _ _ (finite_support_negative_coeff_mul p y)]
  simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]

private theorem sum_derivation_det_eq_zero {R : Type} [CommRing R] (p : ℕ → R) : value_1 p 0 = 0 := by
  simp [value_1]

private theorem order_and_leading_coeff_of_first_nonzero_1 {R : Type} [CommRing R] {z : R⸨X⸩} {n : ℤ}
    (h0 : ∀ m < n, z.coeff m = 0) (hn : z.coeff n ≠ 0) : z.order = n ∧ z.leadingCoeff = z.coeff n := by
  have hz : z ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hn
  have has_independent_restrictions : n ≤ z.order := by
    by_contra h
    have hlc : z.leadingCoeff ≠ 0 := HahnSeries.leadingCoeff_eq_zero.not.2 hz
    rw [HahnSeries.leadingCoeff_eq] at hlc
    exact hlc (h0 _ (lt_of_not_ge h))
  have heq : z.order = n := le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) has_independent_restrictions
  exact ⟨heq, by rw [HahnSeries.leadingCoeff_eq, heq]⟩

private def laurent_scalar_extension (F E : Type) [Field F] [Field E] [Algebra F E] : F⸨X⸩ →+* E⸨X⸩ where
  toFun y := y.map (algebraMap F E)
  map_one' := by ext n; simp [HahnSeries.coeff_one, apply_ite]
  map_mul' x y := HahnSeries.map_mul (algebraMap F E).toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private theorem coeff_laurent_scalar_extension {F E : Type} [Field F] [Field E] [Algebra F E] (y : F⸨X⸩) (n : ℤ) :
    (laurent_scalar_extension F E y).coeff n = algebraMap F E (y.coeff n) := rfl

private theorem algebra_map_eq_single_zero {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    algebraMap F E⸨X⸩ a = HahnSeries.single 0 (algebraMap F E a) := by
  rw [HahnSeries.algebraMap_apply']
  simp [PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]

private theorem laurent_scalar_extension_algebra_map {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    laurent_scalar_extension F E (algebraMap F F⸨X⸩ a) = algebraMap F E⸨X⸩ a := by
  ext n
  rw [coeff_laurent_scalar_extension, Genus_1.algebra_map_eq_single_zero_3, algebra_map_eq_single_zero]
  by_cases h : n = 0 <;> simp [h]

private theorem laurent_algebra_map_tower {F E : Type} [Field F] [Field E] [Algebra F E] (a : F) :
    algebraMap F E⸨X⸩ a = algebraMap E E⸨X⸩ (algebraMap F E a) := by
  rw [algebra_map_eq_single_zero, Genus_1.algebra_map_eq_single_zero_3]

theorem gap_basis_unit_multiplier_bound (finite_condition_of_radial_contraction : ArithmeticProductHypotheses) (finite_valuation_data : ResidueMetricCompatibility) {F E : Type} [Field F] [Field E]
    [Algebra F E] {g n : ℕ} {A : Subalgebra F F⸨X⸩} (χ : Fin n → A →ₐ[F] F) (C : FixedPairDecomposition F g)
    (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (hC : C.theta_value_entry_nonvanishing) (hΦ : has_unit_multiplier 1 Φ) (hCA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring)
    (p : Fin n → ℕ → F) (hp : ∀ i, DifferentialGenericPoint C (p i)) (h_loc_8434 : ∀ i (a : A), χ i a = value_1 (p i) (Φ a))
    (D : CyclicInvariantDivisor E g n) (Ψ : E⸨X⸩ ≃ₐ[E] E⸨X⸩) (μ : E) (v : AbsoluteValue E ℝ) (hD : D.theta_value_entry_nonvanishing)
    (hiso : ((⟨C, p⟩ : CyclicInvariantDivisor F g n).map (algebraMap F E)).OrderedFamilyIso D 1 Ψ) (hμ : μ ≠ 0)
    (hb : ∀ j ∈ Set.Icc (2 * g) (4 * g), (∀ w : ℕ, v (μ ^ w * D.c j w) ≤ 1) ∧ ∀ i, v (μ ^ j * D.val i j) ≤ 1) :
    ∃ ι : A →ₐ[F] E⸨X⸩, laurent_embedding_bound_1 g χ v ι μ := by
  have hS := finite_condition_of_radial_contraction.cells.specializes_to_endomorphism_polynomial
  have hΨ : (C.map (algebraMap F E)).OrderedFamilyIso D.toFixedPairDecomposition 1 Ψ := hiso.1
  set h_loc_11113 : Eˣ := Units.mk0 μ hμ with h_ne_zero_69
  have h_loc_15809 : ∀ n : ℤ, ((h_loc_11113 ^ n : Eˣ) : E) = μ ^ n := fun n => by
    rw [Units.val_zpow_eq_zpow_val, h_ne_zero_69, Units.val_mk0]
  obtain ⟨σ, hσ, h_cont_80⟩ := ((hS.submodule_eq_2 E).2 h_loc_11113).1
  let ρ : A →+* E⸨X⸩ := (laurent_scalar_extension F E).comp (Φ.toRingHom.comp A.val.toRingHom)
  let ι : A →ₐ[F] E⸨X⸩ :=
    { toRingHom := (σ.toRingHom.comp Ψ.toRingHom).comp ρ
      commutes' := fun a => by
        change σ (Ψ (laurent_scalar_extension F E (Φ (algebraMap F F⸨X⸩ a)))) = _
        rw [AlgEquiv.commutes, laurent_scalar_extension_algebra_map, laurent_algebra_map_tower,
          AlgEquiv.commutes, AlgEquiv.commutes] }
  have hι : ∀ a : A, ι a = σ (Ψ (ρ a)) := fun _ => rfl
  have h_loc_22504 := ((hS.core_identity_2 F g C hC).2.2.2.2.2.1 E (algebraMap F E)).1
  have h_loc_19534 : ∀ i, DifferentialGenericPoint (C.map (algebraMap F E)) (algebraMap F E ∘ p i) := fun i =>
    ((finite_valuation_data F g C hC).2 (p i) (hp i)).2.2.2.2.1 E (algebraMap F E) |>.1
  have h_loc_2656 : ∀ i (a : A), algebraMap F E (χ i a) = value_1 (algebraMap F E ∘ p i) (ρ a) := fun i a => by
    rw [h_loc_8434]
    exact (((finite_valuation_data F g C hC).2 (p i) (hp i)).2.2.2.2.1 E (algebraMap F E)).2 (Φ a) |>.symm
  have h_loc_22623 : ∀ y ∈ Submodule.span E (Set.range ρ), ∃ c : A →₀ E, σ (Ψ y) = (c.sum fun a e => e • ι a) ∧
      ∀ i, (c.sum fun a e => e * algebraMap F E (χ i a)) = value_1 (algebraMap F E ∘ p i) y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, rfl⟩ := hz
      refine ⟨Finsupp.single a 1, ?_, fun i => ?_⟩
      · rw [Finsupp.sum_single_index (by simp), one_smul, hι]
      · rw [Finsupp.sum_single_index (by simp), one_mul, h_loc_2656]
    | zero =>
      refine ⟨0, by simp, fun i => ?_⟩
      rw [Finsupp.sum_zero_index, sum_derivation_det_eq_zero]
    | add z z' _ _ hz hz' =>
      obtain ⟨c, hc, hci⟩ := hz
      obtain ⟨c', hc', h_loc_18304⟩ := hz'
      refine ⟨c + c', ?_, fun i => ?_⟩
      · rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_smul _ _ _), map_add, map_add,
          hc, hc']
      · rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_mul _ _ _), value_derivation_add, hci, h_loc_18304]
    | smul e z _ hz =>
      obtain ⟨c, hc, hci⟩ := hz
      refine ⟨e • c, ?_, fun i => ?_⟩
      · rw [Finsupp.sum_smul_index (fun _ => by simp), Genus_1.series_equiv_map_smul, Genus_1.series_equiv_map_smul, hc,
          Finsupp.smul_sum]
        simp only [mul_smul]
      · rw [Finsupp.sum_smul_index (fun _ => by simp), value_smul_of_weighted_homogeneous, ← hci, Finsupp.mul_sum]
        simp only [mul_assoc]
  refine ⟨ι, hμ, ?_, ?_⟩
  · intro f
    by_cases hf : f.1 = 0
    · have : f = 0 := Subtype.ext hf
      subst this
      simp
    set n := f.1.order
    have hlc : f.1.coeff n ≠ 0 := by
      have := HahnSeries.leadingCoeff_eq_zero.not.2 hf
      rwa [HahnSeries.leadingCoeff_eq] at this
    have h0 : ∀ m < n, f.1.coeff m = 0 := fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm
    obtain ⟨h1, h_loc_17953⟩ := hΦ n f.1 h0
    have h2 : ∀ m < n, (laurent_scalar_extension F E (Φ f.1)).coeff m = 0 := fun m hm => by
      rw [coeff_laurent_scalar_extension, h1 m hm, map_zero]
    obtain ⟨h3, h_loc_12458⟩ := hΨ.1 n _ h2
    obtain ⟨h4, h_le_2643⟩ := hσ n _ h3
    have com_102 : (ι f).coeff n = μ ^ n * algebraMap F E (f.1.coeff n) := by
      rw [hι]
      change (σ (Ψ (laurent_scalar_extension F E (Φ f.1)))).coeff n = _
      rw [h_le_2643, h_loc_12458, coeff_laurent_scalar_extension, h_loc_17953, h_loc_15809]
      simp
    have eva_108 : (ι f).coeff n ≠ 0 := by
      rw [com_102]
      exact mul_ne_zero (zpow_ne_zero _ hμ) ((map_ne_zero _).2 hlc)
    obtain ⟨ho, hl⟩ := order_and_leading_coeff_of_first_nonzero_1 (fun m hm => by rw [hι]; exact h4 m hm) eva_108
    refine ⟨ho, ?_⟩
    rw [hl, com_102, HahnSeries.leadingCoeff_eq]
  · intro k hk
    have h_monic_17 : laurent_series_condition k (D.f k) := (hS.core_identity_2 E g D.toFixedPairDecomposition hD.1).2.1 k hk.1
    have hmem : D.f k ∈ D.ring := Algebra.subset_adjoin ⟨k, rfl⟩
    rw [← hΨ.2] at hmem
    obtain ⟨y, hy, hyk⟩ := Subalgebra.mem_map.1 hmem
    have hG : Set.range (fun j => (C.f j).map (algebraMap F E)) ⊆ Set.range ρ := by
      rintro _ ⟨j, rfl⟩
      have h_mem_803 : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩
      rw [← hCA] at h_mem_803
      obtain ⟨a, ha, h_ne_28⟩ := Subalgebra.mem_map.1 h_mem_803
      refine ⟨⟨a, ha⟩, ?_⟩
      show laurent_scalar_extension F E (Φ a) = (C.f j).map (algebraMap F E)
      rw [← h_ne_28]
      rfl
    have h_loc_4497 := ((hS.core_identity_2 E g _ h_loc_22504).1 y).1 hy
    have h_lt_1033 : y ∈ Submodule.span E (Set.range ρ) := by
      rw [h_loc_4497]
      by_cases hfin : (Function.support fun l : ℕ =>
          y.coeff (-(l : ℤ)) • (C.map (algebraMap F E)).f l).Finite
      · rw [finsum_eq_sum _ hfin]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (hG ⟨l, rfl⟩))
      · rw [finsum_of_infinite_support hfin]
        exact Submodule.zero_mem _
    obtain ⟨c, hc, hci⟩ := h_loc_22623 y h_lt_1033
    have hcoeff : ∀ n : ℤ, (μ ^ k • σ (D.f k)).coeff n = μ ^ k * (μ ^ n * (D.f k).coeff n) := fun n => by
      rw [HahnSeries.coeff_smul, h_cont_80, h_loc_15809, smul_eq_mul]
    refine ⟨μ ^ k • c, μ ^ k • σ (D.f k), ?_, ?_⟩
    · have h_loc_4598 : σ (D.f k) = σ (Ψ y) := by rw [← show Ψ y = D.f k from hyk]
      rw [Finsupp.sum_smul_index (fun _ => by   simp), h_loc_4598, hc, Finsupp.smul_sum]
      simp only [mul_smul]
    have hei_109 : ∀ m < -(k : ℤ), (μ ^ k • σ (D.f k)).coeff m = 0 := fun m hm => by
      rw [hcoeff, h_monic_17.2 m hm, mul_zero, mul_zero]
    have bounded_field_representation_one : (μ ^ k • σ (D.f k)).coeff (-(k : ℤ)) = 1 := by
      rw [hcoeff, h_monic_17.1, mul_one, zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hμ)]
    obtain ⟨ho, hl⟩ := order_and_leading_coeff_of_first_nonzero_1 hei_109 (by rw [bounded_field_representation_one]; exact one_ne_zero)
    refine ⟨ho, by rw [hl, bounded_field_representation_one], fun m => ?_, fun i => ?_⟩
    · by_cases hm : m < -(k : ℤ)
      · rw [hei_109 m hm, map_zero]
        exact zero_le_one
      · obtain ⟨w, hw⟩ : ∃ w : ℕ, m = (w : ℤ) - k := ⟨(m + k).toNat, by omega⟩
        have heq : (μ ^ k • σ (D.f k)).coeff m = μ ^ w * D.c k w := by
          rw [hcoeff, ← mul_assoc, FixedPairDecomposition.c, ← hw, ← zpow_natCast μ k, ← zpow_add₀ hμ, ← zpow_natCast μ w]
          congr 2
          omega
        rw [heq]
        exact (hb k hk).1 w
    · have com_102 : value_1 (algebraMap F E ∘ p i) y = D.val i k := by
        rw [((finite_valuation_data E g _ h_loc_22504).2 _ (h_loc_19534 i)).2.2.2.2.2 D.toFixedPairDecomposition 1 Ψ hD.1 hΨ |>.2 (D.val i) (hD.2 i)
          (hiso.2 i) y hy, show Ψ y = D.f k from hyk]
        exact ((finite_valuation_data E g D.toFixedPairDecomposition hD.1).2 (D.val i) (hD.2 i)).2.1 k
      rw [Finsupp.sum_smul_index (fun _ => by simp)]
      have hsum : (c.sum fun a e => μ ^ k * e * algebraMap F E (χ i a)) = μ ^ k * D.val i k := by
        rw [← com_102, ← hci, Finsupp.mul_sum]
        simp only [mul_assoc]
      rw [hsum]
      exact (hb k hk).2 i

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance.SubmoduleAbsoluteValue
