import P.ModelLiftingPrinciples_M30599

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance.NumberFieldHeightOne

open w_arith.PolynomialLinearAlgebra_1 w_arith.PolynomialLinearAlgebra_1.Genus_1 w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility

private theorem finite_support_negative_coeff_mul {R : Type} [CommRing R] (p : ℕ → R) (y : R⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * p l).Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset ?_
  intro l hl
  have h : y.coeff (-(l : ℤ)) ≠ 0 := fun h => hl (by simp [h])
  have := HahnSeries.order_le_of_coeff_ne_zero h
  simp only [Set.mem_Iic]
  omega

private theorem value_smul_of_weighted_homogeneous {R : Type} [CommRing R] (p : ℕ → R) (c : R) (y : R⸨X⸩) :
    value_1 p (c • y) = c * value_1 p y := by
  unfold value_1
  rw [mul_finsum' _ _ (finite_support_negative_coeff_mul p y)]
  congr 1
  ext l
  rw [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]

private theorem order_leading_coeff_map {R : Type} [CommRing R] {μ : Rˣ} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : has_unit_multiplier μ Φ)
    {y : R⸨X⸩} (hy : y ≠ 0) :
    (Φ y).order = y.order ∧ (Φ y).leadingCoeff = (μ ^ y.order : Rˣ) * y.leadingCoeff := by
  obtain ⟨hei_109, hlead⟩ := hΦ y.order y (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)
  have eva_108 : (Φ y).coeff y.order ≠ 0 := by
    rw [hlead]
    intro h
    exact hy (HahnSeries.coeff_order_eq_zero.1 ((Units.mul_right_eq_zero _).1 h))
  have h_loc_10489 : Φ y ≠ 0 := fun h => eva_108 (by rw [h, HahnSeries.coeff_zero])
  have h_loc_11950 : (Φ y).order = y.order := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero eva_108) ?_
    by_contra h
    exact h_loc_10489 (HahnSeries.coeff_order_eq_zero.1 (hei_109 _ (lt_of_not_ge h)))
  refine ⟨h_loc_11950, ?_⟩
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, h_loc_11950, hlead]

private theorem finite_place_le_one_iff_valuation_le_one_2 {F : Type} [Field F] [NumberField F] (w : NumberField.FinitePlace F)
    (a : F) : w a ≤ 1 ↔ (NumberField.FinitePlace.maximalIdeal w).valuation F a ≤ 1 := by
  rw [← NumberField.FinitePlace.norm_embedding_eq, NumberField.FinitePlace.norm_embedding', NNReal.coe_le_one,
    WithZeroMulInt.toNNReal_le_one_iff (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal _)]

private theorem iterated_algebra_map_eq_single {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (r : R) :
    algebraMap R S⸨X⸩ r = HahnSeries.single 0 (algebraMap R S r) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  simp [HahnSeries.C_apply]

private def laurent_series_base_change (R S : Type) [CommRing R] [CommRing S] [Algebra R S] : R⸨X⸩ →ₐ[R] S⸨X⸩ where
  toFun y := y.map (algebraMap R S)
  map_one' := HahnSeries.map_one (algebraMap R S).toMonoidWithZeroHom
  map_mul' _ _ := HahnSeries.map_mul (algebraMap R S).toNonUnitalRingHom
  map_zero' := HahnSeries.map_zero (algebraMap R S).toAddMonoidHom.toZeroHom
  map_add' _ _ := HahnSeries.map_add (algebraMap R S).toAddMonoidHom
  commutes' r := by
    ext n
    change algebraMap R S ((algebraMap R R⸨X⸩ r).coeff n) = (algebraMap R S⸨X⸩ r).coeff n
    rw [algebra_map_eq_single_zero_3, iterated_algebra_map_eq_single]
    by_cases h : n = 0 <;> simp [h]

private theorem laurent_base_change_injective_1 {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (h : Function.Injective (algebraMap R S)) : Function.Injective (laurent_series_base_change R S) := by
  intro y z hyz
  ext n
  apply h
  have := congrArg (fun s : S⸨X⸩ => s.coeff n) hyz
  exact this

theorem height_bound_of_pair_decomposition (finite_condition_of_radial_contraction : ArithmeticProductHypotheses) (finite_valuation_data : ResidueMetricCompatibility) {F : Type} [Field F]
    [NumberField F] {g n : ℕ} {A : Subalgebra F F⸨X⸩} (χ : Fin n → A →ₐ[F] F) (hg : 0 < g)
    (hA : laurent_genus_condition g A) (C : FixedPairDecomposition F g) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩) (hC : C.theta_value_entry_nonvanishing) (hΦ : has_unit_multiplier 1 Φ)
    (hCA : A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = C.ring) (p : Fin n → ℕ → F) (hp : ∀ i, DifferentialGenericPoint C (p i))
    (h_loc_8434 : ∀ i (a : A), χ i a = value_1 (p i) (Φ a)) (w : NumberField.FinitePlace F)
    (hw : sharp_mordell_character_bound g χ w.1) : cyclic_divisor_local_condition (⟨C, p⟩ : CyclicInvariantDivisor F g n) w := by
  have specializes_to_endomorphism_polynomial := finite_condition_of_radial_contraction.cells.specializes_to_endomorphism_polynomial
  obtain ⟨-, h_loc_11950, h_loc_11985⟩ := hA
  obtain ⟨ι, μ, O, B, ⟨hμ, h_arg_4068, h_monic_17⟩, hO, hB, hlo_136, h_arg_3270, h_mem_2021⟩ := hw
  have h_loc_14139 : O = ((NumberField.FinitePlace.maximalIdeal w).valuation F).integer := by
    ext a
    exact (hO a).trans (finite_place_le_one_iff_valuation_le_one_2 w a)
  have : IsDiscreteValuationRing O := h_loc_14139 ▸ inferInstance
  have : IsFractionRing O F := h_loc_14139 ▸ inferInstance
  have h_inj_60 : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h := (h_arg_4068 f).2
    rw [hf, HahnSeries.leadingCoeff_zero, Algebra.algebraMap_self, RingHom.id_apply] at h
    have h' := (mul_eq_zero.1 h.symm).resolve_left (zpow_ne_zero _ hμ)
    exact Subtype.ext (HahnSeries.leadingCoeff_eq_zero.1 h')
  have h_le_7896 : ∀ f ∈ ι.range, f.order ≤ 0 := by
    intro f hf
    obtain ⟨a, rfl⟩ := (AlgHom.mem_range ι).1 hf
    rw [(h_arg_4068 a).1]
    exact h_loc_11950 a.1 a.2
  have h_loc_13264 : {k : ℕ | ∀ f ∈ ι.range, f.order ≠ -k}.encard = g := by
    rw [← h_loc_11985]
    congr 1
    ext k
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h f hf
      have := h (ι ⟨f, hf⟩) (AlgHom.mem_range_self _ _)
      rwa [(h_arg_4068 _).1] at this
    · intro h f hf
      obtain ⟨a, rfl⟩ := (AlgHom.mem_range ι).1 hf
      rw [(h_arg_4068 a).1]
      exact h a.1 a.2
  obtain ⟨C', h_loc_10454, -, h_arg_222⟩ := (specializes_to_endomorphism_polynomial.polynomial_linear_independence F g ι.range).1 h_le_7896 h_loc_13264
  have hm1 : ∀ x y : ℝ, x ≤ 1 → 0 ≤ y → y ≤ 1 → x * y ≤ 1 := fun x y hx hy0 hy => by nlinarith
  have h_loc_21911 : ∀ (c : F) (y : A), ι (c • y) = c • ι y := fun c y => by
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, laurent_series_smul_eq_mul]
  have h_loc_21964 : ∀ (x : A) (n : ℤ), x ∈ B → w ((ι x).coeff n) ≤ 1 := fun x n hx => (hB x).1 hx n
  have h_loc_17476 : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C'.ring, laurent_series_condition j y ∧
      BoundedFiltration (algebraMap O F).range y := by
    intro j hj
    obtain ⟨f, hf, hfo, hfl, hfw⟩ := h_monic_17 j hj
    have hfR : f ∈ ι.range := by
      clear hfo hfl hfw
      induction hf using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, rfl⟩ := hy
        exact AlgHom.mem_range_self _ _
      | zero => exact Subalgebra.zero_mem _
      | add y z _ _ hy hz => exact Subalgebra.add_mem _ hy hz
      | smul c y _ hy => exact smul_mem_subalgebra _ c hy
    refine ⟨f, h_arg_222 ▸ hfR, ⟨?_, fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (hfo ▸ hn)⟩,
      fun n => ⟨⟨f.coeff n, (hO _).2 (hfw n)⟩, rfl⟩⟩
    rw [← hfo, ← HahnSeries.leadingCoeff_eq, hfl]
  have hint : ∀ x : A, ∃ a : F, a ≠ 0 ∧ w a ≤ 1 ∧ ∀ n, w ((a • ι x).coeff n) ≤ 1 := by
    intro x
    have hx : x ∈ Submodule.span F (B : Set A) := hlo_136 ▸ Submodule.mem_top
    induction hx using Submodule.span_induction with
    | mem y hy => exact ⟨1, one_ne_zero, by simp, fun n => by simpa using h_loc_21964 y n hy⟩
    | zero => exact ⟨1, one_ne_zero, by simp, fun n => by simp⟩
    | add y z _ _ hy hz =>
      obtain ⟨a, ha0, harnack_imaginary_part, ha⟩ := hy
      obtain ⟨c, hc0, hc1, hc⟩ := hz
      refine ⟨a * c, mul_ne_zero ha0 hc0, ?_, fun n => ?_⟩
      · rw [map_mul]
        exact hm1 _ _ harnack_imaginary_part (by positivity) hc1
      · have he : ((a * c) • ι (y + z)).coeff n = c * (a • ι y).coeff n + a * (c • ι z).coeff n := by
          simp only [map_add, HahnSeries.coeff_smul, HahnSeries.coeff_add, smul_eq_mul]
          ring
        rw [he]
        refine (NumberField.FinitePlace.add_le w _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
        · exact hm1 _ _ hc1 (by positivity) (ha n)
        · exact hm1 _ _ harnack_imaginary_part (by positivity) (hc n)
    | smul c y _ hy =>
      obtain ⟨a, ha0, harnack_imaginary_part, ha⟩ := hy
      by_cases hc : w c ≤ 1
      · refine ⟨a, ha0, harnack_imaginary_part, fun n => ?_⟩
        have he : (a • ι (c • y)).coeff n = c * (a • ι y).coeff n := by
          simp only [h_loc_21911, HahnSeries.coeff_smul, smul_eq_mul]
          ring
        rw [he, map_mul]
        exact hm1 _ _ hc (by positivity) (ha n)
      · have hc0 : c ≠ 0 := by
          rintro rfl
          simp at hc
        refine ⟨a * c⁻¹, mul_ne_zero ha0 (inv_ne_zero hc0), ?_, fun n => ?_⟩
        · rw [map_mul, map_inv₀]
          exact hm1 _ _ harnack_imaginary_part (by positivity) (inv_le_one_of_one_le₀ (le_of_not_ge hc))
        · have he : ((a * c⁻¹) • ι (c • y)).coeff n = (a • ι y).coeff n := by
            simp only [h_loc_21911, HahnSeries.coeff_smul, smul_eq_mul]
            field_simp
          rw [he]
          exact ha n
  have eval_weighted_homogeneous_smul_1 : ∀ h < 2 * g, ∃ a ≠ (0 : F), BoundedFiltration (algebraMap O F).range (a • C'.f h) := by
    intro h _
    have hmem : C'.f h ∈ ι.range := h_arg_222 ▸ Algebra.subset_adjoin ⟨h, rfl⟩
    obtain ⟨x, hx⟩ := (AlgHom.mem_range ι).1 hmem
    obtain ⟨a, ha0, -, ha⟩ := hint x
    exact ⟨a, ha0, fun n => ⟨⟨_, (hO _).2 (hx ▸ ha n)⟩, rfl⟩⟩
  obtain ⟨D, h_loc_17076, h_le_487, -⟩ := finite_condition_of_radial_contraction.cells.model O F g C' hg h_loc_10454 h_loc_17476 eval_weighted_homogeneous_smul_1
  have h_loc_1773 := (specializes_to_endomorphism_polynomial.core_identity_2 O g D h_loc_17076).2.2.2.2.2.1 F (algebraMap O F)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad := (specializes_to_endomorphism_polynomial.core_identity_2 F g (D.map (algebraMap O F)) h_loc_1773.1).1
  let φ₁ : B →ₐ[O] F⸨X⸩ :=
    { (ι : A →+* F⸨X⸩).comp (B.val : B →+* A) with
      commutes' := fun r => by
        change ι (algebraMap O A r) = algebraMap O F⸨X⸩ r
        rw [IsScalarTower.algebraMap_apply O F A, AlgHom.commutes, iterated_algebra_map_eq_single,
          iterated_algebra_map_eq_single]
        rfl }
  let T : Subalgebra O F⸨X⸩ := Algebra.adjoin O (Set.range (D.map (algebraMap O F)).f)
  have h_loc_6991 : ∀ (c : O) (s : F⸨X⸩), s ∈ T → (c : F) • s ∈ T := by
    intro c s hs
    have he : algebraMap F F⸨X⸩ (c : F) = algebraMap O F⸨X⸩ c := by
      rw [algebra_map_eq_single_zero_3, iterated_algebra_map_eq_single]
      rfl
    rw [laurent_series_smul_eq_mul, he]
    exact T.mul_mem (T.algebraMap_mem c) hs
  have hφ₂ : ((laurent_series_base_change O F).comp D.ring.val).range = T := by
    rw [AlgHom.range_comp, Subalgebra.range_val, FixedPairDecomposition.ring, AlgHom.map_adjoin, ← Set.range_comp]
    rfl
  have hφ₁ : φ₁.range = T := by
    apply le_antisymm
    · rintro _ ⟨b, rfl⟩
      change ι b.1 ∈ T
      have hz : ι b.1 ∈ (D.map (algebraMap O F)).ring := by
        rw [h_le_487, h_arg_222]
        exact AlgHom.mem_range_self ι b.1
      rw [(parabolic_lie_automorphism_exp_of_nilpotent_ad _).1 hz]
      refine finsum_induction (· ∈ T) T.zero_mem (fun _ _ => T.add_mem) (fun l => ?_)
      exact h_loc_6991 ⟨_, (hO _).2 ((hB b.1).1 b.2 _)⟩ _ (Algebra.subset_adjoin ⟨l, rfl⟩)
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨l, rfl⟩
      have hz : (D.map (algebraMap O F)).f l ∈ ι.range := by
        rw [← h_arg_222, ← h_le_487]
        exact Algebra.subset_adjoin ⟨l, rfl⟩
      obtain ⟨a, ha⟩ := (AlgHom.mem_range ι).1 hz
      have h_lt_297 : a ∈ B := by
        refine (hB a).2 (fun n => ?_)
        rw [ha]
        exact (hO _).1 ((D.f l).coeff n).2
      exact ⟨⟨a, h_lt_297⟩, ha⟩
  have h₁ : Function.Injective φ₁ := fun x y h => Subtype.ext (h_inj_60 h)
  have h₂ : Function.Injective ((laurent_series_base_change O F).comp D.ring.val) :=
    (laurent_base_change_injective_1 (IsFractionRing.injective O F)).comp Subtype.val_injective
  let e : B ≃ₐ[O] D.ring := (AlgEquiv.ofInjective φ₁ h₁).trans
    ((Subalgebra.equivOfEq _ _ (hφ₁.trans hφ₂.symm)).trans (AlgEquiv.ofInjective _ h₂).symm)
  have he : ∀ b : B, laurent_series_base_change O F (e b).1 = ι b.1 := by
    intro b
    have h := AlgEquiv.ofInjective_apply _ h₂ (e b)
    simp only [e, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply] at h
    exact h.symm
  have h_loc_5713 : Algebra.Smooth O D.ring := Algebra.Smooth.of_equiv e
  let κ : C.ring →ₐ[F] A :=
    AlgHom.codRestrict ((Φ.symm : F⸨X⸩ →ₐ[F] F⸨X⸩).comp C.ring.val) A (fun x => by
    have hx : (x : F⸨X⸩) ∈ A.map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) := by rw [hCA]; exact x.2
    obtain ⟨a, ha, hax⟩ := Subalgebra.mem_map.1 hx
    change Φ.symm x ∈ A
    rw [← hax]
    simpa using ha)
  have hκ : ∀ x : C.ring, Φ (κ x : F⸨X⸩) = x := fun x => by simp [κ]
  let μ' : Fˣ := Units.mk0 μ hμ
  obtain ⟨Ψ, hΨ, h_arg_14711⟩ := (finite_condition_of_radial_contraction.cells.finite_integer_condition_3 F g C μ' hC).2.2 (ι.comp κ) (fun f => by
    by_cases ha : (κ f : F⸨X⸩) = 0
    · have hf : (f : F⸨X⸩) = 0 := by rw [← hκ f, ha, map_zero]
      have ha' : κ f = 0 := Subtype.ext ha
      simp [hf, ha']
    · obtain ⟨ho, hl⟩ := order_leading_coeff_map hΦ ha
      change (ι (κ f)).order = _ ∧ (ι (κ f)).leadingCoeff = _
      rw [← hκ f, ho, hl, (h_arg_4068 _).1, (h_arg_4068 _).2]
      simp [μ'])
  have hCD : C.OrderedFamilyIso (D.map O.subtype) μ' Ψ := by
    refine ⟨hΨ, ?_⟩
    change C.ring.map (Ψ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (D.map (algebraMap O F)).ring
    rw [h_le_487, h_arg_222]
    ext z
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.1 hz
      exact ⟨κ ⟨x, hx⟩, h_arg_14711 ⟨x, hx⟩⟩
    · intro hz
      obtain ⟨a, rfl⟩ := (AlgHom.mem_range ι).1 hz
      have hxa : Φ a.1 ∈ C.ring := by
        rw [← hCA]
        exact Subalgebra.mem_map.2 ⟨a.1, a.2, rfl⟩
      refine Subalgebra.mem_map.2 ⟨Φ a.1, hxa, ?_⟩
      have h_loc_9485 : κ ⟨Φ a.1, hxa⟩ = a := Subtype.ext (by simp [κ])
      rw [AlgEquiv.coe_toAlgHom, ← h_arg_14711 ⟨_, hxa⟩, AlgHom.comp_apply, h_loc_9485]
  let h_loc_10787 : Fin n → B →ₐ[O] O := fun i =>
    { toFun := fun b => ⟨χ i b.1, (hO _).2 ((h_mem_2021 i).1 b.1 b.2)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun x y => Subtype.ext (by simp)
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp)
      commutes' := fun r => Subtype.ext (by
        change χ i (algebraMap O A r) = (r : F)
        rw [IsScalarTower.algebraMap_apply O F A, AlgHom.commutes]
        rfl) }
  choose q hq hqv using fun i => (finite_valuation_data O g D h_loc_17076).1 ((h_loc_10787 i).comp (e.symm : D.ring →ₐ[O] B))
  have h_loc_18040 : ∀ i (b : B), ((value_1 (q i) (e b).1 : O) : F) = χ i b.1 := fun i b => by
    rw [← hqv i (e b)]
    simp [h_loc_10787]
  have com_102 : ∀ i (a : A), value_1 (O.subtype ∘ q i) (ι a) = χ i a := by
    intro i a
    obtain ⟨c, hc0, -, hc⟩ := hint a
    have h_loc_13642 : c • a ∈ B := (hB _).2 (fun m => by rw [h_loc_21911]; exact hc m)
    have h1 : value_1 (O.subtype ∘ q i) ((e ⟨c • a, h_loc_13642⟩).1.map O.subtype) =
        O.subtype (value_1 (q i) (e ⟨c • a, h_loc_13642⟩).1) :=
      (((finite_valuation_data O g D h_loc_17076).2 (q i) (hq i)).2.2.2.2.1 F O.subtype).2 _
    have h2 : (e ⟨c • a, h_loc_13642⟩).1.map O.subtype = c • ι a := by
      rw [← h_loc_21911]
      exact he ⟨c • a, h_loc_13642⟩
    rw [h2, value_smul_of_weighted_homogeneous, Subring.coe_subtype, h_loc_18040, map_smul, smul_eq_mul] at h1
    exact mul_left_cancel₀ hc0 h1
  refine ⟨O, ⟨D, q⟩, μ', Ψ, hO, ⟨h_loc_17076, hq⟩, ?_, hCD, fun i j => ?_⟩
  · intro L _ _ ρ
    refine ⟨fun _ => ⟨(finite_condition_of_radial_contraction.cells.integral_ideal_eq g).2 O D h_loc_17076 h_loc_5713 L ρ, fun i j hij => ?_⟩,
      fun _ => ⟨(), by simp⟩⟩
    by_contra eva_108
    obtain ⟨f, hfB, hf1⟩ := (h_mem_2021 i).2 j (fun h => eva_108 h.symm)
    set x := e ⟨f, hfB⟩
    have hu : IsUnit (value_1 (q i) x.1 - value_1 (q j) x.1) := by
      have hd : ((value_1 (q i) x.1 - value_1 (q j) x.1 : O) : F) = χ i f - χ j f := by
        rw [AddSubgroupClass.coe_sub, h_loc_18040, h_loc_18040]
      have has_matrix_derivative_at_ratio : χ i f - χ j f ≠ 0 := fun h => by rw [h, map_zero] at hf1; exact zero_ne_one hf1
      refine isUnit_iff_exists_inv.2 ⟨⟨(χ i f - χ j f)⁻¹, (hO _).2 (by rw [map_inv₀, hf1, inv_one])⟩,
        Subtype.ext ?_⟩
      rw [MulMemClass.coe_mul, hd]
      exact mul_inv_cancel₀ has_matrix_derivative_at_ratio
    have hρ : ∀ k, ρ (value_1 (q k) x.1) = value_1 (ρ ∘ q k) (x.1.map ρ) := fun k =>
      ((((finite_valuation_data O g D h_loc_17076).2 (q k) (hq k)).2.2.2.2.1 L ρ).2 x.1).symm
    have heq : ρ (value_1 (q i) x.1 - value_1 (q j) x.1) = 0 := by
      rw [map_sub, hρ, hρ, sub_eq_zero]
      exact congrArg (fun r => value_1 r (x.1.map ρ)) hij
    exact (hu.map ρ).ne_zero heq
  · have hj : C.f j ∈ C.ring := Algebra.subset_adjoin ⟨j, rfl⟩
    change p i j = value_1 (O.subtype ∘ q i) (Ψ (C.f j))
    rw [← h_arg_14711 ⟨_, hj⟩, AlgHom.comp_apply, com_102, h_loc_8434, hκ, ((finite_valuation_data F g C hC).2 (p i) (hp i)).2.1 j]


end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.DerivationEmbeddingInvariance.NumberFieldHeightOne
