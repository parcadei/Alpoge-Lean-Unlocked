import P.SlopeComparisonHypotheses_M58392

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace field_property_of_valuation

open TensorProduct

theorem eventually_siegel_family_estimate {k A κ L : Type} [Field k] [CommRing A] [Algebra k A] [Field κ] [Field L]
    [Algebra κ L] (C : Subalgebra κ L) [Algebra.FormallySmooth κ C] (σ : k →+* κ)
    (hσ : Function.Bijective σ) (Ψ : A →+* L) (hΨ : Function.Injective Ψ)
    (hC : ∀ y, y ∈ C ↔ ∃ a, Ψ a = y)
    (hcomm : ∀ x, Ψ (algebraMap k A x) = algebraMap κ L (σ x)) :
    Algebra.FormallySmooth k A := by
  let h_loc_19654 : k ≃+* κ := RingEquiv.ofBijective σ hσ
  let h_loc_7990 : A →+* C := Ψ.codRestrict C.toSubsemiring (fun a => (hC _).2 ⟨a, rfl⟩)
  have h_le_3072 : Function.Bijective h_loc_7990 := by
    refine ⟨fun a b h => hΨ (congrArg Subtype.val h), fun y => ?_⟩
    obtain ⟨a, ha⟩ := (hC y).1 y.2
    exact ⟨a, Subtype.ext ha⟩
  let τ : A ≃+* C := RingEquiv.ofBijective h_loc_7990 h_le_3072
  let : Algebra k κ := σ.toAlgebra
  let : Algebra k C := ((algebraMap κ C).comp σ).toAlgebra
  have : IsScalarTower k κ C := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FormallySmooth k κ :=
    Algebra.FormallySmooth.of_equiv (AlgEquiv.ofRingEquiv (f := h_loc_19654) (fun x => rfl))
  have : Algebra.FormallySmooth k C := Algebra.FormallySmooth.comp k κ C
  refine Algebra.FormallySmooth.of_equiv (AlgEquiv.ofRingEquiv (f := τ.symm) (fun x => ?_))
  rw [RingEquiv.symm_apply_eq]
  exact Subtype.ext (hcomm x).symm

theorem exists_nearby_value_with_bounded_finset {O B k' L' : Type} [CommRing O] [CommRing B] [Algebra O B] (I : Ideal O)
    [I.IsPrime] [Field k'] [Field L'] [Algebra k' L'] (C : Subalgebra k' L')
    [Algebra.FormallySmooth k' C] (f : O →+* k') (hf₁ : ∀ a ∈ I, f a = 0)
    (hf₂ : ∀ a ∉ I, f a ≠ 0) (pairing_sub_left : ∀ y : k', ∃ a b, b ∉ I ∧ f a = y * f b)
    (h_loc_7115 : B →+* L') (h_arg_5062 : ∀ a, h_loc_7115 (algebraMap O B a) = algebraMap k' L' (f a))
    (combine_arithmetic_bounds : ∀ b, h_loc_7115 b ∈ C) (hon : ∀ y ∈ C, ∃ r ∉ I, ∃ b, h_loc_7115 b = algebraMap k' L' (f r) * y)
    (exists_det_difference_representation : ∀ b, h_loc_7115 b = 0 → (1 : I.ResidueField) ⊗ₜ[O] b = 0) :
    Algebra.FormallySmooth I.ResidueField (I.Fiber B) := by
  have h1 : I ≤ RingHom.ker f := fun a ha => hf₁ a ha
  have h2 : I.primeCompl ≤ (IsUnit.submonoid k').comap f := fun a ha =>
    (isUnit_iff_ne_zero.2 (hf₂ a ha))
  let σ : I.ResidueField →+* k' := Ideal.ResidueField.lift I f h1 h2
  have h_loc_16077 : ∀ a, σ (algebraMap O I.ResidueField a) = f a := fun a =>
    Ideal.ResidueField.lift_algebraMap I f h1 h2 a
  let : Algebra O L' := ((algebraMap k' L').comp f).toAlgebra
  have eval2_smul_of_is_homogeneous : ∀ (a : O) (z : L'), a • z = algebraMap k' L' (f a) * z := fun a z => by
    rw [Algebra.smul_def]; rfl
  let f1 : I.ResidueField →ₐ[O] L' :=
    { toRingHom := (algebraMap k' L').comp σ
      commutes' := fun a => by simp [h_loc_16077]; rfl }
  let f2 : B →ₐ[O] L' := { toRingHom := h_loc_7115, commutes' := fun a => (h_arg_5062 a).trans rfl }
  let Ψ : I.Fiber B →ₐ[O] L' := Algebra.TensorProduct.lift f1 f2 (fun _ _ => .all _ _)
  have h_loc_14350 : ∀ s, Ψ (1 ⊗ₜ s) = h_loc_7115 s := fun s => by simp [Ψ, f1, f2]
  have hr0 : ∀ r ∉ I, algebraMap O I.ResidueField r ≠ 0 := fun r hr h =>
    hr (Ideal.algebraMap_residueField_eq_zero.1 h)
  have aeval_smul_of_homogeneous_2 : ∀ (r : O) (x : I.Fiber B), r • x = algebraMap O I.ResidueField r • x :=
    fun r x => (algebraMap_smul I.ResidueField r x).symm
  refine eventually_siegel_family_estimate C σ ⟨σ.injective, fun y => ?_⟩ Ψ.toRingHom ?_ ?_ ?_
  · obtain ⟨a, b, hb, e⟩ := pairing_sub_left y
    refine ⟨algebraMap O I.ResidueField a * (algebraMap O I.ResidueField b)⁻¹, ?_⟩
    rw [map_mul, map_inv₀, h_loc_16077, h_loc_16077, e, mul_inv_cancel_right₀ (hf₂ b hb)]
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, hr, s, e⟩ := Ideal.Fiber.exists_smul_eq_one_tmul I x
    have : h_loc_7115 s = 0 := by
      rw [← h_loc_14350, ← e]
      change Ψ (r • x) = 0
      rw [map_smul]; change r • Ψ x = 0; rw [show Ψ x = 0 from hx, smul_zero]
    have h0 := exists_det_difference_representation s this
    rw [← e, aeval_smul_of_homogeneous_2] at h0
    exact (smul_eq_zero.1 h0).resolve_left (hr0 r hr)
  · intro y
    constructor
    · intro hy
      obtain ⟨r, hr, b, e⟩ := hon y hy
      refine ⟨(algebraMap O I.ResidueField r)⁻¹ ⊗ₜ b, ?_⟩
      change Ψ _ = y
      simp only [Ψ, Algebra.TensorProduct.lift_tmul]
      change algebraMap k' L' (σ _) * h_loc_7115 b = y
      rw [e, map_inv₀, h_loc_16077, map_inv₀, ← mul_assoc, inv_mul_cancel₀, one_mul]
      exact (map_ne_zero _).2 (hf₂ r hr)
    · rintro ⟨x, rfl⟩
      obtain ⟨r, hr, s, e⟩ := Ideal.Fiber.exists_smul_eq_one_tmul I x
      have h3 : algebraMap k' L' (f r) * Ψ x = h_loc_7115 s := by
        rw [← h_loc_14350, ← e, map_smul, eval2_smul_of_is_homogeneous]
      have h4 : Ψ x = algebraMap k' L' (f r)⁻¹ * h_loc_7115 s := by
        rw [← h3, map_inv₀, ← mul_assoc, inv_mul_cancel₀, one_mul]
        exact (map_ne_zero _).2 (hf₂ r hr)
      change Ψ x ∈ C
      rw [h4]
      exact C.mul_mem (C.algebraMap_mem _) (combine_arithmetic_bounds s)
  · intro x
    change Ψ (x ⊗ₜ 1) = _
    simp only [Ψ, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    rfl



theorem is_unit_at_iff_valuation_eq_one {K : Type} [Field K] (V : ValuationSubring K) (x : V) :
    IsUnit x ↔ (x : K) ≠ 0 ∧ (x : K)⁻¹ ∈ V := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := hx.exists_right_inv
    have h : (x : K) * (y : K) = 1 := congrArg Subtype.val hy
    refine ⟨left_ne_zero_of_mul_eq_one h, ?_⟩
    rw [inv_eq_of_mul_eq_one_right h]
    exact y.2
  · rintro ⟨hx, hi⟩
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ hx)⟩

open IntermediateField Module IsLocalRing in
theorem exists_quartic_duplication_matrix (hB : SlopeComparisonHypotheses) {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    (g : ℕ) (w : NumberField.FinitePlace F) (O : ValuationSubring F) (hO : ∀ a, a ∈ O ↔ w a ≤ 1)
    (hg : rational_bivariate_degree_condition F K g) (V : ValuationSubring K) (κ L : Type) [Field κ] [Field L]
    [Algebra κ L] (ρ : V →+* L) (φ : V) (hV : ∀ a, algebraMap F K a ∈ V ↔ w a ≤ 1)
    (hρ : Function.Surjective ρ)
    (hc : ρ '' {f | f.1 ∈ (algebraMap F K).range} = (algebraMap κ L).range)
    (h_mem_2490 : rational_bivariate_degree_condition κ L g) (hr : ρ φ ∉ (algebraMap κ L).range)
    (hd : finrank κ⟮ρ φ⟯ L = finrank F⟮φ.1⟯ K) :
    Algebra.Smooth O (exists_seq_lift_with_algebraic_extension O φ.1) ∧
      Module.Finite (Algebra.adjoin O {φ.1}) (integralClosure (Algebra.adjoin O {φ.1}) K) := by
  let D : Field.ResidueFieldSpecialization F K g := ⟨w, O.toSubring, V, κ, L, ρ, φ, fun a => ⟨hO a, hV a⟩, hρ,
    hc, ⟨hg, h_mem_2490⟩, ⟨hr, hd⟩⟩
  obtain ⟨hfin, house_zero_2, com_102, hint⟩ := hB.regular F K g D
  obtain ⟨h_arg_11566, hiff⟩ := hint φ.1 (by simp [D])
  have h_loc_462 := hB.exists_theta_mem_mul_with_smul_identity F K g D
  refine ⟨?_, h_arg_11566⟩
  have h_mem_290 : ∀ x : K, x ∈ exists_seq_lift_with_algebraic_extension O φ.1 ↔ x ∈ V ∧ x ∈ exists_seq_lift_with_algebraic_extension F φ.1 := fun x => hiff x
  obtain ⟨⟨h_loc_6526, -⟩, -⟩ := hB.prime_condition F K w O ∅ g hO
  have hφc : φ.1 ∉ (algebraMap F K).range := fun h => hr (by
    have : ρ φ ∈ ρ '' {f | f.1 ∈ (algebraMap F K).range} := ⟨φ, h, rfl⟩
    rw [hc] at this; exact this)
  obtain ⟨trace_bound_of_entry_bounds, hfd, -⟩ := hg.2 φ.1 hφc
  have h_loc_18094 : sharp_mordell_conjecture F K := ⟨φ.1, trace_bound_of_entry_bounds, hfd⟩
  have h_mem_130 : Algebra.FormallySmooth F (exists_seq_lift_with_algebraic_extension F φ.1) :=
    ((hB.ring_algebra_condition_4 F K h_loc_18094 _ (hB.valuation_submodule_condition_4 F K h_loc_18094 φ.1 trace_bound_of_entry_bounds).1.1).1).formallySmooth
  obtain ⟨h_arg_8663, h_arg_7842, -⟩ := h_mem_2490.2 (ρ φ) hr
  have h_loc_2213 : sharp_mordell_conjecture κ L := ⟨ρ φ, h_arg_8663, h_arg_7842⟩
  have : Finite κ := hfin
  have special_linear : Algebra.FormallySmooth κ (exists_seq_lift_with_algebraic_extension κ (ρ φ)) :=
    ((hB.ring_algebra_condition_4 κ L h_loc_2213 _ (hB.valuation_submodule_condition_4 κ L h_loc_2213 (ρ φ) h_arg_8663).1.1).1).formallySmooth
  have h_le_5388 : Algebra.FiniteType O (exists_seq_lift_with_algebraic_extension O φ.1) := by
    have h1 : Algebra.FiniteType O (Algebra.adjoin O {φ.1}) :=
      Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton _)
    have h2 : Algebra.FiniteType (Algebra.adjoin O {φ.1})
      (integralClosure (Algebra.adjoin O {φ.1}) K) := by
      have : Module.Finite (Algebra.adjoin O {φ.1}) (integralClosure (Algebra.adjoin O {φ.1}) K) :=
        h_arg_11566
      infer_instance
    have h3 : Algebra.FiniteType O (integralClosure (Algebra.adjoin O {φ.1}) K) :=
      Algebra.FiniteType.trans h1 h2
    exact h3
  have h_loc_4848 : Algebra.FinitePresentation O (exists_seq_lift_with_algebraic_extension O φ.1) :=
    Algebra.FinitePresentation.of_finiteType.1 h_le_5388
  have exists_chain_preimage : Module.Flat O (exists_seq_lift_with_algebraic_extension O φ.1) := by
    rw [Module.Flat.flat_iff_torsion_eq_bot_of_isBezout, eq_bot_iff]
    rintro x ⟨⟨a, ha⟩, hax⟩
    have ha0 : (a : F) ≠ 0 := fun h => nonZeroDivisors.ne_zero ha (Subtype.ext h)
    have h : algebraMap F K a * (x : K) = 0 := by
      have h' : ((a • x : exists_seq_lift_with_algebraic_extension O φ.1) : K) = 0 := congrArg Subtype.val hax
      rw [Subalgebra.coe_smul, Algebra.smul_def] at h'
      exact h'
    rw [Submodule.mem_bot]
    exact Subtype.ext ((mul_eq_zero.1 h).resolve_left (by simpa using ha0))
  refine Algebra.Smooth.of_formallySmooth_fiber (fun I hI => ?_)
  rcases eq_or_ne I ⊥ with rfl | eva_108
  ·
    refine exists_nearby_value_with_bounded_finset ⊥ (exists_seq_lift_with_algebraic_extension F φ.1) (algebraMap O F) (fun a ha => by
        rw [Ideal.mem_bot.1 ha, map_zero]) (fun a ha => ?_) (fun y => ?_)
      (exists_seq_lift_with_algebraic_extension O φ.1).val.toRingHom (fun a => rfl) (fun b => ((h_mem_290 b.1).1 b.2).2)
      (fun y hy => ?_) (fun b hb => ?_)
    · have h0 : a ≠ 0 := fun h => ha (by rw [h]; exact Ideal.zero_mem _)
      exact fun h => h0 (Subtype.ext h)
    · obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (A := O) y
      refine ⟨a, b, fun h => nonZeroDivisors.ne_zero hb (Ideal.mem_bot.1 h), ?_⟩
      rw [← e, div_mul_cancel₀]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
    · obtain ⟨c, h_le_1258⟩ := com_102 y
      by_cases hyV : y ∈ V
      · refine ⟨1, fun h => one_ne_zero (Ideal.mem_bot.1 h), ⟨y, (h_mem_290 y).2 ⟨hyV, hy⟩⟩, ?_⟩
        rw [map_one, map_one, one_mul]
        rfl
      · have hvy : 1 < V.valuation y := by
          rw [← not_le, ValuationSubring.valuation_le_one_iff]; exact hyV
        have hc0 : c ≠ 0 := by
          rintro rfl
          rw [map_zero, map_zero] at h_le_1258
          rw [h_le_1258] at hvy
          exact absurd hvy (not_lt.2 zero_le')
        have hvc : V.valuation (algebraMap F K c) ≠ 0 := by
          rw [← h_le_1258]; exact ne_of_gt (lt_trans zero_lt_one hvy)
        have hci : algebraMap F K c⁻¹ ∈ V := by
          rw [← ValuationSubring.valuation_le_one_iff, map_inv₀, map_inv₀, ← h_le_1258]
          exact inv_le_one_of_one_le₀ hvy.le
        have h_mem_1318 : c⁻¹ ∈ O := (hO _).2 ((hV _).1 hci)
        refine ⟨⟨c⁻¹, h_mem_1318⟩, fun h => inv_ne_zero hc0 (congrArg Subtype.val (Ideal.mem_bot.1 h)),
          ⟨algebraMap F K c⁻¹ * y, (h_mem_290 _).2 ⟨?_, ?_⟩⟩, rfl⟩
        · rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀, map_inv₀, ← h_le_1258,
            inv_mul_cancel₀ (by rw [h_le_1258]; exact hvc)]
        · exact (exists_seq_lift_with_algebraic_extension F φ.1).mul_mem ((exists_seq_lift_with_algebraic_extension F φ.1).algebraMap_mem _) hy
    · have : b = 0 := Subtype.ext hb
      rw [this, tmul_zero]
  · have hmax : I = maximalIdeal O := IsLocalRing.eq_maximalIdeal (hI.isMaximal eva_108)
    subst hmax
    let ι : O →+* V := ((algebraMap F K).comp O.subtype).codRestrict V
      (fun a => (hV a).2 ((hO a).1 a.2))
    have hsub : ∀ a, (ρ.comp ι) a ∈ (algebraMap κ L).range := fun a => by
      have : ρ (ι a) ∈ ρ '' {f | f.1 ∈ (algebraMap F K).range} := ⟨ι a, ⟨(a : F), rfl⟩, rfl⟩
      rw [hc] at this; exact this
    let h_loc_24655 : κ ≃+* (algebraMap κ L).range := RingEquiv.ofBijective (algebraMap κ L).rangeRestrict
      ⟨fun x y h => (algebraMap κ L).injective (congrArg Subtype.val h),
        (algebraMap κ L).rangeRestrict_surjective⟩
    let χ : O →+* κ := h_loc_24655.symm.toRingHom.comp ((ρ.comp ι).codRestrict _ hsub)
    have hχ : ∀ a, algebraMap κ L (χ a) = ρ (ι a) := fun a =>
      congrArg Subtype.val (h_loc_24655.apply_symm_apply ((ρ.comp ι).codRestrict _ hsub a))
    have hunit : ∀ a : O, IsUnit a → ρ (ι a) ≠ 0 := fun a ha => ((ha.map ι).map ρ).ne_zero
    have hnon : ∀ a : O, a ∈ maximalIdeal O → ρ (ι a) = 0 := by
      intro a ha
      apply (house_zero_2 (ι a)).2
      rw [← ValuationSubring.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal,
        mem_nonunits_iff, is_unit_at_iff_valuation_eq_one]
      rintro ⟨h0, hinv⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, is_unit_at_iff_valuation_eq_one] at ha
      apply ha
      have h_loc_23187 : (a : F) ≠ 0 := fun h => h0 (by
        change algebraMap F K a = 0; rw [h, map_zero])
      refine ⟨h_loc_23187, (hO _).2 ((hV _).1 ?_)⟩
      rw [map_inv₀]; exact hinv
    have h_loc_10182 : (1 : O) ∉ maximalIdeal O := fun h =>
      (IsLocalRing.maximalIdeal.isMaximal O).ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
    let incl : exists_seq_lift_with_algebraic_extension O φ.1 →+* V :=
      { toFun := fun b => ⟨b.1, ((h_mem_290 b.1).1 b.2).1⟩, map_one' := rfl,
        map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
    refine exists_nearby_value_with_bounded_finset (maximalIdeal O) (exists_seq_lift_with_algebraic_extension κ (ρ φ)) χ
      (fun a ha => (algebraMap κ L).injective (by rw [hχ, map_zero]; exact hnon a ha))
      (fun a ha h => hunit a (by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at ha; exact ha)
        (by rw [← hχ, h, map_zero])) (fun y => ?_) (ρ.comp incl) (fun a => ?_) (fun b => ?_)
      (fun y hy => ?_) (fun b hb => ?_)
    · obtain ⟨f, ⟨c, hcf⟩, hfy⟩ : algebraMap κ L y ∈ ρ '' {f | f.1 ∈ (algebraMap F K).range} := by
        rw [hc]; exact ⟨y, rfl⟩
      have h_mem_1318 : c ∈ O := (hO c).2 ((hV c).1 (hcf ▸ f.2))
      refine ⟨⟨c, h_mem_1318⟩, 1, h_loc_10182, ?_⟩
      rw [map_one, mul_one]
      apply (algebraMap κ L).injective
      rw [hχ, ← hfy]
      congr 1
      exact Subtype.ext hcf
    · show ρ _ = _
      rw [hχ]; rfl
    · exact (h_loc_462 (ρ (incl b))).2 ⟨incl b, b.2, rfl⟩
    · obtain ⟨f, hf, hfy⟩ := (h_loc_462 y).1 hy
      refine ⟨1, h_loc_10182, ⟨f.1, hf⟩, ?_⟩
      rw [map_one, map_one, one_mul, ← hfy]
      rfl
    · by_cases analytic_polynomial_condition_of_special_linear : b = 0
      · rw [analytic_polynomial_condition_of_special_linear, tmul_zero]
      have wed_100 := (house_zero_2 (incl b)).1 hb
      obtain ⟨c, h_le_1258⟩ := com_102 b.1
      have h_loc_513 : (b : K) ≠ 0 := fun h => analytic_polynomial_condition_of_special_linear (Subtype.ext h)
      have h_loc_21280 : V.valuation (b : K) ≠ 0 := by simpa using h_loc_513
      have hc0 : c ≠ 0 := by
        rintro rfl; apply h_loc_21280; rw [h_le_1258, map_zero, map_zero]
      have h_mem_256 : algebraMap F K c ∈ V := by
        rw [← ValuationSubring.valuation_le_one_iff, ← h_le_1258]; exact wed_100.le
      have h_mem_1318 : c ∈ O := (hO c).2 ((hV c).1 h_mem_256)
      have commute_adjoin_of_commute_pow : (⟨c, h_mem_1318⟩ : O) ∈ maximalIdeal O := by
        by_contra hn
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not] at hn
        refine hunit _ hn ((house_zero_2 (ι ⟨c, h_mem_1318⟩)).2 ?_)
        show V.valuation (algebraMap F K c) < 1
        rw [← h_le_1258]; exact wed_100
      have hb' : (algebraMap F K c)⁻¹ * b ∈ exists_seq_lift_with_algebraic_extension O φ.1 := by
        refine (h_mem_290 _).2 ⟨?_, ?_⟩
        · rw [← ValuationSubring.valuation_le_one_iff, map_mul, map_inv₀, ← h_le_1258,
            inv_mul_cancel₀ h_loc_21280]
        · rw [← map_inv₀]
          exact (exists_seq_lift_with_algebraic_extension F φ.1).mul_mem ((exists_seq_lift_with_algebraic_extension F φ.1).algebraMap_mem _) ((h_mem_290 b.1).1 b.2).2
      have h_ne_zero_1195 : b = (⟨c, h_mem_1318⟩ : O) • (⟨_, hb'⟩ : exists_seq_lift_with_algebraic_extension O φ.1) := by
        apply Subtype.ext
        rw [Subalgebra.coe_smul, Algebra.smul_def]
        change (b : K) = algebraMap F K c * ((algebraMap F K c)⁻¹ * b)
        rw [← mul_assoc, mul_inv_cancel₀ ((map_ne_zero _).2 hc0), one_mul]
      rw [h_ne_zero_1195, TensorProduct.tmul_smul, ← algebraMap_smul (maximalIdeal O).ResidueField,
        Ideal.algebraMap_residueField_eq_zero.2 commute_adjoin_of_commute_pow, zero_smul]

theorem adjoin_inv_eq_adjoin_1 {k E : Type} [Field k] [Field E] [Algebra k E] (x : E) :
    IntermediateField.adjoin k {x⁻¹} = IntermediateField.adjoin k {x} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self k x)
  · rw [IntermediateField.adjoin_simple_le_iff]
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k x⁻¹)

end field_property_of_valuation

theorem field_property_of_valuation : field_condition := by
  intro hB F K _ _ _ _ g w O j hO hg _ V φ hk ψ hψ
  obtain ⟨κ, L, _, _, _, ρ, hV, hρ, hc, h_mem_2490, hr, hd⟩ := hk
  rcases hψ with rfl | rfl
  · exact field_property_of_valuation.exists_quartic_duplication_matrix hB g w O hO hg V κ L ρ φ hV hρ hc h_mem_2490 hr hd
  · have h_le_170 : ρ φ ≠ 0 := fun h => hr ⟨0, by rw [h, map_zero]⟩
    have h_loc_7227 : (φ : K) ≠ 0 := fun h => h_le_170 (by rw [show φ = 0 from Subtype.ext h, map_zero])
    have h_mem_1742 : (φ : K)⁻¹ ∈ V := by
      by_contra hn
      apply h_le_170
      have exists_det_difference_representation : RingHom.ker ρ = IsLocalRing.maximalIdeal V :=
        IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ρ hρ)
      have : φ ∈ RingHom.ker ρ := by
        rw [exists_det_difference_representation, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, field_property_of_valuation.is_unit_at_iff_valuation_eq_one]
        exact fun h => hn h.2
      exact this
    let φ' : V := ⟨(φ : K)⁻¹, h_mem_1742⟩
    have hm : φ * φ' = 1 := Subtype.ext (mul_inv_cancel₀ h_loc_7227)
    have h_loc_17569 : ρ φ' = (ρ φ)⁻¹ := by
      have := congrArg ρ hm
      rw [map_mul, map_one] at this
      exact eq_inv_of_mul_eq_one_right this
    have hr' : ρ φ' ∉ (algebraMap κ L).range := by
      rintro ⟨c, hc'⟩
      exact hr ⟨c⁻¹, by rw [map_inv₀, hc', h_loc_17569, inv_inv]⟩
    have hd' : Module.finrank (IntermediateField.adjoin κ {ρ φ'}) L =
        Module.finrank (IntermediateField.adjoin F {φ'.1}) K := by
      show Module.finrank (IntermediateField.adjoin κ {ρ φ'}) L =
        Module.finrank (IntermediateField.adjoin F {(φ : K)⁻¹}) K
      rw [h_loc_17569, field_property_of_valuation.adjoin_inv_eq_adjoin_1, field_property_of_valuation.adjoin_inv_eq_adjoin_1]
      exact hd
    exact field_property_of_valuation.exists_quartic_duplication_matrix hB g w O hO hg V κ L ρ φ' hV hρ hc h_mem_2490 hr' hd'

end w_arith.SmoothCurve_1
