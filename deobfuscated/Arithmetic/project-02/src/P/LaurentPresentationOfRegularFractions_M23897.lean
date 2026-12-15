import P.ValuationGrowthHypotheses_M42263

noncomputable section

namespace w_arith.SmoothCurve_1



section h_arg_13510

open PolynomialLinearAlgebra_1 NumberField MeasureTheory KaehlerDifferential Polynomial
open LaurentSeries (derivative)
open scoped LaurentSeries ENNReal IntermediateField

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem embedding_pair_size_zero_left (σ : F →+* ℂ) {m : ℕ} (hm : 0 < m) (t : K) :
    embedding_pair_size σ m (0 : K) t = 0 := by
  have h : (0 : ℝ) < 2 / m := div_pos two_pos (Nat.cast_pos.mpr hm)
  simp [embedding_pair_size, ENNReal.zero_rpow_of_pos h]

theorem ae_eval_injective_over_number_field [NumberField F] (σ : F →+* ℂ) :
    ∀ᵐ T : ℂ, ∀ p : F[X], p.eval₂ σ T = 0 → p = 0 := by
  letI : Algebra F ℂ := σ.toAlgebra
  haveI : Countable F :=
    Function.Injective.countable (Module.finBasis ℚ F).equivFun.injective
  have hc := Algebraic.countable F ℂ
  refine ae_iff.2 (Set.Countable.measure_zero (hc.mono ?_) _)
  intro T hT
  simp only [Set.mem_ofPred_eq, not_forall] at hT
  obtain ⟨p, hp, eva_108⟩ := hT
  exact ⟨p, eva_108, by rw [aeval_def]; exact hp⟩

theorem not_order_algebra_map_lt_zero (c : F) : ¬ (algebraMap F F⸨X⸩ c).order < 0 := by
  by_cases hc : c = 0
  · simp [hc]
  · simp [HahnSeries.algebraMap_apply', HahnSeries.order_single hc]

theorem laurent_presentation_of_regular_fractions [NumberField F] (σ : F →+* ℂ) (m : ℕ) (j : K →ₐ[F] F⸨X⸩)
    (hA : ∀ y, y ∈ regular_away_from_pole_algebra j ↔ ∃ f, Field.regular_at_laurent_place j f ∧ j f = y)
    (hfr : ∀ f : K, ∃ c ≠ 0, Field.regular_at_laurent_place j c ∧ Field.regular_at_laurent_place j (c * f)) (φ₀ a₀ b₀ : K)
    (halg : Algebra.IsAlgebraic F⟮φ₀⟯ K) (φ a b : regular_away_from_pole_algebra j)
    (h_loc_1601 : j φ₀ = φ) (hae : j a₀ = a) (hbe : j b₀ = b) :
    ∫⁻ T : ℂ, ∑' x : {x : regular_away_from_pole_algebra j →+* ℂ //
        x.comp (algebraMap F (regular_away_from_pole_algebra j)) = σ ∧ x φ = T},
      ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) = embedding_pair_size σ m (a₀ / b₀) φ₀ := by
  classical
  have hj : Function.Injective j := j.toRingHom.injective
  have hle : regular_away_from_pole_algebra j ≤ j.range := fun y hy => by
    obtain ⟨f, -, rfl⟩ := (hA y).1 hy
    exact ⟨f, rfl⟩
  let r : regular_away_from_pole_algebra j →ₐ[F] K :=
    (AlgEquiv.ofInjective j hj).symm.toAlgHom.comp (Subalgebra.inclusion hle)
  have hr : ∀ y : regular_away_from_pole_algebra j, j (r y) = y := fun y => by
    rw [← AlgEquiv.ofInjective_apply j hj]
    simp [r]
  have hrj : ∀ (f : K) (hf : j f ∈ regular_away_from_pole_algebra j), r ⟨j f, hf⟩ = f := fun f hf => hj (hr _)
  let B : Subalgebra F K := (regular_away_from_pole_algebra j).comap j
  have h_loc_15134 : ∀ f, Field.regular_at_laurent_place j f → f ∈ B := fun f hf => (hA _).2 ⟨f, hf, rfl⟩
  haveI : IsFractionRing B K := IsFractionRing.of_field B K fun z => by
    obtain ⟨c, hc, hc1, nor_101⟩ := hfr z
    exact ⟨⟨c * z, h_loc_15134 _ nor_101⟩, ⟨c, h_loc_15134 _ hc1⟩, (mul_div_cancel_left₀ z hc).symm⟩
  let ι : B →ₐ[F] regular_away_from_pole_algebra j := (j.comp B.val).codRestrict (regular_away_from_pole_algebra j) fun f => f.2
  have h_loc_11298 : ∀ f : B, r (ι f) = f := fun f => hrj f.1 f.2
  have h_ne_zero_686 : φ₀ ∈ B := show j φ₀ ∈ regular_away_from_pole_algebra j by rw [h_loc_1601]; exact φ.2
  have h_loc_14703 : ι ⟨φ₀, h_ne_zero_686⟩ = φ := Subtype.ext h_loc_1601
  have h_loc_12385 : r φ = φ₀ := by rw [← h_loc_14703, h_loc_11298]
  have hra : r a = a₀ := hj (by rw [hr, hae])
  have computability_principle_3 : r b = b₀ := hj (by rw [hr, hbe])
  have hinj : ∀ x : regular_away_from_pole_algebra j →+* ℂ, x.comp (algebraMap F (regular_away_from_pole_algebra j)) = σ →
      (∀ p : F[X], p.eval₂ σ (x φ) = 0 → p = 0) →
        Function.Injective (x.comp ι.toRingHom) := by
    intro x h_loc_17434 hT
    rw [injective_iff_map_eq_zero]
    intro b' hb'
    by_contra eva_108
    let R := Algebra.adjoin F {φ₀}
    have h_loc_13832 : R ≤ B := Algebra.adjoin_le (Set.singleton_subset_iff.2 h_ne_zero_686)
    letI : Algebra R B := (Subalgebra.inclusion h_loc_13832).toRingHom.toAlgebra
    obtain ⟨p, hp0, hpb⟩ : IsAlgebraic R (b' : K) :=
      IntermediateField.isAlgebraic_adjoin_iff.1 (halg.isAlgebraic _)
    have h_loc_25035 : p.eval₂ (algebraMap R B) b' = 0 := by
      apply Subtype.val_injective
      have h1 := hom_eval₂ p (algebraMap R B) (B.val : B →+* K) b'
      refine h1.trans ?_
      rw [ZeroMemClass.coe_zero, ← hpb, aeval_def]
      rfl
    obtain ⟨i, hi, hmem⟩ :=
      Ideal.exists_coeff_ne_zero_mem_comap_of_root_mem eva_108 (RingHom.mem_ker.2 hb') hp0 h_loc_25035
    have hc : (p.coeff i : K) ∈ Algebra.adjoin F {φ₀} := (p.coeff i).2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
    obtain ⟨q, hq⟩ := hc
    replace hq : aeval φ₀ q = (p.coeff i : K) := hq
    have h_loc_21181 : ι (algebraMap R B (p.coeff i)) = aeval φ q := by
      apply Subtype.ext
      rw [aeval_subalgebra_coe, ← h_loc_1601, aeval_algHom_apply, hq]
      rfl
    have hx0 : q.eval₂ σ (x φ) = 0 := by
      have h2 : x (aeval φ q) = 0 := by
        rw [← h_loc_21181]; exact RingHom.mem_ker.1 (Ideal.mem_comap.1 hmem)
      rw [aeval_def, hom_eval₂, h_loc_17434] at h2
      exact h2
    have tan_101 := hT q hx0
    apply hi
    apply Subtype.val_injective
    rw [← hq, tan_101, map_zero]
    rfl
  have hsum : ∀ T : ℂ, (∀ p : F[X], p.eval₂ σ T = 0 → p = 0) →
      ∑' x : {x : regular_away_from_pole_algebra j →+* ℂ // x.comp (algebraMap F (regular_away_from_pole_algebra j)) = σ ∧ x φ = T},
        ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) =
      ∑' χ : {χ : ProjectiveCoordinateCover K σ // χ.1 φ₀ = T}, ‖χ.1.1 (a₀ / b₀)‖ₑ ^ (2 / m : ℝ) := by
    intro T hT
    let e : {χ : ProjectiveCoordinateCover K σ // χ.1 φ₀ = T} → {x : regular_away_from_pole_algebra j →+* ℂ //
        x.comp (algebraMap F (regular_away_from_pole_algebra j)) = σ ∧ x φ = T} := fun χ =>
      ⟨χ.1.1.comp r.toRingHom, RingHom.ext fun c => by
          show χ.1.1 (r (algebraMap F (regular_away_from_pole_algebra j) c)) = σ c
          rw [r.commutes]
          exact RingHom.congr_fun χ.1.2 c,
        by show χ.1.1 (r φ) = T; rw [h_loc_12385]; exact χ.2⟩
    have he : Function.Bijective e := by
      constructor
      · intro χ₁ χ₂ h
        have h' : χ₁.1.1.comp r.toRingHom = χ₂.1.1.comp r.toRingHom := congrArg Subtype.val h
        have : χ₁.1.1 = χ₂.1.1 :=
          IsLocalization.ringHom_ext (nonZeroDivisors B) <| RingHom.ext fun f => by
            have := RingHom.congr_fun h' (ι f)
            simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
              RingHom.coe_coe, h_loc_11298] at this
            exact this
        exact Subtype.ext (Subtype.ext this)
      · rintro ⟨x, h_loc_17434, h_loc_6446⟩
        have hi := hinj x h_loc_17434 (h_loc_6446 ▸ hT)
        let χ : K →+* ℂ := IsFractionRing.lift hi
        have hχ : ∀ f : B, χ (f : K) = x (ι f) := fun f => IsFractionRing.lift_algebraMap hi f
        refine ⟨⟨⟨χ, RingHom.ext fun c => ?_⟩, ?_⟩, Subtype.ext (RingHom.ext fun y => ?_)⟩
        · show χ (algebraMap F K c) = σ c
          exact (hχ (algebraMap F B c)).trans
            ((congrArg x (ι.commutes c)).trans (RingHom.congr_fun h_loc_17434 c))
        · show χ φ₀ = T
          exact (hχ ⟨φ₀, h_ne_zero_686⟩).trans ((congrArg x h_loc_14703).trans h_loc_6446)
        · show χ (r y) = x y
          have hy : r y ∈ B := show j (r y) ∈ regular_away_from_pole_algebra j by rw [hr]; exact y.2
          have h_loc_90 : ι ⟨r y, hy⟩ = y := Subtype.ext (hr y)
          exact (hχ ⟨r y, hy⟩).trans (congrArg x h_loc_90)
    refine (Equiv.tsum_eq (Equiv.ofBijective e he)
      (fun x : {x : regular_away_from_pole_algebra j →+* ℂ // x.comp (algebraMap F (regular_away_from_pole_algebra j)) = σ ∧ x φ = T} =>
        ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ))).symm.trans (tsum_congr fun χ => ?_)
    show ‖χ.1.1 (r a) / χ.1.1 (r b)‖ₑ ^ (2 / m : ℝ) = _
    rw [hra, computability_principle_3, map_div₀]
  unfold embedding_pair_size
  exact lintegral_congr_ae ((ae_eval_injective_over_number_field σ).mono hsum)

end h_arg_13510

theorem number_field_specialization : degree_hypothesis := by
  intro hG h_le_66 h_le_3895 F K _ _ _ _ h_mem_1663 j t m hz ht hm σ s
  open PolynomialLinearAlgebra_1 KaehlerDifferential in
  · haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
    obtain ⟨hfin, -, hbij⟩ := hG.finite_index_condition_42 F K h_mem_1663.1
    have halg : ∀ u : K, Transcendental F u →
        Algebra.IsAlgebraic (IntermediateField.adjoin F {u}) K := fun u hu => by
      haveI := hfin u hu
      exact Algebra.IsAlgebraic.of_finite _ _
    have hsep : ∀ u : K, Transcendental F u → valuation_tuple_condition F u := fun u hu => by
      haveI := hfin u hu
      exact ⟨hu, inferInstance⟩
    have hgen := ((hG.algebra_extension_condition F K).1 _).2 ⟨h_mem_1663, rfl⟩
    obtain ⟨hA, -⟩ := hG.absolute_value_extension_laws F K _ j hgen hz
    obtain ⟨y₀, hy₀, h_arg_10236⟩ := hG.dedekind_condition_6 F K _ j hgen hz
    obtain ⟨-, -, hfr⟩ := hG.card_mul_error_le F K _ j hgen hz
    obtain ⟨h_loc_6798, hch⟩ := h_le_3895 F K h_mem_1663 j t m hz ht hm
    have h_inj_42 : Function.Injective j := j.toRingHom.injective
    have h_ne_zero_343 : LaurentSeries.derivative F (j t) ^ m ≠ 0 := pow_ne_zero _ h_loc_6798
    have hbt := hbij t (hsep t ht)
    constructor
    · rintro ⟨φ, a, b, analytic_polynomial_condition_of_special_linear, heq, hint⟩
      obtain ⟨φ₀, -, h_loc_1601⟩ := (hA φ).1 φ.2
      obtain ⟨a₀, -, hae⟩ := (hA a).1 a.2
      obtain ⟨b₀, -, hbe⟩ := (hA b).1 b.2
      obtain ⟨d, hd⟩ := hbt.2 (D F K φ₀)
      replace hd : d • D F K t = D F K φ₀ := hd
      have has_deriv_at_radial_eval : LaurentSeries.derivative F (j φ₀) = j d * LaurentSeries.derivative F (j t) :=
        (hch φ₀ d).1 hd.symm
      have hb₀ : b₀ ≠ 0 := by
        rintro rfl
        exact analytic_polynomial_condition_of_special_linear (Subtype.ext (by simp [← hbe]))
      have hs : s = a₀ / b₀ * d ^ m := by
        have h1 : j (b₀ * s) * LaurentSeries.derivative F (j t) ^ m =
            j (a₀ * d ^ m) * LaurentSeries.derivative F (j t) ^ m := by
          calc j (b₀ * s) * LaurentSeries.derivative F (j t) ^ m
              = b.1 * (j s * LaurentSeries.derivative F (j t) ^ m) := by
                rw [map_mul, hbe, mul_assoc]
            _ = a.1 * LaurentSeries.derivative F φ.1 ^ m := heq
            _ = j (a₀ * d ^ m) * LaurentSeries.derivative F (j t) ^ m := by
                rw [← h_loc_1601, has_deriv_at_radial_eval, map_mul, map_pow, hae, mul_pow, mul_assoc]
        have h2 := h_inj_42 (mul_right_cancel₀ h_ne_zero_343 h1)
        rw [div_mul_eq_mul_div, eq_div_iff hb₀]
        linear_combination h2
      by_cases hφa : IsAlgebraic F φ₀
      · obtain ⟨c, rfl⟩ := h_mem_1663.2 φ₀ hφa
        have has_matrix_derivative_at_ratio : d = 0 := by
          apply hbt.1
          show d • D F K t = (0 : K) • D F K t
          rw [hd, zero_smul]
          exact (D F K).map_algebraMap c
        rw [hs, has_matrix_derivative_at_ratio, zero_pow hm.ne', mul_zero, embedding_pair_size_zero_left σ hm]
        exact zero_le_one
      · rw [hs, ← h_le_66 F K h_mem_1663 σ m t φ₀ _ d hm ht hd.symm,
          ← laurent_presentation_of_regular_fractions σ m j hA hfr φ₀ a₀ b₀ (halg φ₀ hφa) φ a b h_loc_1601 hae hbe]
        exact hint
    · intro h_le_3549
      have h_loc_23903 : Transcendental F y₀ := fun hy => by
        obtain ⟨c, rfl⟩ := h_mem_1663.2 y₀ hy
        rw [j.commutes] at h_arg_10236
        exact not_order_algebra_map_lt_zero c h_arg_10236
      obtain ⟨d, hd⟩ := hbt.2 (D F K y₀)
      replace hd : d • D F K t = D F K y₀ := hd
      have has_matrix_derivative_at_ratio : d ≠ 0 := by
        rintro rfl
        have h1 := (hbij y₀ (hsep y₀ h_loc_23903)).1
          (show (1 : K) • D F K y₀ = (0 : K) • D F K y₀ by rw [← hd]; simp)
        exact one_ne_zero h1
      have hdm : d ^ m ≠ 0 := pow_ne_zero _ has_matrix_derivative_at_ratio
      obtain ⟨c, hc, hc1, nor_101⟩ := hfr (s / d ^ m)
      refine ⟨⟨j y₀, (hA _).2 ⟨y₀, hy₀, rfl⟩⟩, ⟨j (c * (s / d ^ m)), (hA _).2 ⟨_, nor_101, rfl⟩⟩,
        ⟨j c, (hA _).2 ⟨_, hc1, rfl⟩⟩, ?_, ?_, ?_⟩
      · intro h
        apply hc
        apply h_inj_42
        rw [map_zero]
        exact congrArg Subtype.val h
      · show j c * (j s * LaurentSeries.derivative F (j t) ^ m) =
          j (c * (s / d ^ m)) * LaurentSeries.derivative F (j y₀) ^ m
        have e1 : c * (s / d ^ m) * d ^ m = c * s := by rw [mul_assoc, div_mul_cancel₀ s hdm]
        calc j c * (j s * LaurentSeries.derivative F (j t) ^ m)
            = j (c * (s / d ^ m) * d ^ m) * LaurentSeries.derivative F (j t) ^ m := by
              rw [e1, map_mul, mul_assoc]
          _ = j (c * (s / d ^ m)) * LaurentSeries.derivative F (j y₀) ^ m := by
              rw [(hch y₀ d).1 hd.symm, mul_pow, map_mul j (c * (s / d ^ m)) (d ^ m), map_pow,
                mul_assoc]
      · rw [laurent_presentation_of_regular_fractions σ m j hA hfr y₀ (c * (s / d ^ m)) c (halg y₀ h_loc_23903) _ _ _
            rfl rfl rfl,
          mul_div_cancel_left₀ _ hc, h_le_66 F K h_mem_1663 σ m t y₀ _ d hm ht hd.symm,
          div_mul_cancel₀ _ hdm]
        exact h_le_3549

end w_arith.SmoothCurve_1
