import P.ModelLiftingPrinciples_M49747

noncomputable section

open NumberField MeasureTheory Metric
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.DifferentialExactness
open Genus_1 Genus_1.OppositeUnipotentFactorization

variable {E : Type} [Field E]

private def map_coefficients_additive (σ : E →+* ℂ) : E⸨X⸩ →+* ℂ⸨X⸩ where
  toFun f := f.map σ
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' f f' := by
    ext n
    exact congrArg (fun x : ℂ⸨X⸩ => x.coeff n) (HahnSeries.map_mul (x := f) (y := f') σ.toNonUnitalRingHom)
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

private lemma coeff_map_add_hom_1 (σ : E →+* ℂ) (f : E⸨X⸩) (n : ℤ) : (map_coefficients_additive σ f).coeff n = σ (f.coeff n) := rfl

private lemma map_coefficients_injective (σ : E →+* ℂ) : Function.Injective (map_coefficients_additive σ) := by
  intro f f' h
  ext n
  exact σ.injective (by simpa [coeff_map_add_hom_1] using congrArg (fun x : ℂ⸨X⸩ => x.coeff n) h)

private lemma map_coefficients_algebra_map (σ : E →+* ℂ) (e : E) :
    map_coefficients_additive σ (algebraMap E E⸨X⸩ e) = algebraMap ℂ ℂ⸨X⸩ (σ e) := by
  rw [LaurentSeries.algebraMap_apply, LaurentSeries.algebraMap_apply]
  ext n
  by_cases h : n = 0 <;> simp [h, HahnSeries.C_apply, coeff_map_add_hom_1]

private lemma iterated_algebra_map_eq_single {F : Type} [Field F] [Algebra F E] (c : F) :
    algebraMap F E⸨X⸩ c = algebraMap E E⸨X⸩ (algebraMap F E c) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
    LaurentSeries.algebraMap_apply]

private lemma derivative_map_coefficients (σ : E →+* ℂ) (f : E⸨X⸩) :
    LaurentSeries.derivative ℂ (map_coefficients_additive σ f) = map_coefficients_additive σ (LaurentSeries.derivative E f) := by
  ext n
  simp [LaurentSeries.derivative_apply, coeff_map_add_hom_1]

private lemma laurent_condition_map_coefficients (σ : E →+* ℂ) {k : ℕ} {y : E⸨X⸩} (hy : laurent_series_condition k y) : laurent_series_condition k (map_coefficients_additive σ y) :=
  ⟨by simp [coeff_map_add_hom_1, hy.1], fun n hn => by simp [coeff_map_add_hom_1, hy.2 n hn]⟩

private lemma map_coefficients_mem_of_mem_adjoin (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩) {S : Set E⸨X⸩}
    (hS : ∀ x ∈ S, map_coefficients_additive σ x ∈ B) {f : E⸨X⸩} (hf : f ∈ Algebra.adjoin E S) : map_coefficients_additive σ f ∈ B := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap e => rw [map_coefficients_algebra_map]; exact B.algebraMap_mem _
  | add x x' _ _ hx hx' => rw [map_add]; exact B.add_mem hx hx'
  | mul x x' _ _ hx hx' => rw [map_mul]; exact B.mul_mem hx hx'

private lemma conjugate_torus_product (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩)
    (h_arg_14821 : ∀ f, BoundedFiltration {a | ‖a‖ ≤ 1} f → f ∈ B)
    (h_arg_4890 : ∀ f, IsIntegral B f → (∃ c ∈ B, c ≠ 0 ∧ c * f ∈ B) → f ∈ B)
    {R : Subalgebra E E⸨X⸩} {k : ℕ} {y z : E⸨X⸩} (hp : ConjugateTorusForms R {a | ‖σ a‖ ≤ 1} k y z) {f : E⸨X⸩}
    (hf : f ∈ R) : map_coefficients_additive σ f ∈ B := by
  obtain ⟨-, -, -, -, h_loc_1835, h_mem_2367, hint⟩ := hp
  have hy : map_coefficients_additive σ y ∈ B := h_arg_14821 _ fun n => h_loc_1835 n
  have hz : map_coefficients_additive σ z ∈ B := h_arg_14821 _ fun n => h_mem_2367 n
  have h_mem_824 : ∀ x ∈ Algebra.adjoin E {y}, map_coefficients_additive σ x ∈ B := fun x hx =>
    map_coefficients_mem_of_mem_adjoin σ B (fun x' hx' => by rw [Set.mem_singleton_iff.mp hx']; exact hy) hx
  have h_mem_1619 : ∀ x ∈ Algebra.adjoin E {y, z}, map_coefficients_additive σ x ∈ B := fun x hx =>
    map_coefficients_mem_of_mem_adjoin σ B (by rintro _ (rfl | rfl); exacts [hy, hz]) hx
  obtain ⟨hfi, c, hc, hc0, hcf⟩ := hint f hf
  refine h_arg_4890 _ ?_ ⟨map_coefficients_additive σ c, h_mem_824 c hc,
    fun h0 => hc0 (map_coefficients_injective σ (h0.trans (map_zero _).symm)), by rw [← map_mul]; exact h_mem_1619 _ hcf⟩
  exact IsIntegral.map_of_comp_eq
    (RingHom.codRestrict ((map_coefficients_additive σ).comp (Algebra.adjoin E {y}).val.toRingHom) B (fun x => h_mem_824 x.1 x.2))
    (map_coefficients_additive σ) (by ext x; rfl) hfi

private lemma ext_on_mapped_generators (σ : E →+* ℂ) (B : Subalgebra ℂ ℂ⸨X⸩) (e e' : B →ₐ[ℂ] ℂ) {S : Set E⸨X⸩}
    (hmem : ∀ f ∈ Algebra.adjoin E S, map_coefficients_additive σ f ∈ B)
    (hS : ∀ (x : E⸨X⸩) (hx : x ∈ S), e ⟨map_coefficients_additive σ x, hmem x (Algebra.subset_adjoin hx)⟩ =
      e' ⟨map_coefficients_additive σ x, hmem x (Algebra.subset_adjoin hx)⟩)
    {f : E⸨X⸩} (hf : f ∈ Algebra.adjoin E S) : e ⟨map_coefficients_additive σ f, hmem f hf⟩ = e' ⟨map_coefficients_additive σ f, hmem f hf⟩ := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r =>
    have hr : (⟨map_coefficients_additive σ (algebraMap E E⸨X⸩ r), hmem _ (Subalgebra.algebraMap_mem _ r)⟩ : B) =
        algebraMap ℂ B (σ r) := Subtype.ext (map_coefficients_algebra_map σ r)
    rw [hr, AlgHom.commutes, AlgHom.commutes]
  | add x x' hx hx' ihx h_arg_4703 =>
    have hsum : (⟨map_coefficients_additive σ (x + x'), hmem _ (add_mem hx hx')⟩ : B) =
        ⟨map_coefficients_additive σ x, hmem x hx⟩ + ⟨map_coefficients_additive σ x', hmem x' hx'⟩ := Subtype.ext (map_add _ _ _)
    rw [hsum, map_add, map_add, ihx, h_arg_4703]
  | mul x x' hx hx' ihx h_arg_4703 =>
    have height_bound_prod : (⟨map_coefficients_additive σ (x * x'), hmem _ (mul_mem hx hx')⟩ : B) =
        ⟨map_coefficients_additive σ x, hmem x hx⟩ * ⟨map_coefficients_additive σ x', hmem x' hx'⟩ := Subtype.ext (map_mul _ _ _)
    rw [height_bound_prod, map_mul, map_mul, ihx, h_arg_4703]

private lemma coefficient_map_adjoin {F : Type} [Field F] [Algebra F E] {A : Subalgebra F F⸨X⸩} (σ : E →+* ℂ)
    (B : Subalgebra ℂ ℂ⸨X⸩) (hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B) (ι : A →ₐ[F] E⸨X⸩)
    (hι : ∀ a : A, map_coefficients_additive σ (ι a) ∈ B) (Ψ : F⸨X⸩ →+* E⸨X⸩) (J : E⸨X⸩) (hΨ : ∀ a : A, Ψ a.1 = ι a)
    (hchain : ∀ f, LaurentSeries.derivative E (Ψ f) = Ψ (LaurentSeries.derivative F f) * J) (m : ℕ)
    {η : F⸨X⸩} (hη : η ∈ Submodule.span A (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).1)) :
    map_coefficients_additive σ (Ψ η * J ^ m) ∈ B := by
  induction hη using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have blo_104 : J ^ m = ∏ _i : Fin m, J := by simp
    rw [map_prod, blo_104, ← Finset.prod_mul_distrib, map_prod]
    refine prod_mem fun i _ => ?_
    rw [← hchain, hΨ, ← derivative_map_coefficients]
    exact hderiv _ (hι _)
  | zero => simp
  | add x x' _ _ hx hx' =>
    rw [map_add, add_mul, map_add]
    exact B.add_mem hx hx'
  | smul r x _ hx =>
    have aeval_smul_of_homogeneous_2 : Ψ (r • x) * J ^ m = ι r * (Ψ x * J ^ m) := by
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul, hΨ, mul_assoc]
    rw [aeval_smul_of_homogeneous_2, map_mul]
    exact B.mul_mem (hι r) hx

private lemma norm_le_pow_of_enorm_bound {c : ℂ} {m : ℕ} (hm : 0 < m)
    (h : ‖c‖ₑ ^ (2 / m : ℝ) * ENNReal.ofReal ((1 / 50 : ℝ) ^ 2) ≤ 1) : ‖c‖ ≤ 50 ^ m := by
  by_contra hle
  have hlt := not_le.mp hle
  have hpos : (0 : ℝ) < 2 / m := by positivity
  have par_101 : (m : ℝ) * (2 / m) = 2 := by field_simp
  have key : (2500 : ℝ) < ‖c‖ ^ (2 / m : ℝ) := by
    have hlt' := Real.rpow_lt_rpow (by positivity) hlt hpos
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), par_101] at hlt'
    norm_num at hlt'
    exact hlt'
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpos.le,
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one] at h
  norm_num at h
  linarith

theorem differential_absolute_value_bound : global_height_condition_3 := by
  intro pull convergent real_nat_eq valuation_matrix_of_block_normal_form F E _ _ _ g m A σ ι μ η hg hm h_loc_11985 hdisc mat_106 h_loc_18941
  obtain ⟨Ψ, J, y, z, hΨ, hchain, com_102, h_loc_7251⟩ := pull F E g A (InfinitePlace.mk σ).1 ι μ hg h_loc_11985 hdisc
  obtain ⟨B, ev, h_arg_14821, h_arg_4890, hB⟩ := convergent
  obtain ⟨φ, a, b, hb, hrel, h_loc_18941⟩ := h_loc_18941
  have h_le_5631 : ConjugateTorusForms (Algebra.adjoin E (Set.range ι)) {x | ‖σ x‖ ≤ 1} (2 * g) y z := by
    have wed_100 : {x | (InfinitePlace.mk σ).1 x ≤ 1} = {x | ‖σ x‖ ≤ 1} := by
      ext x
      exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (InfinitePlace.apply σ x))
    exact wed_100 ▸ h_loc_7251
  have hR : ∀ f ∈ Algebra.adjoin E (Set.range ι), map_coefficients_additive σ f ∈ B :=
    fun f hf => conjugate_torus_product σ B h_arg_14821 h_arg_4890 h_le_5631 hf
  have hι : ∀ x : A, map_coefficients_additive σ (ι x) ∈ B := fun x => hR _ (Algebra.subset_adjoin ⟨x, rfl⟩)
  have hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B := by
    intro f hf
    obtain ⟨f', hf', -⟩ := (hB ⟨f, hf⟩).2.1
    exact hf' ▸ f'.2
  let χ : ℂ → A →+* ℂ := fun s =>
    (ev s : B →+* ℂ).comp (RingHom.codRestrict ((map_coefficients_additive σ).comp (ι : A →+* E⸨X⸩)) B hι)
  have hχ : ∀ s x, χ s x = ev s ⟨map_coefficients_additive σ (ι x), hι x⟩ := fun _ _ => rfl
  have h_loc_10025 : ∀ s, (χ s).comp (algebraMap F A) = σ.comp (algebraMap F E) := by
    intro s
    ext c
    have : (⟨map_coefficients_additive σ (ι (algebraMap F A c)), hι _⟩ : B) = algebraMap ℂ B (σ (algebraMap F E c)) := by
      apply Subtype.ext
      change map_coefficients_additive σ (ι (algebraMap F A c)) = algebraMap ℂ ℂ⸨X⸩ (σ (algebraMap F E c))
      rw [AlgHom.commutes, iterated_algebra_map_eq_single, map_coefficients_algebra_map]
    show ev s ⟨map_coefficients_additive σ (ι (algebraMap F A c)), hι _⟩ = σ (algebraMap F E c)
    rw [this, AlgHom.commutes]
    rfl
  set U : Set ℂ := ball (0 : ℂ) (1 / 50) \ {0} with hU
  have hUopen : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have h_loc_11555 : U ⊆ ball (0 : ℂ) 1 \ {0} :=
    Set.sdiff_subset_sdiff_left (ball_subset_ball (by norm_num))
  have hinj : ∀ s ∈ U, ∀ s' ∈ U, χ s = χ s' → s = s' := by
    intro s hs s' hs' hss
    have h_loc_19329 : ∀ f (hf : f ∈ Algebra.adjoin E (Set.range ι)),
        ev s ⟨map_coefficients_additive σ f, hR f hf⟩ = ev s' ⟨map_coefficients_additive σ f, hR f hf⟩ := by
      intro f hf
      refine ext_on_mapped_generators σ B (ev s) (ev s') hR ?_ hf
      rintro _ ⟨x, rfl⟩
      exact (hχ s x).symm.trans ((congrArg (fun χ' : A →+* ℂ => χ' x) hss).trans (hχ s' x))
    refine real_nat_eq (2 * g) (map_coefficients_additive σ y) (map_coefficients_additive σ z) s s' (ev s ⟨_, hR y h_le_5631.1⟩)
      (ev s ⟨_, hR z h_le_5631.2.1⟩) (laurent_condition_map_coefficients σ h_le_5631.2.2.1) (laurent_condition_map_coefficients σ h_le_5631.2.2.2.1)
      (fun n => h_le_5631.2.2.2.2.1 n) (fun n => h_le_5631.2.2.2.2.2.1 n) ?_
    intro t ht
    rcases ht with rfl | rfl
    · exact ⟨hs, (hB ⟨_, hR y h_le_5631.1⟩).1 t (h_loc_11555 hs), (hB ⟨_, hR z h_le_5631.2.1⟩).1 t (h_loc_11555 hs)⟩
    · refine ⟨hs', ?_, ?_⟩
      · rw [h_loc_19329 y h_le_5631.1]
        exact (hB ⟨_, hR y h_le_5631.1⟩).1 t (h_loc_11555 hs')
      · rw [h_loc_19329 z h_le_5631.2.1]
        exact (hB ⟨_, hR z h_le_5631.2.1⟩).1 t (h_loc_11555 hs')
  obtain ⟨φ', h_arg_13112, h_arg_13497⟩ := (hB ⟨map_coefficients_additive σ (ι φ), hι φ⟩).2.1
  set ϕ : ℂ → ℂ := fun s => χ s φ with hϕ
  have h_mem_2464 : ∀ s ∈ ball (0 : ℂ) 1 \ {0}, deriv ϕ s = ev s φ' := fun s hs => (h_arg_13497 s hs).deriv
  have hH : map_coefficients_additive σ (Ψ η * J ^ m) ∈ B :=
    coefficient_map_adjoin σ B hderiv ι hι Ψ J hΨ hchain m mat_106.2
  let H : B := ⟨_, hH⟩
  have h_loc_5078 : (⟨map_coefficients_additive σ (ι b), hι b⟩ : B) * H = ⟨map_coefficients_additive σ (ι a), hι a⟩ * φ' ^ m := by
    have height_bound_prod : Ψ b.1 * (Ψ η * J ^ m) = Ψ a.1 * (Ψ (LaurentSeries.derivative F φ.1) * J) ^ m := by
      rw [← mul_assoc, ← map_mul, hrel, map_mul, map_pow, mul_pow, mul_assoc]
    apply Subtype.ext
    change map_coefficients_additive σ (ι b) * map_coefficients_additive σ (Ψ η * J ^ m) = map_coefficients_additive σ (ι a) * (φ' : ℂ⸨X⸩) ^ m
    rw [h_arg_13112, ← hΨ a, ← hΨ b, derivative_map_coefficients, ← hΨ φ, hchain, ← map_pow, ← map_mul, ← map_mul, height_bound_prod]
  have h_le_1937 : (⟨map_coefficients_additive σ (ι b), hι b⟩ : B) ≠ 0 := by
    intro h0
    have h1 : ι b = 0 := map_coefficients_injective σ ((congrArg Subtype.val h0).trans (map_zero _).symm)
    have h2 := (hdisc.2.1 b).2
    rw [h1, HahnSeries.leadingCoeff_zero] at h2
    have h3 : μ ^ (b : F⸨X⸩).order = 0 ∨ b = 0 := by simpa using h2.symm
    exact hb (h3.resolve_left (zpow_ne_zero _ hdisc.1))
  have int_109 := (hB ⟨map_coefficients_additive σ (ι b), hι b⟩).2.2.1 h_le_1937
  obtain ⟨h_arg_9947, h_ne_zero_173⟩ := com_102 m η mat_106.1
  have h_diff_60 := (hB H).2.2.2 (fun n hn => show σ _ = 0 by rw [h_arg_9947 n hn, map_zero])
  let G : ℂ → ENNReal := fun s => ‖χ s a / χ s b‖ₑ ^ (2 / m : ℝ)
  let h : ℂ → ℂ := Function.update (fun s => ev s H) 0 ((H : ℂ⸨X⸩).coeff 0)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ s ∈ U, s ∉ {s | s ∈ ball (0 : ℂ) 1 \ {0} ∧ ev s ⟨map_coefficients_additive σ (ι b), hι b⟩ = 0} →
      ‖h s‖ₑ ^ (2 / m : ℝ) = G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    intro s hs h_ne_zero_1119
    have analytic_polynomial_condition_of_special_linear : ev s ⟨map_coefficients_additive σ (ι b), hι b⟩ ≠ 0 := fun h0 => h_ne_zero_1119 ⟨h_loc_11555 hs, h0⟩
    have h_loc_20898 := congrArg (ev s) h_loc_5078
    simp only [map_mul, map_pow] at h_loc_20898
    have hHs : ev s H = ev s ⟨map_coefficients_additive σ (ι a), hι a⟩ / ev s ⟨map_coefficients_additive σ (ι b), hι b⟩ * (ev s φ') ^ m := by
      rw [div_mul_eq_mul_div, eq_div_iff analytic_polynomial_condition_of_special_linear, mul_comm]
      exact h_loc_20898
    have par_101 : (m : ℝ) * (2 / m) = 2 := by field_simp
    simp only [h, G, Function.update_of_ne (show s ≠ 0 from hs.2), hHs, h_mem_2464 s (h_loc_11555 hs)]
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), enorm_pow, ← ENNReal.rpow_natCast,
      ← ENNReal.rpow_mul, par_101, ENNReal.rpow_two]
    rfl
  have h_diff_23 : DifferentiableOn ℂ ϕ U :=
    fun s hs => (h_arg_13497 s (h_loc_11555 hs)).differentiableAt.differentiableWithinAt
  have h_measurable_38 : AEMeasurable G (volume.restrict U) := by
    have hcont : ∀ x : A, ContinuousOn (fun s => χ s x) U := fun x s hs =>
      ((hB ⟨_, hι x⟩).2.1.choose_spec.2 s (h_loc_11555 hs)).continuousAt.continuousWithinAt
    exact (((hcont a).aemeasurable hUopen.measurableSet).div
      ((hcont b).aemeasurable hUopen.measurableSet)).enorm.pow_const _
  have hsum : ∀ T, ∑' s : {s // s ∈ U ∧ ϕ s = T}, G s ≤
      ∑' x : {x : A →+* ℂ // x.comp (algebraMap F A) = σ.comp (algebraMap F E) ∧ x φ = T},
        ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ) := by
    intro T
    have h_inj_67 : Function.Injective (fun s : {s // s ∈ U ∧ ϕ s = T} =>
        (⟨χ s.1, h_loc_10025 s.1, s.2.2⟩ :
          {x : A →+* ℂ // x.comp (algebraMap F A) = σ.comp (algebraMap F E) ∧ x φ = T})) :=
      fun s s' hss => Subtype.ext (hinj s.1 s.2.1 s'.1 s'.2.1 (congrArg Subtype.val hss))
    exact ENNReal.tsum_comp_le_tsum_of_injective h_inj_67 (fun x => ‖x.1 a / x.1 b‖ₑ ^ (2 / m : ℝ))
  have dedekind_valuation : ∫⁻ s in U, G s * ‖deriv ϕ s‖ₑ ^ 2 ≤ 1 :=
    (valuation_matrix_of_block_normal_form.2 ϕ G U hUopen h_diff_23 h_measurable_38).trans ((lintegral_mono hsum).trans h_loc_18941)
  have h_loc_21451 := valuation_matrix_of_block_normal_form.1 h (1 / 50) (2 / m) (by norm_num) (by positivity)
    (h_diff_60.mono (ball_subset_ball (by norm_num)))
  have hae : U =ᵐ[volume] ball (0 : ℂ) (1 / 50) := sdiff_null_ae_eq_self (measure_singleton 0)
  have hball : ∫⁻ s in ball (0 : ℂ) (1 / 50), ‖h s‖ₑ ^ (2 / m : ℝ) = ∫⁻ s in U, G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    rw [← setLIntegral_congr hae]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hUopen.measurableSet, ae_restrict_of_ae (int_109.ae_notMem volume)] with s hs h_ne_zero_1119
    exact exists_ad_nilpotent_eigenvector_of_row_pairings s hs h_ne_zero_1119
  have h0 : h 0 = σ (μ ^ m * algebraMap F E (η.coeff 0)) := by
    simp only [h, Function.update_self]
    exact congrArg σ h_ne_zero_173
  rw [hball, h0] at h_loc_21451
  exact norm_le_pow_of_enorm_bound hm (h_loc_21451.trans dedekind_valuation)

end w_arith.PolynomialLinearAlgebra_1.DifferentialExactness
