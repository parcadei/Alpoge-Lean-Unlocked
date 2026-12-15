import P.IsMeromorphicUnitAtCusp_M10354
import P.LaurentSeriesSmulEqMul_M41921

noncomputable section
namespace w_arith.SmoothCurve_1.SublatticeShiftAndTailConditions
open PolynomialLinearAlgebra_1 NumberField IntermediateField
open Genus_1 (laurent_series_condition BoundedFiltration)
open DifferentialExactness (laurent_subalgebra_condition ConjugateTorusForms)
open DifferentialExactness.IndependentSubmodule
open LaurentSeries (derivative)
open scoped LaurentSeries

section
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

private lemma coefficient_map_adjoin {F : Type} [Field F] [Algebra F E] {A : Subalgebra F F⸨X⸩} (σ : E →+* ℂ)
    (B : Subalgebra ℂ ℂ⸨X⸩) (hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B) (ι : A →ₐ[F] E⸨X⸩)
    (hR : ∀ f ∈ Algebra.adjoin E (Set.range ι), map_coefficients_additive σ f ∈ B) (Ψ : F⸨X⸩ →+* E⸨X⸩) (J : E⸨X⸩)
    (hΨ : ∀ a : A, Ψ a.1 = ι a)
    (hchain : ∀ f, LaurentSeries.derivative E (Ψ f) = Ψ (LaurentSeries.derivative F f) * J) (m : ℕ) {x : E⸨X⸩}
    (hx : x ∈ Submodule.span (Algebra.adjoin E (Set.range ι))
      (Set.range fun a : Fin m → A => ∏ i, Ψ (LaurentSeries.derivative F (a i).1))) :
    map_coefficients_additive σ (x * J ^ m) ∈ B := by
  have hι : ∀ a : A, map_coefficients_additive σ (ι a) ∈ B := fun a => hR _ (Algebra.subset_adjoin ⟨a, rfl⟩)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    have blo_104 : J ^ m = ∏ _i : Fin m, J := by simp
    rw [blo_104, ← Finset.prod_mul_distrib, map_prod]
    refine prod_mem fun i _ => ?_
    rw [← hchain, hΨ, ← derivative_map_coefficients]
    exact hderiv _ (hι _)
  | zero => simp
  | add x x' _ _ hx hx' =>
    rw [add_mul, map_add]
    exact B.add_mem hx hx'
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc, map_mul]
    exact B.mul_mem (hR r r.2) hx


private lemma order_map_coefficients (σ : E →+* ℂ) (f : E⸨X⸩) : (map_coefficients_additive σ f).order = f.order := by
  by_cases hf : f = 0
  · subst hf; simp
  refine (order_and_leading_coeff ?_ fun m hm => ?_).1
  · rw [coeff_map_add_hom_1, map_ne_zero]
    rw [← HahnSeries.leadingCoeff_eq]
    exact mt HahnSeries.leadingCoeff_eq_zero.1 hf
  · rw [coeff_map_add_hom_1, HahnSeries.coeff_eq_zero_of_lt_order hm, map_zero]

end

private lemma order_of_base_change {F : Type} [Field F] {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0)
    (ρ : F →+* ℂ) (Φ : F⸨X⸩ →+* ℂ⸨X⸩) (hc : ∀ c, Φ (algebraMap F _ c) = algebraMap ℂ _ (ρ c))
    (ho : ∀ a ∈ A, (Φ a).order = a.order) {f : ℂ⸨X⸩} (hf : f ∈ Algebra.adjoin ℂ (Φ '' A)) : f.order ≤ 0 := by
  set V := Submodule.span ℂ ((fun k => Φ (laurent_subalgebra_element A k)) '' {k | series_subalgebra_condition A k}) with hV
  have h1 : ∀ a ∈ A, Φ a ∈ V := by
    intro a ha
    have := mem_span_laurent_basis hA ha
    clear ha
    induction this using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, hk, rfl⟩ := hx
      exact Submodule.subset_span ⟨k, hk, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact V.add_mem hx hy
    | smul c x _ hx =>
      rw [laurent_series_smul_eq_mul, map_mul, hc, ← laurent_series_smul_eq_mul]
      exact V.smul_mem _ hx
  have h2 : ∀ v ∈ V, f * v ∈ V := by
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      intro v wed_100
      induction wed_100 using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k, hk, rfl⟩ := hx
        rw [← map_mul]
        exact h1 _ (A.mul_mem ha (laurent_subalgebra_element_mem A k))
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact V.add_mem hx hy
      | smul c x _ hx =>
        rw [laurent_series_smul_eq_mul, mul_left_comm, ← laurent_series_smul_eq_mul]
        exact V.smul_mem _ hx
    | algebraMap c =>
      intro v wed_100
      rw [← laurent_series_smul_eq_mul]
      exact V.smul_mem _ wed_100
    | add x y _ _ hx hy => intro v wed_100; rw [add_mul]; exact V.add_mem (hx v wed_100) (hy v wed_100)
    | mul x y _ _ hx hy => intro v wed_100; rw [mul_assoc]; exact hx _ (hy v wed_100)
  have h3 : f ∈ V := by simpa using h2 _ (h1 1 A.one_mem)
  by_cases eq_zero_of_rat_mul_integral : f = 0
  · simp [eq_zero_of_rat_mul_integral]
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1 h3
  have eva_108 : l ≠ 0 := by rintro rfl; exact eq_zero_of_rat_mul_integral (by simp)
  have hs : l.support.Nonempty := Finsupp.support_nonempty_iff.2 eva_108
  have hb : ∀ k ∈ l.support, Φ (laurent_subalgebra_element A k) ≠ 0 ∧ (Φ (laurent_subalgebra_element A k)).order = -k := fun k hk => by
    have hm := ne_zero_and_order_eq_neg (laurent_subalgebra_element_normalized (hl hk))
    exact ⟨(map_ne_zero Φ).2 hm.1, (ho _ (laurent_subalgebra_element_mem A k)).trans hm.2⟩
  rw [(order_linear_combination_of_max _ l hb (l.support.max'_mem hs) (fun k hk => l.support.le_max' k hk)).1]
  omega

theorem dedekind_arithmetic_principle : dedekind_domain_arithmetic_condition := by
  intro hG pull convergent clear specializes_to_endomorphism_polynomial g m M N hg
  obtain ⟨c, hc1, hc⟩ := specializes_to_endomorphism_polynomial (2 * g) m M N (by omega)
  refine ⟨c, hc1, ?_⟩
  intro F K _ _ _ _ h_mem_1663 E _ _ j n homogeneous_system_of_integral_extension σ ι μ s τ hτ h_loc_11985 hdisc mem_adjoint_orbit_approximation_1 h_loc_3113
  have hgen := ((hG.algebra_extension_condition F K).1 _).2 ⟨h_mem_1663, rfl⟩
  obtain ⟨hA, -⟩ := hG.absolute_value_extension_laws F K _ j hgen ⟨τ, hτ⟩
  obtain ⟨-, -, hfr⟩ := hG.card_mul_error_le F K _ j hgen ⟨τ, hτ⟩
  have wed_100 : ∀ x, (InfinitePlace.mk σ).1 x = ‖σ x‖ := fun x => InfinitePlace.apply σ x
  obtain ⟨h_le_2929, y, a, e, h_arg_3750, h_loc_1835, ha, h_loc_20170⟩ := clear F E g n m _ homogeneous_system_of_integral_extension (InfinitePlace.mk σ).1 ι μ _ hdisc mem_adjoint_orbit_approximation_1
  obtain ⟨Ψ, J, y₀, z₀, hΨ, hchain, com_102, h_loc_7251⟩ := pull F E g _ (InfinitePlace.mk σ).1 ι μ hg h_loc_11985 h_le_2929
  obtain ⟨B, ev, hconv⟩ := exists_laurent_evaluation convergent
  obtain ⟨h_arg_14821, h_arg_4890, hB⟩ := id hconv
  have h_loc_4613 : {x | (InfinitePlace.mk σ).1 x ≤ 1} = {x | ‖σ x‖ ≤ 1} := by
    ext x
    exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (wed_100 x))
  rw [h_loc_4613] at h_loc_7251 h_loc_1835
  have hR : ∀ f ∈ Algebra.adjoin E (Set.range ι), map_coefficients_additive σ f ∈ B :=
    fun f hf => conjugate_torus_product σ B h_arg_14821 h_arg_4890 h_loc_7251 hf
  have hderiv : ∀ f ∈ B, LaurentSeries.derivative ℂ f ∈ B := by
    intro f hf
    obtain ⟨f', hf', -⟩ := (hB ⟨f, hf⟩).2.1
    exact hf' ▸ f'.2
  let Φ : F⸨X⸩ →+* ℂ⸨X⸩ := (map_coefficients_additive σ).comp Ψ
  let Θ : K →+* ℂ⸨X⸩ := Φ.comp (j : K →+* F⸨X⸩)
  have hΘ : ∀ f, Θ f = map_coefficients_additive σ (Ψ (j f)) := fun _ => rfl
  have h_cont_19 : ∀ c, Φ (algebraMap F _ c) = algebraMap ℂ _ (σ.comp (algebraMap F E) c) := by
    intro c
    have := hΨ (algebraMap F _ c)
    rw [AlgHom.commutes, iterated_algebra_map_eq_single] at this
    change map_coefficients_additive σ (Ψ (algebraMap F _ c)) = _
    rw [show Ψ (algebraMap F _ c) = _ from this, map_coefficients_algebra_map]
    rfl
  have hη : Θ s * derivative ℂ (Θ τ) ^ m = map_coefficients_additive σ (Ψ (j s * derivative F (j τ) ^ m) * J ^ m) := by
    rw [hΘ, hΘ, derivative_map_coefficients, hchain]
    simp only [map_mul, map_pow, mul_pow, mul_assoc]
  obtain ⟨h_arg_9947, h_ne_zero_173⟩ := com_102 m _ mem_adjoint_orbit_approximation_1.1
  have h_loc_24378 : Transcendental F τ := by
    intro halg
    obtain ⟨b, rfl⟩ := h_mem_1663.2 τ halg
    have := h_loc_11985.1 _ ((regular_away_from_pole_algebra j).algebraMap_mem b)
    rw [AlgHom.commutes] at hτ
    omega
  have hU : ∀ {k : ℕ} {w : E⸨X⸩}, laurent_series_condition k w → BoundedFiltration {x | ‖σ x‖ ≤ 1} w → laurent_series_condition_1 k (map_coefficients_additive σ w) :=
    fun h1 h2 => ⟨laurent_condition_map_coefficients σ h1, fun n => h2 n⟩
  have key := hc F K h_mem_1663 B ev (σ.comp (algebraMap F E)) Θ (map_coefficients_additive σ y₀) (map_coefficients_additive σ z₀) s τ hconv
    (RingHom.ext fun b => by
      change Φ (j (algebraMap F K b)) = _
      rw [AlgHom.commutes, h_cont_19]; rfl)
    (hU h_loc_7251.2.2.1 h_loc_7251.2.2.2.2.1) (hU h_loc_7251.2.2.2.1 h_loc_7251.2.2.2.2.2.1) ?_ ?_ h_loc_24378 ?_ h_loc_3113
  · rwa [hη, coeff_map_add_hom_1, h_ne_zero_173] at key
  · intro f hf
    refine order_of_base_change h_loc_11985.1 _ Φ h_cont_19 (fun a ha => ?_) (Algebra.adjoin_le ?_ hf)
    · change (map_coefficients_additive σ (Ψ a)).order = _
      rw [order_map_coefficients, hΨ ⟨a, ha⟩, (h_le_2929.2.1 _).1]
    · have h : ∀ w ∈ Algebra.adjoin E (Set.range ι), map_coefficients_additive σ w ∈ Algebra.adjoin ℂ (Φ '' regular_away_from_pole_algebra j) :=
        fun w hw => map_coefficients_mem_of_mem_adjoin σ _ (by
          rintro _ ⟨b, rfl⟩
          exact Algebra.subset_adjoin ⟨b.1, b.2, congrArg (map_coefficients_additive σ) (hΨ b)⟩) hw
      rintro _ (rfl | rfl)
      exacts [h _ h_loc_7251.1, h _ h_loc_7251.2.1]
  · apply le_antisymm
    · have hyz : ∀ w ∈ Algebra.adjoin E {y₀, z₀}, map_coefficients_additive σ w ∈ ℂ⟮map_coefficients_additive σ y₀, map_coefficients_additive σ z₀⟯ :=
        fun w hw => map_coefficients_mem_of_mem_adjoin σ (ℂ⟮map_coefficients_additive σ y₀, map_coefficients_additive σ z₀⟯).toSubalgebra (by
          rintro _ (rfl | rfl)
          exacts [subset_adjoin ℂ _ (Or.inl rfl), subset_adjoin ℂ _ (Or.inr rfl)]) hw
      have hoff : ∀ f, j f ∈ regular_away_from_pole_algebra j → Θ f ∈ ℂ⟮map_coefficients_additive σ y₀, map_coefficients_additive σ z₀⟯ := by
        intro f hf
        obtain ⟨-, d, hd, has_matrix_derivative_at_ratio, transformed_vector_eigenvalue⟩ := h_loc_7251.2.2.2.2.2.2 (ι ⟨_, hf⟩) (Algebra.subset_adjoin ⟨_, rfl⟩)
        have h1 := hyz _ transformed_vector_eigenvalue
        have h2 := hyz d (Algebra.adjoin_mono (by simp) hd)
        have h3 : Θ f = map_coefficients_additive σ (d * ι ⟨_, hf⟩) / map_coefficients_additive σ d := by
          rw [map_mul, mul_div_cancel_left₀ _ ((map_ne_zero _).2 has_matrix_derivative_at_ratio), ← hΨ, hΘ]
        rw [h3]
        exact div_mem h1 h2
      rw [adjoin_le_iff]
      rintro _ ⟨f, rfl⟩
      obtain ⟨d, has_matrix_derivative_at_ratio, hd, transformed_vector_eigenvalue⟩ := hfr f
      have h3 : Θ f = Θ (d * f) / Θ d := by
        rw [map_mul, mul_div_cancel_left₀ _ ((map_ne_zero _).2 has_matrix_derivative_at_ratio)]
      rw [h3]
      exact div_mem (hoff _ ((hA _).2 ⟨_, transformed_vector_eigenvalue, rfl⟩)) (hoff _ ((hA _).2 ⟨_, hd, rfl⟩))
    · have h : ∀ w ∈ Algebra.adjoin E (Set.range ι), map_coefficients_additive σ w ∈ adjoin ℂ (Set.range Θ) :=
        fun w hw => map_coefficients_mem_of_mem_adjoin σ (adjoin ℂ (Set.range Θ)).toSubalgebra (by
          rintro _ ⟨b, rfl⟩
          obtain ⟨f, -, hf⟩ := (hA b.1).1 b.2
          exact subset_adjoin ℂ _ ⟨f, by rw [hΘ, hf, hΨ]⟩) hw
      rw [adjoin_le_iff]
      rintro _ (rfl | rfl)
      exacts [h _ h_loc_7251.1, h _ h_loc_7251.2.1]
  · rw [hη]
    refine ⟨fun k hk => by rw [coeff_map_add_hom_1, h_arg_9947 k hk, map_zero], map_coefficients_additive σ y, n, e, fun i => σ (a i),
      hU h_arg_3750 h_loc_1835, fun i => wed_100 (a i) ▸ ha i, ?_⟩
    have := coefficient_map_adjoin σ B hderiv ι hR Ψ J hΨ hchain m (h_loc_20170 Ψ hΨ)
    simpa only [map_mul, map_pow, map_prod, map_sub, map_coefficients_algebra_map, mul_assoc] using this

end w_arith.SmoothCurve_1.SublatticeShiftAndTailConditions
