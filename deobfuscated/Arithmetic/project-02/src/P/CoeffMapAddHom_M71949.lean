import P.ModelLiftingPrinciples_M66940

noncomputable section

open NumberField MeasureTheory Metric
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.LocalGermData
open Genus_1 (laurent_series_condition BoundedFiltration)
open DifferentialExactness (laurent_subalgebra_condition ConjugateTorusForms ring_lift_compatible laurent_series_evaluation laurent_sum_parameter_uniqueness exists_valued_linear_form_bounds)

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

private lemma of_power_series_coeff_neg_1 (p : PowerSeries ℂ) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff n = 0 := by
  have := PowerSeries.coeff_coe (f := p) n
  rw [ite_eq_left hn] at this
  exact this

private lemma hahn_coeff_zero_of_power_series (p : PowerSeries ℂ) :
    (HahnSeries.ofPowerSeries ℤ ℂ p).coeff 0 = PowerSeries.constantCoeff p := by
  have := LaurentSeries.coeff_coe_powerSeries p 0
  simpa using this

private lemma of_power_series_mk_coeff (x : ℂ⸨X⸩) (hx : ∀ n < 0, x.coeff n = 0) :
    HahnSeries.ofPowerSeries ℤ ℂ (PowerSeries.mk fun k => x.coeff k) = x := by
  ext n
  have := PowerSeries.coeff_coe (f := PowerSeries.mk fun k : ℕ => x.coeff k) n
  refine this.trans ?_
  split_ifs with hn
  · exact (hx n hn).symm
  · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (not_lt.mp hn)]

private lemma coeff_monomial_pow_mul (k : ℕ) (f : ℂ⸨X⸩) (n : ℤ) :
    (HahnSeries.single (1 : ℤ) (1 : ℂ) ^ k * f).coeff n = f.coeff (n - k) := by
  rw [HahnSeries.single_pow, HahnSeries.coeff_single_mul, one_pow, one_mul, nsmul_one]

private lemma coeff_laurent_constant (r : ℂ) (n : ℤ) : (algebraMap ℂ ℂ⸨X⸩ r).coeff n = if n = 0 then r else 0 := by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single]
  by_cases hn : n = 0 <;> simp [hn]

private lemma has_sum_single_one (s : ℂ) :
    HasSum (fun n : ℤ => (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff n * s ^ n) s := by
  have h : (fun n : ℤ => (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff n * s ^ n) = fun n => if n = 1 then s else 0 := by
    ext n
    rw [HahnSeries.coeff_single]
    split_ifs with hn <;> simp [hn]
  rw [h]
  exact hasSum_ite_eq 1 s

private lemma norm_series_ge_of_small_argument {c : ℤ → ℂ} {s w : ℂ} (hneg : ∀ n < 0, c n = 0) (h0 : c 0 = 1)
    (hle : ∀ n, ‖c n‖ ≤ 1) (hs : ‖s‖ < 1 / 50) (hw : HasSum (fun n => c n * s ^ n) w) : 48 / 49 ≤ ‖w‖ := by
  set r := ‖s‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := by linarith
  have hg : HasSum (fun n : ℤ => if 0 < n then r ^ n else 0) (r * (1 - r)⁻¹) := by
    have h_loc_17783 := (hasSum_geometric_of_lt_one hr0 hr1).mul_left r
    have hinj : Function.Injective (fun k : ℕ => (k : ℤ) + 1) := fun a b h => by simpa using h
    rw [← hinj.hasSum_iff]
    · convert h_loc_17783 using 1
      ext k
      simp only [Function.comp_apply]
      rw [ite_eq_left (by omega), ← Nat.cast_succ, zpow_natCast, pow_succ, mul_comm]
    · intro n hn
      rw [ite_eq_right]
      intro hpos
      exact hn ⟨(n - 1).toNat, by simp only; omega⟩
  have hdiff : HasSum (fun n => c n * s ^ n - if n = 0 then 1 else 0) (w - 1) := hw.sub (hasSum_ite_eq 0 1)
  have hbound := hdiff.norm_le_of_bounded hg fun n => by
    rcases lt_trichotomy n 0 with hn | rfl | hn
    · rw [hneg n hn, ite_eq_right hn.ne, ite_eq_right (not_lt.mpr hn.le)]
      simp
    · simp [h0]
    · rw [ite_eq_right hn.ne', sub_zero, ite_eq_left hn, norm_mul, norm_zpow]
      exact mul_le_of_le_one_left (zpow_nonneg hr0 _) (hle n)
  have hq : r * (1 - r)⁻¹ ≤ 1 / 49 := by
    rw [← div_eq_mul_inv, div_le_iff₀ (by linarith)]
    linarith
  have h1 := norm_sub_norm_le (1 : ℂ) w
  rw [norm_sub_rev] at h1
  norm_num at h1
  linarith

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

theorem archimedean_series_estimate : absolute_value_condition_71 := by
  intro pull convergent real_nat_eq valuation_matrix_of_block_normal_form clear F E _ _ _ g n m A homogeneous_system_of_integral_extension σ ι μ η hg hm h_loc_11985 hdisc mem_adjoint_orbit_approximation_1 h_loc_18941
  have wed_100 : ∀ x, (InfinitePlace.mk σ).1 x = ‖σ x‖ := fun x => InfinitePlace.apply σ x
  obtain ⟨h_le_2929, y, c, N, h_arg_3750, h_loc_1835, hc, h_loc_20170⟩ := clear F E g n m A homogeneous_system_of_integral_extension (InfinitePlace.mk σ).1 ι μ η hdisc mem_adjoint_orbit_approximation_1
  obtain ⟨Ψ, J, y₀, z₀, hΨ, hchain, com_102, h_loc_7251⟩ := pull F E g A (InfinitePlace.mk σ).1 ι μ hg h_loc_11985 h_le_2929
  obtain ⟨B, ev, h_arg_14821, h_arg_4890, hB⟩ := convergent
  obtain ⟨φ, a, b, hb, hrel, h_loc_18941⟩ := h_loc_18941
  have h_le_5631 : ConjugateTorusForms (Algebra.adjoin E (Set.range ι)) {x | ‖σ x‖ ≤ 1} (2 * g) y₀ z₀ := by
    have h_loc_4613 : {x | (InfinitePlace.mk σ).1 x ≤ 1} = {x | ‖σ x‖ ≤ 1} := by
      ext x
      exact Iff.of_eq (congrArg (· ≤ (1 : ℝ)) (wed_100 x))
    exact h_loc_4613 ▸ h_loc_7251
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
    refine real_nat_eq (2 * g) (map_coefficients_additive σ y₀) (map_coefficients_additive σ z₀) s s' (ev s ⟨_, hR y₀ h_le_5631.1⟩)
      (ev s ⟨_, hR z₀ h_le_5631.2.1⟩) (laurent_condition_map_coefficients σ h_le_5631.2.2.1) (laurent_condition_map_coefficients σ h_le_5631.2.2.2.1)
      (fun n => h_le_5631.2.2.2.2.1 n) (fun n => h_le_5631.2.2.2.2.2.1 n) ?_
    intro t ht
    rcases ht with rfl | rfl
    · exact ⟨hs, (hB ⟨_, hR y₀ h_le_5631.1⟩).1 t (h_loc_11555 hs), (hB ⟨_, hR z₀ h_le_5631.2.1⟩).1 t (h_loc_11555 hs)⟩
    · refine ⟨hs', ?_, ?_⟩
      · rw [h_loc_19329 y₀ h_le_5631.1]
        exact (hB ⟨_, hR y₀ h_le_5631.1⟩).1 t (h_loc_11555 hs')
      · rw [h_loc_19329 z₀ h_le_5631.2.1]
        exact (hB ⟨_, hR z₀ h_le_5631.2.1⟩).1 t (h_loc_11555 hs')
  obtain ⟨φ', h_arg_13112, h_arg_13497⟩ := (hB ⟨map_coefficients_additive σ (ι φ), hι φ⟩).2.1
  set ϕ : ℂ → ℂ := fun s => χ s φ with hϕ
  have h_mem_2464 : ∀ s ∈ ball (0 : ℂ) 1 \ {0}, deriv ϕ s = ev s φ' := fun s hs => (h_arg_13497 s hs).deriv
  set Hc : ℂ⸨X⸩ := map_coefficients_additive σ (Ψ η * J ^ m) with h_loc_1738
  obtain ⟨h_arg_9947, h_ne_zero_173⟩ := com_102 m η mem_adjoint_orbit_approximation_1.1
  have h_lt_216 : ∀ k < 0, Hc.coeff k = 0 := fun k hk => by
    rw [h_loc_1738, coeff_map_add_hom_1, h_arg_9947 k hk, map_zero]
  have h_mem_1670 : map_coefficients_additive σ (ι b) * Hc = map_coefficients_additive σ (ι a) * (φ' : ℂ⸨X⸩) ^ m := by
    have height_bound_prod : Ψ b.1 * (Ψ η * J ^ m) = Ψ a.1 * (Ψ (LaurentSeries.derivative F φ.1) * J) ^ m := by
      rw [← mul_assoc, ← map_mul, hrel, map_mul, map_pow, mul_pow, mul_assoc]
    rw [h_loc_1738, h_arg_13112, ← hΨ a, ← hΨ b, derivative_map_coefficients, ← hΨ φ, hchain, ← map_pow, ← map_mul, ← map_mul, height_bound_prod]
  set sequence_index_bound : ℂ⸨X⸩ := HahnSeries.single (1 : ℤ) (1 : ℂ) with hXs
  have hX : sequence_index_bound ∈ B := h_arg_14821 _ fun k => by
    show ‖sequence_index_bound.coeff k‖ ≤ 1
    rw [hXs, HahnSeries.coeff_single]
    split_ifs <;> simp
  have h_loc_15048 : ∀ k, ‖σ (y.coeff k)‖ ≤ 1 := fun k => by
    have := h_loc_1835 k
    simp only [Set.mem_ofPred_eq, wed_100] at this
    exact this
  have hy : map_coefficients_additive σ y ∈ B := h_arg_14821 _ fun k => h_loc_15048 k
  let SiegelGeometryCoreHypotheses : B := ⟨sequence_index_bound, hX⟩
  let rank_bound : B := ⟨map_coefficients_additive σ y, hy⟩
  set K := 2 * g * n * N with hK
  let Alg_100 : B := SiegelGeometryCoreHypotheses ^ K * (∏ i, (rank_bound - algebraMap ℂ B (σ (c i)))) ^ N
  let S : Fin n → ℂ⸨X⸩ := fun i => sequence_index_bound ^ (2 * g) * (map_coefficients_additive σ y - algebraMap ℂ ℂ⸨X⸩ (σ (c i)))
  have hg0 : ((2 * g : ℕ) : ℤ) ≠ 0 := by omega
  have h_lt_676 : ∀ i, ∀ k < 0, (S i).coeff k = 0 := by
    intro i k hk
    simp only [S]
    rw [coeff_monomial_pow_mul, HahnSeries.coeff_sub, coeff_laurent_constant, ite_eq_right (by omega), coeff_map_add_hom_1,
      h_arg_3750.2 _ (by omega), map_zero, sub_zero]
  have hS0 : ∀ i, (S i).coeff 0 = 1 := by
    intro i
    simp only [S]
    rw [coeff_monomial_pow_mul, HahnSeries.coeff_sub, coeff_laurent_constant, ite_eq_right (by omega), coeff_map_add_hom_1, zero_sub,
      h_arg_3750.1, map_one, sub_zero]
  let p : Fin n → PowerSeries ℂ := fun i => PowerSeries.mk fun k => (S i).coeff k
  have hp : ∀ i, HahnSeries.ofPowerSeries ℤ ℂ (p i) = S i := fun i => of_power_series_mk_coeff _ (h_lt_676 i)
  have hp0 : ∀ i, PowerSeries.constantCoeff (p i) = 1 := fun i => by
    rw [← hahn_coeff_zero_of_power_series, hp, hS0]
  let h_loc_20596 : PowerSeries ℂ := PowerSeries.mk fun k => Hc.coeff k
  have h_loc_12330 : HahnSeries.ofPowerSeries ℤ ℂ h_loc_20596 = Hc := of_power_series_mk_coeff _ h_lt_216
  have hQ : (Alg_100 : ℂ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℂ ((∏ i, p i) ^ N) := by
    rw [map_pow, map_prod]
    simp only [hp, S, Alg_100, SiegelGeometryCoreHypotheses, rank_bound]
    push_cast
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, ← pow_mul,
      ← pow_mul, hK, mul_assoc (2 * g) n N]
  have h_ne_zero_368 : (Alg_100 : ℂ⸨X⸩).coeff 0 = 1 := by
    rw [hQ, hahn_coeff_zero_of_power_series, map_pow, map_prod]
    simp [hp0]
  have h_mem_700 : map_coefficients_additive σ ((∏ i, (y - algebraMap E E⸨X⸩ (c i))) ^ N * Ψ η * J ^ m) ∈ B :=
    coefficient_map_adjoin σ B hderiv ι hR Ψ J hΨ hchain m (h_loc_20170 Ψ hΨ)
  let h_loc_14864 : B := SiegelGeometryCoreHypotheses ^ K * ⟨_, h_mem_700⟩
  have h_loc_11784 : (h_loc_14864 : ℂ⸨X⸩) = (Alg_100 : ℂ⸨X⸩) * Hc := by
    simp only [h_loc_14864, Alg_100, SiegelGeometryCoreHypotheses, rank_bound, h_loc_1738]
    push_cast
    simp only [map_mul, map_pow, map_prod, map_sub, map_coefficients_algebra_map]
    ring
  have h_loc_22100 : (h_loc_14864 : ℂ⸨X⸩) = HahnSeries.ofPowerSeries ℤ ℂ ((∏ i, p i) ^ N * h_loc_20596) := by
    rw [h_loc_11784, hQ, map_mul, h_loc_12330]
  have h_loc_24261 : (h_loc_14864 : ℂ⸨X⸩).coeff 0 = σ (μ ^ m * algebraMap F E (η.coeff 0)) := by
    rw [h_loc_22100, hahn_coeff_zero_of_power_series, map_mul, ← hahn_coeff_zero_of_power_series, ← hahn_coeff_zero_of_power_series, ← hQ,
      h_ne_zero_368, h_loc_12330, one_mul, h_loc_1738, coeff_map_add_hom_1, h_ne_zero_173]
  have h_loc_16563 : ∀ s ∈ U, ev s SiegelGeometryCoreHypotheses = s := fun s hs => ((hB SiegelGeometryCoreHypotheses).1 s (h_loc_11555 hs)).unique (has_sum_single_one s)
  have h_loc_21877 : ∀ s ∈ U, 1 < ‖ev s rank_bound‖ := by
    intro s hs
    have hsr : ‖s‖ < 1 / 50 := mem_ball_zero_iff.mp hs.1
    have hXY : ((SiegelGeometryCoreHypotheses ^ (2 * g) * rank_bound : B) : ℂ⸨X⸩) = sequence_index_bound ^ (2 * g) * map_coefficients_additive σ y := rfl
    have hw := norm_series_ge_of_small_argument (c := fun k => ((SiegelGeometryCoreHypotheses ^ (2 * g) * rank_bound : B) : ℂ⸨X⸩).coeff k) (s := s)
      (fun k hk => by
        simp only [hXY]
        rw [coeff_monomial_pow_mul, coeff_map_add_hom_1, h_arg_3750.2 _ (by omega), map_zero])
      (by simp only [hXY]; rw [coeff_monomial_pow_mul, coeff_map_add_hom_1, zero_sub, h_arg_3750.1, map_one])
      (fun k => by simp only [hXY]; rw [coeff_monomial_pow_mul, coeff_map_add_hom_1]; exact h_loc_15048 _)
      hsr ((hB (SiegelGeometryCoreHypotheses ^ (2 * g) * rank_bound)).1 s (h_loc_11555 hs))
    rw [map_mul, map_pow, h_loc_16563 s hs, norm_mul, norm_pow] at hw
    have ten_101 : ‖s‖ ^ (2 * g) ≤ ‖s‖ := pow_le_of_le_one (norm_nonneg _) (by linarith) (by omega)
    by_contra ht
    rw [not_lt] at ht
    have := mul_le_mul_of_nonneg_left ht (pow_nonneg (norm_nonneg s) (2 * g))
    linarith
  have h_ne_zero_514 : ∀ s ∈ U, ev s Alg_100 ≠ 0 := by
    intro s hs
    simp only [Alg_100, map_mul, map_pow, map_prod, map_sub, AlgHom.commutes, h_loc_16563 s hs]
    refine mul_ne_zero (pow_ne_zero _ hs.2) (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun i _ => ?_))
    refine sub_ne_zero.mpr fun h => ?_
    have h1 := h_loc_21877 s hs
    have h2 : ‖σ (c i)‖ ≤ 1 := by rw [← wed_100]; exact hc i
    rw [h] at h1
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h1
    linarith
  have hf₁ := (hB h_loc_14864).2.2.2 (fun k hk => by rw [h_loc_22100]; exact of_power_series_coeff_neg_1 _ hk)
  have hf₂ := (hB Alg_100).2.2.2 (fun k hk => by rw [hQ]; exact of_power_series_coeff_neg_1 _ hk)
  let f₁ : ℂ → ℂ := Function.update (ev · h_loc_14864) 0 ((h_loc_14864 : ℂ⸨X⸩).coeff 0)
  let f₂ : ℂ → ℂ := Function.update (ev · Alg_100) 0 ((Alg_100 : ℂ⸨X⸩).coeff 0)
  have h_mem_1816 : ∀ s ∈ ball (0 : ℂ) (1 / 50), f₂ s ≠ 0 := by
    intro s hs
    by_cases h0 : s = 0
    · subst h0
      simp only [f₂, Function.update_self, h_ne_zero_368]
      exact one_ne_zero
    · simp only [f₂, Function.update_of_ne h0]
      exact h_ne_zero_514 s ⟨hs, h0⟩
  let h : ℂ → ℂ := fun s => f₁ s / f₂ s
  have hsub : ball (0 : ℂ) (1 / 50) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have h_diff_60 : DifferentiableOn ℂ h (ball (0 : ℂ) (1 / 50)) := (hf₁.mono hsub).div (hf₂.mono hsub) h_mem_1816
  have h_le_1937 : (⟨map_coefficients_additive σ (ι b), hι b⟩ : B) ≠ 0 := by
    intro h0
    have h1 : ι b = 0 := map_coefficients_injective σ ((congrArg Subtype.val h0).trans (map_zero _).symm)
    have h2 := (h_le_2929.2.1 b).2
    rw [h1, HahnSeries.leadingCoeff_zero] at h2
    have h3 : μ ^ (b : F⸨X⸩).order = 0 ∨ b = 0 := by simpa using h2.symm
    exact hb (h3.resolve_left (zpow_ne_zero _ h_le_2929.1))
  have int_109 := (hB ⟨map_coefficients_additive σ (ι b), hι b⟩).2.2.1 h_le_1937
  have h_loc_5078 : (⟨map_coefficients_additive σ (ι b), hι b⟩ : B) * h_loc_14864 = ⟨map_coefficients_additive σ (ι a), hι a⟩ * Alg_100 * φ' ^ m := by
    apply Subtype.ext
    change map_coefficients_additive σ (ι b) * (h_loc_14864 : ℂ⸨X⸩) = map_coefficients_additive σ (ι a) * (Alg_100 : ℂ⸨X⸩) * (φ' : ℂ⸨X⸩) ^ m
    rw [h_loc_11784, mul_left_comm, h_mem_1670]
    ring
  let G : ℂ → ENNReal := fun s => ‖χ s a / χ s b‖ₑ ^ (2 / m : ℝ)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ s ∈ U, s ∉ {s | s ∈ ball (0 : ℂ) 1 \ {0} ∧ ev s ⟨map_coefficients_additive σ (ι b), hι b⟩ = 0} →
      ‖h s‖ₑ ^ (2 / m : ℝ) = G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    intro s hs h_ne_zero_1119
    have analytic_polynomial_condition_of_special_linear : ev s ⟨map_coefficients_additive σ (ι b), hι b⟩ ≠ 0 := fun h0 => h_ne_zero_1119 ⟨h_loc_11555 hs, h0⟩
    have hQs := h_ne_zero_514 s hs
    have h_loc_20898 := congrArg (ev s) h_loc_5078
    simp only [map_mul, map_pow] at h_loc_20898
    have hHs : h s = ev s ⟨map_coefficients_additive σ (ι a), hι a⟩ / ev s ⟨map_coefficients_additive σ (ι b), hι b⟩ * (ev s φ') ^ m := by
      simp only [h, f₁, f₂, Function.update_of_ne (show s ≠ 0 from hs.2)]
      rw [div_mul_eq_mul_div, div_eq_div_iff hQs analytic_polynomial_condition_of_special_linear]
      linear_combination h_loc_20898
    have par_101 : (m : ℝ) * (2 / m) = 2 := by field_simp
    simp only [G, hHs, h_mem_2464 s (h_loc_11555 hs)]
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
  have h_loc_21451 := valuation_matrix_of_block_normal_form.1 h (1 / 50) (2 / m) (by norm_num) (by positivity) h_diff_60
  have hae : U =ᵐ[volume] ball (0 : ℂ) (1 / 50) := sdiff_null_ae_eq_self (measure_singleton 0)
  have hball : ∫⁻ s in ball (0 : ℂ) (1 / 50), ‖h s‖ₑ ^ (2 / m : ℝ) = ∫⁻ s in U, G s * ‖deriv ϕ s‖ₑ ^ 2 := by
    rw [← setLIntegral_congr hae]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hUopen.measurableSet, ae_restrict_of_ae (int_109.ae_notMem volume)] with s hs h_ne_zero_1119
    exact exists_ad_nilpotent_eigenvector_of_row_pairings s hs h_ne_zero_1119
  have h0 : h 0 = σ (μ ^ m * algebraMap F E (η.coeff 0)) := by
    simp only [h, f₁, f₂, Function.update_self, h_ne_zero_368, h_loc_24261, div_one]
  rw [hball, h0] at h_loc_21451
  exact norm_le_pow_of_enorm_bound hm (h_loc_21451.trans dedekind_valuation)

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.LocalGermData
