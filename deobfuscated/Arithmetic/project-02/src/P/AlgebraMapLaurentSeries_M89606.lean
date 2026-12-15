import P.ModelLiftingPrinciples_M66940
import P.TorusApproximationOfLinearMaps_M81413
import P.IntegralExtensionComparison_M84796
import P.LaurentSeriesSmulEqMul_M41921

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.LocalGermData
open Genus_1 Genus_1.BaseChange DifferentialExactness DifferentialExactness.IndependentSubmodule

variable {F : Type} [Field F]

private theorem algebra_map_laurent_series {S R : Type} [Field S] [Field R] [Algebra S R] (x : S) :
    algebraMap S R⸨X⸩ x = HahnSeries.C (algebraMap S R x) := by
  rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C, PowerSeries.algebraMap_apply]

private theorem map_order_and_leading_coeff {K K' : Type} [Field K] [Field K'] (φ : K →+* K') (f : K⸨X⸩) :
    (f.map φ).order = f.order ∧ (f.map φ).leadingCoeff = φ f.leadingCoeff := by
  by_cases hf : f = 0
  · subst hf
    have h0 : (0 : K⸨X⸩).map φ = 0 := by ext; simp
    simp [h0]
  have hc : f.coeff f.order ≠ 0 := mt HahnSeries.coeff_order_eq_zero.1 hf
  obtain ⟨h1, h2⟩ := order_and_leading_coeff (x := f.map φ) (n := f.order) (by simpa using hc)
    (fun m hm => by simp [HahnSeries.coeff_eq_zero_of_lt_order hm])
  exact ⟨h1, by rw [h2, HahnSeries.leadingCoeff_eq]; simp⟩

private theorem laurent_condition_base_change (E : Type) [Field E] [Algebra F E] {g : ℕ} {A : Subalgebra F F⸨X⸩}
    (hA : laurent_subalgebra_condition g A) : laurent_subalgebra_condition g (exists_countable_compatible_extension A E) := by
  have key : ∀ k : ℕ, (∃ f ∈ exists_countable_compatible_extension A E, f.order = -(k : ℤ)) ↔ ∃ f ∈ A, f.order = -(k : ℤ) := by
    intro k
    constructor
    · rintro ⟨f, hf, hk⟩
      by_cases h0 : f = 0
      · refine ⟨0, A.zero_mem, ?_⟩
        rw [h0, HahnSeries.order_zero] at hk
        rw [HahnSeries.order_zero]
        exact hk
      · obtain ⟨a, ha, -, hao⟩ := taylor_valuation_estimate E hA.1 hf h0
        exact ⟨a, ha, hao.trans hk⟩
    · rintro ⟨a, ha, hk⟩
      exact ⟨_, map_mem_compatible_extension E ha, (map_order_and_leading_coeff (algebraMap F E) a).1.trans hk⟩
  refine ⟨fun f hf => ?_, ?_⟩
  · by_cases h0 : f = 0
    · simp [h0]
    · obtain ⟨a, ha, -, hao⟩ := taylor_valuation_estimate E hA.1 hf h0
      exact hao ▸ hA.1 a ha
  · have h_loc_4613 : {k : ℕ | ∀ f ∈ exists_countable_compatible_extension A E, f.order ≠ -(k : ℤ)} = {k : ℕ | ∀ f ∈ A, f.order ≠ -(k : ℤ)} := by
      ext k
      have := key k
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h f hf hk
        obtain ⟨f', hf', hk'⟩ := this.2 ⟨f, hf, hk⟩
        exact h f' hf' hk'
      · intro h f hf hk
        obtain ⟨f', hf', hk'⟩ := this.1 ⟨f, hf, hk⟩
        exact h f' hf' hk'
    rw [h_loc_4613]
    exact hA.2

private theorem exists_alg_hom_extension {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {E R : Type} [Field E]
    [CommRing R] [Algebra F E] [Algebra F R] [Algebra E R] [IsScalarTower F E R] (κ : A →ₐ[F] R) :
    ∃ κ' : exists_countable_compatible_extension A E →ₐ[E] R, ∀ a : A, κ' ⟨a.1.map (algebraMap F E), map_mem_compatible_extension E a.2⟩ = κ a := by
  set ψ : TensorProduct F E A →ₐ[E] R :=
    Algebra.TensorProduct.lift (Algebra.ofId E R) κ fun _ _ => Commute.all _ _
  set e := AlgEquiv.ofInjective (laurent_series_base_change_1 A E) (laurent_base_change_injective hA E)
  refine ⟨(ψ.comp e.symm.toAlgHom).comp
    (Subalgebra.equivOfEq _ _ (laurent_base_change_range A E).symm).toAlgHom, fun a => ?_⟩
  have he : (Subalgebra.equivOfEq _ _ (laurent_base_change_range A E).symm ⟨a.1.map (algebraMap F E), map_mem_compatible_extension E a.2⟩) =
      e (1 ⊗ₜ a) := by
    apply Subtype.ext
    change a.1.map (algebraMap F E) = laurent_series_base_change_1 A E (1 ⊗ₜ a)
    rw [laurent_base_change_tmul, one_smul]
  change ψ (e.symm (Subalgebra.equivOfEq _ _ (laurent_base_change_range A E).symm _)) = _
  rw [he, e.symm_apply_apply]
  change Algebra.TensorProduct.lift (Algebra.ofId E R) κ (fun _ _ => Commute.all _ _) (1 ⊗ₜ a) = κ a
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

private theorem leading_coeff_sum_ne_zero {K : Type} [Field K] (s : Finset ℕ) (c : ℕ → K) (b : ℕ → K⸨X⸩)
    (hb : ∀ k ∈ s, b k ≠ 0 ∧ (b k).order = -(k : ℤ)) (hc : ∀ k ∈ s, c k ≠ 0) {k₀ : ℕ} (hk₀ : k₀ ∈ s)
    (hmax : ∀ k ∈ s, k ≤ k₀) :
    (∑ k ∈ s, c k • b k).order = -(k₀ : ℤ) ∧
      (∑ k ∈ s, c k • b k).leadingCoeff = c k₀ * (b k₀).leadingCoeff := by
  have hei_109 : ∀ k ∈ s, ∀ m : ℤ, m < -(k : ℤ) → (b k).coeff m = 0 := fun k hk m hm =>
    HahnSeries.coeff_eq_zero_of_lt_order (by rw [(hb k hk).2]; exact hm)
  have htop : (∑ k ∈ s, c k • b k).coeff (-(k₀ : ℤ)) = c k₀ * (b k₀).leadingCoeff := by
    rw [HahnSeries.coeff_sum, Finset.sum_eq_single k₀]
    · rw [HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.leadingCoeff_eq, (hb k₀ hk₀).2]
    · intro k hk eva_108
      have hlt : k < k₀ := lt_of_le_of_ne (hmax k hk) eva_108
      rw [HahnSeries.coeff_smul, hei_109 k hk _ (by omega), smul_zero]
    · intro h
      exact absurd hk₀ h
  have eva_108 : c k₀ * (b k₀).leadingCoeff ≠ 0 :=
    mul_ne_zero (hc k₀ hk₀) (HahnSeries.leadingCoeff_ne_zero.2 (hb k₀ hk₀).1)
  obtain ⟨h1, h2⟩ := order_and_leading_coeff (htop ▸ eva_108) fun m hm => by
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [HahnSeries.coeff_smul, hei_109 k hk m (lt_of_lt_of_le hm (by have := hmax k hk; omega)), smul_zero]
  exact ⟨h1, h2.trans htop⟩

private theorem series_extension_comparison {g n : ℕ} {A : Subalgebra F F⸨X⸩} (hA : ∀ f ∈ A, f.order ≤ 0) {E E' L : Type}
    [Field E] [Field E'] [Field L] [Algebra F E] [Algebra F E'] [Algebra F L] [Algebra E L] [Algebra E' L]
    [IsScalarTower F E L] [IsScalarTower F E' L] {χ : Fin n → A →ₐ[F] F} {χ' : Fin n → exists_countable_compatible_extension A E →ₐ[E] E}
    (hχ : compatible_character_extensions χ χ') {v : AbsoluteValue E' ℝ} {w : AbsoluteValue L ℝ}
    (hvw : ∀ x, w (algebraMap E' L x) ≤ 1 ↔ v x ≤ 1) {ι : A →ₐ[F] E'⸨X⸩} {μ : E'} (hι : laurent_embedding_bound_1 g χ v ι μ) :
    ∃ ι' : exists_countable_compatible_extension A E →ₐ[E] L⸨X⸩, laurent_embedding_bound_1 g χ' w ι' (algebraMap E' L μ) := by
  classical
  let ρ := laurent_scalar_extension (algebraMap E' L)
  let κ : A →ₐ[F] L⸨X⸩ := AlgHom.mk (ρ.comp (ι : A →+* E'⸨X⸩)) fun r => by
    change ρ (ι (algebraMap F A r)) = _
    rw [AlgHom.commutes, algebra_map_laurent_series, algebra_map_laurent_series, map_series_eq, HahnSeries.map_C,
      ← IsScalarTower.algebraMap_apply]
  obtain ⟨ι', hι'⟩ := exists_laurent_hom_extension hA (E := E) κ
  obtain ⟨P, e, he, hlo_136⟩ := exists_laurent_spanning_family E hA
  let φ : A → exists_countable_compatible_extension A E := fun a => ⟨a.1.map (algebraMap F E), map_mem_compatible_extension E a.2⟩
  have hsum : ∀ d : A →₀ E', ((d.mapRange (algebraMap E' L) (map_zero _)).mapDomain φ).sum (fun a c => c • ι' a) =
      ρ (d.sum fun a c => c • ι a) := by
    intro d
    rw [Finsupp.sum_mapDomain_index (h := fun a (c : L) => c • ι' a) (fun _ => zero_smul _ _)
        (fun _ _ _ => add_smul _ _ _),
      Finsupp.sum_mapRange_index (h := fun a (c : L) => c • ι' (φ a)) (fun _ => zero_smul _ _), Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hι' a, map_series_eq, submodule_map_smul]
    rfl
  have com_102 : ∀ (d : A →₀ E') (i : Fin n),
      ((d.mapRange (algebraMap E' L) (map_zero _)).mapDomain φ).sum (fun a c => c * algebraMap E L (χ' i a)) =
        algebraMap E' L (d.sum fun a c => c * algebraMap F E' (χ i a)) := by
    intro d i
    rw [Finsupp.sum_mapDomain_index (h := fun a (c : L) => c * algebraMap E L (χ' i a)) (fun _ => zero_mul _)
        (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_mapRange_index (h := fun a (c : L) => c * algebraMap E L (χ' i (φ a))) (fun _ => zero_mul _), Finsupp.sum, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hχ i a (φ a) rfl, map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply F E' L]
  refine ⟨ι', (map_ne_zero _).2 hι.1, fun f => ?_, fun k hk => ?_⟩
  · by_cases eq_zero_of_rat_mul_integral : f = 0
    · subst eq_zero_of_rat_mul_integral
      simp
    obtain ⟨l, h_loc_11775, hl⟩ := (Finsupp.mem_span_image_iff_linearCombination E).1 (hlo_136 f.1 f.2)
    have hsupp : ∀ k ∈ l.support, k ∈ P := fun k hk => h_loc_11775 hk
    have hlo_200 : l.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      rintro rfl
      apply eq_zero_of_rat_mul_integral
      ext1
      rw [← hl]
      simp
    set k₀ := l.support.max' hlo_200
    have hk₀ : k₀ ∈ l.support := l.support.max'_mem hlo_200
    have hmax : ∀ k ∈ l.support, k ≤ k₀ := fun k hk => l.support.le_max' k hk
    let b' : ℕ → L⸨X⸩ := fun k => if h : e k ∈ A then κ ⟨e k, h⟩ else 0
    have hb' : ∀ k ∈ l.support, b' k ≠ 0 ∧ (b' k).order = -(k : ℤ) ∧
        (b' k).leadingCoeff = algebraMap E' L μ ^ (-(k : ℤ)) := by
      intro k hk
      have hA' := (he k (hsupp k hk)).1
      obtain ⟨-, ho⟩ := ne_zero_and_order_eq_neg (he k (hsupp k hk)).2
      have hlc : (e k).leadingCoeff = 1 := by
        rw [HahnSeries.leadingCoeff_eq, ho]
        exact (he k (hsupp k hk)).2.1
      obtain ⟨h_le_5710, h_le_1573⟩ := hι.2.1 ⟨e k, hA'⟩
      have hb'k : b' k = (ι ⟨e k, hA'⟩).map (algebraMap E' L) := by simp [b', hA', κ, ρ, map_series_eq]
      obtain ⟨hm1, par_101⟩ := map_order_and_leading_coeff (algebraMap E' L) (ι ⟨e k, hA'⟩)
      have h_ne_zero_1132 : (b' k).leadingCoeff = algebraMap E' L μ ^ (-(k : ℤ)) := by
        rw [hb'k, par_101, h_le_1573]
        simp [ho, hlc]
      refine ⟨?_, by rw [hb'k, hm1, h_le_5710]; exact ho, h_ne_zero_1132⟩
      rw [← HahnSeries.leadingCoeff_ne_zero, h_ne_zero_1132]
      exact zpow_ne_zero _ ((map_ne_zero _).2 hι.1)
    have hb : ∀ k ∈ l.support, (e k).map (algebraMap F E) ≠ 0 ∧ ((e k).map (algebraMap F E)).order = -(k : ℤ) ∧
        ((e k).map (algebraMap F E)).leadingCoeff = 1 := by
      intro k hk
      have hm := laurent_condition_map_2 E (he k (hsupp k hk)).2
      obtain ⟨h0, ho⟩ := ne_zero_and_order_eq_neg hm
      refine ⟨h0, ho, ?_⟩
      rw [HahnSeries.leadingCoeff_eq, ho]
      exact hm.1
    have h_loc_16559 : f.1 = ∑ k ∈ l.support, l k • (e k).map (algebraMap F E) := by
      rw [← hl, Finsupp.linearCombination_apply, Finsupp.sum]
    have hmem : ∀ k ∈ l.support, (e k).map (algebraMap F E) ∈ exists_countable_compatible_extension A E := fun k hk =>
      map_mem_compatible_extension E (he k (hsupp k hk)).1
    have hf : f = ∑ k ∈ l.support.attach,
        algebraMap E (exists_countable_compatible_extension A E) (l k.1) * ⟨(e k.1).map (algebraMap F E), hmem k.1 k.2⟩ := by
      ext1
      rw [h_loc_16559, AddSubmonoidClass.coe_finsetSum,
        ← Finset.sum_attach l.support fun k => l k • (e k).map (algebraMap F E)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [MulMemClass.coe_mul, Subalgebra.coe_algebraMap, algebra_map_mul_laurent_series, Algebra.algebraMap_self,
        RingHom.id_apply]
    have h_loc_149 : ι' f = ∑ k ∈ l.support, algebraMap E L (l k) • b' k := by
      rw [hf, map_sum, ← Finset.sum_attach l.support fun k => algebraMap E L (l k) • b' k]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hA' := (he k.1 (hsupp k.1 k.2)).1
      rw [map_mul, AlgHom.commutes, algebra_map_mul_laurent_series, show b' k.1 = κ ⟨e k.1, hA'⟩ by simp [b', hA'],
        ← hι' ⟨e k.1, hA'⟩]
    have h_ne_zero_618 : ∀ k ∈ l.support, l k ≠ 0 := fun k hk => Finsupp.mem_support_iff.1 hk
    have h_le_1058 := leading_coeff_sum_ne_zero l.support l (fun k => (e k).map (algebraMap F E))
      (fun k hk => ⟨(hb k hk).1, (hb k hk).2.1⟩) h_ne_zero_618 hk₀ hmax
    have h_loc_17390 := leading_coeff_sum_ne_zero l.support (fun k => algebraMap E L (l k)) b'
      (fun k hk => ⟨(hb' k hk).1, (hb' k hk).2.1⟩)
      (fun k hk => (map_ne_zero _).2 (h_ne_zero_618 k hk)) hk₀ hmax
    rw [h_loc_149, h_loc_16559]
    refine ⟨h_loc_17390.1.trans h_le_1058.1.symm, ?_⟩
    rw [h_loc_17390.2, h_le_1058.2, h_le_1058.1, (hb' k₀ hk₀).2.2, (hb k₀ hk₀).2.2, mul_one, mul_comm]
  · obtain ⟨d, pair_eq_code_of_equality, rfl, ho, hlc, wed_100, h_loc_13866⟩ := hι.2.2 k hk
    obtain ⟨hm1, par_101⟩ := map_order_and_leading_coeff (algebraMap E' L) (d.sum fun a c => c • ι a)
    refine ⟨(d.mapRange (algebraMap E' L) (map_zero _)).mapDomain φ, _, rfl, ?_, ?_, fun m => ?_, fun i => ?_⟩
    · rw [hsum, map_series_eq, hm1, ho]
    · rw [hsum, map_series_eq, par_101, hlc, map_one]
    · rw [hsum, map_series_eq, HahnSeries.map_coeff]
      exact (hvw _).2 (wed_100 m)
    · rw [com_102]
      exact (hvw _).2 (h_loc_13866 i)

private theorem marked_subalgebra_character_bound (exists_finsupp_finite_place_exponents : MarkedSubalgebraFamily) {E : Type} [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {g n : ℕ} {A : Subalgebra F F⸨X⸩} {χ : Fin n → A →ₐ[F] F} {χ' : Fin n → exists_countable_compatible_extension A E →ₐ[E] E}
    {h : ℝ} (hA : ∀ f ∈ A, f.order ≤ 0) (hχ : compatible_character_extensions χ χ') (hle : character_height_bound g χ h) :
    character_height_bound g χ' (finrank F E * h) := by
  obtain ⟨E', _, _, _, μ, ν, hμ, hν, hfin, hsum⟩ := hle
  obtain ⟨L, _, _, _, _, _, h1, h2⟩ := adjoin_base_change_eq_top.integral_extension_comparison F E E'
  obtain ⟨hinf, r, hr, h_loc_16559⟩ := exists_finsupp_finite_place_exponents E' L
  obtain ⟨h_loc_13710, det_eq_weight_two_minor⟩ := h_loc_16559 ν hfin
  have hs1 := hinf fun v => Real.log (v (μ v))
  refine ⟨L, inferInstance, inferInstance, inferInstance, fun w => algebraMap E' L (μ (w.comap (algebraMap E' L))),
    fun w => algebraMap E' L (ν (r w)), fun w => ?_, fun w => ?_, h_loc_13710, ?_⟩
  · obtain ⟨ι, hι⟩ := hμ (w.comap (algebraMap E' L))
    exact series_extension_comparison hA hχ (fun x => Iff.rfl) hι
  · obtain ⟨ι, hι⟩ := hν (r w)
    exact series_extension_comparison hA hχ (fun x => hr w x) hι
  · have hrank : (finrank F E' : ℝ) * finrank E' L = finrank F E * finrank E L := by
      exact_mod_cast (finrank_mul_finrank F E' L).trans (finrank_mul_finrank F E L).symm
    have hd := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (finrank E' L) : (0 : ℝ) ≤ finrank E' L)
    change -(∑ w : InfinitePlace L, w.mult * Real.log (w.comap (algebraMap E' L) (μ (w.comap (algebraMap E' L)))) +
      ∑ᶠ w : FinitePlace L, Real.log (w (algebraMap E' L (ν (r w))))) ≤ _
    rw [hs1, det_eq_weight_two_minor]
    linear_combination hd + h * hrank

theorem number_field_absolute_value_bound_12 : number_field_bound_condition_11 := by
  intro _ exists_finsupp_finite_place_exponents F E _ _ _ _ _ g n A χ hA
  choose χ' hχ' using fun i => exists_alg_hom_extension hA.1 (E := E) ((Algebra.ofId F E).comp (χ i))
  have h_loc_19963 : compatible_character_extensions χ χ' := by
    intro i a a' ha
    obtain rfl : a' = ⟨a.1.map (algebraMap F E), map_mem_compatible_extension E a.2⟩ := Subtype.ext ha
    exact hχ' i a
  exact ⟨laurent_condition_base_change E hA, χ', h_loc_19963, fun h hle => marked_subalgebra_character_bound exists_finsupp_finite_place_exponents hA.1 h_loc_19963 hle⟩

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.LocalGermData
