import P.RangeEqInsertRangeSuccAbove_M26723
import P.SpanPrimeEqMinimalPrime_M06219
import P.DifferentialsOfMaximalIdealGenerators_M13064
import P.SpecMapSubalgebraCondition_M58140
import P.GaloisRestrictionProperties_M19316

noncomputable section

open CategoryTheory AlgebraicGeometry w_arith.V.SchemeSetting_1 MvPolynomial

namespace w_arith.Hyperbolic_1.Log_1

namespace SchemePrimeIdeals

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem mem_germ_iff_exists_fraction (Y : ProjectiveImageCriterion k K) (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b))
    (w : K) : w ∈ Y.localRing_1 b q ↔ ∃ t, localization_to_field (Y.exists_chart_for_parameter_fiber b) q t = w := by
  constructor
  · rintro ⟨s, hs, hlo_119⟩
    refine ⟨IsLocalization.mk' (Localization.AtPrime q.asIdeal) (⟨_, hlo_119⟩ : Y.exists_chart_for_parameter_fiber b)
      (⟨s, hs⟩ : q.asIdeal.primeCompl), ?_⟩
    rw [localization_to_field, IsLocalization.lift_mk'_spec]
    rfl
  · rintro ⟨t, rfl⟩
    obtain ⟨⟨a, s⟩, hst⟩ := IsLocalization.surj q.asIdeal.primeCompl t
    refine ⟨s, s.2, ?_⟩
    have h := congrArg (localization_to_field (Y.exists_chart_for_parameter_fiber b) q) hst
    rw [map_mul, prime_retraction_algebra_map, prime_retraction_algebra_map] at h
    rw [mul_comm, h]
    exact a.2

theorem exists_smooth_blowup_sequence [CharZero k] (h_loc_5310 : height_growth_condition) {Y₀ : ProjectiveImageCriterion k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} (hY : GaloisRestrictionWitness Y₀ f) :
    ∃ t : SchemeGeometry_7.BlowupSequence_1 X, Nonempty t.top ∧ Smooth (t.terminal_tower_map ≫ f) := by
  obtain ⟨R, hR⟩ := h_loc_5310
  obtain ⟨h₁, h₂, h₃, h₄⟩ := ReducedSchemes.galois_restriction_properties hY
  obtain ⟨eval2_smul_of_is_homogeneous, -, hiso, -, -, -⟩ := hR k X f
  obtain ⟨p, hp⟩ := (f.dense_smoothLocus_of_perfectField).nonempty
  exact ⟨R k X f,
    ⟨(Scheme.Opens.ι _).base ((inv ((R k X f).terminal_tower_map ∣_ f.smoothLocus)).base ⟨p, hp⟩)⟩, eval2_smul_of_is_homogeneous⟩

theorem smooth_chart_algebraicity {Y : ProjectiveImageCriterion k K} {X : Scheme.{0}} {F : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ X}
    (hι : chart_morphism_condition Y F η ι) (hs : Smooth F) (b : Fin (Y.M + 1)) :
    Algebra.Smooth k (Y.exists_chart_for_parameter_fiber b) := by
  have := (hι.1 b).1
  have hs' : Smooth (ι b ≫ F) := inferInstance
  rw [(hι.1 b).2.1, HasRingHomProperty.Spec_iff (P := @Smooth)] at hs'
  exact RingHom.smooth_algebraMap.mp hs'

theorem quasi_compact_of_chart_cover {Y : ProjectiveImageCriterion k K} {X : Scheme.{0}}
    {F : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    {ι : ∀ b, Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ X} (hι : chart_morphism_condition Y F η ι) : QuasiCompact F :=
  (ReducedSchemes.galois_restriction_properties ⟨ι, η, hι⟩).2.1

theorem scheme_polynomial_system_transfer {Y₀ : ProjectiveImageCriterion k K} {X₀ : Scheme.{0}} {f₀ : X₀ ⟶ Spec (CommRingCat.of k)}
    {h_loc_230 : Spec (CommRingCat.of K) ⟶ X₀} {ι₀ : ∀ b, Spec (CommRingCat.of (Y₀.exists_chart_for_parameter_fiber b)) ⟶ X₀}
    (hc₀ : chart_morphism_condition Y₀ f₀ h_loc_230 ι₀) (hg₀ : polynomial_system_point_condition h_loc_230) {s d : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {J₀ : X₀.IdealSheafData}
    (hJ₀ : ∀ (x : X₀) (c : Fin (Y₀.M + 1)) (q : PrimeSpectrum (Y₀.exists_chart_for_parameter_fiber c)), (ι₀ c).base q = x →
      ∃ e : Fin s → X₀.presheaf.stalk x,
        (∀ l, stalk_to_generic_field h_loc_230 hg₀ x (e l) = aeval Y₀.x (g l) / Y₀.x c ^ d) ∧
        ideal_sheaf_stalk J₀ x = Ideal.span (Set.range e))
    (eva_108 : ∃ l, aeval Y₀.x (g l) ≠ 0) {X₁ : Scheme.{0}} (π : X₁ ⟶ X₀)
    {η₁ : Spec (CommRingCat.of K) ⟶ X₁} (hg₁ : polynomial_system_point_condition η₁) (hπ : η₁ ≫ π = h_loc_230) : J₀.comap π ≠ ⊥ := by
  intro hbot
  set x₁ := η₁.base (universal_witt_vectors K)
  obtain ⟨-, hcov, -⟩ := hc₀
  obtain ⟨c, q, hq⟩ := hcov (π.base x₁)
  obtain ⟨e, he, hE⟩ := hJ₀ _ c q hq
  obtain ⟨l, hl⟩ := eva_108
  have h0 : ideal_sheaf_stalk (J₀.comap π) x₁ = ⊥ := by rw [hbot, ideal_sheaf_stalk_bot]
  rw [stalk_comap_eq_map, hE] at h0
  have hmem : (π.stalkMap x₁).hom (e l) ∈ (Ideal.span (Set.range e)).map (π.stalkMap x₁).hom :=
    Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨l, rfl⟩)
  rw [h0, Ideal.mem_bot] at hmem
  have := stalk_map_generic_compatibility π hg₀ hg₁ hπ x₁ (e l)
  rw [hmem, map_zero, he] at this
  exact div_ne_zero hl (pow_ne_zero _ (Y₀.x_ne c)) this.symm

theorem smooth_parameter_chart_at_prime [CharZero k] {X : Scheme.{0}} [IsIntegral X] {η : Spec (CommRingCat.of K) ⟶ X}
    (hη : polynomial_system_point_condition η) {Y : ProjectiveImageCriterion k K} {n s d : ℕ} (hK : HasTrdeg_1 k K n) (b : Fin (Y.M + 1))
    [Algebra.Smooth k (Y.exists_chart_for_parameter_fiber b)] (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)) (hq : q.asIdeal.IsMaximal)
    (y : X)
    (e : X.presheaf.stalk y ≃+* Localization.AtPrime q.asIdeal)
    (he : ∀ r, localization_to_field (Y.exists_chart_for_parameter_fiber b) q (e r) = stalk_to_generic_field η hη y r)
    (ε : Fin s → X.presheaf.stalk y) (h : X.presheaf.stalk y) (h0 : h ≠ 0)
    (h_loc_13119 : Ideal.span (Set.range ε) = Ideal.span {h})
    (hreg : IsRegularLocalRing (X.presheaf.stalk y)) {m : ℕ} (z : Fin m → X.presheaf.stalk y)
    (hz : SchemeGeometry_7.local_coordinate_condition _ m z) (S : Finset (Fin m))
    (h_loc_1568 : (Ideal.span {h}).radical = Ideal.span {∏ i ∈ S, z i})
    (v : K) (wed_100 : v ∈ Y.localRing_1 b q) (hv' : v⁻¹ ∈ Y.localRing_1 b q) (height_cons_one_le_sum : v ≠ 0)
    (G : Fin s → K) (hG : ∀ l, G l = stalk_to_generic_field η hη y (ε l) * v ^ d) :
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), (∀ i, z i ∈ Y.localRing_1 b q ∧ z i ≠ 0 ∧
        ∀ w ∈ Y.localRing_1 b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.localRing_1 b q →
          w / z i ∈ Y.localRing_1 b q) ∧
      (∀ w ∈ Y.localRing_1 b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.localRing_1 b q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
      G l ≠ 0 ∧ (∏ i, z i ^ a i) / G l ∈ Y.localRing_1 b q ∧
        ∀ l', G l' / ∏ i, z i ^ a i ∈ Y.localRing_1 b q := by
  classical
  have hφ : Function.Injective (stalk_to_generic_field η hη y) := stalk_to_generic_injective η hη y
  set φ := stalk_to_generic_field η hη y with h_loc_3056
  have hO : ∀ w, w ∈ Y.localRing_1 b q ↔ ∃ r, φ r = w := by
    intro w
    rw [mem_germ_iff_exists_fraction]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨e.symm t, by rw [← he, RingEquiv.apply_symm_apply]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨e r, he r⟩
  have hmn : m = n := by
    have hL : IsRegularLocalRing (Localization.AtPrime q.asIdeal) :=
      IsRegularLocalRing.of_ringEquiv e
    have h3 := hL.spanFinrank_maximalIdeal
    rw [localized_maximal_ideal_property Y hK b q hq, ← ringKrullDim_eq_of_ringEquiv e, ← hz.2] at h3
    exact_mod_cast h3.symm
  subst hmn
  have hp : ∀ i, Prime (z i) := local_coordinate_prime hz
  have hnd : ∀ i j, i ≠ j → ¬ z i ∣ z j := fun i j hij =>
    local_coordinate_not_dvd_of_ne hz hij
  obtain ⟨u, a, h_loc_20700⟩ := exists_unit_times_prime_powers z hp S h0 h_loc_1568
  have hh : h ∈ nonZeroDivisors (X.presheaf.stalk y) := mem_nonZeroDivisors_of_ne_zero h0
  obtain ⟨l, u', hl⟩ := exists_generator_associated_to_principal ε hh h_loc_13119
  have h_loc_8439 : ∀ i, φ (z i) ≠ 0 := fun i => by
    rw [ne_eq, ← map_zero φ, hφ.eq_iff]
    exact (hp i).ne_zero
  have hP0 : ∏ i, φ (z i) ^ a i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (h_loc_8439 i)
  have hU : ∀ w : (X.presheaf.stalk y)ˣ, φ w ≠ 0 := fun w => (w.isUnit.map φ).ne_zero
  have h_le_70 : φ (ε l) = φ (u' * u : (X.presheaf.stalk y)ˣ) * ∏ i, φ (z i) ^ a i := by
    rw [hl, h_loc_20700, ← mul_assoc, map_mul, map_prod]
    simp only [map_pow, Units.val_mul]
  obtain ⟨β, hβ⟩ := (hO _).mp hv'
  obtain ⟨α, hα⟩ := (hO _).mp wed_100
  refine ⟨fun i => φ (z i), a, l, fun i => ⟨(hO _).mpr ⟨z i, rfl⟩, h_loc_8439 i, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro w hw hq'
    obtain ⟨ω, rfl⟩ := (hO _).mp hw
    obtain ⟨ρ, hρ⟩ := (hO _).mp hq'
    have key : ω * ∏ j ∈ Finset.univ.erase i, z j = ρ * z i := by
      apply hφ
      rw [map_mul, map_mul, hρ, map_prod, div_mul_cancel₀ _ (h_loc_8439 i)]
    have hdvd : z i ∣ ω * ∏ j ∈ Finset.univ.erase i, z j := ⟨ρ, by rw [key, mul_comm]⟩
    rcases (hp i).dvd_or_dvd hdvd with ⟨τ, hτ⟩ | hd
    · exact (hO _).mpr ⟨τ, by rw [hτ, map_mul, mul_div_cancel_left₀ _ (h_loc_8439 i)]⟩
    · obtain ⟨j, hj, hdj⟩ := ((hp i).dvd_finsetProd_iff _).mp hd
      exact absurd hdj (hnd i j (Finset.ne_of_mem_erase hj).symm)
  · intro w hw
    obtain ⟨r, rfl⟩ := (hO _).mp hw
    have hlo_136 : Ideal.span (Set.range (e ∘ z)) =
        IsLocalRing.maximalIdeal (Localization.AtPrime q.asIdeal) := by
      rw [Set.range_comp, ← Ideal.map_span, hz.1]
      exact IsLocalRing.map_ringEquiv_maximalIdeal e
    obtain ⟨c, hc⟩ := local_generators_criterion Y b q hq (e ∘ z) hlo_136 (e r)
    refine ⟨fun i => localization_to_field _ q (c i), fun i => (mem_germ_iff_exists_fraction Y b q _).mpr ⟨c i, rfl⟩, ?_⟩
    simpa only [Function.comp_apply, he] using hc
  · rw [hG, h_le_70]
    exact mul_ne_zero (mul_ne_zero (hU _) hP0) (pow_ne_zero _ height_cons_one_le_sum)
  · refine (hO _).mpr ⟨(↑(u' * u)⁻¹ : X.presheaf.stalk y) * β ^ d, ?_⟩
    rw [map_mul, map_pow, hβ, hG, h_le_70, map_units_inv]
    field_simp [hU (u' * u), hP0, height_cons_one_le_sum]
    rw [one_div, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ height_cons_one_le_sum)]
  · intro l'
    have hm : ε l' ∈ Ideal.span {h} := h_loc_13119 ▸ Ideal.subset_span ⟨l', rfl⟩
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hm
    refine (hO _).mpr ⟨t * u * α ^ d, ?_⟩
    rw [hG, ← ht, h_loc_20700, map_mul, map_mul, map_mul, map_mul, map_pow, hα, map_prod]
    simp only [map_pow]
    field_simp [hP0]

theorem parameter_chart_base_change [CharZero k] {Y₀ : ProjectiveImageCriterion k K} {X₀ : Scheme.{0}}
    {f₀ : X₀ ⟶ Spec (CommRingCat.of k)} {h_loc_230 : Spec (CommRingCat.of K) ⟶ X₀}
    {ι₀ : ∀ b, Spec (CommRingCat.of (Y₀.exists_chart_for_parameter_fiber b)) ⟶ X₀} (hc₀ : chart_morphism_condition Y₀ f₀ h_loc_230 ι₀)
    (hg₀ : polynomial_system_point_condition h_loc_230) {n s d : ℕ} (hK : HasTrdeg_1 k K n) {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k}
    {J₀ : X₀.IdealSheafData}
    (hJ₀ : ∀ (x : X₀) (c : Fin (Y₀.M + 1)) (q : PrimeSpectrum (Y₀.exists_chart_for_parameter_fiber c)), (ι₀ c).base q = x →
      ∃ e : Fin s → X₀.presheaf.stalk x,
        (∀ l, stalk_to_generic_field h_loc_230 hg₀ x (e l) = aeval Y₀.x (g l) / Y₀.x c ^ d) ∧
        ideal_sheaf_stalk J₀ x = Ideal.span (Set.range e))
    {Y : ProjectiveImageCriterion k K} {X : Scheme.{0}} {F : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.exists_chart_for_parameter_fiber b)) ⟶ X}
    (hc : chart_morphism_condition Y F η ι) (hg : polynomial_system_point_condition η) (π : X ⟶ X₀) (hπ : η ≫ π = h_loc_230)
    (h_loc_21380 : SchemeGeometry_7.ideal_sheaf_condition_3 (J₀.comap π)) (h_loc_23664 : SchemeGeometry_7.ideal_sheaf_condition_2 (J₀.comap π).radical)
    (b : Fin (Y.M + 1)) [Algebra.Smooth k (Y.exists_chart_for_parameter_fiber b)] (b₀ : Fin (Y₀.M + 1))
    (hb : Y₀.exists_chart_for_parameter_fiber b₀ ≤ Y.exists_chart_for_parameter_fiber b) (q : PrimeSpectrum (Y.exists_chart_for_parameter_fiber b)) (hq : q.asIdeal.IsMaximal) :
    ∃ (z : Fin n → K) (a : Fin n → ℕ) (l : Fin s), (∀ i, z i ∈ Y.localRing_1 b q ∧ z i ≠ 0 ∧
        ∀ w ∈ Y.localRing_1 b q, w * (∏ j ∈ Finset.univ.erase i, z j) / z i ∈ Y.localRing_1 b q →
          w / z i ∈ Y.localRing_1 b q) ∧
      (∀ w ∈ Y.localRing_1 b q, ∃ c : Fin n → K, (∀ i, c i ∈ Y.localRing_1 b q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (z i)) ∧
      aeval Y₀.x (g l) ≠ 0 ∧ (∏ i, z i ^ a i) / (aeval Y₀.x (g l) / Y₀.x b₀ ^ d) ∈ Y.localRing_1 b q ∧
        ∀ l', aeval Y₀.x (g l') / Y₀.x b₀ ^ d / ∏ i, z i ^ a i ∈ Y.localRing_1 b q := by
  have : IsIntegral X := integral_of_chart_condition hc
  obtain ⟨e, he⟩ := generic_chart_comparison hc hg b q _ rfl
  have h_loc_21958 : ∀ r, stalk_to_generic_field η hg ((ι b).base q) r ∈ Y.localRing_1 b q := fun r =>
    (mem_germ_iff_exists_fraction Y b q _).mpr ⟨e r, he r⟩
  obtain ⟨-, hcov, -⟩ := id hc₀
  obtain ⟨c, q₀, hq₀⟩ := hcov (π.base ((ι b).base q))
  obtain ⟨e₀, he₀, h_loc_16118⟩ := hJ₀ _ c q₀ hq₀
  obtain ⟨h_arg_765, h_loc_21617⟩ := generic_chart_comparison hc₀ hg₀ c q₀ _ hq₀
  have hE : ideal_sheaf_stalk (J₀.comap π) ((ι b).base q) =
      Ideal.span (Set.range fun l => (π.stalkMap ((ι b).base q)).hom (e₀ l)) := by
    rw [stalk_comap_eq_map, h_loc_16118, Ideal.map_span, ← Set.range_comp]
    rfl
  obtain ⟨U, hh, hU, hm, h_le_664⟩ := h_loc_21380 ((ι b).base q)
  have h_loc_13119 : ideal_sheaf_stalk (J₀.comap π) ((ι b).base q) =
      Ideal.span {(X.presheaf.germ U.1 _ hU).hom hh} := by
    rw [ideal_sheaf_stalk_eq_map_germ _ U hU, h_le_664, Ideal.map_span, Set.image_singleton]
  have : Nonempty U.1 := ⟨⟨_, hU⟩⟩
  have log_height_linear_family : (X.presheaf.germ U.1 _ hU).hom hh ≠ 0 := by
    intro h0
    exact nonZeroDivisors.ne_zero hm
      (germ_injective_of_isIntegral X _ hU (h0.trans (map_zero _).symm))
  obtain ⟨hreg, U', hU', m, finite_of_separating_valuations, S, h_arg_13461, h_loc_16229⟩ := h_loc_23664 ((ι b).base q)
  have h_loc_1568 : (Ideal.span {(X.presheaf.germ U.1 _ hU).hom hh}).radical =
      Ideal.span {∏ i ∈ S, (X.presheaf.germ U'.1 _ hU').hom (finite_of_separating_valuations i)} := by
    rw [← h_loc_13119, ← stalk_radical_eq_radical_stalk, ideal_sheaf_stalk_eq_map_germ _ U' hU', h_loc_16229, Ideal.map_span,
      Set.image_singleton, map_prod]
  have h_loc_84 : ∀ w ∈ Y.exists_chart_for_parameter_fiber b, w ∈ Y.localRing_1 b q := fun w hw =>
    ⟨1, (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top, by simpa using hw⟩
  have wed_100 : Y₀.x c / Y₀.x b₀ ∈ Y.localRing_1 b q :=
    h_loc_84 _ (hb (Algebra.subset_adjoin ⟨c, rfl⟩))
  have hv' : (Y₀.x c / Y₀.x b₀)⁻¹ ∈ Y.localRing_1 b q := by
    rw [inv_div]
    set a : Y₀.exists_chart_for_parameter_fiber c := ⟨Y₀.x b₀ / Y₀.x c, Algebra.subset_adjoin ⟨b₀, rfl⟩⟩
    have h1 := h_loc_21617 (h_arg_765.symm (algebraMap _ _ a))
    rw [RingEquiv.apply_symm_apply] at h1
    have h3 : (a : K) = stalk_to_generic_field h_loc_230 hg₀ _ (h_arg_765.symm (algebraMap _ _ a)) :=
      (prime_retraction_algebra_map _ q₀ a).symm.trans h1
    have h2 := stalk_map_generic_compatibility π hg₀ hg hπ ((ι b).base q) (h_arg_765.symm (algebraMap _ _ a))
    change (a : K) ∈ Y.localRing_1 b q
    rw [h3, ← h2]
    exact h_loc_21958 _
  have height_cons_one_le_sum : Y₀.x c / Y₀.x b₀ ≠ 0 := div_ne_zero (Y₀.x_ne c) (Y₀.x_ne b₀)
  obtain ⟨h_le_8508, a, l, h1, h2, h3, h4, h5⟩ := smooth_parameter_chart_at_prime hg hK b q hq _ e he
    (fun l => (π.stalkMap ((ι b).base q)).hom (e₀ l)) _ log_height_linear_family (hE.symm.trans h_loc_13119) hreg _ h_arg_13461 S
    h_loc_1568 _ wed_100 hv' height_cons_one_le_sum (fun l => aeval Y₀.x (g l) / Y₀.x b₀ ^ d) (fun l => by
      dsimp only
      rw [stalk_map_generic_compatibility π hg₀ hg hπ _ (e₀ l), he₀ l, div_pow]
      field_simp [Y₀.x_ne c, Y₀.x_ne b₀])
  refine ⟨h_le_8508, a, l, h1, h2, fun h => h3 (by simp only [h, zero_div]), h4, h5⟩

end SchemePrimeIdeals

open SchemePrimeIdeals in
theorem resolution_condition_holds : resolution_condition_2 := by
  intro h_loc_5310 h_arg_628 h_arg_4038 h_arg_7634 k K _ _ _ _ Y₀ n s d g hK hg eva_108
  obtain ⟨X₀, f₀, ι₀, h_loc_230, hc₀⟩ := h_arg_4038 k K Y₀
  have h_loc_17017 : chart_morphism_condition Y₀ f₀ h_loc_230 ι₀ := hc₀
  have hg₀ := polynomial_condition_of_fiber h_loc_17017
  obtain ⟨J₀, hJ₀⟩ := chart_polynomial_system_bound h_loc_17017 hg₀ g hg
  obtain ⟨t₀, ht₀, h_le_6862⟩ := exists_smooth_blowup_sequence h_loc_5310 ⟨ι₀, h_loc_230, hc₀⟩
  obtain ⟨Y₁, η₁, ⟨ι₁, hc₁⟩, hη₁, hch₁⟩ := h_arg_7634 k K Y₀ X₀ f₀ h_loc_230 t₀ ⟨ι₀, hc₀⟩ ht₀
  have hg₁ := polynomial_condition_of_fiber hc₁
  have := integral_of_chart_condition hc₁
  have := h_le_6862
  have : QuasiCompact (t₀.terminal_tower_map ≫ f₀) := quasi_compact_of_chart_cover hc₁
  have hJ₁ : J₀.comap t₀.terminal_tower_map ≠ ⊥ := scheme_polynomial_system_transfer h_loc_17017 hg₀ hJ₀ eva_108 t₀.terminal_tower_map hg₁ hη₁
  obtain ⟨t₁, ht₁, h_loc_14223, h_loc_21380, h_loc_23664⟩ := h_arg_628 k t₀.top (t₀.terminal_tower_map ≫ f₀) (J₀.comap t₀.terminal_tower_map) hJ₁
  obtain ⟨Y, η₂, ⟨ι₂, hc₂⟩, hη₂, hch₂⟩ := h_arg_7634 k K Y₁ t₀.top (t₀.terminal_tower_map ≫ f₀) η₁ t₁ ⟨ι₁, hc₁⟩ ht₁
  have hg₂ := polynomial_condition_of_fiber hc₂
  rw [← Scheme.IdealSheafData.comap_comp] at h_loc_21380
  rw [preimage_support_eq_radical_comap, ← Scheme.IdealSheafData.comap_comp] at h_loc_23664
  refine ⟨Y, fun b => ?_⟩
  have qua_113 : Algebra.Smooth k (Y.exists_chart_for_parameter_fiber b) := smooth_chart_algebraicity hc₂ h_loc_14223 b
  obtain ⟨b₁, hb₁⟩ := hch₂ b
  obtain ⟨b₀, hb₀⟩ := hch₁ b₁
  refine ⟨qua_113, b₀, hb₀.trans hb₁, fun q hq => ?_⟩
  exact parameter_chart_base_change h_loc_17017 hg₀ hK hJ₀ hc₂ hg₂ (t₁.terminal_tower_map ≫ t₀.terminal_tower_map)
    (by rw [← Category.assoc, hη₂, hη₁]) h_loc_21380 h_loc_23664 b b₀ (hb₀.trans hb₁) q hq

end w_arith.Hyperbolic_1.Log_1
