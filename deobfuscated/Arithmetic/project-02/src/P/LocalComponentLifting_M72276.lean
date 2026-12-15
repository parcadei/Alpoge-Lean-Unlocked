import P.LaurentSeriesSmulEqMul_M45309
import P.ModelLiftingPrinciples_M40155

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.PowerSeriesIntegralModel

open OppositeUnipotentFactorization (CoreHypotheses)
open BoxMeasureSpace (analytic_differentiation_condition analytic_splitting_after_power_substitution)
open OppositeUnipotentFactorization (CoreHypotheses)
open BoxMeasureSpace (analytic_differentiation_condition analytic_splitting_after_power_substitution)
open Set Filter Topology Metric IsLocalRing Cone
open scoped LaurentSeries

namespace analytic_section_property_1

variable (G : PuncturedGermField)

lemma differential_cover_transform (a : G.K) : ∃ f : ℂ → ℂ, G.ι a = f :=
  Filter.Germ.inductionOn (p := fun x => ∃ f : ℂ → ℂ, x = f) (G.ι a) fun f => ⟨f, rfl⟩

lemma mem_local_ring_of_analytic {a : G.K} {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (h : G.ι a = f) :
    a ∈ G.O :=
  (G.mem a).2 ⟨f, hf, h⟩

lemma is_unit_of_eval_ne_zero (x : G.O) (hx : G.ev x ≠ 0) : IsUnit x := by
  obtain ⟨f, hf, hxf⟩ := (G.mem x).1 x.2
  have h0 : f 0 ≠ 0 := by rwa [← G.value x f hf hxf]
  have hx0 : (x : G.K) ≠ 0 := by
    intro h
    apply hx
    rw [show x = 0 from Subtype.ext h, map_zero]
  have eva_108 : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0 :=
    nhdsWithin_le_nhds (hf.continuousAt.eventually_ne h0)
  have h1 : G.ι (x : G.K)⁻¹ * G.ι x = 1 := by rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  have h2 : G.ι x * ((f⁻¹ : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) = 1 := by
    rw [hxf, ← Filter.Germ.coe_mul, ← Filter.Germ.coe_one, Filter.Germ.coe_eq]
    filter_upwards [eva_108] with z hz
    simp [hz]
  have hinv : G.ι (x : G.K)⁻¹ = ((f⁻¹ : ℂ → ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) :=
    left_inv_eq_right_inv h1 h2
  have hxy : x * ⟨_, mem_local_ring_of_analytic G (hf.inv h0) hinv⟩ = 1 :=
    Subtype.ext (by simp [mul_inv_cancel₀ hx0])
  exact ⟨⟨x, _, hxy, by rw [mul_comm]; exact hxy⟩, rfl⟩

lemma inverse_reduction_compatibility {x : G.O} (hx : IsUnit x) : G.ev x ≠ 0 := (hx.map G.ev).ne_zero

lemma valuation_eq_one_of_off_boundary {b : G.K} {g : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (h0 : g 0 ≠ 0)
    (h : G.ι b = g) : G.O.valuation b = 1 := by
  have hu := is_unit_of_eval_ne_zero G ⟨b, mem_local_ring_of_analytic G hg h⟩ (by rwa [G.value _ g hg h])
  exact (G.O.valuation_eq_one_iff _).1 hu

def scheme_over_field : G.O := ⟨G.s, (G.mem _).2 ⟨id, analyticAt_id, G.coord⟩⟩

lemma eval_parameter_eq_zero : G.ev (scheme_over_field G) = 0 := G.value (scheme_over_field G) id analyticAt_id G.coord

lemma parameter_ne_zero : scheme_over_field G ≠ 0 := fun h => G.s.ne_zero (congrArg Subtype.val h)

lemma exists_sum_variables_mul (x : G.O) (hx : x ≠ 0) : ∃ (k : ℕ) (u : G.Oˣ), x = scheme_over_field G ^ k * u := by
  obtain ⟨f, hf, hxf⟩ := (G.mem x).1 x.2
  have htop : analyticOrderAt f 0 ≠ ⊤ := by
    intro htop
    apply hx
    apply Subtype.ext
    apply G.ι.injective
    rw [hxf, ZeroMemClass.coe_zero, map_zero, ← Filter.Germ.coe_zero, Filter.Germ.coe_eq]
    exact (analyticOrderAt_eq_top.1 htop).filter_mono nhdsWithin_le_nhds
  obtain ⟨g, hg, hg0, hfg⟩ := hf.analyticOrderAt_ne_top.1 htop
  obtain ⟨b, hb⟩ := (G.range g).2 hg.meromorphicAt
  have hu := is_unit_of_eval_ne_zero G ⟨b, mem_local_ring_of_analytic G hg hb⟩ (by rwa [G.value _ g hg hb])
  refine ⟨analyticOrderNatAt f 0, hu.unit, Subtype.ext (G.ι.injective ?_)⟩
  have hc : ((scheme_over_field G ^ analyticOrderNatAt f 0 * hu.unit : G.O) : G.K)
      = (G.s : G.K) ^ analyticOrderNatAt f 0 * b := by simp [scheme_over_field]
  rw [hc, map_mul, map_pow, G.coord, hb, hxf, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_mul,
    Filter.Germ.coe_eq]
  filter_upwards [hfg.filter_mono nhdsWithin_le_nhds] with z hz
  simp [hz]

lemma scheme_over_field_irreducible : Irreducible (scheme_over_field G) := by
  refine ⟨fun h => inverse_reduction_compatibility G h (eval_parameter_eq_zero G), fun a b hab => ?_⟩
  by_contra hc
  push Not at hc
  have ha0 : a ≠ 0 := by rintro rfl; exact parameter_ne_zero G (by simpa using hab)
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by rintro rfl; exact parameter_ne_zero G (by simpa using hab)
  obtain ⟨i, u, hu⟩ := exists_sum_variables_mul G a ha0
  obtain ⟨j, v, wed_100⟩ := exists_sum_variables_mul G b analytic_polynomial_condition_of_special_linear
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := by
    cases i with
    | zero => exact absurd (by simp [hu]) hc.1
    | succ i' => exact ⟨i', rfl⟩
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := by
    cases j with
    | zero => exact absurd (by simp [wed_100]) hc.2
    | succ j' => exact ⟨j', rfl⟩
  have h1 : scheme_over_field G * 1 = scheme_over_field G * (scheme_over_field G * (scheme_over_field G ^ i * scheme_over_field G ^ j * u * v)) := by
    rw [mul_one]; nth_rewrite 1 [hab]; rw [hu, wed_100]; ring
  have h2 := congrArg G.ev (mul_left_cancel₀ (parameter_ne_zero G) h1)
  simp [eval_parameter_eq_zero] at h2

lemma residue_ring_is_dvr : IsDiscreteValuationRing G.O :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨scheme_over_field G, scheme_over_field_irreducible G, fun {x} hx => by
      obtain ⟨k, u, h⟩ := exists_sum_variables_mul G x hx
      exact ⟨k, u, h.symm⟩⟩

lemma exists_uniformizer_zpow_mul_unit_2 (a : G.K) (ha : a ≠ 0) : ∃ (n : ℤ) (u : G.Oˣ), a = (G.s : G.K) ^ n * u := by
  obtain ⟨f, hf⟩ := differential_cover_transform G a
  obtain ⟨m, hm⟩ := (G.range f).1 ⟨a, hf⟩
  have hmem : (G.s : G.K) ^ m * a ∈ G.O := by
    refine mem_local_ring_of_analytic G hm ?_
    rw [map_mul, map_pow, G.coord, hf, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_mul]
    congr 1
    funext z
    simp
  have hx : (⟨_, hmem⟩ : G.O) ≠ 0 := fun h =>
    mul_ne_zero (pow_ne_zero _ G.s.ne_zero) ha (congrArg Subtype.val h)
  obtain ⟨k, u, hu⟩ := exists_sum_variables_mul G _ hx
  have hu' : (G.s : G.K) ^ m * a = (G.s : G.K) ^ k * u := by
    simpa [scheme_over_field] using congrArg Subtype.val hu
  refine ⟨(k : ℤ) - m, u, ?_⟩
  rw [zpow_sub₀ G.s.ne_zero, zpow_natCast, zpow_natCast, div_mul_eq_mul_div,
    eq_div_iff (pow_ne_zero _ G.s.ne_zero), mul_comm, hu']

lemma exists_valuation_eq_uniformizer_zpow (a : G.K) (ha : a ≠ 0) :
    ∃ (n : ℤ), G.O.valuation a = G.O.valuation (G.s ^ n : G.Kˣ) := by
  obtain ⟨n, u, rfl⟩ := exists_uniformizer_zpow_mul_unit_2 G a ha
  refine ⟨n, ?_⟩
  rw [map_mul, G.O.valuation_unit u, mul_one, Units.val_zpow_eq_zpow_val]

lemma tendsto_pow_punctured_zero (N : ℕ) (hN : 0 < N) :
    Tendsto (fun z : ℂ => z ^ N) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have := ((continuous_pow N).tendsto (0 : ℂ)).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa [zero_pow hN.ne'] using this
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact pow_ne_zero _ hz

lemma exists_uniform_section_witness (N : ℕ) (hN : 0 < N) (a : G.K) :
    ∃ b, G.ι b = (G.ι a).compTendsto (fun z : ℂ => z ^ N) (tendsto_pow_punctured_zero N hN) := by
  obtain ⟨f, hf⟩ := differential_cover_transform G a
  have hm0 : MeromorphicAt f 0 := (G.range f).1 ⟨a, hf⟩
  obtain ⟨b, hb⟩ := (G.range _).2 (MeromorphicAt.comp_analyticAt (g := fun z : ℂ => z ^ N) (x := 0)
    (by simpa [zero_pow hN.ne'] using hm0) (by fun_prop))
  exact ⟨b, by rw [hb, hf, Filter.Germ.coe_compTendsto]⟩

def local_component_lifting (N : ℕ) (hN : 0 < N) : G.K →+* G.K where
  toFun a := (exists_uniform_section_witness G N hN a).choose
  map_one' := G.ι.injective <| by
    rw [(exists_uniform_section_witness G N hN 1).choose_spec, map_one]; rfl
  map_mul' a b := G.ι.injective <| by
    rw [(exists_uniform_section_witness G N hN _).choose_spec, map_mul, map_mul, (exists_uniform_section_witness G N hN a).choose_spec,
      (exists_uniform_section_witness G N hN b).choose_spec]
    exact Filter.Germ.inductionOn₂ (G.ι a) (G.ι b) fun f g => rfl
  map_zero' := G.ι.injective <| by
    rw [(exists_uniform_section_witness G N hN 0).choose_spec, map_zero]; rfl
  map_add' a b := G.ι.injective <| by
    rw [(exists_uniform_section_witness G N hN _).choose_spec, map_add, map_add, (exists_uniform_section_witness G N hN a).choose_spec,
      (exists_uniform_section_witness G N hN b).choose_spec]
    exact Filter.Germ.inductionOn₂ (G.ι a) (G.ι b) fun f g => rfl

lemma local_lift_eq_comp_pow (N : ℕ) (hN : 0 < N) (a : G.K) (f : ℂ → ℂ) (h : G.ι a = f) :
    G.ι (local_component_lifting G N hN a) = (fun s => f (s ^ N) : ℂ → ℂ) := by
  change G.ι (exists_uniform_section_witness G N hN a).choose = _
  rw [(exists_uniform_section_witness G N hN a).choose_spec, h, Filter.Germ.coe_compTendsto]
  rfl

lemma local_lift_uniformizer (N : ℕ) (hN : 0 < N) : local_component_lifting G N hN G.s = (G.s : G.K) ^ N := by
  apply G.ι.injective
  rw [local_lift_eq_comp_pow G N hN _ id G.coord, map_pow, G.coord, ← Filter.Germ.coe_pow]
  rfl

lemma valuation_local_lift_unit (N : ℕ) (hN : 0 < N) (u : G.Oˣ) :
    G.O.valuation (local_component_lifting G N hN u) = 1 := by
  obtain ⟨g, hg, h_loc_1141⟩ := (G.mem u).1 (u : G.O).2
  have h0 : g 0 ≠ 0 := by rw [← G.value _ g hg h_loc_1141]; exact inverse_reduction_compatibility G u.isUnit
  refine valuation_eq_one_of_off_boundary G (g := fun s => g (s ^ N)) ?_ ?_ (local_lift_eq_comp_pow G N hN _ g h_loc_1141)
  · exact hg.comp_of_eq (by fun_prop) (by simp [zero_pow hN.ne'])
  · simpa [zero_pow hN.ne'] using h0

lemma valuation_local_lift (N : ℕ) (hN : 0 < N) (a : G.K) :
    G.O.valuation (local_component_lifting G N hN a) = G.O.valuation a ^ N := by
  by_cases ha : a = 0
  · simp [ha, zero_pow hN.ne']
  obtain ⟨n, u, rfl⟩ := exists_uniformizer_zpow_mul_unit_2 G a ha
  rw [map_mul, map_zpow₀, local_lift_uniformizer, map_mul, map_mul, valuation_local_lift_unit, G.O.valuation_unit,
    mul_one, mul_one]
  simp only [map_zpow₀, map_pow]
  rw [← zpow_natCast, ← zpow_natCast (_ ^ n), ← zpow_mul, ← zpow_mul, mul_comm]

lemma exists_theta_relation_embedding (R : Type) [CommRing R] (ρ : ℂ → R →+* ℂ)
    (hρ : ∀ a, MeromorphicAt (fun s => ρ s a) 0) : ∃ ρ', G.ThetaRelationEmbedding ρ 1 ρ' := by
  have hex : ∀ a, ∃ b, G.ι b = (fun s => ρ (s ^ 1) a : ℂ → ℂ) := fun a =>
    (G.range _).2 (by simpa only [pow_one] using hρ a)
  let ρ' : R →+* G.K :=
    { toFun a := (hex a).choose
      map_one' := G.ι.injective <| by
        rw [(hex 1).choose_spec, map_one, ← Filter.Germ.coe_one]
        congr 1; funext s; simp
      map_mul' a b := G.ι.injective <| by
        rw [(hex _).choose_spec, map_mul, (hex a).choose_spec, (hex b).choose_spec,
          ← Filter.Germ.coe_mul]
        congr 1; funext s; simp
      map_zero' := G.ι.injective <| by
        rw [(hex 0).choose_spec, map_zero, ← Filter.Germ.coe_zero]
        congr 1; funext s; simp
      map_add' a b := G.ι.injective <| by
        rw [(hex _).choose_spec, map_add, (hex a).choose_spec, (hex b).choose_spec,
          ← Filter.Germ.coe_add]
        congr 1; funext s; simp }
  exact ⟨ρ', fun a => (hex a).choose_spec⟩

end analytic_section_property_1

theorem analytic_section_property_1 : local_section_box_parametrization := by
  intro G
  open analytic_section_property_1 in
  refine ⟨⟨residue_ring_is_dvr G, fun c => ?_, fun z => ?_, ?_⟩, ?_, exists_valuation_eq_uniformizer_zpow G,
    fun N hN => ⟨local_component_lifting G N hN, fun a f h => local_lift_eq_comp_pow G N hN a f h, valuation_local_lift G N hN⟩,
    fun R _ ρ hρ => exists_theta_relation_embedding G R ρ hρ⟩
  · have hden : G.O.valuation (c.den : G.K) = 1 := by
      have hu : IsUnit (c.den : G.O) := is_unit_of_eval_ne_zero G _ (by simp)
      simpa using (G.O.valuation_eq_one_iff _).1 hu
    rw [Rat.cast_def, div_eq_mul_inv]
    refine mul_mem (intCast_mem G.O c.num) (G.O.mem_of_valuation_le_one _ ?_)
    rw [map_inv₀, hden, inv_one]
  · obtain ⟨a, ha⟩ := (G.range fun _ => z).2 analyticAt_const.meromorphicAt
    exact ⟨⟨a, mem_local_ring_of_analytic G analyticAt_const ha⟩, G.value _ _ analyticAt_const ha⟩
  · ext x
    rw [RingHom.mem_ker, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact ⟨fun h hu => inverse_reduction_compatibility G hu h, fun h => by_contra fun h' => h (is_unit_of_eval_ne_zero G x h')⟩
  · exact (G.O.valuation_lt_one_iff (scheme_over_field G)).1
      ((IsLocalRing.mem_maximalIdeal _).2 fun h => inverse_reduction_compatibility G h (eval_parameter_eq_zero G))

end w_arith.PolynomialLinearAlgebra_1.Genus_1.PowerSeriesIntegralModel
