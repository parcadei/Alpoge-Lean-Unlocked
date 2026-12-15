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

namespace valuation_ideal_statement

def punctured_germ_subring : Subring (Germ (𝓝[≠] (0 : ℂ)) ℂ) where
  carrier := {g | ∃ f : ℂ → ℂ, MeromorphicAt f 0 ∧ (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = g}
  mul_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f * g, hf.mul hg, Germ.coe_mul f g⟩
  one_mem' := ⟨1, MeromorphicAt.const 1 0, Germ.coe_one⟩
  add_mem' := by
    rintro _ _ ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩
    exact ⟨f + g, hf.add hg, Germ.coe_add f g⟩
  zero_mem' := ⟨0, MeromorphicAt.const 0 0, Germ.coe_zero⟩
  neg_mem' := by
    rintro _ ⟨f, hf, rfl⟩
    exact ⟨-f, hf.neg, Germ.coe_neg f⟩

theorem mem_meromorphic_germs_iff (g : Germ (𝓝[≠] (0 : ℂ)) ℂ) :
    g ∈ punctured_germ_subring ↔ ∃ f : ℂ → ℂ, MeromorphicAt f 0 ∧ (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = g :=
  Iff.rfl

theorem eventually_ne_zero_of_map_ne_zero {f : ℂ → ℂ} (hf : MeromorphicAt f 0)
    (h : (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) ≠ 0) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0 := by
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · exact absurd ((Germ.coe_eq.2 (h0 : f =ᶠ[𝓝[≠] (0 : ℂ)] 0)).trans Germ.coe_zero) h
  · exact h0

instance : Inv punctured_germ_subring :=
  ⟨fun x => ⟨x.1⁻¹, by
    obtain ⟨f, hf, h⟩ := (mem_meromorphic_germs_iff _).1 x.2
    exact ⟨f⁻¹, hf.inv, by rw [Germ.coe_inv, h]⟩⟩⟩

theorem meromorphic_inv_val (x : punctured_germ_subring) : (x⁻¹).1 = x.1⁻¹ := rfl

theorem eventually_ne_zero_of_meromorphic_germ (a : punctured_germ_subring) (ha : a ≠ 0) {f : ℂ → ℂ} (hf : MeromorphicAt f 0)
    (h : (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = a.1) : ∀ᶠ z in 𝓝[≠] (0 : ℂ), f z ≠ 0 :=
  eventually_ne_zero_of_map_ne_zero hf (by rw [h]; exact fun h' => ha (Subtype.ext h'))

instance : Field punctured_germ_subring where
  __ := (inferInstance : CommRing punctured_germ_subring)
  inv := fun x => x⁻¹
  exists_pair_ne := ⟨0, 1, fun h =>
    zero_ne_one (congrArg Subtype.val h : (0 : Germ (𝓝[≠] (0 : ℂ)) ℂ) = 1)⟩
  mul_inv_cancel := by
    intro a ha
    obtain ⟨f, hf, h⟩ := (mem_meromorphic_germs_iff _).1 a.2
    apply Subtype.ext
    show a.1 * a.1⁻¹ = 1
    rw [← h, ← Germ.coe_inv, ← Germ.coe_mul, ← Germ.coe_one]
    apply Germ.coe_eq.2
    filter_upwards [eventually_ne_zero_of_meromorphic_germ a ha hf h] with z hz
    simp [hz]
  inv_zero := by
    apply Subtype.ext
    show (0 : Germ (𝓝[≠] (0 : ℂ)) ℂ)⁻¹ = 0
    rw [← Germ.coe_zero, ← Germ.coe_inv]
    exact Germ.coe_eq.2 (Eventually.of_forall fun z => by simp)
  nnqsmul := _
  nnqsmul_def := fun _ _ => rfl
  qsmul := _
  qsmul_def := fun _ _ => rfl

instance : CharZero punctured_germ_subring := by
  refine charZero_of_inj_zero fun n hn => ?_
  have h2 : (n : Germ (𝓝[≠] (0 : ℂ)) ℂ) = 0 := congrArg Subtype.val hn
  rw [← Germ.natCast_def] at h2
  have h3 : ((n : ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) = ((0 : ℂ) : Germ (𝓝[≠] (0 : ℂ)) ℂ) := h2
  exact_mod_cast Germ.const_inj.1 h3

def flag_function_space : ValuationSubring punctured_germ_subring where
  carrier := {a | ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ a.1 = (f : Germ (𝓝[≠] (0 : ℂ)) ℂ)}
  mul_mem' := by
    rintro a b ⟨f, hf, ha⟩ ⟨g, hg, hb⟩
    exact ⟨f * g, hf.mul hg, by rw [Germ.coe_mul, ← ha, ← hb]; rfl⟩
  one_mem' := ⟨1, analyticAt_const, Germ.coe_one.symm⟩
  add_mem' := by
    rintro a b ⟨f, hf, ha⟩ ⟨g, hg, hb⟩
    exact ⟨f + g, hf.add hg, by rw [Germ.coe_add, ← ha, ← hb]; rfl⟩
  zero_mem' := ⟨0, analyticAt_const, Germ.coe_zero.symm⟩
  neg_mem' := by
    rintro a ⟨f, hf, ha⟩
    exact ⟨-f, hf.neg, by rw [Germ.coe_neg, ← ha]; rfl⟩
  mem_or_inv_mem' := by
    intro a
    obtain ⟨f, hf, h⟩ := (mem_meromorphic_germs_iff _).1 a.2
    by_cases ha : a = 0
    · left
      rw [ha]
      exact ⟨0, analyticAt_const, Germ.coe_zero.symm⟩
    have eva_108 := eventually_ne_zero_of_meromorphic_germ a ha hf h
    have htop : meromorphicOrderAt f 0 ≠ ⊤ := fun ht =>
      ((eva_108.and (meromorphicOrderAt_eq_top_iff.1 ht)).exists).elim fun z hz => hz.1 hz.2
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.1 htop
    obtain ⟨g, hg, hg0, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).1 hn.symm
    rcases le_or_gt 0 n with form_nonneg_of_mem | form_nonneg_of_mem
    · left
      lift n to ℕ using form_nonneg_of_mem
      refine ⟨fun z => z ^ n * g z, (analyticAt_id.pow n).mul hg, ?_⟩
      rw [← h]
      apply Germ.coe_eq.2
      filter_upwards [hfg] with z hz
      rw [hz]
      simp
    · right
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨n.natAbs, by omega⟩
      refine ⟨fun z => z ^ m * (g z)⁻¹, (analyticAt_id.pow m).mul (hg.inv hg0), ?_⟩
      show a.1⁻¹ = _
      rw [← h, ← Germ.coe_inv]
      apply Germ.coe_eq.2
      filter_upwards [hfg] with z hz
      simp only [Pi.inv_apply, hz, sub_zero, smul_eq_mul, zpow_neg, zpow_natCast, mul_inv,
        inv_inv]

theorem mem_iff_analytic_germ (a : punctured_germ_subring) :
    a ∈ flag_function_space ↔ ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ a.1 = (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) :=
  Iff.rfl

theorem value_unique {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : (f : Germ (𝓝[≠] (0 : ℂ)) ℂ) = g) : f 0 = g 0 := by
  have h1 : Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto f (𝓝[≠] 0) (𝓝 (g 0)) :=
    (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (Germ.coe_eq.1 h).symm
  exact tendsto_nhds_unique h1 h2

def fiber_chart_value (a : flag_function_space) : ℂ := ((mem_iff_analytic_germ _).1 a.2).choose 0

theorem valuation_eq_value_at_zero (a : flag_function_space) (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (h : (a : punctured_germ_subring).1 = (f : Germ (𝓝[≠] (0 : ℂ)) ℂ)) : fiber_chart_value a = f 0 := by
  have hs := ((mem_iff_analytic_germ _).1 a.2).choose_spec
  exact value_unique hs.1 hf (hs.2.symm.trans h)

def ev : flag_function_space →+* ℂ where
  toFun := fiber_chart_value
  map_one' := valuation_eq_value_at_zero 1 1 analyticAt_const Germ.coe_one.symm
  map_mul' a b := by
    obtain ⟨f, hf, ha⟩ := (mem_iff_analytic_germ _).1 a.2
    obtain ⟨g, hg, hb⟩ := (mem_iff_analytic_germ _).1 b.2
    rw [valuation_eq_value_at_zero a f hf ha, valuation_eq_value_at_zero b g hg hb]
    exact valuation_eq_value_at_zero (a * b) (f * g) (hf.mul hg) (by rw [Germ.coe_mul, ← ha, ← hb]; rfl)
  map_zero' := valuation_eq_value_at_zero 0 0 analyticAt_const Germ.coe_zero.symm
  map_add' a b := by
    obtain ⟨f, hf, ha⟩ := (mem_iff_analytic_germ _).1 a.2
    obtain ⟨g, hg, hb⟩ := (mem_iff_analytic_germ _).1 b.2
    rw [valuation_eq_value_at_zero a f hf ha, valuation_eq_value_at_zero b g hg hb]
    exact valuation_eq_value_at_zero (a + b) (f + g) (hf.add hg) (by rw [Germ.coe_add, ← ha, ← hb]; rfl)

theorem meromorphic_identity_ne_zero : (⟨(id : ℂ → ℂ), id, MeromorphicAt.id 0, rfl⟩ : punctured_germ_subring) ≠ 0 := by
  intro h
  have h1 : (id : ℂ → ℂ) =ᶠ[𝓝[≠] (0 : ℂ)] 0 :=
    Germ.coe_eq.1 ((congrArg Subtype.val h).trans Germ.coe_zero.symm)
  obtain ⟨z, coordinate_height_bound_one, hz2⟩ := (h1.and (self_mem_nhdsWithin : {(0 : ℂ)}ᶜ ∈ 𝓝[≠] (0 : ℂ))).exists
  exact hz2 (by simpa using coordinate_height_bound_one)

end valuation_ideal_statement

theorem valuation_ideal_statement : exists_compatible_valued_derivations :=
  ⟨{ K := valuation_ideal_statement.punctured_germ_subring
     field := inferInstance
     char := inferInstance
     ι := valuation_ideal_statement.punctured_germ_subring.subtype
     range := fun f => by
       constructor
       · rintro ⟨a, ha⟩
         obtain ⟨g, hg, h⟩ := (valuation_ideal_statement.mem_meromorphic_germs_iff _).1 a.2
         exact hg.congr (Germ.coe_eq.1 (h.trans ha))
       · intro hf
         exact ⟨⟨(f : Germ (𝓝[≠] (0 : ℂ)) ℂ), f, hf, rfl⟩, rfl⟩
     O := valuation_ideal_statement.flag_function_space
     mem := fun a => Iff.rfl
     s := Units.mk0 _ valuation_ideal_statement.meromorphic_identity_ne_zero
     coord := rfl
     ev := valuation_ideal_statement.ev
     value := fun a f hf h => valuation_ideal_statement.valuation_eq_value_at_zero a f hf h }⟩

end w_arith.PolynomialLinearAlgebra_1.Genus_1.PowerSeriesIntegralModel
