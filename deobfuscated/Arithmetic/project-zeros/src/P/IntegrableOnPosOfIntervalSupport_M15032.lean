module

public import P.ObservableRelationTrans_M49004
public import P.IntegrableOnPosOfIntervalSupport_M94808
public import P.PairedIntegralEqWeightIntegral_M81353

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeIntegrability

open com_125 com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

theorem integrable_on_pos_of_interval_support {f : ℝ → ℝ≥0} (hf : Measurable f) (h1 : ∀ μ, f μ ≤ 1) {Lp : ℝ}
    (hs : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < Lp) :
    IntegrableOn (fun μ => (f μ : ℝ)) (Set.Ioi (0 : ℝ)) := by
  have hI : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 1 Lp) := integrableOn_const (by simp)
  have hg : Integrable ((Set.Ioo 1 Lp).indicator fun _ : ℝ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Ioo).2 hI
  refine (hg.mono' (by fun_prop) (Filter.Eventually.of_forall fun μ => ?_)).integrableOn
  by_cases h0 : f μ = 0
  · simp [h0, Set.indicator_nonneg]
  · have hμ := hs μ h0
    rw [Set.indicator_of_mem (Set.mem_Ioo.2 hμ)]
    simpa [abs_of_nonneg (NNReal.coe_nonneg _)] using h1 μ

theorem measurable_family_integral_comparison (hW : pri_102) {p : ℕ} [Fact p.Prime] {n : ℕ} {Lp : ℝ} (hLp : Lp ≤ p)
    {a c : ℕ → ℝ → ℝ≥0} (ham : ∀ m, Measurable (a m)) (commute_adjoin_of_commute_pow : ∀ m, Measurable (c m))
    (harnack_imaginary_part : ∀ m μ, a m μ ≤ 1) (hc1 : ∀ m μ, c m μ ≤ 1)
    (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < Lp) (hc : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < Lp) :
    prime_power_weight_bound_1 p n a c = family_mass n a - family_mass n c := by
  unfold prime_power_weight_bound_1 family_mass
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hW.1 p, ← integral_indicator measurableSet_Ioo]
  rw [com_125.integral_real_line_eq_mellin (fun μ hμ => ?_)]
  · rw [← integral_sub (integrable_on_pos_of_interval_support (ham m) (harnack_imaginary_part m) (ha m))
      (integrable_on_pos_of_interval_support (commute_adjoin_of_commute_pow m) (hc1 m) (hc m))]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    have hμ0 : μ ≠ 0 := ne_of_gt hμ
    by_cases combine_arithmetic_bounds : μ ∈ Set.Ioo (1 : ℝ) p
    · rw [Set.indicator_of_mem combine_arithmetic_bounds]
      field_simp
    · rw [Set.indicator_of_notMem combine_arithmetic_bounds, zero_div]
      have h1 : a m μ = 0 := by
        by_contra h
        obtain ⟨h2, h3⟩ := ha m μ h
        exact combine_arithmetic_bounds ⟨h2, lt_of_lt_of_le h3 hLp⟩
      have h2 : c m μ = 0 := by
        by_contra h
        obtain ⟨h4, h5⟩ := hc m μ h
        exact combine_arithmetic_bounds ⟨h4, lt_of_lt_of_le h5 hLp⟩
      simp [h1, h2]
  · by_contra hout
    exact hμ (Set.indicator_of_notMem (show μ ∉ Set.Ioo (1 : ℝ) p from hout) _)

variable {Pl h_arg_11590 σ : Type} [Fintype Pl] [Fintype h_arg_11590] [Fintype σ] [DecidableEq σ]

open Classical in
theorem compact_support_weight_estimate (w : com_125.FlatUltrafilterModel) (e : endpoint_order_condition Pl h_arg_11590 σ) (st : σ → ℕ → ℝ → ℝ≥0) (n : ℕ)
    (hst : ∀ α, nonnegative_function_family_bound n (st α)) (h_loc_20923 : scale_family_condition e st) (hle : ∀ α j μ, st α j μ ≤ 1)
    {lo hi Lp : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < Lp)
    (P : Nat.Primes) [Fact (P : ℕ).Prime] (h_le_1176 : 7 ≤ (P : ℕ)) (hLp : Lp ≤ P)
    (E : σ → characteristic_locus → ZMod ((P : ℕ) ^ n)) (hE : siegel_uniformization_1 fun o α => E α o)
    {k : ℕ} (hk : 3 ≤ k) (ν : Fin k → ℤ) (hinj : Function.Injective fun v => ((ν v : ℤ) : ZMod (P : ℕ)))
    (σ' : ℝ≥0) (h_loc_18522 : (σ' : ℝ) ≤ lo)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F)
    (hz : ∀ v, ∃ map_partial_sum : (w.core P).W'.M.F, admissible_parameter map_partial_sum ∧
      zc ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) = prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
        (fun π => projective_residue_weight (w.sys P h_le_1176) n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => sum_filtration_increments (w.sys P h_le_1176) n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ map_partial_sum)
    (v₀ : ℤ) (hv₀ : ∀ u, ((v₀ : ℤ) : ZMod (P : ℕ)) ≠ ((ν u : ℤ) : ZMod (P : ℕ)))
    (hz₀ : ∃ e₀ : (w.core P).W'.M.F, admissible_parameter e₀ ∧
      zc (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = prime_power_fiber_scaling_finset_sum Finset.univ
        (fun π => projective_residue_weight (w.sys P h_le_1176) n (pri_103 n fun _ => lo.toNNReal) 0 (E (e.up π)) (E (e.lo π))
          (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ e₀)
    (s : ℤ) (intermediate_field_valuation_condition_holds_3 : ((s : ℤ) : ZMod (P : ℕ)) ≠ ((v₀ : ℤ) : ZMod (P : ℕ)))
    (h_le_951 : ∀ u, ((s : ℤ) : ZMod (P : ℕ)) ≠ ((ν u : ℤ) : ZMod (P : ℕ)))
    (hp : 16 * (n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (h_loc_3445 : 8 * √(n : ℝ) * isi_100 (real_place_factor (P : ℕ) (insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
        (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) zc
        (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ (P : ℕ)) :
    k * σ' * stage_measure_bound n st - aggregate_weight e n st + lo * family_scale_sum e n st - 2 * Fintype.card Pl ≤
      matrix_family_bilinear_form (real_place_factor (P : ℕ) (insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
               (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) zc
               (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (prime_power_fiber_scaling_finset_sum Finset.univ (Sum.elim
          (fun π => projective_residue_weight (w.sys P h_le_1176) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
            (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
          (fun i => sum_filtration_increments (w.sys P h_le_1176) n (st (e (Sum.inr i))) (E (e (Sum.inr i)))))) := by
  set N : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hN
  have hcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hinj (OnePoint.coe_injective h))]
    simp
  have hle_130 : 0 ≤ lo := by linarith
  have hlt_200 : 0 ≤ hi := by linarith
  have h_loc_9612 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ hle_130
  have h_loc_19977 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ hlt_200
  have h_loc_20540 : OnePoint.infty ∉ N := by
    rw [hN, Finset.mem_image]
    rintro ⟨u, -, hu⟩
    exact OnePoint.coe_ne_infty _ hu
  have h_loc_20621 : (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ∉ N := by
    rw [hN, Finset.mem_image]
    rintro ⟨u, -, hu⟩
    exact hv₀ u (OnePoint.coe_injective hu).symm
  have hsN : (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ∉
      insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) N := by
    rw [Finset.mem_insert, hN, Finset.mem_image]
    rintro (h | ⟨u, -, hu⟩)
    · exact intermediate_field_valuation_condition_holds_3 (OnePoint.coe_injective h)
    · exact h_le_951 u (OnePoint.coe_injective hu).symm
  let f : (σ → ZMod ((P : ℕ) ^ n)) →
      (Pl → ZMod ((P : ℕ) ^ n)) × (Pl → ZMod ((P : ℕ) ^ n)) × (h_arg_11590 → ZMod ((P : ℕ) ^ n)) :=
    fun x => (fun π => x (e.up π), fun π => x (e.lo π), fun i => x (e (Sum.inr i)))
  have hfb : Function.Bijective f := by
    constructor
    · intro x y hxy
      simp only [f, Prod.mk.injEq] at hxy
      obtain ⟨h1, h2, h3⟩ := hxy
      funext α
      obtain ⟨t, rfl⟩ := e.surjective α
      rcases t with ⟨π, i⟩ | j
      · fin_cases i
        · exact congrFun h1 π
        · exact congrFun h2 π
      · exact congrFun h3 j
    · rintro ⟨A, B, C⟩
      refine ⟨fun α => match e.symm α with
        | Sum.inl (π, i) => if i = 0 then A π else B π
        | Sum.inr j => C j, ?_⟩
      simp [f, endpoint_order_condition.up, endpoint_order_condition.lo]
  have specialize_rename_eq_aeval : siegel_uniformization_1 fun o => ((fun π => E (e.up π) o), (fun π => E (e.lo π) o), (fun i => E (e (Sum.inr i)) o)) :=
    hE.comp (uniform_fibers_of_equiv (Equiv.ofBijective f hfb))
  have key := PrimeFamilyBounds.prime_measure_weight_comparison (w.sys P h_le_1176) w.exists_int_of_linear_tests (n := n) (a := fun π => st (e.up π))
    (c := fun π => st (e.lo π)) (d := fun i => st (e (Sum.inr i))) (fun π => hst _) (fun π => hst _)
    (fun i => hst _) (fun π m μ _ => ⟨(h_loc_20923 π m μ).1, (h_loc_20923 π m μ).2.1⟩) (fun π m μ => (h_loc_20923 π m μ).2.2.1)
    (fun i m μ => hle _ m μ)
    (lo := lo.toNNReal) (hi := hi.toNNReal) (by rw [← NNReal.coe_le_coe, h_loc_9612]; simpa using hlo)
    (Real.toNNReal_le_toNNReal hlh) (by rw [h_loc_9612, h_loc_19977]; exact hhi)
    (fun π m μ h => by rw [h_loc_9612, h_loc_19977]; exact hsupp _ m μ h)
    (fun i m μ h => by rw [h_loc_9612, h_loc_19977]; exact hsupp _ m μ h)
    (fun π => E (e.up π)) (fun π => E (e.lo π)) (fun i => E (e (Sum.inr i))) specialize_rename_eq_aeval N h_loc_20540 (by rw [hcard]; exact hk)
    (σ := σ') (by rw [← NNReal.coe_le_coe, h_loc_9612]; exact h_loc_18522) (by rw [hcard, h_loc_19977]; exact_mod_cast hp) zc
    (fun v wed_100 => by
      rw [hN, Finset.mem_image] at wed_100
      obtain ⟨u, -, rfl⟩ := wed_100
      exact hz u) _ h_loc_20621 hz₀ _ hsN h_loc_3445
  have hg : ∀ α, sum_100 (P : ℕ) n (st α) (st α) = profile_comparison n (st α) (st α) :=
    fun α => inner_product_eq_profile_comparison w.exists_int_of_linear_tests hLp (hs1 α) (hs1 α)
  have h_loc_3952 : ∑ π, prime_power_comparison (P : ℕ) n (st (e.up π)) (st (e.lo π)) +
      ∑ i, sum_100 (P : ℕ) n (st (e (Sum.inr i))) (st (e (Sum.inr i))) = stage_measure_bound n st := by
    unfold stage_measure_bound prime_power_comparison
    simp only [hg]
    rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, endpoint_order_condition.up, endpoint_order_condition.lo]
  have con_105 : ∑ π, prime_power_weight_bound_1 (P : ℕ) n (st (e.up π)) (st (e.lo π)) = aggregate_weight e n st := by
    unfold aggregate_weight
    refine Finset.sum_congr rfl fun π _ => ?_
    exact measurable_family_integral_comparison w.exists_int_of_linear_tests hLp (hst _).1 (hst _).1 (hle _) (hle _) (hs1 _) (hs1 _)
  have hms : ∑ π, com_125.Cone.paired_integrals_eq_diagonal (P : ℕ) n (st (e.up π)) = family_scale_sum e n st := by
    unfold family_scale_sum
    refine Finset.sum_congr rfl fun π _ => ?_
    exact paired_integral_eq_weight_integral w.exists_int_of_linear_tests P (hst _).1 (hs1 _) hLp
  rw [hcard, h_loc_3952, con_105, hms, h_loc_9612] at key
  exact key

end ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeIntegrability
