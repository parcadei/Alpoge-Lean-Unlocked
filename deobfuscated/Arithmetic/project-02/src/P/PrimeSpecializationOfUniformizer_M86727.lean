import P.ValuationGrowthHypotheses_M42263

noncomputable section

namespace w_arith.SmoothCurve_1



namespace valuation_property_2
open PolynomialLinearAlgebra_1 CategoryTheory AlgebraicGeometry NumberField
open LaurentSeries (derivative)
open scoped LaurentSeries

section Series
variable {F : Type} [Field F]

theorem laurent_derivative_coeff (f : F⸨X⸩) (n : ℤ) :
    (derivative F f).coeff n = ((n + 1 : ℤ) : F) * f.coeff (n + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Ring.choose_one_right,
    zsmul_eq_mul]
  simp

theorem order_coeff_ne_zero {w : F⸨X⸩} (hw : w ≠ 0) : w.coeff w.order ≠ 0 := by
  rw [← HahnSeries.leadingCoeff_eq]
  exact mt HahnSeries.leadingCoeff_eq_zero.1 hw

theorem order_eq_zero_of_constant_coeff_ne_zero {w : F⸨X⸩} (hneg : ∀ n < 0, w.coeff n = 0) (h0 : w.coeff 0 ≠ 0) :
    w.order = 0 := by
  have hw : w ≠ 0 := fun h => h0 (by simp [h])
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero h0) ?_
  by_contra hlt
  exact order_coeff_ne_zero hw (hneg _ (not_le.1 hlt))

theorem product_coeff_of_nonneg_order {g w : F⸨X⸩} (hw0 : w.order = 0) (hw : w ≠ 0) (hg : 0 ≤ g.order) :
    (∀ n < 0, (g * w).coeff n = 0) ∧ (g * w).coeff 0 = g.coeff 0 * w.coeff 0 := by
  by_cases hg0 : g = 0
  · subst hg0
    simp
  have h_loc_11950 : (g * w).order = g.order := by rw [HahnSeries.order_mul hg0 hw, hw0, add_zero]
  refine ⟨fun n hn => HahnSeries.coeff_eq_zero_of_lt_order (by rw [h_loc_11950]; omega), ?_⟩
  rcases hg.lt_or_eq with hlt | heq
  · rw [HahnSeries.coeff_eq_zero_of_lt_order (x := g) hlt,
      HahnSeries.coeff_eq_zero_of_lt_order (x := g * w) (by rw [h_loc_11950]; exact hlt), zero_mul]
  · have := HahnSeries.coeff_mul_order_add_order g w
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, ← heq, hw0, add_zero] at this
    exact this

theorem order_nonneg_of_product_coeffs {g w : F⸨X⸩} (hw0 : w.order = 0) (hw : w ≠ 0)
    (hneg : ∀ n < 0, (g * w).coeff n = 0) (h0 : (g * w).coeff 0 ≠ 0) : 0 ≤ g.order := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at h0
  have h_loc_11950 : (g * w).order = g.order := by rw [HahnSeries.order_mul hg0 hw, hw0, add_zero]
  by_contra hlt
  exact order_coeff_ne_zero (mul_ne_zero hg0 hw) (by rw [h_loc_11950]; exact hneg _ (not_le.1 hlt))

theorem derivative_pow_of_order_one {f : F⸨X⸩} (hf : f.order = 1) (m : ℕ) :
    (derivative F f ^ m).order = 0 ∧ derivative F f ^ m ≠ 0 ∧
      (derivative F f ^ m).coeff 0 = f.coeff 1 ^ m ∧ f.coeff 1 ≠ 0 := by
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hc : f.coeff 1 ≠ 0 := by
    have := order_coeff_ne_zero eq_zero_of_rat_mul_integral
    rwa [hf] at this
  have hneg : ∀ n < 0, (derivative F f).coeff n = 0 := fun n hn => by
    rw [laurent_derivative_coeff, HahnSeries.coeff_eq_zero_of_lt_order (by rw [hf]; omega), mul_zero]
  have has_matrix_derivative_at_ratio : (derivative F f).coeff 0 = f.coeff 1 := by
    rw [laurent_derivative_coeff]
    simp
  have hu0 : (derivative F f).order = 0 := order_eq_zero_of_constant_coeff_ne_zero hneg (by rw [has_matrix_derivative_at_ratio]; exact hc)
  have hu : derivative F f ≠ 0 := fun h => hc (by rw [← has_matrix_derivative_at_ratio, h]; simp)
  refine ⟨by rw [HahnSeries.order_pow, hu0, smul_zero], pow_ne_zero _ hu, ?_, hc⟩
  induction m with
  | zero => simp
  | succ k ih =>
    have hk : 0 ≤ (derivative F f ^ k).order := by rw [HahnSeries.order_pow, hu0, smul_zero]
    rw [pow_succ, (product_coeff_of_nonneg_order hu0 hu hk).2, ih, has_matrix_derivative_at_ratio, pow_succ]

end Series

section MarkedSubalgebraFamily
variable {F : Type} [Field F]

theorem infinite_place_log_mul_pow (v : InfinitePlace F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) (m : ℕ) :
    Real.log (v (a * c ^ m)) = Real.log (v a) + m * Real.log (v c) := by
  rw [map_mul, map_pow, Real.log_mul (InfinitePlace.pos_iff.2 ha).ne'
    (pow_ne_zero _ (InfinitePlace.pos_iff.2 hc).ne'), Real.log_pow]

variable [NumberField F]

theorem finite_place_log_mul_pow (v : FinitePlace F) {a c : F} (ha : a ≠ 0) (hc : c ≠ 0) (m : ℕ) :
    Real.log (v (a * c ^ m)) = Real.log (v a) + m * Real.log (v c) := by
  rw [map_mul, map_pow, Real.log_mul (FinitePlace.pos_iff.2 ha).ne'
    (pow_ne_zero _ (FinitePlace.pos_iff.2 hc).ne'), Real.log_pow]

theorem log_product_formula_9 {c : F} (hc : c ≠ 0) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) +
      ∑ᶠ v : FinitePlace F, Real.log (v c) = 0 := by
  have h := NumberField.prod_abs_eq_one hc
  have h1 : ∀ w : InfinitePlace F, 0 < w c ^ w.mult :=
    fun w => pow_pos (InfinitePlace.pos_iff.2 hc) _
  have h2 : ∀ w : FinitePlace F, 0 < w c := fun w => FinitePlace.pos_iff.2 hc
  have hA : ∏ w : InfinitePlace F, w c ^ w.mult ≠ 0 := (Finset.prod_pos fun w _ => h1 w).ne'
  have hB : ∏ᶠ w : FinitePlace F, w c ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h
    exact zero_ne_one h
  have := congrArg Real.log h
  rw [Real.log_one, Real.log_mul hA hB, Real.log_prod (fun w _ => (h1 w).ne'),
    Real.log_finprod h2] at this
  simpa [Real.log_pow] using this

theorem finite_nonunit_places_mul_pow_iff {c : F} (hc : c ≠ 0) (m : ℕ) (a' : FinitePlace F → F) :
    {v : FinitePlace F | v (a' v * c ^ m) ≠ 1}.Finite ↔
      {v : FinitePlace F | v (a' v) ≠ 1}.Finite := by
  have hC : (Function.mulSupport fun v : FinitePlace F => v c).Finite :=
    FinitePlace.hasFiniteMulSupport hc
  constructor
  · intro hf
    refine (hf.union hC).subset fun v wed_100 => ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, Function.mem_mulSupport, not_or, not_not] at hn wed_100
    apply wed_100
    rw [← hn.1, map_mul, map_pow, hn.2, one_pow, mul_one]
  · intro hf
    refine (hf.union hC).subset fun v wed_100 => ?_
    by_contra hn
    simp only [Set.mem_union, Set.mem_ofPred_eq, Function.mem_mulSupport, not_or, not_not] at hn wed_100
    apply wed_100
    rw [map_mul, map_pow, hn.1, hn.2, one_pow, mul_one]

theorem infinite_place_log_sum {c : F} (hc : c ≠ 0) (m : ℕ) (a : InfinitePlace F → F)
    (a' : FinitePlace F → F) (ha : ∀ v, a v ≠ 0) (ha' : ∀ v, a' v ≠ 0)
    (hfin : {v : FinitePlace F | v (a' v) ≠ 1}.Finite) :
    ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v * c ^ m)) +
        ∑ᶠ v : FinitePlace F, Real.log (v (a' v * c ^ m)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v)) +
        ∑ᶠ v : FinitePlace F, Real.log (v (a' v)) := by
  have hP := log_product_formula_9 hc
  simp only [infinite_place_log_mul_pow _ (ha _) hc, finite_place_log_mul_pow _ (ha' _) hc]
  have hs1 : Function.HasFiniteSupport fun v : FinitePlace F => Real.log (v (a' v)) := by
    refine hfin.subset fun v wed_100 => ?_
    simp only [Function.mem_support] at wed_100
    simp only [Set.mem_ofPred_eq]
    intro h1
    rw [h1, Real.log_one] at wed_100
    exact wed_100 rfl
  have det_eq_weight_two_minor : Function.HasFiniteSupport fun v : FinitePlace F => (m : ℝ) * Real.log (v c) := by
    refine (FinitePlace.hasFiniteMulSupport hc).subset fun v wed_100 => ?_
    simp only [Function.mem_support] at wed_100
    simp only [Function.mem_mulSupport]
    intro h1
    rw [h1, Real.log_one, mul_zero] at wed_100
    exact wed_100 rfl
  rw [finsum_add_distrib hs1 det_eq_weight_two_minor, ← mul_finsum]
  have hI : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v (a v)) + m * Real.log (v c)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (a v)) +
        m * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v c) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [hI]
  linear_combination (m : ℝ) * hP

end MarkedSubalgebraFamily

section FixedPairDecomposition
variable {F : Type} [Field F] {C : SmoothCurve_1 F}

theorem mem_differential_space_iff (e : C.X ≃ {W : ValuationSubring C.field // Over F W})
    (he : ∀ x, (e x).1.toSubring = localRing_1 x) {n : ℕ} (y : Fin n → C.X) (m : ℕ) :
    ∀ ω, ω ∈ C.tensor_differentials (Set.range y) m ↔
      ∀ W ∉ Set.range fun i => (e (y i)).1, Over F W → ω ∈ differential_tensor_span F m (W : Set C.field) := by
  intro ω
  have h_loc_4613 : ∀ x, (((e x).1 : ValuationSubring C.field) : Set C.field) =
      ((localRing_1 x : Subring C.field) : Set C.field) := fun x => by
    rw [← he x]
    rfl
  simp only [tensor_differentials, Submodule.mem_iInf]
  constructor
  · intro h W hW hO
    have hx : e.symm ⟨W, hO⟩ ∉ Set.range y := by
      rintro ⟨i, hi⟩
      exact hW ⟨i, by simp only [hi, Equiv.apply_symm_apply]⟩
    have := h _ hx
    rwa [← h_loc_4613, Equiv.apply_symm_apply] at this
  · intro h x hx
    have hW : (e x).1 ∉ Set.range fun i => (e (y i)).1 := by
      rintro ⟨i, hi⟩
      exact hx ⟨i, e.injective (Subtype.ext hi)⟩
    have := h _ hW (e x).2
    rwa [h_loc_4613] at this

theorem valuation_lt_one_of_regular (e : C.X ≃ {W : ValuationSubring C.field // Over F W})
    (he : ∀ x, (e x).1.toSubring = localRing_1 x) (x : C.X) {g : C.field}
    (h : regular_at_point x g) : (e x).1.valuation g < 1 := by
  obtain ⟨a, ha, rfl⟩ := h
  have hmem : ∀ z : C.field, z ∈ (e x).1 ↔ ∃ b, algebraMap _ C.field b = z := fun z => by
    change z ∈ (e x).1.toSubring ↔ _
    rw [he x]
    rfl
  have mem : algebraMap _ C.field a ∈ (e x).1 := (hmem _).2 ⟨a, rfl⟩
  refine ((e x).1.valuation_lt_one_iff ⟨_, mem⟩).1 ?_
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, hu⟩
  obtain ⟨b, hb⟩ := (hmem _).1 ((u⁻¹ : ((e x).1)ˣ) : (e x).1).2
  have ha' := (IsLocalRing.mem_maximalIdeal a).1 ha
  apply ha'
  have hab : a * b = 1 := IsFractionRing.injective _ C.field ?_
  · exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, rfl⟩
  have h1 : (((⟨_, mem⟩ : (e x).1) * ((u⁻¹ : ((e x).1)ˣ) : (e x).1) : (e x).1) : C.field) = 1 := by
    rw [← hu, u.mul_inv]
    rfl
  rw [map_mul, map_one, hb]
  exact h1

end FixedPairDecomposition

theorem prime_specialization_of_uniformizer (G : ValuationGrowthHypotheses) (h_le_3861 : absolute_value_comparison_3) (h_loc_3178 : laurent_embedding_iff_pair_size_le_one) (h_loc_3728 : absolute_height_condition_3)
    (h_loc_14536 : local_absolute_value_bound_1) (h_arg_5368 : global_place_condition_2) : sharp_mordell_conjecture_6 := by
  intro F _ _ C x j n m y χ h hx hm hχ
  have : PerfectField F := PerfectField.ofCharZero
  have h_mem_1663 : IsFunctionField_1 F C.field := (G.words' F C).1
  obtain ⟨-, e, lie_bracket_eq_zero_of_ne⟩ := G.dedekind_domain_data_1 F C
  have he : ∀ x, (e x).1.toSubring = localRing_1 x := fun x => (lie_bracket_eq_zero_of_ne x).1
  have hPx := h_arg_5368 F C x j hx
  have trace_bound_of_entry_bounds : ∀ t : C.field, (j t).order = 1 → Transcendental F t := by
    intro t ht halg
    obtain ⟨c, rfl⟩ := h_mem_1663.2 t halg
    rw [AlgHom.commutes] at ht
    apply (derivative_pow_of_order_one ht 0).2.2.2
    rw [HahnSeries.algebraMap_apply']
    simp
  let P : Fin n → ValuationSubring C.field := fun i => (e (y i).exists_balanced_affine_rescaling).1
  have hPc : ∀ i, Over F (P i) ∧ ∀ f (c : regular_away_from_pole_algebra j), j f = c.1 →
      (P i).valuation (f - algebraMap F C.field (χ i c)) < 1 := fun i =>
    ⟨(e (y i).exists_balanced_affine_rescaling).2, fun f c hf => valuation_lt_one_of_regular e he _ (hχ i f c hf)⟩
  have mat_106 := mem_differential_space_iff e he (fun i => (y i).exists_balanced_affine_rescaling) m
  constructor
  · intro hC η θ hη hθ hfin
    obtain ⟨t, ht⟩ := hx.1
    obtain ⟨hw0, hw, hwc, hc⟩ := derivative_pow_of_order_one (F := F) ht m
    have h_loc_16547 := trace_bound_of_entry_bounds t ht
    have h_loc_2934 := h_loc_14536 F C.field h_mem_1663 j t m ⟨t, ht⟩ h_loc_16547 hm n χ P hPc
    have h_loc_18841 := h_loc_3178 F C.field h_mem_1663 j t m ⟨t, ht⟩ h_loc_16547 hm
    have h_loc_24578 := h_loc_3728 F C.field h_mem_1663 j t m ⟨t, ht⟩ h_loc_16547 hm
    choose s hs1 det_eq_weight_two_minor using fun v => (h_loc_2934 (η v)).1 (hη v).1
    choose s' h_ne_zero_630 h_loc_2198 using fun v => (h_loc_2934 (θ v)).1 (hθ v).1
    have key : ∀ (g : C.field) (ζ : F⸨X⸩), ζ = j g * derivative F (j t) ^ m →
        (∀ k < 0, ζ.coeff k = 0) → ζ.coeff 0 ≠ 0 →
          0 ≤ (j g).order ∧ ζ.coeff 0 = (j g).coeff 0 * (j t).coeff 1 ^ m ∧ (j g).coeff 0 ≠ 0 := by
      intro g ζ hζ h1 h2
      subst hζ
      have hg := order_nonneg_of_product_coeffs hw0 hw h1 h2
      have h3 := (product_coeff_of_nonneg_order hw0 hw hg).2
      rw [hwc] at h3
      refine ⟨hg, h3, fun h0 => h2 (by rw [h3, h0, zero_mul])⟩
    have complex_coordinates := fun v => key (s v) (η v) (hs1 v) (hη v).1.1 (hη v).2.1
    have h_loc_10794 := fun v => key (s' v) (θ v) (h_ne_zero_630 v) (hθ v).1.1 (hθ v).2.1
    have h_loc_13710 : {v : FinitePlace F | v ((j (s' v)).coeff 0) ≠ 1}.Finite := by
      refine (finite_nonunit_places_mul_pow_iff hc m _).1 ?_
      simpa only [(h_loc_10794 _).2.1] using hfin
    have hle := hC t s (fun v => (j (s v)).coeff 0) s' (fun v => (j (s' v)).coeff 0)
      ((hPx.1 t).2 ht)
      (fun v => ⟨⟨(mat_106 _).2 (det_eq_weight_two_minor v), (hPx.2 _ _).2 ⟨(complex_coordinates v).1, rfl⟩, (complex_coordinates v).2.2⟩,
        fun σ hσ => by
          rw [h_le_3861]
          exact (h_loc_18841 σ (s v)).1 (by rw [← hs1 v]; exact (hη v).2.2 σ hσ)⟩)
      (fun v => ⟨⟨(mat_106 _).2 (h_loc_2198 v), (hPx.2 _ _).2 ⟨(h_loc_10794 v).1, rfl⟩, (h_loc_10794 v).2.2⟩,
        (h_loc_24578 v.1 (s' v)).1 (by rw [← h_ne_zero_630 v]; exact (hθ v).2.2)⟩) h_loc_13710
    simp only [(complex_coordinates _).2.1, (h_loc_10794 _).2.1]
    rw [infinite_place_log_sum hc m _ _ (fun v => (complex_coordinates v).2.2) (fun v => (h_loc_10794 v).2.2) h_loc_13710]
    exact hle
  · intro hP t s a s' a' ht hs hs' hfin
    have mem_base_of_mem_dvr_localizations := (hPx.1 t).1 ht
    obtain ⟨hw0, hw, hwc, hc⟩ := derivative_pow_of_order_one (F := F) mem_base_of_mem_dvr_localizations m
    have h_loc_16547 := trace_bound_of_entry_bounds t mem_base_of_mem_dvr_localizations
    have h_loc_2934 := h_loc_14536 F C.field h_mem_1663 j t m ⟨t, mem_base_of_mem_dvr_localizations⟩ h_loc_16547 hm n χ P hPc
    have h_loc_18841 := h_loc_3178 F C.field h_mem_1663 j t m ⟨t, mem_base_of_mem_dvr_localizations⟩ h_loc_16547 hm
    have h_loc_24578 := h_loc_3728 F C.field h_mem_1663 j t m ⟨t, mem_base_of_mem_dvr_localizations⟩ h_loc_16547 hm
    have key : ∀ (g : C.field) (b : F), regular_at_point x.exists_balanced_affine_rescaling (g - algebraMap F _ b) →
        (j g * derivative F (j t) ^ m).coeff 0 = b * (j t).coeff 1 ^ m := by
      intro g b wed_100
      obtain ⟨h1, h2⟩ := (hPx.2 g b).1 wed_100
      rw [(product_coeff_of_nonneg_order hw0 hw h1).2, hwc, h2]
    have h_loc_13710 : {v : FinitePlace F |
        v ((j (s' v) * derivative F (j t) ^ m).coeff 0) ≠ 1}.Finite := by
      simp only [key _ _ (hs' _).1.2.1]
      exact (finite_nonunit_places_mul_pow_iff hc m a').2 hfin
    have hle := hP (fun v => j (s v) * derivative F (j t) ^ m)
      (fun v => j (s' v) * derivative F (j t) ^ m)
      (fun v => ⟨(h_loc_2934 _).2 ⟨s v, rfl, (mat_106 _).1 (hs v).1.1⟩,
        by rw [key _ _ (hs v).1.2.1]; exact mul_ne_zero (hs v).1.2.2 (pow_ne_zero _ hc),
        fun σ hσ => (h_loc_18841 σ (s v)).2 (by rw [← h_le_3861]; exact (hs v).2 σ hσ)⟩)
      (fun v => ⟨(h_loc_2934 _).2 ⟨s' v, rfl, (mat_106 _).1 (hs' v).1.1⟩,
        by rw [key _ _ (hs' v).1.2.1]; exact mul_ne_zero (hs' v).1.2.2 (pow_ne_zero _ hc),
        (h_loc_24578 v.1 (s' v)).2 (hs' v).2⟩) h_loc_13710
    simp only [key _ _ (hs _).1.2.1, key _ _ (hs' _).1.2.1] at hle
    rwa [infinite_place_log_sum hc m a a' (fun v => (hs v).1.2.2) (fun v => (hs' v).1.2.2) hfin] at hle

end valuation_property_2

theorem valuation_property_2 : compatibility_hypothesis_2 := by
  intro G h_le_3861 _ h_loc_3178 h_loc_3728 h_loc_14536 h_arg_5368
  exact valuation_property_2.prime_specialization_of_uniformizer G h_le_3861 h_loc_3178 h_loc_3728 h_loc_14536 h_arg_5368

end w_arith.SmoothCurve_1
