import P.EquivariantRadialContraction_M76444

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.RingExpr

open Filter

namespace RealLog

variable {K : Type} [Field K] {A : Subfield K}

theorem even_four_point_inequality_congr {f g : supported_on K → ℝ} (hf : EvenFourPointInequality A f) (hfg : ∀ᶠ τ in gen K, f τ = g τ) : EvenFourPointInequality A g := by
  obtain ⟨S, T, hSA, h_mem_380, hS, hT, hf⟩ := hf
  refine ⟨S, T, hSA, h_mem_380, hS, hT, ?_⟩
  filter_upwards [hf, hfg] with τ h1 h2
  rw [← h2, h1]

theorem even_four_point_zero : EvenFourPointInequality A fun _ => 0 :=
  ⟨{1}, {1}, by simp, by simp, ⟨1, by simp, one_ne_zero⟩,
    ⟨1, by simp, one_ne_zero⟩, Eventually.of_forall fun τ => by simp⟩

theorem even_four_point_log (hS : radial_contraction_valuation_extension_condition) {f : supported_on K → ℝ} (hf : Mat_100 A f) : EvenFourPointInequality A fun τ => Real.log (f τ) := by
  obtain ⟨S, T, hSA, h_mem_380, ⟨t, ht, exc_101⟩, hf⟩ := hf
  by_cases hs : ∃ s ∈ S, s ≠ 0
  · refine ⟨S, T, hSA, h_mem_380, hs, ⟨t, ht, exc_101⟩, ?_⟩
    filter_upwards [(hS K S T).2, (hS K T S).2, hf] with τ h1 h2 h3
    rw [h3, Real.log_div (h1.2.mpr hs).ne' (h2.2.mpr ⟨t, ht, exc_101⟩).ne']
  · refine even_four_point_inequality_congr even_four_point_zero ?_
    filter_upwards [(hS K S T).2, hf] with τ h1 h2
    have h0 : τ.ana_100 S = 0 := le_antisymm (not_lt.mp fun h => hs (h1.2.mp h)) ((hS K S T).1 τ).1
    rw [h2, h0, zero_div, Real.log_zero]

theorem exists_eventual_log_rational_span (hS : radial_contraction_valuation_extension_condition) {f : supported_on K → ℝ} (hf : EvenFourPointInequality A f) :
    ∃ g, Mat_100 A g ∧ ∀ᶠ τ in gen K, 0 < g τ ∧ f τ = Real.log (g τ) := by
  obtain ⟨S, T, hSA, h_mem_380, ⟨s, hs, hs0⟩, ⟨t, ht, exc_101⟩, hf⟩ := hf
  refine ⟨fun τ => τ.ana_100 S / τ.ana_100 T, ⟨S, T, hSA, h_mem_380, ⟨t, ht, exc_101⟩, Eventually.of_forall fun _ => rfl⟩, ?_⟩
  filter_upwards [(hS K S T).2, (hS K T S).2, hf] with τ h1 h2 h3
  have p1 : 0 < τ.ana_100 S := h1.2.mpr ⟨s, hs, hs0⟩
  have p2 : 0 < τ.ana_100 T := h2.2.mpr ⟨t, ht, exc_101⟩
  exact ⟨div_pos p1 p2, by rw [h3, Real.log_div p1.ne' p2.ne']⟩

theorem four_point_of_eventually_log (hS : radial_contraction_valuation_extension_condition) {f g : supported_on K → ℝ} (hg : Mat_100 A g)
    (h : ∀ᶠ τ in gen K, f τ = Real.log (g τ)) : EvenFourPointInequality A f :=
  even_four_point_inequality_congr (even_four_point_log hS hg) (h.mono fun _ h => h.symm)

theorem log_max {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log (max x y) = max (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log hx h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hy h)]

theorem log_min {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : Real.log (min x y) = min (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (Real.log_le_log hx h)]
  · rw [min_eq_right h, min_eq_right (Real.log_le_log hy h)]

theorem log_iinf {ι : Type} [Finite ι] {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    Real.log (⨅ i, x i) = ⨅ i, Real.log (x i) := by
  cases isEmpty_or_nonempty ι
  · simp
  · obtain ⟨i, hi⟩ := Finite.exists_min x
    have e1 : ⨅ j, x j = x i := le_antisymm (ciInf_le (Set.finite_range x).bddBelow i) (le_ciInf hi)
    have e2 : ⨅ j, Real.log (x j) = Real.log (x i) :=
      le_antisymm (ciInf_le (Set.finite_range _).bddBelow i)
        (le_ciInf fun j => Real.log_le_log (hx i) (hi j))
    rw [e1, e2]

theorem even_four_point_nat_mul (hS : radial_contraction_valuation_extension_condition) (hM : RationalAdjointSpanLaws A) {f : supported_on K → ℝ} (hf : EvenFourPointInequality A f) (n : ℕ) :
    EvenFourPointInequality A fun τ => (n : ℝ) * f τ := by
  obtain ⟨g, hg, hgf⟩ := exists_eventual_log_rational_span hS hf
  refine four_point_of_eventually_log hS (hM.pow g n hg) ?_
  filter_upwards [hgf] with τ h
  rw [h.2, Real.log_pow]

end RealLog

open RealLog in
theorem absolute_value_log_bound : intermediate_abs_condition := by
  intro hS hM K _ A
  have hM := hM K A
  have neg : ∀ f, EvenFourPointInequality A f → EvenFourPointInequality A fun τ => -f τ := fun f hf => by
    obtain ⟨g, hg, hgf⟩ := exists_eventual_log_rational_span hS hf
    refine four_point_of_eventually_log hS (hM.inv g hg) ?_
    filter_upwards [hgf] with τ h
    rw [h.2, Real.log_inv]
  refine ⟨fun f g hf hfg => even_four_point_inequality_congr hf hfg, fun f hf => even_four_point_log hS hf, even_four_point_zero, ?_, neg, ?_, ?_, ?_, ?_⟩
  · intro f f' hf hf'
    obtain ⟨g, hg, hgf⟩ := exists_eventual_log_rational_span hS hf
    obtain ⟨g', hg', h_le_7744⟩ := exists_eventual_log_rational_span hS hf'
    refine four_point_of_eventually_log hS (hM.mul g g' hg hg') ?_
    filter_upwards [hgf, h_le_7744] with τ h h'
    rw [h.2, h'.2, Real.log_mul h.1.ne' h'.1.ne']
  · intro f n hf
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
    · exact even_four_point_inequality_congr (even_four_point_nat_mul hS hM hf m) (Eventually.of_forall fun τ => by push_cast; rfl)
    · exact even_four_point_inequality_congr (neg _ (even_four_point_nat_mul hS hM hf m)) (Eventually.of_forall fun τ => by push_cast; ring)
  · intro f f' hf hf'
    obtain ⟨g, hg, hgf⟩ := exists_eventual_log_rational_span hS hf
    obtain ⟨g', hg', h_le_7744⟩ := exists_eventual_log_rational_span hS hf'
    refine four_point_of_eventually_log hS (hM.max g g' hg hg') ?_
    filter_upwards [hgf, h_le_7744] with τ h h'
    rw [h.2, h'.2, log_max h.1 h'.1]
  · intro f f' hf hf'
    obtain ⟨g, hg, hgf⟩ := exists_eventual_log_rational_span hS hf
    obtain ⟨g', hg', h_le_7744⟩ := exists_eventual_log_rational_span hS hf'
    refine four_point_of_eventually_log hS (hM.min g g' hg hg') ?_
    filter_upwards [hgf, h_le_7744] with τ h h'
    rw [h.2, h'.2, log_min h.1 h'.1]
  · intro ι _ f hf
    choose g hg hgf using fun i => exists_eventual_log_rational_span hS (hf i)
    refine four_point_of_eventually_log hS (hM.inf ι g hg) ?_
    filter_upwards [eventually_all.mpr hgf] with τ h
    rw [log_iinf fun i => (h i).1]
    exact iInf_congr fun i => (h i).2

end w_arith.ValuedFieldExtensions_5.RingExpr
