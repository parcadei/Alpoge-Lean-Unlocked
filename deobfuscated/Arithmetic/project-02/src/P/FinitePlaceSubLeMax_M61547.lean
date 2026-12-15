module
public import P.HeightBoundOfDegreewiseEstimate_M56592
public import P.QuotientEvalIndependence_M54042
public import P.ResidueCongrMul_M07629
public import P.SumNegLogPlacesLe_M86751

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace intermediate_condition_of_number_field_extension
open NumberField Module MvPolynomial w_arith.V PolynomialFieldExtension_2

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ}
  {K : Type} [Field K] [Algebra k K]

def field_point_polynomial_bound (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) {ι' : Type} (τ : ι' → MvPolynomial (Fin (r + 1)) k) :
    ∀ (F : Type) [Field F] [NumberField F], FieldValuedPoint K F → ℝ → Prop :=
  fun F _ _ z t => ∃ T : Finset (FinitePlace F), (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
    t = ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))))

private theorem log_difference_nonneg {x c : ℝ} (hx : 0 ≤ x) (hxc : x ≤ c) (hc : 1 ≤ c) :
    0 ≤ -Real.log x + Real.log c := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, Real.log_zero]
    linarith [Real.log_nonneg hc]
  · linarith [Real.log_le_log h hxc]

private theorem neg_log_le_of_le_mul {ν ν' c : ℝ} (hν : 0 ≤ ν) (hνν' : ν ≤ ν') (h : ν' ≤ c * ν) (hc : 1 ≤ c) :
    -Real.log ν ≤ -Real.log ν' + Real.log c := by
  rcases hν.eq_or_lt with h0 | hpos
  · rw [← h0] at h hνν' ⊢
    have : ν' = 0 := le_antisymm (by simpa using h) hνν'
    rw [this, Real.log_zero]
    linarith [Real.log_nonneg hc]
  · have h_lt_273 : 0 < ν' := hpos.trans_le hνν'
    have := Real.log_le_log h_lt_273 h
    rw [Real.log_mul (by linarith) hpos.ne'] at this
    linarith

private theorem neg_log_product_bound {ν h_arg_11220 h_arg_3904 c : ℝ} (hν : 0 ≤ ν) (hf : ν ≤ h_arg_11220) (hg : ν ≤ h_arg_3904)
    (hfg : h_arg_11220 * h_arg_3904 ≤ c * ν) (hfc : h_arg_11220 ≤ c) (mem_bot_of_is_algebraic : h_arg_3904 ≤ c) (hc : 1 ≤ c) :
    -Real.log ν ≤ -Real.log h_arg_11220 + -Real.log h_arg_3904 + Real.log c := by
  rcases hν.eq_or_lt with h0 | hpos
  · rw [← h0] at hf hg hfg ⊢
    have h_loc_23187 : h_arg_11220 * h_arg_3904 = 0 := le_antisymm (by simpa using hfg) (mul_nonneg hf hg)
    rw [Real.log_zero]
    rcases mul_eq_zero.1 h_loc_23187 with h | h
    · rw [h, Real.log_zero]
      linarith [log_difference_nonneg hg mem_bot_of_is_algebraic hc]
    · rw [h, Real.log_zero]
      linarith [log_difference_nonneg hf hfc hc]
  · have h1 := Real.log_le_log (mul_pos (hpos.trans_le hf) (hpos.trans_le hg)) hfg
    rw [Real.log_mul (hpos.trans_le hf).ne' (hpos.trans_le hg).ne', Real.log_mul (by linarith) hpos.ne'] at h1
    linarith

private theorem isup_option_eq_max {ι' : Type} [Finite ι'] (h : Option ι' → ℝ) (h0 : ∀ o, 0 ≤ h o) :
    ⨆ o, h o = max (h none) (⨆ i, h (some i)) := by
  apply le_antisymm
  · refine ciSup_le fun o => ?_
    cases o with
    | none => exact le_max_left _ _
    | some i => exact (le_ciSup (f := fun i => h (some i)) (Set.finite_range _).bddAbove i).trans (le_max_right _ _)
  · exact max_le (le_ciSup (Set.finite_range h).bddAbove none)
      (Real.iSup_le (fun i => le_ciSup (Set.finite_range h).bddAbove (some i)) (Real.iSup_nonneg fun o => h0 o))

theorem exists_common_denominator_for_mv_coeffs [NumberField k] (S : Finset (MvPolynomial (Fin (r + 1)) k)) :
    ∃ R : ℕ, 0 < R ∧ ∀ (F : Type) [Field F] [NumberField F] (χ : k →+* F) (w : FinitePlace F),
      ∀ p ∈ S, ∀ m, w ((R : F) * χ (p.coeff m)) ≤ 1 := by
  classical
  obtain ⟨R, hR, h⟩ := exists_common_integral_denominator_2 (S.biUnion fun p => p.support.image p.coeff)
  refine ⟨R, hR, fun F _ _ χ w p hp m => ?_⟩
  by_cases hm : m ∈ p.support
  · exact h F χ w _ (Finset.mem_biUnion.2 ⟨p, hp, Finset.mem_image.2 ⟨m, hm, rfl⟩⟩)
  · rw [MvPolynomial.notMem_support_iff.1 hm, map_zero, mul_zero, map_zero]
    exact zero_le_one

private theorem finite_place_polynomial_estimate_1 {F : Type} [Field F] [NumberField F] {z : FieldValuedPoint K F}
    (hk : ∀ c : k, algebraMap k K c ∈ z.A) {y : Fin (r + 1) → K} (hy : ∀ l, y l ∈ z.A) (w : FinitePlace F)
    (R : ℕ) {ι' : Type} [Fintype ι'] (a τ : ι' → MvPolynomial (Fin (r + 1)) k)
    (ha : ∀ i m, w ((R : F) * integer_to_subring z hk ((a i).coeff m)) ≤ 1) (hw : ∀ l, w (z.val (y l)) ≤ 1) :
    w (R : F) * w (∑ i, z.val (aeval y (a i)) * z.val (aeval y (τ i))) ≤ ⨆ i, w (z.val (aeval y (τ i))) := by
  rw [← map_mul, Finset.mul_sum]
  refine valuation_approximation_property_1.finite_place_sum_le w _ _ (Real.iSup_nonneg fun i => apply_nonneg w _) fun i _ => ?_
  rw [← mul_assoc, map_mul, map_mul]
  have h1 := place_mul_eval_le_one hk hy w R (a i) (ha i) hw
  have h2 : w (z.val (aeval y (τ i))) ≤ ⨆ i, w (z.val (aeval y (τ i))) :=
    le_ciSup (f := fun i => w (z.val (aeval y (τ i)))) (Set.finite_range _).bddAbove i
  calc w (R : F) * w (z.val (aeval y (a i))) * w (z.val (aeval y (τ i)))
      ≤ 1 * w (z.val (aeval y (τ i))) := mul_le_mul_of_nonneg_right h1 (apply_nonneg w _)
    _ ≤ _ := by rw [one_mul]; exact h2

private theorem finite_place_coordinate_sup_bound {F : Type} [Field F] [NumberField F] (z : FieldValuedPoint K F) (y : Fin (r + 1) → K)
    (w : FinitePlace F) {ι' : Type} [Finite ι'] (f : MvPolynomial (Fin (r + 1)) k)
    (τ : ι' → MvPolynomial (Fin (r + 1)) k) :
    ⨆ q : Option ι', w (z.val (aeval y (q.elim f τ))) =
      max (w (z.val (aeval y f))) (⨆ i, w (z.val (aeval y (τ i)))) :=
  isup_option_eq_max (fun q => w (z.val (aeval y (q.elim f τ)))) fun _ => apply_nonneg w _

private theorem max_mul_max_le {A B n c : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hn : 0 ≤ n) (h_loc_13737 : A ≤ c)
    (hBc : B ≤ c) (hnc : n ≤ c) (hAB : A * B ≤ c * n) : max A n * max B n ≤ c * n := by
  rcases le_total A n with h | h <;> rcases le_total B n with h' | h'
  · rw [max_eq_right h, max_eq_right h']
    nlinarith
  · rw [max_eq_right h, max_eq_left h']
    nlinarith
  · rw [max_eq_left h, max_eq_right h']
    nlinarith
  · rw [max_eq_left h, max_eq_left h']
    exact hAB

private theorem derivation_det_quotient (D₁ D₂ : Derivation k K K) {A B : K} (hB : B ≠ 0) :
    D₁ A * D₂ B - D₂ A * D₁ B = B * (D₁ (A / B) * D₂ B - D₂ (A / B) * D₁ B) := by
  rw [Derivation.leibniz_div, Derivation.leibniz_div]
  simp only [smul_eq_mul]
  field_simp
  ring

private theorem finite_place_sub_le_max_2 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (x y : F) :
    w (x - y) ≤ max (w x) (w y) := by
  rw [sub_eq_add_neg]
  exact (FinitePlace.add_le w x (-y)).trans (by rw [map_neg_eq_map])

private theorem valuation_one_add_eq_one {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {U : F} (hU : w U < 1) :
    w (1 + U) = 1 := by
  apply le_antisymm
  · exact (FinitePlace.add_le w 1 U).trans (by rw [map_one]; exact max_le le_rfl hU.le)
  · have h := FinitePlace.add_le w (1 + U) (-U)
    rw [add_neg_cancel_right, map_one, map_neg_eq_map] at h
    rcases le_max_iff.1 h with h' | h'
    · exact h'
    · exact absurd h' (not_le.2 hU)

private theorem neg_log_max_bound {ν m a G c : ℝ} (hν : 0 ≤ ν) (ha0 : 0 ≤ a) (hG : 0 ≤ G)
    (ha : a ≤ c * ν) (hm : m ≤ a * (G * c)) (hc : 1 ≤ c) :
    -Real.log ν ≤ -Real.log (max m ν) + Real.log (max 1 G) + 2 * Real.log c := by
  have hc0 : 0 ≤ c := by linarith
  have hC : 1 ≤ c ^ 2 * max 1 G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hc) (le_max_left _ _)
  have h := neg_log_le_of_le_mul hν (le_max_right m ν) (c := c ^ 2 * max 1 G) ?_ hC
  · rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h
    push_cast at h
    linarith
  · refine max_le ?_ (by nlinarith)
    calc m ≤ a * (G * c) := hm
      _ ≤ (c * ν) * (max 1 G * c) :=
        mul_le_mul ha (mul_le_mul_of_nonneg_right (le_max_right 1 G) hc0) (by positivity) (by positivity)
      _ = c ^ 2 * max 1 G * ν := by ring

private theorem finite_place_selection_condition {F B : Type} [Field F] [NumberField F] (j : Option B → F)
    (u : Option B → Unit → F) (hj : j none = 1) (hu : ∀ i, u none i = 1) (T : Finset (FinitePlace F))
    (complexity_select_option : FinitePlace F → Option B) (aeval_factorization : ∀ w ∉ T, complexity_select_option w = none) (hex_100 : ∀ w ∈ T, ∀ i, w (u (complexity_select_option w) i) = 1) :
    adelic_height j u (fun _ => none) complexity_select_option = ∑ w ∈ T, Real.log (w (j (complexity_select_option w))) := by
  classical
  unfold adelic_height
  have h1 : ∑ v : InfinitePlace F, v.mult * Real.log (v (j none)) = 0 := by simp [hj]
  rw [h1, zero_add, finsum_eq_sum_of_support_subset (s := T)]
  · refine Finset.sum_congr rfl fun w hw => ?_
    have : ¬ ∃ i, w (u (complexity_select_option w) i) ≠ 1 := by
      push_neg
      exact hex_100 w hw
    rw [if_neg this, sub_zero]
  · intro w hw
    by_contra h_mem_1890
    apply hw
    simp [aeval_factorization w h_mem_1890, hj, hu]

theorem chart_ideal_condition [NumberField k] (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) {ι' : Type} [Finite ι']
    (τ : ι' → MvPolynomial (Fin (r + 1)) k) (hτ : Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) = ⊤) :
    ω.projective_point_field_condition ξ (field_point_polynomial_bound ξ b τ) := by
  classical
  have := Fintype.ofFinite ι'
  obtain ⟨a, ha⟩ := polynomial_of_mem_span_sup τ
    (show (1 : MvPolynomial (Fin (r + 1)) k) ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) from hτ ▸ Submodule.mem_top)
  obtain ⟨R, hR, h_le_7125⟩ := exists_common_denominator_for_mv_coeffs (r := r) (Finset.univ.image a)
  refine HomogeneousCoefficientSystem.projective_point_field_condition.hei_100 0 (Finset.univ.image fun l => ξ l / ξ b) fun d =>
    ⟨d * Real.log R, fun F _ _ hd z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hy : ∀ l, ξ l / ξ b ∈ z.A := fun l => hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  have h_loc_5752 : ∀ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i)))) ≤
      -Real.log (w (R : F)) := by
    intro w hw
    have hlo_118 : 0 < w (R : F) := FinitePlace.pos_iff.2 (by exact_mod_cast hR.ne')
    have h1 := finite_place_polynomial_estimate_1 hk hy w R a τ
      (fun i m => h_le_7125 F (integer_to_subring z hk) w (a i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) m) (hT w hw)
    rw [← eval_sum_mul hk hy, ← ha, map_one, val_100, map_one, mul_one] at h1
    linarith [Real.log_le_log hlo_118 h1]
  have hsum := sum_neg_log_places_le R hR T
  have hL := HomogeneousCoefficientSystem.one_le_one_add_log_discr F
  have h_loc_15062 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  rw [ht]
  calc ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))))
      ≤ ∑ w ∈ T, -Real.log (w (R : F)) := Finset.sum_le_sum h_loc_5752
    _ ≤ finrank ℚ F * Real.log R := hsum
    _ ≤ 0 * ω.filtered_finite_place_log_norm_sum (fun l => z.val (ξ l)) + d * Real.log R * (1 + Real.log |(discr F : ℝ)|) := by
      rw [hd, zero_mul, zero_add]
      nlinarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) h_loc_15062]

theorem mul_mem_chart_ideal_condition [NumberField k] (ξ : Fin (r + 1) → K) (b : Fin (r + 1)) {ι' : Type} [Finite ι']
    (τ : ι' → MvPolynomial (Fin (r + 1)) k) (f g : MvPolynomial (Fin (r + 1)) k)
    (hfg : f * g ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K))
    (hf : ω.projective_point_field_condition ξ (field_point_polynomial_bound ξ b fun q : Option ι' => q.elim f τ))
    (hg : ω.projective_point_field_condition ξ (field_point_polynomial_bound ξ b fun q : Option ι' => q.elim g τ)) :
    ω.projective_point_field_condition ξ (field_point_polynomial_bound ξ b τ) := by
  classical
  have := Fintype.ofFinite ι'
  obtain ⟨a, ha⟩ := polynomial_of_mem_span_sup τ hfg
  obtain ⟨R, hR, h_le_7125⟩ := exists_common_denominator_for_mv_coeffs (r := r) (Finset.univ.image a ∪ Finset.univ.image τ ∪ {f, g})
  refine (hf.add hg).mono (Finset.univ.image fun l => ξ l / ξ b) 0 fun d =>
    ⟨d * Real.log R, fun F _ _ hd z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hy : ∀ l, ξ l / ξ b ∈ z.A := fun l => hz _ (Finset.mem_image_of_mem _ (Finset.mem_univ l))
  refine ⟨(∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim f τ))))) +
      ∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim g τ)))),
    ⟨_, _, ⟨T, hT, rfl⟩, ⟨T, hT, rfl⟩, le_rfl⟩, ?_⟩
  have h_loc_5752 : ∀ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i)))) ≤
      -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim f τ)))) +
      -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim g τ)))) +
      -Real.log (w (R : F)) := by
    intro w hw
    have hlo_118 : 0 < w (R : F) := FinitePlace.pos_iff.2 (by exact_mod_cast hR.ne')
    have hc : 1 ≤ (w (R : F))⁻¹ := (one_le_inv₀ hlo_118).2 (finite_place_nat_cast_le_one_4 w R)
    have hle : ∀ p ∈ Finset.univ.image a ∪ Finset.univ.image τ ∪ {f, g},
        w (z.val (aeval (fun l => ξ l / ξ b) p)) ≤ (w (R : F))⁻¹ := fun p hp => by
      rw [← one_div, le_div_iff₀' hlo_118]
      exact place_mul_eval_le_one hk hy w R p (h_le_7125 F (integer_to_subring z hk) w p hp) (hT w hw)
    have h_loc_5653 : 0 ≤ ⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))) :=
      Real.iSup_nonneg fun i => apply_nonneg w _
    have h_ne_zero_944 : ⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))) ≤ (w (R : F))⁻¹ :=
      Real.iSup_le (fun i => hle _ (by simp)) (inv_nonneg.2 hlo_118.le)
    have hfg' : w (z.val (aeval (fun l => ξ l / ξ b) f)) * w (z.val (aeval (fun l => ξ l / ξ b) g)) ≤
        (w (R : F))⁻¹ * ⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))) := by
      have h1 := finite_place_polynomial_estimate_1 hk hy w R a τ
        (fun i m => h_le_7125 F (integer_to_subring z hk) w (a i) (by simp) m) (hT w hw)
      rw [← eval_sum_mul hk hy, ← ha, map_mul, residue_congr_mul z (aeval_mem_of_integral_coeffs hk hy f) (aeval_mem_of_integral_coeffs hk hy g), map_mul] at h1
      rw [inv_mul_eq_div, le_div_iff₀' hlo_118]
      exact h1
    rw [finite_place_coordinate_sup_bound z _ w f τ, finite_place_coordinate_sup_bound z _ w g τ]
    have := neg_log_product_bound h_loc_5653 (le_max_right _ _) (le_max_right _ _)
      (max_mul_max_le (apply_nonneg w _) (apply_nonneg w _) h_loc_5653 (hle f (by simp)) (hle g (by simp)) h_ne_zero_944 hfg')
      (max_le (hle f (by simp)) h_ne_zero_944) (max_le (hle g (by simp)) h_ne_zero_944) hc
    rwa [Real.log_inv] at this
  have hsum := sum_neg_log_places_le R hR T
  have hL := HomogeneousCoefficientSystem.one_le_one_add_log_discr F
  have h_loc_15062 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  have h2 := Finset.sum_le_sum h_loc_5752
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
  rw [ht, hd] at *
  nlinarith [mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) h_loc_15062]

theorem homogeneous_chart_derivation_condition [NumberField k] (hρ : Homogeneous_1 ρ) {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (Φ : ω.GeneratingPointData o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅) (h_mem_1352 : ξ b ≠ 0)
    {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l)) (h_le_986 : number_field_extension_condition_21) {ι' : Type}
    [Finite ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k) {s₁ s₂ : MvPolynomial (Fin (r + 1)) k}
    (h₁ : s₁ ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K)) (h₂ : s₂ ∈ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K)) (i j : Fin Φ.n)
    (hM : (∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂) ∉ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K))
    (hs : ω.projective_point_field_condition ξ (field_point_polynomial_bound ξ b fun q : Option ι' => q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ)) :
    ω.projective_point_field_condition ξ (field_point_polynomial_bound ξ b τ) := by
  classical
  have := Fintype.ofFinite ι'
  have hchain : ∀ (c : Fin Φ.n) (s : MvPolynomial (Fin (r + 1)) k),
      aeval (fun l => ξ l / ξ b) (∑ l, d c l * pderiv l s) = Φ.D c (aeval (fun l => ξ l / ξ b) s) := by
    intro c s
    rw [IntegralExtensions_2.derivation_aeval_eq_sum (Φ.D c) (fun l => ξ l / ξ b) s, map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    show _ = _ • Φ.D c (ξ l / ξ b)
    rw [hd c l, map_mul, smul_eq_mul, mul_comm]
  have exists_det_difference_representation : RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) ≤ Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) := le_sup_right
  have h_loc_24416 : aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) = Φ.D i (aeval (fun l => ξ l / ξ b) s₁) * Φ.D j (aeval (fun l => ξ l / ξ b) s₂) -
      Φ.D j (aeval (fun l => ξ l / ξ b) s₁) * Φ.D i (aeval (fun l => ξ l / ξ b) s₂) := by
    simp only [map_sub, map_mul, hchain]
  have h_loc_15711 : aeval (fun l => ξ l / ξ b) s₁ ≠ 0 := fun h0 => hM (exists_det_difference_representation (by rw [RingHom.mem_ker, h_loc_24416, h0]; simp))
  have h_loc_23095 : aeval (fun l => ξ l / ξ b) s₂ ≠ 0 := fun h0 => hM (exists_det_difference_representation (by rw [RingHom.mem_ker, h_loc_24416, h0]; simp))
  obtain ⟨fn, pairing_neg_left⟩ : ∃ fn : Fin 2 × Fin 2 × Fin 2 → K, ∀ e p c, fn (e, p, c) = (if p = 0 then 0 else 1) +
      (if e = 0 then aeval (fun l => ξ l / ξ b) s₁ / aeval (fun l => ξ l / ξ b) s₂ else aeval (fun l => ξ l / ξ b) s₂ / aeval (fun l => ξ l / ξ b) s₁) :=
    ⟨fun β => (if β.2.1 = 0 then 0 else 1) +
      (if β.1 = 0 then aeval (fun l => ξ l / ξ b) s₁ / aeval (fun l => ξ l / ξ b) s₂ else aeval (fun l => ξ l / ξ b) s₂ / aeval (fun l => ξ l / ξ b) s₁), fun _ _ _ => rfl⟩
  obtain ⟨idx, hidx⟩ : ∃ idx : Fin 2 × Fin 2 × Fin 2 → Fin Φ.n, ∀ e p c, idx (e, p, c) = if c = 0 then i else j :=
    ⟨fun β => if β.2.2 = 0 then i else j, fun _ _ _ => rfl⟩
  have h_loc_21339 := h_le_986 k r ι ρ hρ ω K o ξ Φ {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0} (fun β => fn β.1) (fun β => idx β.1) (fun β => β.2)
  obtain ⟨a₁, ha₁⟩ := polynomial_of_mem_span_sup τ h₁
  obtain ⟨a₂, ha₂⟩ := polynomial_of_mem_span_sup τ h₂
  obtain ⟨R, hR, h_le_7125⟩ := exists_common_denominator_for_mv_coeffs (r := r) (Finset.univ.image a₁ ∪ Finset.univ.image a₂ ∪
    Finset.univ.image τ ∪ {∑ l, d i l * pderiv l s₁, ∑ l, d j l * pderiv l s₁, ∑ l, d i l * pderiv l s₂,
      ∑ l, d j l * pderiv l s₂})
  refine (hs.add h_loc_21339).mono (Finset.univ.image (fun l => ξ l / ξ b) ∪ (Finset.univ.image fn ∪
    (Finset.univ.image (fun β => Φ.D (idx β) (fn β)) ∪ Finset.univ.image (fun β => Φ.D (idx β) (fn β) / fn β)))) 0
    fun exists_continuous_polynomial_divided_difference => ⟨2 * exists_continuous_polynomial_divided_difference * Real.log R, fun F _ _ h_diff_20 z hz hk t ⟨T, hT, ht⟩ => ?_⟩
  have hy : ∀ l, ξ l / ξ b ∈ z.A := fun l => hz _ (by simp)
  have h_mem_1703 : ∀ β, fn β ∈ z.A := fun β => hz _ (by simp)
  have hDA : ∀ β, Φ.D (idx β) (fn β) ∈ z.A := fun β => hz _ (by simp)
  have h_mem_2118 : ∀ β, Φ.D (idx β) (fn β) / fn β ∈ z.A := fun β => hz _ (by simp)
  obtain ⟨sec_103, h_loc_15441⟩ : ∃ sec_103 : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0} → F,
      sec_103 = fun β => β.elim 1 fun β => z.val (Φ.D (idx β.1) (fn β.1) / fn β.1) := ⟨_, rfl⟩
  obtain ⟨eva_110, h_ne_zero_489⟩ : ∃ eva_110 : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0} → Unit → F,
      eva_110 = fun β _ => β.elim 1 fun β => z.val (fn β.1) := ⟨_, rfl⟩
  have h_loc_5752 : ∀ w ∈ T, ∃ β : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, (∀ i', w (eva_110 β i') = 1) ∧
      -Real.log (⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q)))) ≤
        -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ)))) + Real.log (w (sec_103 β)) +
          2 * -Real.log (w (R : F)) := by
    intro w hw
    have hlo_118 : 0 < w (R : F) := FinitePlace.pos_iff.2 (by exact_mod_cast hR.ne')
    have hc : 1 ≤ (w (R : F))⁻¹ := (one_le_inv₀ hlo_118).2 (finite_place_nat_cast_le_one_4 w R)
    have h_loc_15062 : 0 ≤ -Real.log (w (R : F)) := by
      linarith [Real.log_nonpos hlo_118.le (finite_place_nat_cast_le_one_4 w R)]
    have hle : ∀ p ∈ Finset.univ.image a₁ ∪ Finset.univ.image a₂ ∪ Finset.univ.image τ ∪
        {∑ l, d i l * pderiv l s₁, ∑ l, d j l * pderiv l s₁, ∑ l, d i l * pderiv l s₂, ∑ l, d j l * pderiv l s₂},
        w (z.val (aeval (fun l => ξ l / ξ b) p)) ≤ (w (R : F))⁻¹ := fun p hp => by
      rw [← one_div, le_div_iff₀' hlo_118]
      exact place_mul_eval_le_one hk hy w R p (h_le_7125 F (integer_to_subring z hk) w p hp) (hT w hw)
    have h_loc_5653 : 0 ≤ ⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q))) := Real.iSup_nonneg fun q => apply_nonneg w _
    have h_le_951 : ∀ (s : MvPolynomial (Fin (r + 1)) k) (a : ι' → MvPolynomial (Fin (r + 1)) k),
        aeval (fun l => ξ l / ξ b) s = aeval (fun l => ξ l / ξ b) (∑ q, a q * τ q) →
        (∀ q m, w ((R : F) * integer_to_subring z hk ((a q).coeff m)) ≤ 1) →
        w (z.val (aeval (fun l => ξ l / ξ b) s)) ≤ (w (R : F))⁻¹ * ⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q))) := by
      intro s a is_unit_of_invertible_change ham
      have h1 := finite_place_polynomial_estimate_1 hk hy w R a τ ham (hT w hw)
      rw [← eval_sum_mul hk hy, ← is_unit_of_invertible_change] at h1
      rw [inv_mul_eq_div, le_div_iff₀' hlo_118]
      exact h1
    have hs₁ := h_le_951 s₁ a₁ ha₁ fun q m => h_le_7125 F (integer_to_subring z hk) w (a₁ q) (by simp) m
    have hs₂ := h_le_951 s₂ a₂ ha₂ fun q m => h_le_7125 F (integer_to_subring z hk) w (a₂ q) (by simp) m
    rw [finite_place_coordinate_sup_bound z _ w _ τ]
    generalize (⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q)))) = ν at h_loc_5653 hs₁ hs₂ ⊢
    have h_loc_18050 : ∀ (e : Fin 2) (finite_sequence_average h_loc_14320 : MvPolynomial (Fin (r + 1)) k) (c₁ c₂ : Fin Φ.n),
        (if e = 0 then aeval (fun l => ξ l / ξ b) s₁ / aeval (fun l => ξ l / ξ b) s₂ else aeval (fun l => ξ l / ξ b) s₂ / aeval (fun l => ξ l / ξ b) s₁) =
          aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320 →
        aeval (fun l => ξ l / ξ b) h_loc_14320 ≠ 0 → (c₁ = i ∧ c₂ = j ∨ c₁ = j ∧ c₂ = i) →
        aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) = aeval (fun l => ξ l / ξ b) h_loc_14320 * (Φ.D c₁ (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320) * Φ.D c₂ (aeval (fun l => ξ l / ξ b) h_loc_14320) -
          Φ.D c₂ (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320) * Φ.D c₁ (aeval (fun l => ξ l / ξ b) h_loc_14320)) →
        w (z.val (aeval (fun l => ξ l / ξ b) finite_sequence_average)) ≤ w (z.val (aeval (fun l => ξ l / ξ b) h_loc_14320)) →
        w (z.val (aeval (fun l => ξ l / ξ b) h_loc_14320)) ≤ (w (R : F))⁻¹ * ν →
        w (z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₁ l * pderiv l h_loc_14320))) ≤ (w (R : F))⁻¹ →
        w (z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₂ l * pderiv l h_loc_14320))) ≤ (w (R : F))⁻¹ →
        ∃ β : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, (∀ i', w (eva_110 β i') = 1) ∧
          -Real.log ν ≤ -Real.log (max (w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂))))) ν) + Real.log (w (sec_103 β)) +
            2 * -Real.log (w (R : F)) := by
      intro e finite_sequence_average h_loc_14320 c₁ c₂ hbase hD h_le_3098 h_loc_4049 exists_linear_derivation_matrix h_arg_2185 he₁ he₂
      have h_mem_376 : aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320 ∈ z.A := by
        have := h_mem_1703 (e, 0, 0)
        rwa [pairing_neg_left, if_pos rfl, zero_add, hbase] at this
      have h_loc_1297 : ∀ c : Fin 2, Φ.D (if c = 0 then i else j) (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320) ∈ z.A := fun c => by
        have := hDA (e, 0, c)
        rwa [pairing_neg_left, hidx, if_pos rfl, zero_add, hbase] at this
      have h_loc_2268 : ∀ c, (c = i ∨ c = j) → Φ.D c (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320) ∈ z.A := by
        rintro c (rfl | rfl)
        · simpa using h_loc_1297 0
        · simpa using h_loc_1297 1
      have hc₁ : c₁ = i ∨ c₁ = j := by rcases h_le_3098 with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]
      have hc₂ : c₂ = i ∨ c₂ = j := by rcases h_le_3098 with ⟨-, h⟩ | ⟨-, h⟩ <;> simp [h]
      have h_le_8236 : z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂))) = z.val (aeval (fun l => ξ l / ξ b) h_loc_14320) *
          (z.val (Φ.D c₁ (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320)) * z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₂ l * pderiv l h_loc_14320)) -
            z.val (Φ.D c₂ (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320)) * z.val (aeval (fun l => ξ l / ξ b) (∑ l, d c₁ l * pderiv l h_loc_14320))) := by
        rw [h_loc_4049, ← hchain c₂ h_loc_14320, ← hchain c₁ h_loc_14320,
          residue_congr_mul z (aeval_mem_of_integral_coeffs hk hy _) (z.A.sub_mem (z.A.mul_mem (h_loc_2268 c₁ hc₁) (aeval_mem_of_integral_coeffs hk hy _))
            (z.A.mul_mem (h_loc_2268 c₂ hc₂) (aeval_mem_of_integral_coeffs hk hy _))),
          val_sub_1 z (z.A.mul_mem (h_loc_2268 c₁ hc₁) (aeval_mem_of_integral_coeffs hk hy _)) (z.A.mul_mem (h_loc_2268 c₂ hc₂) (aeval_mem_of_integral_coeffs hk hy _)),
          residue_congr_mul z (h_loc_2268 c₁ hc₁) (aeval_mem_of_integral_coeffs hk hy _), residue_congr_mul z (h_loc_2268 c₂ hc₂) (aeval_mem_of_integral_coeffs hk hy _)]
      have hne_106 : 0 ≤ max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320))))
          (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320)))) := le_max_of_le_left (apply_nonneg w _)
      have h_le_4818 : w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)))) ≤ w (z.val (aeval (fun l => ξ l / ξ b) h_loc_14320)) *
          (max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320)))) * (w (R : F))⁻¹) := by
        have key : w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)))) ≤ w (z.val (aeval (fun l => ξ l / ξ b) h_loc_14320)) *
            (max (w (z.val (Φ.D c₁ (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320))))
              (w (z.val (Φ.D c₂ (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320)))) * (w (R : F))⁻¹) := by
          rw [h_le_8236, map_mul]
          refine mul_le_mul_of_nonneg_left ((finite_place_sub_le_max_2 w _ _).trans (max_le ?_ ?_)) (apply_nonneg w _)
          · rw [map_mul]
            exact mul_le_mul (le_max_left _ _) he₂ (apply_nonneg w _) (le_max_of_le_left (apply_nonneg w _))
          · rw [map_mul]
            exact mul_le_mul (le_max_right _ _) he₁ (apply_nonneg w _) (le_max_of_le_left (apply_nonneg w _))
        rcases h_le_3098 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact key
        · rwa [max_comm] at key
      by_cases hD0 : w (z.val (aeval (fun l => ξ l / ξ b) h_loc_14320)) = 0
      · refine ⟨none, fun _ => by simp [h_ne_zero_489], ?_⟩
        have hm0 : w (z.val (aeval (fun l => ξ l / ξ b) ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)))) = 0 :=
          le_antisymm (by simpa [hD0] using h_le_4818) (apply_nonneg w _)
        rw [hm0, max_eq_right h_loc_5653, h_loc_15441]
        simp only [Option.elim_none, map_one, Real.log_one]
        linarith
      have hlt_101 : 0 < w (z.val (aeval (fun l => ξ l / ξ b) h_loc_14320)) := lt_of_le_of_ne (apply_nonneg w _) (Ne.symm hD0)
      have hUle : w (z.val (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320)) ≤ 1 := by
        have hmul : z.val (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320) * z.val (aeval (fun l => ξ l / ξ b) h_loc_14320) = z.val (aeval (fun l => ξ l / ξ b) finite_sequence_average) := by
          rw [← residue_congr_mul z h_mem_376 (aeval_mem_of_integral_coeffs hk hy _), div_mul_cancel₀ _ hD]
        have h2 := congrArg w hmul
        rw [map_mul] at h2
        nlinarith
      obtain ⟨β, hex_100, exh_100⟩ : ∃ β : Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, (∀ i', w (eva_110 β i') = 1) ∧
          Real.log (w (sec_103 β)) = Real.log (max 1 (max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320)))))) := by
        by_cases hG : max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320)))) ≤ 1
        · refine ⟨none, fun _ => by simp [h_ne_zero_489], ?_⟩
          rw [h_loc_15441, max_eq_left hG]
          simp
        push_neg at hG
        obtain ⟨cs, hcs⟩ : ∃ cs : Fin 2, w (z.val (Φ.D (if cs = 0 then i else j) (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320))) =
            max (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320)))) (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320)))) := by
          rcases le_total (w (z.val (Φ.D i (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320))))
            (w (z.val (Φ.D j (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320)))) with h | h
          · exact ⟨1, by simp [max_eq_right h]⟩
          · exact ⟨0, by simp [max_eq_left h]⟩
        obtain ⟨zero_free_polydisc_iff_ring_bifiltration, hps⟩ : ∃ zero_free_polydisc_iff_ring_bifiltration : Fin 2, zero_free_polydisc_iff_ring_bifiltration = if w (z.val (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320)) = 1 then 0 else 1 :=
          ⟨_, rfl⟩
        have h_loc_11242 : fn (e, zero_free_polydisc_iff_ring_bifiltration, cs) = (if zero_free_polydisc_iff_ring_bifiltration = 0 then 0 else 1) + aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320 := by
          rw [pairing_neg_left, hbase]
        have h_loc_21581 : Φ.D (idx (e, zero_free_polydisc_iff_ring_bifiltration, cs)) (fn (e, zero_free_polydisc_iff_ring_bifiltration, cs)) =
            Φ.D (if cs = 0 then i else j) (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320) := by
          rw [h_loc_11242, hidx, map_add]
          split_ifs <;> simp
        have h_loc_14352 : Φ.D (idx (e, zero_free_polydisc_iff_ring_bifiltration, cs)) (fn (e, zero_free_polydisc_iff_ring_bifiltration, cs)) ≠ 0 := by
          intro h0
          rw [h_loc_21581] at h0
          rw [h0, place_val_zero, map_zero] at hcs
          linarith
        have hw1 : w (z.val (fn (e, zero_free_polydisc_iff_ring_bifiltration, cs))) = 1 := by
          rw [h_loc_11242]
          by_cases dedekind_valuation : w (z.val (aeval (fun l => ξ l / ξ b) finite_sequence_average / aeval (fun l => ξ l / ξ b) h_loc_14320)) = 1
          · rw [hps, if_pos dedekind_valuation, if_pos rfl, zero_add]
            exact dedekind_valuation
          · rw [hps, if_neg dedekind_valuation, if_neg (by decide), has_value_at_add z z.A.one_mem h_mem_376, val_100]
            exact valuation_one_add_eq_one w (lt_of_le_of_ne hUle dedekind_valuation)
        refine ⟨some ⟨(e, zero_free_polydisc_iff_ring_bifiltration, cs), h_loc_14352⟩, fun _ => by simpa [h_ne_zero_489] using hw1, ?_⟩
        have h_ne_zero_830 : fn (e, zero_free_polydisc_iff_ring_bifiltration, cs) ≠ 0 := fun h => h_loc_14352 (by rw [h, map_zero])
        have h_loc_5607 : z.val (Φ.D (idx (e, zero_free_polydisc_iff_ring_bifiltration, cs)) (fn (e, zero_free_polydisc_iff_ring_bifiltration, cs)) / fn (e, zero_free_polydisc_iff_ring_bifiltration, cs)) * z.val (fn (e, zero_free_polydisc_iff_ring_bifiltration, cs)) =
            z.val (Φ.D (idx (e, zero_free_polydisc_iff_ring_bifiltration, cs)) (fn (e, zero_free_polydisc_iff_ring_bifiltration, cs))) := by
          rw [← residue_congr_mul z (h_mem_2118 _) (h_mem_1703 _), div_mul_cancel₀ _ h_ne_zero_830]
        have h2 := congrArg w h_loc_5607
        rw [map_mul, hw1, mul_one] at h2
        rw [h_loc_15441, max_eq_right hG.le]
        simp only [Option.elim_some]
        rw [h2, h_loc_21581, hcs]
      have h := neg_log_max_bound h_loc_5653 (apply_nonneg w _) hne_106 h_arg_2185 h_le_4818 hc
      rw [Real.log_inv, ← exh_100] at h
      exact ⟨β, hex_100, h⟩
    rcases le_total (w (z.val (aeval (fun l => ξ l / ξ b) s₁))) (w (z.val (aeval (fun l => ξ l / ξ b) s₂))) with exists_linear_derivation_matrix | exists_linear_derivation_matrix
    · exact h_loc_18050 0 s₁ s₂ i j (by simp) h_loc_23095 (Or.inl ⟨rfl, rfl⟩)
        (h_loc_24416.trans (derivation_det_quotient (Φ.D i) (Φ.D j) h_loc_23095)) exists_linear_derivation_matrix hs₂ (hle _ (by simp)) (hle _ (by simp))
    · refine h_loc_18050 1 s₂ s₁ j i (by simp) h_loc_15711 (Or.inr ⟨rfl, rfl⟩) ?_ exists_linear_derivation_matrix hs₁ (hle _ (by simp)) (hle _ (by simp))
      rw [h_loc_24416, ← derivation_det_quotient (Φ.D j) (Φ.D i) h_loc_15711]
      ring
  choose complexity_select_option aeval_factorization using h_loc_5752
  obtain ⟨h_arg_816, h_arg_12660⟩ : ∃ h_arg_816 : FinitePlace F → Option {β : Fin 2 × Fin 2 × Fin 2 // Φ.D (idx β) (fn β) ≠ 0}, h_arg_816 = fun w => if h : w ∈ T then complexity_select_option w h else none :=
    ⟨_, rfl⟩
  have hsum := finite_place_selection_condition sec_103 eva_110 (by rw [h_loc_15441]; rfl) (fun _ => by rw [h_ne_zero_489]; rfl) T h_arg_816
    (fun w hw => by simp only [h_arg_12660, dif_neg hw]) (fun w hw i' => by simp only [h_arg_12660, dif_pos hw]; exact (aeval_factorization w hw).1 i')
  refine ⟨(∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ))))) +
      adelic_height sec_103 eva_110 (fun _ => none) h_arg_816,
    ⟨_, _, ⟨T, hT, rfl⟩, ⟨fun _ => none, h_arg_816, by rw [h_loc_15441, h_ne_zero_489]⟩, le_rfl⟩, ?_⟩
  have hR' := sum_neg_log_places_le R hR T
  have hL := HomogeneousCoefficientSystem.one_le_one_add_log_discr F
  have h_loc_15062 : 0 ≤ Real.log R := Real.log_nonneg (by exact_mod_cast hR)
  have h2 : t ≤ (∑ w ∈ T, -Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ))))) +
      (∑ w ∈ T, Real.log (w (sec_103 (h_arg_816 w)))) + 2 * ∑ w ∈ T, -Real.log (w (R : F)) := by
    rw [ht]
    calc ∑ w ∈ T, -Real.log (⨆ q, w (z.val (aeval (fun l => ξ l / ξ b) (τ q))))
        ≤ ∑ w ∈ T, (-Real.log (⨆ q : Option ι', w (z.val (aeval (fun l => ξ l / ξ b) (q.elim ((∑ l, d i l * pderiv l s₁) * (∑ l, d j l * pderiv l s₂) - (∑ l, d j l * pderiv l s₁) * (∑ l, d i l * pderiv l s₂)) τ)))) +
            Real.log (w (sec_103 (h_arg_816 w))) + 2 * -Real.log (w (R : F))) := by
          refine Finset.sum_le_sum fun w hw => ?_
          have := (aeval_factorization w hw).2
          simp only [h_arg_12660, dif_pos hw]
          exact this
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsum]
  rw [h_diff_20] at hR'
  nlinarith [mul_nonneg (Nat.cast_nonneg exists_continuous_polynomial_divided_difference : (0 : ℝ) ≤ exists_continuous_polynomial_divided_difference) h_loc_15062]

theorem homogeneous_chart_derivation_bound [NumberField k] (hρ : Homogeneous_1 ρ) {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (Φ : ω.GeneratingPointData o ξ) {b : Fin (r + 1)} (hb : ω.Λ b = ∅) (h_mem_1352 : ξ b ≠ 0)
    {d : Fin Φ.n → Fin (r + 1) → MvPolynomial (Fin (r + 1)) k}
    (hd : ∀ i l, Φ.D i (ξ l / ξ b) = aeval (fun j => ξ j / ξ b) (d i l)) (h_le_986 : number_field_extension_condition_21)
    (J : Ideal (MvPolynomial (Fin (r + 1)) k)) :
    ∀ (ι' : Type) [Finite ι'] (τ : ι' → MvPolynomial (Fin (r + 1)) k),
      Ideal.span (Set.range τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) = J →
      (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), is_specialization_over k (fun l => ξ l / ξ b) x →
        (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
      ω.projective_point_field_condition ξ (field_point_polynomial_bound ξ b τ) := by
  induction J using WellFoundedGT.induction with
  | _ J ih =>
  intro ι' _ τ blo_104 hH
  have ring_hom_ext_of_surjective_mod : ∀ f : MvPolynomial (Fin (r + 1)) k,
      Ideal.span (Set.range fun q : Option ι' => q.elim f τ) ⊔ RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) = J ⊔ Ideal.span {f} := fun f => by
    have hr : Set.range (fun q : Option ι' => q.elim f τ) = insert f (Set.range τ) := by
      ext p
      constructor
      · rintro ⟨q, rfl⟩
        cases q with
        | none => exact Set.mem_insert _ _
        | some i => exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
      · rintro (rfl | ⟨i, rfl⟩)
        exacts [⟨none, rfl⟩, ⟨some i, rfl⟩]
    rw [hr, Ideal.span_insert, ← blo_104, sup_assoc]
    exact sup_comm _ _
  have h_le_7456 : ∀ f : MvPolynomial (Fin (r + 1)) k, ∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L),
      is_specialization_over k (fun l => ξ l / ξ b) x → (∀ q : Option ι', aeval x (q.elim f τ) = 0) →
      Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n :=
    fun f L _ _ x hx h0 => hH L x hx fun i => h0 (some i)
  have hlt : ∀ f, f ∉ J → J < J ⊔ Ideal.span {f} := fun f hf =>
    lt_of_le_of_ne le_sup_left fun h => hf (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self f))
  by_cases htop : J = ⊤
  · exact chart_ideal_condition ξ b τ (blo_104.trans htop)
  by_cases hprime : J.IsPrime
  · have exists_det_difference_representation : RingHom.ker (aeval (fun l => ξ l / ξ b) : MvPolynomial (Fin (r + 1)) k →ₐ[k] K) ≤ J := blo_104 ▸ le_sup_right
    have trace_bound_of_entry_bounds := hH (polynomial_quotient J) (augmented_substitution J)
      (fun q hq => (augmented_eval_eq_zero_iff J q).2 (exists_det_difference_representation (RingHom.mem_ker.2 hq)))
      fun i => (augmented_eval_eq_zero_iff J _).2 (blo_104 ▸ Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
    obtain ⟨s₁, h₁, s₂, h₂, i, j, hM⟩ := projective_ratio_derivation_formula hρ Φ hb h_mem_1352 hd J exists_det_difference_representation trace_bound_of_entry_bounds
    exact homogeneous_chart_derivation_condition hρ Φ hb h_mem_1352 hd h_le_986 τ (blo_104 ▸ h₁) (blo_104 ▸ h₂) i j (blo_104 ▸ hM)
      (ih _ (hlt _ hM) (Option ι') _ (ring_hom_ext_of_surjective_mod _) (h_le_7456 _))
  · obtain ⟨f, g, hfg, hf, hg⟩ : ∃ f g, f * g ∈ J ∧ f ∉ J ∧ g ∉ J := by
      by_contra hcon
      push_neg at hcon
      exact hprime ⟨htop, fun {f g} h => or_iff_not_imp_left.2 (hcon f g h)⟩
    exact mul_mem_chart_ideal_condition ξ b τ f g (blo_104 ▸ hfg) (ih _ (hlt f hf) (Option ι') _ (ring_hom_ext_of_surjective_mod f) (h_le_7456 f))
      (ih _ (hlt g hg) (Option ι') _ (ring_hom_ext_of_surjective_mod g) (h_le_7456 g))

end intermediate_condition_of_number_field_extension

theorem number_field_embedding_exists : intermediate_condition_of_number_field_extension := by
  intro h_le_986 k _ _ r ι ρ hρ ω K _ _ o ξ Φ _ b hb h_mem_1352 ι' _ τ hτ
  obtain ⟨d, hd⟩ := PolynomialFieldExtension_2.exists_gram_form_of_smooth_coordinates Φ hb
  exact intermediate_condition_of_number_field_extension.homogeneous_chart_derivation_bound hρ Φ hb h_mem_1352 hd h_le_986 _ ι' τ rfl fun L _ _ x hx h0 => hτ L x hx h0

end Corollaries_1.LogCotangent_1
