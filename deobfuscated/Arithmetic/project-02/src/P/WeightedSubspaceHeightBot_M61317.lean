import P.CommonValuationCriteria_M26430
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.ValuationLattice_2

open Module
open scoped NNReal

section Linear

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']

theorem finrank_map_add_inf_ker_2 (h : V →ₗ[Ω] V') (W : Submodule Ω V) [FiniteDimensional Ω W] :
    finrank Ω (W.map h) + finrank Ω (W ⊓ LinearMap.ker h : Submodule Ω V) = finrank Ω W := by
  have h1 := (h.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  have h2 : (LinearMap.ker h).comap W.subtype = (W ⊓ LinearMap.ker h).comap W.subtype := by
    ext x
    simp
  rw [h2, LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inf_le_left)] at h1
  exact h1

theorem valuation_pos_of_mem_subspace {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {W : Submodule Ω V} (h : PeriodPairCorrespondence b ν W) {v : V}
    (wed_100 : v ∈ W) (h0 : v ≠ 0) : 0 < ν v := by
  obtain ⟨r, e, hs, he⟩ := h
  obtain ⟨a, rfl⟩ := valued_family_condition.mem_span_of_valuation_tests v (by rw [hs]; exact wed_100)
  rw [he, pos_iff_ne_zero]
  intro hz
  apply h0
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := (Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ i)).trans hz.le
  rw [(Valuation.zero_iff b).mp (le_antisymm hi (by positivity)), zero_smul]

theorem derivation_valuation_div_le (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V) {v : V} (wed_100 : v ∈ W) :
    exists_factor_cyclic_quotient ν f W (f v) ≤ ν v :=
  csInf_le (OrderBot.bddBelow _) ⟨v, wed_100, rfl, rfl⟩

theorem rectangle_comparison (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') {W Y : Submodule Ω V} (hY : Y ≤ W)
    {X : Submodule Ω V'} (hYX : ∀ v ∈ W, f v ∈ X → v ∈ Y) {y : V'} (hy : y ∈ X) :
    exists_factor_cyclic_quotient ν f W y = exists_factor_cyclic_quotient ν f Y y := by
  unfold exists_factor_cyclic_quotient
  congr 1
  ext s
  constructor
  · rintro ⟨v, wed_100, hfv, rfl⟩
    exact ⟨v, hYX v wed_100 (hfv ▸ hy), hfv, rfl⟩
  · rintro ⟨v, wed_100, hfv, rfl⟩
    exact ⟨v, hY wed_100, hfv, rfl⟩

end Linear

theorem neg_mul_le_of_forall_pos {c F X : ℝ} (hF : 0 ≤ F) (h : ∀ ε : ℝ, 0 < ε → -((c + ε) * F) ≤ X) :
    -(c * F) ≤ X := by
  by_contra hlt
  rw [not_le] at hlt
  have hδ : 0 < -(c * F) - X := by linarith
  have h1 := h ((-(c * F) - X) / (F + 1)) (by positivity)
  have h2 : (-(c * F) - X) / (F + 1) * F < -(c * F) - X := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

section absolute_value_sum_dedekind_condition

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem finite_dimensional_of_bounded_subspace {V : Type} [AddCommGroup V] [Module Ω V] {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0}
    {W : Submodule Ω V} (h : is_bounded_subspace ν W) : FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, hs, -, -⟩ := h
  rw [← hs]
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem weighted_subspace_height_bot (hM : valued_extension_principle) (hb : TrivialPolynomialReduction L t) {V : Type} [AddCommGroup V] [Module Ω V]
    (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) : weighted_subspace_height ν (⊥ : Submodule Ω V) = 0 := by
  have h := ((hM L Ω t hb).product 1 one_ne_zero).2
  have h1 : (fun b : AbsoluteValueExtensionPoint L t => eta_100 (b.1 1)) = fun _ => (0 : ℝ) := by
    funext b
    simp [eta_100]
  have h2 : (fun b : AbsoluteValueExtensionPoint L t => eta_100 (compact_chart_density_gluing Ω (ν b) (exists_valuation_adapted_coordinates (⊥ : Submodule Ω V)))) = fun _ => 0 := by
    funext b
    have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω V))) := by
      rw [finrank_bot]
      infer_instance
    simp [compact_chart_density_gluing, eta_100]
  unfold weighted_subspace_height
  rw [h2]
  rw [h1] at h
  exact h

theorem cyclic_quotient_factorization (hQ : frame_valuation_condition) (hb : TrivialPolynomialReduction L t) {V : Type} [AddCommGroup V] [Module Ω V]
    (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) {U S : Submodule Ω V} (hU : is_bounded_subspace ν U) (hS : S ≤ U) :
    is_bounded_subspace (fun b => exists_factor_cyclic_quotient (ν b) S.mkQ U) (U.map S.mkQ) ∧
      weighted_subspace_height (fun b => exists_factor_cyclic_quotient (ν b) S.mkQ U) (U.map S.mkQ) = weighted_subspace_height ν U - weighted_subspace_height ν S ∧
      (finrank Ω (U.map S.mkQ) : ℝ) = finrank Ω U - finrank Ω S := by
  have hq := hQ L Ω t hb V (V ⧸ S) V ν S.mkQ U hU
  have hk : U ⊓ LinearMap.ker S.mkQ = S := by
    rw [Submodule.ker_mkQ]
    exact inf_eq_right.mpr hS
  have := finite_dimensional_of_bounded_subspace hU
  have hr := finrank_map_add_inf_ker_2 S.mkQ U
  rw [hk] at hq hr
  refine ⟨hq.1, hq.2, ?_⟩
  rw [← hr]
  push_cast
  ring

theorem subspace_norm_bound_restrict (hQ : frame_valuation_condition) (hD : bounded_subspace_of_le) (hb : TrivialPolynomialReduction L t) {V : Type} [AddCommGroup V]
    [Module Ω V] (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) {W S : Submodule Ω V} {a : ℝ} (hW : is_bounded_subspace ν W)
    (hS : S ≤ W) (hn : subspace_norm_bound ν W a) : subspace_norm_bound (fun b => exists_factor_cyclic_quotient (ν b) S.mkQ W) (W.map S.mkQ) a := by
  unfold subspace_norm_bound
  intro X hX
  have hYW : W ⊓ X.comap S.mkQ ≤ W := inf_le_left
  have h_loc_6240 : S ≤ W ⊓ X.comap S.mkQ := by
    refine le_inf hS fun x hx => ?_
    show S.mkQ x ∈ X
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hx]
    exact X.zero_mem
  have hYX : (W ⊓ X.comap S.mkQ).map S.mkQ = X := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      exact inf_le_right
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := hX hx
      exact Submodule.mem_map_of_mem ⟨hw, hx⟩
  have hY : is_bounded_subspace ν (W ⊓ X.comap S.mkQ) := hD L Ω t hb V V V ν W _ hW hYW
  obtain ⟨-, h1, d1⟩ := cyclic_quotient_factorization hQ hb ν hW hS
  obtain ⟨-, h2, d2⟩ := cyclic_quotient_factorization hQ hb ν hY h_loc_6240
  have hc : weighted_subspace_height (fun b => exists_factor_cyclic_quotient (ν b) S.mkQ W) X =
      weighted_subspace_height (fun b => exists_factor_cyclic_quotient (ν b) S.mkQ (W ⊓ X.comap S.mkQ)) X :=
    weighted_subspace_height_congr fun b y hy => rectangle_comparison (ν b) S.mkQ hYW (fun v wed_100 hfv => ⟨wed_100, hfv⟩) hy
  rw [hYX] at h2 d2
  rw [hc, h1, h2, d1, d2]
  have := hn _ hYW
  linarith

theorem product_subspace_norm_condition (hN : valuation_extension_criterion) (hM : valued_extension_principle) (hD : bounded_subspace_of_le) (hL : line_height_eq_size_of_mem_bounded_subspace) (hQ : frame_valuation_condition)
    (h_arg_6218 : valued_extension_law) (hS : relative_valuation_bound_1) (hb : TrivialPolynomialReduction L t) {V' : Type} [AddCommGroup V'] [Module Ω V']
    (ν' : AbsoluteValueExtensionPoint L t → V' → ℝ≥0) (W' : Submodule Ω V') (a a' ε : ℝ) (hε : 0 < ε)
    (hW' : is_bounded_subspace ν' W') (hn' : subspace_norm_bound ν' W' a') :
    ∀ (n : ℕ) (V V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V''] [Module Ω V'']
      (ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0) (h_ge_6 : AbsoluteValueExtensionPoint L t → V'' → ℝ≥0) (g : V →ₗ[Ω] V' →ₗ[Ω] V'')
      (W : Submodule Ω V), finrank Ω W = n → is_bounded_subspace ν W → subspace_norm_bound ν W a →
      is_bounded_subspace h_ge_6 (Submodule.map₂ g W W') →
      (∀ b, ∀ v ∈ W, ∀ v' ∈ W', h_ge_6 b (g v v') ≤ ν b v * ν' b v') →
      -((a + a' + ε) * finrank Ω (Submodule.map₂ g W W')) ≤ weighted_subspace_height h_ge_6 (Submodule.map₂ g W W') := by
  have := finite_dimensional_of_bounded_subspace hW'
  intro n
  induction n with
  | zero =>
    intro V V'' _ _ _ _ ν h_ge_6 g W hr hW hn hU hg
    have := finite_dimensional_of_bounded_subspace hW
    have : W = ⊥ := Submodule.finrank_eq_zero.mp hr
    subst this
    rw [Submodule.map₂_bot_left, weighted_subspace_height_bot hM hb, finrank_bot]
    simp
  | succ n ih =>
    intro V V'' _ _ _ _ ν h_ge_6 g W hr hW hn hU hg
    have := finite_dimensional_of_bounded_subspace hW
    have h_ne_zero_699 : W ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hr
      exact Nat.succ_ne_zero n hr.symm
    obtain ⟨v, h_le_18, height_cons_one_le_sum, h_loc_15804⟩ := hS L Ω t hb V V V ν W ε hW h_ne_zero_699 hε
    have h_le_7000 : -a ≤ weighted_subspace_height ν W / finrank Ω W := by
      have h0 := hn ⊥ bot_le
      rw [weighted_subspace_height_bot hM hb, finrank_bot] at h0
      have hpos : (0 : ℝ) < finrank Ω W := by
        rw [hr]
        positivity
      rw [le_div_iff₀ hpos]
      push_cast at h0
      linarith
    have h_le_3362 : -a - ε ≤ bivariate_polynomial_size ν v := by linarith
    have h_le_6217 : W'.map (g v) ≤ Submodule.map₂ g W W' := by
      rw [Submodule.map_le_iff_le_comap]
      intro x hx
      exact Submodule.apply_mem_map₂ g h_le_18 hx
    have hA₁ : is_bounded_subspace h_ge_6 (W'.map (g v)) := hD L Ω t hb V'' V'' V'' h_ge_6 _ _ hU h_le_6217
    have h_loc_17868 := hL L Ω t hb V V V ν W v hW h_le_18 height_cons_one_le_sum
    have is_unit_of_matrix_base_change := h_arg_6218 L Ω t hb V' V'' V' ν' h_ge_6 (g v) W' (fun b => ν b v) hW' hA₁
      (fun b => valuation_pos_of_mem_subspace (hW.1 b) h_le_18 height_cons_one_le_sum) h_loc_17868.1 (fun b v' hv' => hg b v h_le_18 v' hv')
    have hr₁ := finrank_map_add_inf_ker_2 (g v) W'
    have hn₁ := hn' (W' ⊓ LinearMap.ker (g v)) inf_le_left
    have h_loc_10892 : -((a + a' + ε) * finrank Ω (W'.map (g v))) ≤ weighted_subspace_height h_ge_6 (W'.map (g v)) := by
      have e1 : (finrank Ω W' : ℝ) - finrank Ω (W' ⊓ LinearMap.ker (g v) : Submodule Ω V') =
          finrank Ω (W'.map (g v)) := by
        rw [← hr₁]
        push_cast
        ring
      rw [e1] at hn₁
      have h_loc_23247 : bivariate_polynomial_size ν v = mul_volume_ball_le_lintegral_of_circle_average fun b => eta_100 (ν b v) := rfl
      rw [← h_loc_23247] at is_unit_of_matrix_base_change
      have hf : (0 : ℝ) ≤ finrank Ω (W'.map (g v)) := Nat.cast_nonneg _
      nlinarith
    obtain ⟨P, hP⟩ := W'.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype W')
    have h_loc_19122 : ∀ v' ∈ W', (P v' : V') = v' := by
      intro v' hv'
      have h1 := LinearMap.congr_fun hP ⟨v', hv'⟩
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at h1
      rw [h1]
    obtain ⟨g', hg'⟩ : ∃ g' : (V ⧸ (Ω ∙ v)) →ₗ[Ω] V' →ₗ[Ω] (V'' ⧸ W'.map (g v)),
        ∀ w v', g' ((Ω ∙ v).mkQ w) v' = (W'.map (g v)).mkQ (g w (P v')) := by
      refine ⟨(Ω ∙ v).liftQ ((g.compl₂ (W'.subtype ∘ₗ P)).compr₂ (W'.map (g v)).mkQ) ?_,
        fun w v' => rfl⟩
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      refine LinearMap.ext fun v' => ?_
      simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
        Submodule.subtype_apply, Submodule.mkQ_apply, LinearMap.zero_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_map_of_mem (P v').2
    have h_mem_296 : ∀ w, ∀ v' ∈ W', g' ((Ω ∙ v).mkQ w) v' = (W'.map (g v)).mkQ (g w v') := by
      intro w v' hv'
      rw [hg', h_loc_19122 v' hv']
    have h_loc_23218 : Submodule.map₂ g' (W.map (Ω ∙ v).mkQ) W' =
        (Submodule.map₂ g W W').map (W'.map (g v)).mkQ := by
      apply le_antisymm
      · rw [Submodule.map₂_le]
        intro x hx v' hv'
        obtain ⟨w, hw, rfl⟩ := hx
        rw [h_mem_296 w v' hv']
        exact Submodule.mem_map_of_mem (Submodule.apply_mem_map₂ g hw hv')
      · rw [Submodule.map_le_iff_le_comap, Submodule.map₂_le]
        intro w hw v' hv'
        show (W'.map (g v)).mkQ (g w v') ∈ Submodule.map₂ g' (W.map (Ω ∙ v).mkQ) W'
        rw [← h_mem_296 w v' hv']
        exact Submodule.apply_mem_map₂ g' (Submodule.mem_map_of_mem hw) hv'
    have h_le_7875 : Ω ∙ v ≤ W := (Submodule.span_singleton_le_iff_mem v W).mpr h_le_18
    obtain ⟨h_arg_12144, -, directional_derivative⟩ := cyclic_quotient_factorization hQ hb ν hW h_le_7875
    obtain ⟨hAU, h_arg_3151, matrix_relation_complexity_bound⟩ := cyclic_quotient_factorization hQ hb h_ge_6 hU h_le_6217
    have h_loc_13508 : finrank Ω (W.map (Ω ∙ v).mkQ) = n := by
      have h1 : (finrank Ω (W.map (Ω ∙ v).mkQ) : ℝ) = n := by
        rw [directional_derivative, hr, finrank_span_singleton height_cons_one_le_sum]
        push_cast
        ring
      exact_mod_cast h1
    have h_loc_236 := subspace_norm_bound_restrict hQ hD hb ν hW h_le_7875 hn
    have hbound : ∀ b, ∀ x ∈ W.map (Ω ∙ v).mkQ, ∀ v' ∈ W',
        exists_factor_cyclic_quotient (h_ge_6 b) (W'.map (g v)).mkQ (Submodule.map₂ g W W') (g' x v') ≤
          exists_factor_cyclic_quotient (ν b) (Ω ∙ v).mkQ W x * ν' b v' := by
      intro b x hx v' hv'
      obtain ⟨w, hw, hfw, h_loc_11341⟩ :=
        ((hN Ω V (V ⧸ (Ω ∙ v)) b.1).period_pair_map (ν b) (Ω ∙ v).mkQ W (hW.1 b)).2 x hx
      rw [← h_loc_11341, ← hfw, h_mem_296 w v' hv']
      exact (derivation_valuation_div_le _ _ _ (Submodule.apply_mem_map₂ g hw hv')).trans (hg b w hw v' hv')
    rw [← h_loc_23218] at hAU h_arg_3151 matrix_relation_complexity_bound
    have h_loc_17198 := ih (V ⧸ (Ω ∙ v)) (V'' ⧸ W'.map (g v)) (fun b => exists_factor_cyclic_quotient (ν b) (Ω ∙ v).mkQ W)
      (fun b => exists_factor_cyclic_quotient (h_ge_6 b) (W'.map (g v)).mkQ (Submodule.map₂ g W W')) g'
      (W.map (Ω ∙ v).mkQ) h_loc_13508 h_arg_12144 h_loc_236 hAU hbound
    rw [h_arg_3151, matrix_relation_complexity_bound] at h_loc_17198
    linarith

end absolute_value_sum_dedekind_condition

end w_arith.IntermediateFieldIndependence_2.ValuationLattice_2

namespace w_arith.IntermediateFieldIndependence_2

open Module ValuationLattice_2

theorem intermediate_place_property : valuation_place_condition := by
  intro hN hM hD _ hL hQ h_arg_6218 _ hS L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' h_ge_6 f W W' a a' hW hW'
    hU hf hn hn'
  unfold subspace_norm_bound
  intro U' hU'
  obtain ⟨h_le_5948, hdi_100, hrq⟩ := cyclic_quotient_factorization hQ hb h_ge_6 hU hU'
  rw [Submodule.map_map₂] at h_le_5948 hdi_100 hrq
  rw [← hrq, ← hdi_100]
  refine neg_mul_le_of_forall_pos (Nat.cast_nonneg _) fun ε hε => ?_
  refine product_subspace_norm_condition hN hM hD hL hQ h_arg_6218 hS hb ν' W' a a' ε hε hW' hn' _ V (V'' ⧸ U') ν _
    (f.compr₂ U'.mkQ) W rfl hW hn h_le_5948 fun b v wed_100 v' hv' => ?_
  rw [LinearMap.compr₂_apply]
  exact (derivation_valuation_div_le _ _ _ (Submodule.apply_mem_map₂ f wed_100 hv')).trans (hf b v wed_100 v' hv')

end w_arith.IntermediateFieldIndependence_2
