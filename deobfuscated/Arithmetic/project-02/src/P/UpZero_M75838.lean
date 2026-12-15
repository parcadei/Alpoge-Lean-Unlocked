import P.Bounded_M98742
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces.Int_103

open Module IntermediateFieldIndependence_2
open scoped NNReal Classical Matrix

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ} {t : Ω}

theorem frobenius_scaling_estimate (e e' : Fin ρ → Ω) : up F (e + e') = up F e + up F e' := by
  ext <;> simp [up]

theorem up_smul (c : Ω) (e : Fin ρ → Ω) : up F (c • e) = algebraMap Ω F c • up F e := by
  ext <;> simp [up, Algebra.smul_def]

theorem up_zero : up F (0 : Fin ρ → Ω) = 0 := by
  ext <;> simp [up]

def prods_1 (d : Finset (ValuedLinearData Ω F ρ)) : Finset F := (d ×ˢ d).image fun p => p.1.g.2 * p.2.s

def exists_valuation_unit_family (E : Ext Ω F ρ r) (d : Finset (ValuedLinearData Ω F ρ)) : Finset (F × F) :=
  (d ×ˢ d).image fun p => p.1.s • det_linear_evaluations_eq_det_mul_det E.a E.X.D p.2.φ

theorem finite_derivative_family (E : Ext Ω F ρ r) (d : Finset (ValuedLinearData Ω F ρ)) :
    (exists_valuation_unit_family E d : Set (F × F)) = {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • det_linear_evaluations_eq_det_mul_det E.a E.X.D i''.φ} := by
  ext ω
  simp only [exists_valuation_unit_family, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product, Prod.exists,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

omit [Field Ω] [Algebra Ω F] in
theorem sup_valuation_factorization (V : ValuationSubring F) {d : Finset (ValuedLinearData Ω F ρ)} (hd : d.Nonempty) :
    (prods_1 d).sup V.valuation = exists_combined_theta_data d V * exists_injective_matrix_extension d V := by
  obtain ⟨i, hi, hi'⟩ := d.exists_mem_eq_sup hd fun i => V.valuation i.g.2
  obtain ⟨j, hj, hj'⟩ := d.exists_mem_eq_sup hd fun i => V.valuation i.s
  have e1 : exists_combined_theta_data d V = V.valuation i.g.2 := hi'
  have e2 : exists_injective_matrix_extension d V = V.valuation j.s := hj'
  rw [prods_1, Finset.sup_image, e1, e2]
  refine le_antisymm (Finset.sup_le fun p hp => ?_) ?_
  · rw [Finset.mem_product] at hp
    simp only [Function.comp_apply, map_mul]
    exact mul_le_mul' (hi' ▸ Finset.le_sup (f := fun i => V.valuation i.g.2) hp.1)
      (hj' ▸ Finset.le_sup (f := fun i => V.valuation i.s) hp.2)
  · rw [← map_mul]
    exact Finset.le_sup (f := V.valuation ∘ fun p : ValuedLinearData Ω F ρ × ValuedLinearData Ω F ρ => p.1.g.2 * p.2.s) (b := (i, j))
      (Finset.mem_product.2 ⟨hi, hj⟩)

theorem horizontal_pair_mem_of_ratio_mem {V : ValuationSubring F} {U : Submodule V (GermExpressionBound F ρ)} {u : F} (hu : u ≠ 0)
    (hU : ∀ j, u • up F (Pi.single j (1 : Ω)) ∈ U) (v : Fin ρ → F) (wed_100 : ∀ j, v j / u ∈ V) :
    ((v, 0) : GermExpressionBound F ρ) ∈ U := by
  have e : ((v, 0) : GermExpressionBound F ρ) = ∑ j, (v j / u) • (u • up F (Pi.single j (1 : Ω))) := by
    refine Prod.ext (funext fun l => ?_) ?_
    · rw [Prod.fst_sum, Finset.sum_apply]
      simp [up, Pi.single_apply]
      field_simp
    · rw [Prod.snd_sum]
      simp [up]
  rw [e]
  exact U.sum_mem fun j _ => smul_mem_integral_differential_span (wed_100 j) (hU j)

theorem germ_submodule_of_spanning {b₀ : Valuation Ω ℝ≥0} {d : Finset (ValuedLinearData Ω F ρ)} {V : ValuationSubring F}
    (hV : ∀ a, algebraMap Ω F a ∈ V)
    (hadm : (∃ i ∈ d, i.c ≠ 0) ∧ Submodule.span Ω (eval_sum_smul_basis d : Set (Fin ρ → Ω)) = ⊤)
    {U : Submodule V (GermExpressionBound F ρ)} (u : F) (hU : ∀ e ∈ exists_ball_differentiable_scaled_chart b₀ d, u • up F e ∈ U) (e : Fin ρ → Ω) :
    u • up F e ∈ U := by
  obtain ⟨⟨i₀, hi₀, hc₀⟩, commuting_matrix_polynomial_relation⟩ := hadm
  obtain ⟨m, hm, hmax⟩ :=
    (d.filter fun i => i.c ≠ 0).exists_max_image (fun i => b₀ i.c) ⟨i₀, by simp [hi₀, hc₀]⟩
  rw [Finset.mem_filter] at hm
  have hm0 : b₀ m.c ≠ 0 := (Valuation.ne_zero_iff b₀).2 hm.2
  have hb : ∀ v ∈ eval_sum_smul_basis d, m.c⁻¹ • v ∈ exists_ball_differentiable_scaled_chart b₀ d := by
    intro v wed_100 i hi
    by_cases hci : i.c = 0
    · simp [hci]
    · have hle : b₀ (i.c * m.c⁻¹) ≤ 1 := by
        rw [← div_eq_mul_inv, map_div₀, div_le_one₀ (pos_iff_ne_zero.2 hm0)]
        exact hmax i (by simp [hi, hci])
      rw [smul_smul]
      exact Submodule.smul_mem _ (⟨_, hle⟩ : b₀.integer) (Submodule.subset_span wed_100)
  have he : e ∈ Submodule.span Ω (eval_sum_smul_basis d : Set (Fin ρ → Ω)) := commuting_matrix_polynomial_relation ▸ Submodule.mem_top
  induction he using Submodule.span_induction with
  | mem v wed_100 =>
    have e1 : u • up F v = algebraMap Ω F m.c • (u • up F (m.c⁻¹ • v)) := by
      rw [up_smul, smul_comm u, smul_smul, ← map_mul, mul_inv_cancel₀ hm.2, map_one, one_smul]
    rw [e1]
    exact smul_mem_integral_differential_span (hV _) (hU _ (hb v wed_100))
  | zero => rw [up_zero, smul_zero]; exact U.zero_mem
  | add x y _ _ hx hy => rw [frobenius_scaling_estimate, smul_add]; exact U.add_mem hx hy
  | smul c x _ hx => rw [up_smul, smul_comm]; exact smul_mem_integral_differential_span (hV c) hx


theorem uniform_extension_of_embedding (exi_136 : ValuationActionHypotheses L t) (hs : discriminant_error_bound.IntegralZeroSetBounds) {W : Type} [AddCommGroup W] [Module F W]
    (G : Finset W) (w : W) (h : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → w ∈ exists_kernel_vector_or_bounded_multiplier G V) :
    uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => ∀ V : ValuationSubring F, PolynomialTraceRealization b.1 V → w ∈ exists_kernel_vector_or_bounded_multiplier G V := by
  obtain ⟨A, hA⟩ := hs Ω F W G w h
  refine uniform_extension_mono (integral_family_bound exi_136 A) fun b hb V hV => ?_
  simpa using hA V 1 V.one_mem fun a ha => by simpa using hV a (hb a ha).1

theorem matrix_extension_of_spanning_data {b₀ : Valuation Ω ℝ≥0} {E : Ext Ω F ρ r} {d : Finset (ValuedLinearData Ω F ρ)} {V : ValuationSubring F}
    (hV : ∀ a, algebraMap Ω F a ∈ V)
    (hadm : (∃ i ∈ d, i.c ≠ 0) ∧ Submodule.span Ω (eval_sum_smul_basis d : Set (Fin ρ → Ω)) = ⊤) (hf : InvariantPairApproximation t E b₀ d V)
    {i : ValuedLinearData Ω F ρ} (hi : i ∈ d) (j : Fin ρ) : i.s • up F (Pi.single j (1 : Ω)) ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V := by
  obtain ⟨u, x, σ, hu, -, -, hvu, -, ⟨p, -, -, w, hlo_136⟩, -⟩ := hf
  have hmem : u • up F (Pi.single j (1 : Ω)) ∈ Submodule.span V (integral_and_residue_independent d : Set (GermExpressionBound F ρ)) := by
    rw [hlo_136]
    exact germ_submodule_of_spanning hV hadm u (fun e he => Submodule.subset_span (.inl ⟨e, he, rfl⟩)) _
  have hc : i.s / u ∈ V := (valuation_aeval_le_pow V hu).1 (hvu ▸ Finset.le_sup (f := fun i => V.valuation i.s) hi)
  have e : i.s • up F (Pi.single j (1 : Ω)) = (i.s / u) • (u • up F (Pi.single j (1 : Ω))) := by
    rw [smul_smul, div_mul_cancel₀ _ hu]
  rw [e]
  exact smul_mem_integral_differential_span hc hmem

theorem valuation_matrix_refinement_identity {b₀ : Valuation Ω ℝ≥0} {E : Ext Ω F ρ r} {d : Finset (ValuedLinearData Ω F ρ)} {V : ValuationSubring F}
    (hV : ∀ a, algebraMap Ω F a ∈ V) (hd : d.Nonempty) (hf : InvariantPairApproximation t E b₀ d V)
    (hc : exists_combined_theta_data d V ^ 3 * exists_ring_maps_with_nilpotent_images t E V = exists_injective_matrix_extension d V ^ 3 * E.l.sup V.valuation) {k k' : ValuedLinearData Ω F ρ} (hk : k ∈ d)
    (hk' : k' ∈ d) (j : Fin ρ) : k'.g.2 * k.g.1 j - k.g.2 * k'.g.1 j ∈ exists_kernel_vector_or_bounded_multiplier (prods_1 d) V := by
  obtain ⟨u, x, σ, hu, hx, hσ, hvu, hxV, ⟨p, -, -, w, hlo_136⟩, h_loc_14487⟩ := hf
  have hlo_166 : exists_ring_maps_with_nilpotent_images t E V ≠ 0 := by
    simp only [exists_ring_maps_with_nilpotent_images]
    exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left _ _)))
  have hx0 : V.valuation x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have h_loc_8438 : V.valuation σ = V.valuation x * exists_combined_theta_data d V := by
    refine SaturatedSiegelFamilyData.eq_of_pow_eq_pow (n := 3) (by norm_num) (mul_right_cancel₀ hlo_166 ?_)
    rw [h_loc_14487, mul_pow, mul_assoc, hc, map_mul, mul_pow, hvu, mul_assoc]
  have key : ∀ h ∈ Submodule.span V ((fun e => u • up F e) '' exists_ball_differentiable_scaled_chart b₀ d ∪ {(u / x) • up F p, (w, σ)}),
      V.valuation h.2 ≤ V.valuation σ ∧ ∀ j, V.valuation (h.1 j - h.2 / σ * w j) ≤ V.valuation (u / x) := by
    have h_loc_24253 : u / x ≠ 0 := div_ne_zero hu hx
    intro h hh
    induction hh using Submodule.span_induction with
    | mem h hh =>
      rcases hh with ⟨e, -, rfl⟩ | hh
      · refine ⟨by simp [up], fun j => (valuation_aeval_le_pow V h_loc_24253).2 ?_⟩
        have : ((u • up F e).1 j - (u • up F e).2 / σ * w j) / (u / x) = x * algebraMap Ω F (e j) := by
          simp [up]
          field_simp
        rw [this]
        exact V.mul_mem _ _ hxV (hV _)
      · rcases hh with rfl | rfl
        · refine ⟨by simp [up], fun j => (valuation_aeval_le_pow V h_loc_24253).2 ?_⟩
          have : (((u / x) • up F p).1 j - ((u / x) • up F p).2 / σ * w j) / (u / x) = algebraMap Ω F (p j) := by
            simp [up]
            field_simp
          rw [this]
          exact hV _
        · exact ⟨le_rfl, fun j => by simp [div_self hσ]⟩
    | zero => simp
    | add h h' _ _ ih ih' =>
      refine ⟨(V.valuation.map_add _ _).trans (max_le ih.1 ih'.1), fun j => ?_⟩
      have e : (h + h').1 j - (h + h').2 / σ * w j = (h.1 j - h.2 / σ * w j) + (h'.1 j - h'.2 / σ * w j) := by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
        ring
      rw [e]
      exact (V.valuation.map_add _ _).trans (max_le (ih.2 j) (ih'.2 j))
    | smul c h _ ih =>
      have hc1 : V.valuation (c : F) ≤ 1 := V.valuation_le_one c
      refine ⟨?_, fun j => ?_⟩
      · change V.valuation ((c : F) * h.2) ≤ _
        rw [map_mul]
        exact mul_le_of_le_one_of_le hc1 ih.1
      · have e : (c • h).1 j - (c • h).2 / σ * w j = (c : F) * (h.1 j - h.2 / σ * w j) := by
          change (c : F) * h.1 j - (c : F) * h.2 / σ * w j = _
          ring
        rw [e, map_mul]
        exact mul_le_of_le_one_of_le hc1 (ih.2 j)
  have global_bound_of_local_estimates_1 : ∀ k ∈ d, k.g ∈ Submodule.span V ((fun e => u • up F e) '' exists_ball_differentiable_scaled_chart b₀ d ∪ {(u / x) • up F p, (w, σ)}) :=
    fun k hk => hlo_136 ▸ Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hk))
  obtain ⟨h1, h2⟩ := key _ (global_bound_of_local_estimates_1 k hk)
  obtain ⟨h_loc_21736, h2'⟩ := key _ (global_bound_of_local_estimates_1 k' hk')
  refine (mem_lattice_iff_valuation_le V (prods_1 d) _).2 ?_
  have e : k'.g.2 * k.g.1 j - k.g.2 * k'.g.1 j =
      k'.g.2 * (k.g.1 j - k.g.2 / σ * w j) - k.g.2 * (k'.g.1 j - k'.g.2 / σ * w j) := by
    ring
  have hb : V.valuation σ * V.valuation (u / x) = exists_combined_theta_data d V * exists_injective_matrix_extension d V := by
    rw [h_loc_8438, map_div₀, hvu, mul_assoc, mul_comm (V.valuation x), mul_assoc, div_mul_cancel₀ _ hx0]
  rw [sup_valuation_factorization V hd, e, ← hb]
  refine (V.valuation.map_sub _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
  · exact mul_le_mul' h_loc_21736 (h2 j)
  · exact mul_le_mul' h1 (h2' j)

theorem valuation_matrix_extension_bound {b : Valuation Ω ℝ≥0} {E : Ext Ω F ρ r} {d : Finset (ValuedLinearData Ω F ρ)} {V : ValuationSubring F}
    (hV : PolynomialTraceRealization b V) (hd : d.Nonempty) (hball : exists_ball_differentiable_scaled_chart b d = {v | ∀ j, b (v j) ≤ 1}) (finite_family_of_valuation_bound : exists_injective_matrix_extension d V ≠ 0)
    (hsg : exists_combined_theta_data d V ≠ 0) (hc : exists_combined_theta_data d V ^ 3 * exists_ring_maps_with_nilpotent_images t E V = exists_injective_matrix_extension d V ^ 3 * E.l.sup V.valuation)
    (ha : ∀ i ∈ d, ∀ j, i.s • up F (Pi.single j (1 : Ω)) ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V)
    (hm : ∀ k ∈ d, ∀ k' ∈ d, ∀ j, k'.g.2 * k.g.1 j - k.g.2 * k'.g.1 j ∈ exists_kernel_vector_or_bounded_multiplier (prods_1 d) V) : InvariantPairApproximation t E b d V := by
  obtain ⟨m, h_le_3771, h_loc_24055⟩ := d.exists_mem_eq_sup hd fun i => V.valuation i.s
  obtain ⟨m', h_loc_18453, exists_homogeneous_specialization⟩ := d.exists_mem_eq_sup hd fun i => V.valuation i.g.2
  have hvu : exists_injective_matrix_extension d V = V.valuation m.s := h_loc_24055
  have h_loc_4404 : exists_combined_theta_data d V = V.valuation m'.g.2 := exists_homogeneous_specialization
  have hu : m.s ≠ 0 := fun h => finite_family_of_valuation_bound (by rw [hvu, h, map_zero])
  have hσ : m'.g.2 ≠ 0 := fun h => hsg (by rw [h_loc_4404, h, map_zero])
  obtain ⟨i₀, hi₀⟩ := hd
  have h_loc_6107 : ∀ j, Pi.single j (1 : Ω) ∈ exists_ball_differentiable_scaled_chart b d := by
    intro j
    rw [hball]
    intro l
    rw [Pi.single_apply]
    split_ifs <;> simp
  refine ⟨m.s, 1, m'.g.2, hu, one_ne_zero, hσ, hvu.symm, V.one_mem,
    ⟨(0 : Fin ρ → Ω), by rw [hball]; simp,
      ⟨(0 : Ω), i₀.e, Finset.mem_image_of_mem _ hi₀, (zero_smul Ω i₀.e).symm⟩, m'.g.1, ?_⟩, ?_⟩
  · set R := Submodule.span V
      ((fun e => m.s • up F e) '' exists_ball_differentiable_scaled_chart b d ∪ {(m.s / 1) • up F (0 : Fin ρ → Ω), (m'.g.1, m'.g.2)})
    have hU : Submodule.span V (integral_and_residue_independent d : Set (GermExpressionBound F ρ)) = exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V := rfl
    refine le_antisymm (Submodule.span_le.2 fun g hg => ?_) (Submodule.span_le.2 fun g hg => ?_)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
      have hR1 : ∀ j, m.s • up F (Pi.single j (1 : Ω)) ∈ R :=
        fun j => Submodule.subset_span (.inl ⟨_, h_loc_6107 j, rfl⟩)
      have h_le_389 : ((m'.g.1, m'.g.2) : GermExpressionBound F ρ) ∈ R := Submodule.subset_span (.inr (by simp))
      have valuation_condition_of_analytic_hypotheses : k.g.2 / m'.g.2 ∈ V := (valuation_aeval_le_pow V hσ).1 (h_loc_4404 ▸ Finset.le_sup (f := fun i => V.valuation i.g.2) hk)
      have e : k.g = (k.g.2 / m'.g.2) • ((m'.g.1, m'.g.2) : GermExpressionBound F ρ) +
          ((fun j => k.g.1 j - k.g.2 / m'.g.2 * m'.g.1 j, 0) : GermExpressionBound F ρ) := by
        refine Prod.ext (funext fun j => ?_) ?_
        · simp
        · simp [div_mul_cancel₀ _ hσ]
      rw [e]
      refine R.add_mem (smul_mem_integral_differential_span valuation_condition_of_analytic_hypotheses h_le_389) (horizontal_pair_mem_of_ratio_mem hu hR1 _ fun j => ?_)
      have stable_subspace_of_commuting_span := (mem_lattice_iff_valuation_le V (prods_1 d) _).1 (hm k hk m' h_loc_18453 j)
      rw [sup_valuation_factorization V ⟨i₀, hi₀⟩, hvu, h_loc_4404, ← map_mul] at stable_subspace_of_commuting_span
      have e2 : (k.g.1 j - k.g.2 / m'.g.2 * m'.g.1 j) / m.s =
          (m'.g.2 * k.g.1 j - k.g.2 * m'.g.1 j) / (m'.g.2 * m.s) := by
        field_simp
      rw [e2]
      exact (valuation_aeval_le_pow V (mul_ne_zero hσ hu)).1 stable_subspace_of_commuting_span
    · rw [hU]
      rcases hg with ⟨e, he, rfl⟩ | hg
      · have e1 : m.s • up F e = ((fun j => m.s * algebraMap Ω F (e j), 0) : GermExpressionBound F ρ) := by
          ext <;> simp [up]
        show m.s • up F e ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V
        rw [e1]
        refine horizontal_pair_mem_of_ratio_mem hu (ha m h_le_3771) _ fun j => ?_
        rw [mul_div_cancel_left₀ _ hu]
        rw [hball] at he
        exact hV _ (he j)
      · rcases hg with rfl | rfl
        · rw [up_zero, smul_zero]
          exact Submodule.zero_mem _
        · exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ h_loc_18453))
  · rw [one_mul, ← hvu, ← h_loc_4404]
    exact hc

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces.Int_103

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 Int_103
open scoped NNReal Classical Matrix

theorem valued_matrix_estimate : absolute_height_comparison := by
  intro k transcendence_basis_specialization_step _ h_loc_24806 L Ω F _ _ _ _ _ _ t hB hg ρ r E η ξ hE b₀ n d hF
  have exi_136 : ValuationActionHypotheses L t := k.valuation_matrix_of_block_normal_form hB
  have hd : d.Nonempty := let ⟨i, hi, _⟩ := hF.adm.base.1; ⟨i, hi⟩
  have h_loc_13053 := h_loc_24806 L Ω F t hB hg ρ r E η ξ hE n d hF.adm
  obtain ⟨b₁, hb₁⟩ := exists_of_uniform_extension k hB h_loc_13053
  have full : ∀ V : ValuationSubring F, (∀ a, algebraMap Ω F a ∈ V) → ∀ b : Valuation Ω ℝ≥0, PolynomialTraceRealization b V :=
    fun V hV _ a _ => hV a
  have hA : ∀ p ∈ d ×ˢ (Finset.univ : Finset (Fin ρ)), uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => ∀ V : ValuationSubring F,
      PolynomialTraceRealization b.1 V → p.1.s • up F (Pi.single p.2 (1 : Ω)) ∈ exists_kernel_vector_or_bounded_multiplier (integral_and_residue_independent d) V := fun p hp =>
    uniform_extension_of_embedding exi_136 transcendence_basis_specialization_step.eventually_transfer_to_alg_closed_fields _ _ fun V hV =>
      matrix_extension_of_spanning_data hV hF.adm.base (hF.exists_integral_tuple_of_valuation_bound V (full V hV _)) (Finset.mem_product.1 hp).1 p.2
  have hM : ∀ p ∈ d ×ˢ d ×ˢ (Finset.univ : Finset (Fin ρ)), uniform_extension_property fun b : AbsoluteValueExtensionPoint L t =>
      ∀ V : ValuationSubring F, PolynomialTraceRealization b.1 V → p.2.1.g.2 * p.1.g.1 p.2.2 - p.1.g.2 * p.2.1.g.1 p.2.2 ∈
        exists_kernel_vector_or_bounded_multiplier (prods_1 d) V := fun p hp =>
    uniform_extension_of_embedding exi_136 transcendence_basis_specialization_step.eventually_transfer_to_alg_closed_fields _ _ fun V hV => by
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
      obtain ⟨h2, -⟩ := Finset.mem_product.1 h2
      exact valuation_matrix_refinement_identity hV hd (hF.exists_integral_tuple_of_valuation_bound V (full V hV _)) (hb₁.2.2.2.2 V (full V hV _)).2.2 h1 h2 p.2.2
  have hL : ∀ i ∈ d, uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => ∀ V : ValuationSubring F, PolynomialTraceRealization b.1 V →
      lie_representation_of_adjoint_generation E.κ i.g ∈ exists_kernel_vector_or_bounded_multiplier (exists_valuation_unit_family E d) V := fun i hi =>
    uniform_extension_of_embedding exi_136 transcendence_basis_specialization_step.eventually_transfer_to_alg_closed_fields _ _ fun V hV => by
      change _ ∈ Submodule.span V _
      rw [finite_derivative_family]
      exact hF.log V (full V hV _) i hi
  refine uniform_extension_mono (exi_136.both _ _ h_loc_13053 (exi_136.both _ _ (uniform_extension_finset exi_136 _ hA)
    (exi_136.both _ _ (uniform_extension_finset exi_136 _ hM) (uniform_extension_finset exi_136 _ hL)))) ?_
  rintro b ⟨⟨hball, -, hκ, -, hs⟩, ha, hm, hl⟩
  refine ⟨hF.adm, fun V hV => ?_, fun V hV i hi => ?_, ⟨0, fun v wed_100 => by simpa using hκ v wed_100⟩⟩
  · obtain ⟨finite_family_of_valuation_bound, hsg, hc⟩ := hs V hV
    exact valuation_matrix_extension_bound hV hd hball finite_family_of_valuation_bound hsg hc
      (fun i hi j => ha (i, j) (Finset.mem_product.2 ⟨hi, Finset.mem_univ _⟩) V hV)
      (fun k hk k' hk' j =>
        hm (k, k', j) (Finset.mem_product.2 ⟨hk, Finset.mem_product.2 ⟨hk', Finset.mem_univ _⟩⟩) V hV)
  · have := hl i hi V hV
    change _ ∈ Submodule.span V _ at this
    rwa [finite_derivative_family] at this

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces

