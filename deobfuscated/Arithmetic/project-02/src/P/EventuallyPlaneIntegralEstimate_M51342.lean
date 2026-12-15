import P.NumberFieldCoordinateConditions_M94060
import P.MapPowAndAevalOfMapMulRight_M03869
import P.PolynomialExpressionBoundMapOfMonomial_M29592

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedSectionVars false

variable {L Ω F K : Type} [Field L] [Field Ω] [Field F] [Field K] [Algebra L Ω] [Algebra Ω F] {t : Ω}

theorem valuation_aeval_le_pow (V : ValuationSubring F) {a b : F} (hb : b ≠ 0) : V.valuation a ≤ V.valuation b ↔ a / b ∈ V := by
  rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 (by simpa using hb))]

theorem valuation_comap_le_iff_map_le (V : ValuationSubring K) (f : F →+* K) (a b : F) :
    (V.comap f).valuation a ≤ (V.comap f).valuation b ↔ V.valuation (f a) ≤ V.valuation (f b) := by
  by_cases hb : b = 0
  · simp [hb]
  · rw [valuation_aeval_le_pow _ hb, valuation_aeval_le_pow _ (by simpa using hb), ValuationSubring.mem_comap, map_div₀]

theorem comap_valuation_eq_iff_image_valuation_eq (V : ValuationSubring K) (f : F →+* K) (a b : F) :
    (V.comap f).valuation a = (V.comap f).valuation b ↔ V.valuation (f a) = V.valuation (f b) := by
  simp only [le_antisymm_iff, valuation_comap_le_iff_map_le]

theorem exists_common_valuation_max (V : ValuationSubring K) (f : F →+* K) {ι : Type} (s : Finset ι) (g : ι → F) :
    ∃ a, (a = 0 ∨ ∃ i ∈ s, a = g i) ∧ s.sup (fun i => (V.comap f).valuation (g i)) = (V.comap f).valuation a ∧
      s.sup (fun i => V.valuation (f (g i))) = V.valuation (f a) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨0, .inl rfl, by simp [bot_eq_zero], by simp [bot_eq_zero]⟩
  obtain ⟨i, hi, h⟩ := s.exists_max_image (fun i => V.valuation (f (g i))) hs
  exact ⟨g i, .inr ⟨i, hi, rfl⟩,
    le_antisymm (Finset.sup_le fun j hj => (valuation_comap_le_iff_map_le V f _ _).2 (h j hj))
      (Finset.le_sup (f := fun i => (V.comap f).valuation (g i)) hi),
    le_antisymm (Finset.sup_le h) (Finset.le_sup (f := fun i => V.valuation (f (g i))) hi)⟩

theorem mem_lattice_iff_valuation_le (V : ValuationSubring F) (s : Finset F) (a : F) :
    a ∈ exists_kernel_vector_or_bounded_multiplier s V ↔ V.valuation a ≤ s.sup V.valuation := by
  constructor
  · intro h
    induction h using Submodule.span_induction with
    | mem x hx => exact Finset.le_sup hx
    | zero => simp
    | add x y _ _ hx hy => exact (V.valuation.map_add x y).trans (max_le hx hy)
    | smul c x _ hx =>
      have : c • x = (c : F) * x := rfl
      rw [this, map_mul]
      exact (mul_le_of_le_one_left' (V.valuation_le_one c)).trans hx
  · intro h
    rcases s.eq_empty_or_nonempty with rfl | hs
    · have : a = 0 := by simpa [bot_eq_zero] using h
      simp [this]
    obtain ⟨i, hi, e⟩ := s.exists_mem_eq_sup hs V.valuation
    obtain ⟨c, rfl⟩ := (V.valuation_le_iff _ _).1 (e ▸ h)
    exact Submodule.smul_mem _ c (Submodule.subset_span hi)

theorem smul_mem_integral_differential_span {W : Type} [AddCommGroup W] [Module F W] {V : ValuationSubring F} {U : Submodule V W} {c : F}
    (hc : c ∈ V) {w : W} (hw : w ∈ U) : c • w ∈ U := U.smul_mem ⟨c, hc⟩ hw

theorem valuation_ring_top_or_place {V : ValuationSubring F} (h : ∀ a, algebraMap Ω F a ∈ V) : V = ⊤ ∨ ∃ y : Place_1 Ω F, y.R = V :=
  (em _).imp id fun h' => ⟨⟨V, h, h'⟩, rfl⟩

theorem valuation_le_iff_order_bound [IsCurveFunctionField Ω F] (hC : Bou_101) (y : Place_1 Ω F) {a b : F} (hb : b ≠ 0) :
    y.R.valuation a ≤ y.R.valuation b ↔ y.finrank_le_sum_local_contributions (y.valuation_pow_degree_le_of_total_degree_le b) a := by
  rw [valuation_aeval_le_pow _ hb, hC.field_algebra_condition_4]
  by_cases ha : a = 0
  · simp [ha, Place_1.finrank_le_sum_local_contributions]
  · rw [y.filtration_iff_le_valuation ha, y.filtration_iff_le_valuation (div_ne_zero ha hb), y.ord_div hC.intermediate_field_polynomial_condition_holds_6 ha hb, sub_nonneg]

theorem over_of_trace_realization {b : AbsoluteValueExtensionPoint L t} {V : ValuationSubring F} (h : PolynomialTraceRealization b.1 V) : Over L Ω V :=
  fun c => h _ (b.valuation_algebra_map_le_one c)

theorem uniform_extension_mono {p q : AbsoluteValueExtensionPoint L t → Prop} (h : uniform_extension_property p) (hpq : ∀ b, p b → q b) : uniform_extension_property q :=
  let ⟨a, h0, ha⟩ := h
  ⟨a, h0, fun b hb => hpq b (ha b hb)⟩

theorem uniform_extension_finset (exi_136 : ValuationActionHypotheses L t) {ι : Type} (s : Finset ι) {p : ι → AbsoluteValueExtensionPoint L t → Prop}
    (h : ∀ i ∈ s, uniform_extension_property (p i)) : uniform_extension_property fun b => ∀ i ∈ s, p i b := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | insert i s _ ih =>
    exact uniform_extension_mono (exi_136.both _ _ (h i (by simp)) (ih fun j hj => h j (by simp [hj]))) fun b hb => by
      simpa using hb

theorem integral_family_bound (exi_136 : ValuationActionHypotheses L t) (s : Finset Ω) :
    uniform_extension_property fun b : AbsoluteValueExtensionPoint L t => ∀ a ∈ s, b.1 a ≤ 1 ∧ (a ≠ 0 → b.1 a = 1) :=
  uniform_extension_finset exi_136 s fun a _ => by
    by_cases h : a = 0
    · exact ⟨1, one_ne_zero, by simp [h]⟩
    · exact ⟨a, h, fun b hb => ⟨hb.le, fun _ => hb⟩⟩

theorem exists_of_uniform_extension (k : NormalLevelSubgroup) (h : TrivialPolynomialReduction L t) {p : AbsoluteValueExtensionPoint L t → Prop} (hp : uniform_extension_property p) : ∃ b, p b := by
  obtain ⟨s, hs⟩ := (k.valuation_matrix_of_block_normal_form h).finite IterateUpperBound.box_parametrization_bot p hp
  obtain ⟨hc, π, hπ, hs', -⟩ := (k.valuation_matrix_of_block_normal_form h).exists_finsupp_finite_place_exponents IterateUpperBound.box_parametrization_bot
  obtain ⟨P, hP⟩ := @Infinite.exists_notMem_finset _ (@k.has_100.algebraic_field_condition_1 L _ _ _ _ hc) (s.image π)
  obtain ⟨b, rfl⟩ := hπ P
  exact ⟨b, (hs b).resolve_right fun ⟨b', hb', e⟩ => hP (Finset.mem_image.2 ⟨b', hb', ((hs' b b').2 e).symm⟩)⟩

def eventually_plane_integral_estimate {N N' : IterateUpperBound L t} (h : N.1 ≤ N'.1) (γ : Ω ≃ₐ[N'.1] Ω) : Ω ≃ₐ[N.1] Ω :=
  { γ.toRingEquiv with commutes' := fun a => γ.commutes ⟨a.1, h a.2⟩ }

theorem restrict_aut_apply {N N' : IterateUpperBound L t} (h : N.1 ≤ N'.1) (γ : Ω ≃ₐ[N'.1] Ω) (a : Ω) : eventually_plane_integral_estimate h γ a = γ a := rfl

theorem exists_projective_data_at_blowup_stage (exi_136 : ValuationActionHypotheses L t) {ι : Type} (s : Finset ι) (N : ι → IterateUpperBound L t) (N₀ : IterateUpperBound L t)
    (A : Finset Ω) : ∃ N' : IterateUpperBound L t, N₀.1 ≤ N'.1 ∧ (∀ i ∈ s, (N i).1 ≤ N'.1) ∧ (∀ a ∈ A, a ∈ N'.1) ∧
      IsGalois L⟮t⟯ N'.1 := by
  have : ∃ N₁ : IterateUpperBound L t, N₀.1 ≤ N₁.1 ∧ ∀ i ∈ s, (N i).1 ≤ N₁.1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨N₀, le_rfl, by simp⟩
    | insert i s _ ih =>
      obtain ⟨N₁, h0, h1⟩ := ih
      have := N₁.2
      have := (N i).2
      refine ⟨⟨N₁.1 ⊔ (N i).1, inferInstance⟩, h0.trans le_sup_left, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact le_sup_right
      · exact (h1 j hj).trans le_sup_left
  obtain ⟨N₁, h0, h1⟩ := this
  obtain ⟨N', h2, h3, h4⟩ := exi_136.level N₁ A
  exact ⟨N', h0.trans h2, fun i hi => (h1 i hi).trans h2, h3, h4⟩

def germ_pair_linear_map {ρ : ℕ} (κ : Fin ρ → Ω) : GermExpressionBound F ρ →ₗ[F] F × F where
  toFun := lie_representation_of_adjoint_generation κ
  map_add' g g' := by simp [lie_representation_of_adjoint_generation, Finset.sum_add_distrib]
  map_smul' c g := by simp [lie_representation_of_adjoint_generation, Finset.mul_sum]

theorem adjoint_generation_eq {ρ : ℕ} (κ : Fin ρ → Ω) (g : GermExpressionBound F ρ) : germ_pair_linear_map κ g = lie_representation_of_adjoint_generation κ g := rfl

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
