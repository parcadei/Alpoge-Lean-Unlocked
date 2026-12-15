module
public import P.UniformBoxBounds_M87300

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion
open NumberField Module AbcStatement_1 Filter

section Slow
variable {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]

private lemma eventually_le_mul_of_tendsto_at_top (blo_104 : Tendsto J U atTop) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in U, C ≤ ε * J i := by
  filter_upwards [blo_104.eventually_ge_atTop (C / ε)] with i hi
  calc C = ε * (C / ε) := by field_simp
    _ ≤ ε * J i := mul_le_mul_of_nonneg_left hi hε.le

private lemma negligible_height_add (height : UniformBoxBounds) (blo_104 : Tendsto J U atTop) (𝔸 : NumberFieldLimitModel U J F) {x y : 𝔸.L}
    (hx : 𝔸.has_negligible_height x) (hy : 𝔸.has_negligible_height y) : 𝔸.has_negligible_height (x + y) := by
  intro ε hε
  filter_upwards [hx (ε / 3) (by positivity), hy (ε / 3) (by positivity), 𝔸.val_add x y,
    eventually_le_mul_of_tendsto_at_top blo_104 1 (show 0 < ε / 3 by positivity)] with i h₁ h₂ h₃ h₄
  rw [h₃]
  have := ((height.1 (F i)).2.2 (𝔸.val i x) (𝔸.val i y)).2.1
  linarith

private lemma negligible_height_mul (height : UniformBoxBounds) (𝔸 : NumberFieldLimitModel U J F) {x y : 𝔸.L}
    (hx : 𝔸.has_negligible_height x) (hy : 𝔸.has_negligible_height y) : 𝔸.has_negligible_height (x * y) := by
  intro ε hε
  filter_upwards [hx (ε / 2) (by positivity), hy (ε / 2) (by positivity), 𝔸.val_mul x y]
    with i h₁ h₂ h₃
  rw [h₃]
  have := ((height.1 (F i)).2.2 (𝔸.val i x) (𝔸.val i y)).2.2.1
  linarith

private lemma negligible_height_neg (height : UniformBoxBounds) (value : ded_100) (𝔸 : NumberFieldLimitModel U J F) {x : 𝔸.L}
    (hx : 𝔸.has_negligible_height x) : 𝔸.has_negligible_height (-x) := by
  intro ε hε
  filter_upwards [hx ε hε, (value U J F 𝔸).2.1 x] with i h₁ h₂
  rw [h₂, ((height.1 (F i)).2.2 (𝔸.val i x) 0).2.2.2.1]
  exact h₁

private lemma negligible_height_inv (height : UniformBoxBounds) (value : ded_100) (𝔸 : NumberFieldLimitModel U J F) {x : 𝔸.L}
    (hx : 𝔸.has_negligible_height x) : 𝔸.has_negligible_height x⁻¹ := by
  intro ε hε
  filter_upwards [hx ε hε, (value U J F 𝔸).2.2.1 x] with i h₁ h₂
  rw [h₂, ((height.1 (F i)).2.2 (𝔸.val i x) 0).2.2.2.2]
  exact h₁

private lemma negligible_height_rat (height : UniformBoxBounds) (value : ded_100) (blo_104 : Tendsto J U atTop)
    (𝔸 : NumberFieldLimitModel U J F) (q : ℚ) : 𝔸.has_negligible_height (q : 𝔸.L) := by
  intro ε hε
  obtain ⟨C, hC⟩ := height.2 q
  filter_upwards [(value U J F 𝔸).1 q, eventually_le_mul_of_tendsto_at_top blo_104 C hε] with i h₁ h₂
  rw [h₁]
  exact (hC (F i)).trans h₂

end Slow

theorem intermediate_field_filter_condition : field_embedding_condition_11 := by
  intro height value U J F _ _ 𝔸 blo_104
  refine ⟨{ carrier := {x | 𝔸.has_negligible_height x}
            mul_mem' := fun hx hy => negligible_height_mul height 𝔸 hx hy
            one_mem' := by simpa using negligible_height_rat height value blo_104 𝔸 1
            add_mem' := fun hx hy => negligible_height_add height blo_104 𝔸 hx hy
            zero_mem' := by simpa using negligible_height_rat height value blo_104 𝔸 0
            algebraMap_mem' := fun q => by
              rw [eq_ratCast (algebraMap ℚ 𝔸.L) q]
              exact negligible_height_rat height value blo_104 𝔸 q
            inv_mem' := fun _ hx => negligible_height_inv height value 𝔸 hx }, fun _ => Iff.rfl⟩

end w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion
