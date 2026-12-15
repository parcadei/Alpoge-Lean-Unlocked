module
public import P.PairedIntegralsEqDiagonal_M72369
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds
open AbcStatement_1 NumberField MvPolynomial Module w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field

private theorem abc_height_nonneg (x : ℚ) : 0 ≤ ht x := by
  unfold ht; positivity

private theorem effective_form_bound_mono {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : Bounded_1 e P) :
    Bounded_1 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem exceptional_mono_1 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : e ≤ e')
    (ht : Exceptional_1 e t) : Exceptional_1 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := ht
  exact ⟨H, hH, effective_form_bound_mono h hb, hz⟩

private theorem alg_111 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x :=
  exceptional_mono_1 h hx

private theorem arithmetic_tuple_bound_mono {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (he : e ≤ e') (hr : r ≤ r') (h : w_arith.V.bounded_field_coordinates e r t) : w_arith.V.bounded_field_coordinates e' r' t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, fun α => (hc α).trans hr, hz⟩

namespace AnalyticLocalSection
variable (X : AnalyticLocalSection)

private theorem polynomial_size_bounds_mono_2 {g g₁ : ℕ} (h : g ≤ g₁) (hX : X.Pol_100 g) : X.Pol_100 g₁ := by
  obtain ⟨hi, hb, ht, hc, ⟨h1, h2, h3⟩⟩ := hX
  exact ⟨hi, hb, ht, hc.trans h, fun j => alg_111 h (h1 j), fun l => alg_111 h (h2 l),
    fun i => alg_111 h (h3 i)⟩

private theorem genus_height_bound_mono {g g₁ : ℕ} {J : ℝ} (h : g ≤ g₁) (blo_104 : 0 ≤ J) (hX : X.genus_height_bound_2 g J) : X.genus_height_bound_2 g₁ J := by
  have hm : (g : ℝ) * J ≤ g₁ * J := mul_le_mul_of_nonneg_right (by exact_mod_cast h) blo_104
  exact ⟨fun l => (hX.1 l).trans hm, fun i => (hX.2 i).trans hm⟩

private theorem negligible_height_mono {N N₁ : ℕ} {J : ℝ} (h : N₁ ≤ N) (hX : X.has_negligible_height N J) : X.has_negligible_height N₁ J := by
  refine ⟨(Nat.cast_le.mpr h).trans hX.1, fun k => ?_⟩
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h) (abc_height_nonneg _)).trans (hX.2 k)

private theorem degree_radius_condition_mono {e e' : ℕ} {r r' : ℝ} (he : e ≤ e') (hr : r ≤ r') (hX : X.degree_radius_condition e r) : X.degree_radius_condition e' r' :=
  hX.imp (exceptional_mono_1 he) (arithmetic_tuple_bound_mono he hr)

end AnalyticLocalSection

theorem wronskian_product_bounds_mono_1 : wronskian_product_bounds_transfer := by
  intro G G' X g g₁ k J hG hg hg₁ hG' ⟨hsize, h_le_641, g', hg', h_loc_11949, h_loc_9104⟩
  have blo_104 : 0 ≤ J := (Nat.cast_nonneg _).trans h_loc_11949.1
  have h₁ : g₁ ≤ G^[k] g' := hg₁.trans (hG.iterate_le_size_add_mul le_rfl hg')
  have h₂ : G (g' + g₁) ≤ G' g' := by
    have hs : g' + g₁ ≤ G^[k + 1] g' := hG.lev_100 (hG.le_iterate_of_growth k g') h₁
    exact ((hG.apply_le_iterate_succ hs).trans (hG.iterate_le_size_add_mul (by omega) le_rfl)).trans (hG' g' hg')
  have h₃ : G g₁ ≤ G' g :=
    ((hG.apply_le_iterate_succ hg₁).trans (hG.iterate_le_size_add_mul (by omega) le_rfl)).trans (hG' g le_rfl)
  have h₄ : J / ((g' + g₁ : ℕ) + 1 : ℝ) ≤ J / (g' + 1 : ℝ) :=
    div_le_div_of_nonneg_left blo_104 (by positivity) (by push_cast; linarith [(Nat.cast_nonneg g₁ : (0 : ℝ) ≤ g₁)])
  refine ⟨X.polynomial_size_bounds_mono_2 hg hsize, X.genus_height_bound_mono hg blo_104 h_le_641, g' + g₁, by omega, X.negligible_height_mono h₂ h_loc_11949,
    fun hx => h_loc_9104 (X.degree_radius_condition_mono h₃ h₄ hx)⟩
