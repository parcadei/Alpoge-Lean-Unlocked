import P.PlaceSelectionHeightInequality_M39165
import P.EffectiveFormBoundMono_M84549

noncomputable section
namespace w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 NumberField AbcStatement_1 w_arith.V w_arith.V.SeparatingFormFamily w_arith.V.EffectiveForm_1.FiniteIndexData.number_field_polynomial_condition_21
open Fintype (card)

namespace number_field_polynomial_condition_21

theorem invariant_family_estimate_mono (exists_bihomogeneous_coordinates : number_field_extension_condition_5) {γ σ ν ζ φ : Type} {𝒜 : SeparatingFormFamily γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {e B B' : ℕ} {δ C r ρ : ℝ} (hB : B ≤ B') (h : invariant_family_estimate_1 𝒜 I e B δ C r ρ) :
    invariant_family_estimate_1 𝒜 I e B' δ C r ρ :=
  fun F _ _ J c t ϑ a b hs => h F J c t ϑ a b ((((exists_bihomogeneous_coordinates F).2 B).2.2 B' hB).trans hs)

end number_field_polynomial_condition_21

open number_field_polynomial_condition_21 in
theorem arithmetic_predicate_lift_to_true : number_field_polynomial_condition_21 := by
  intro exists_bihomogeneous_coordinates lift G G' hL sum base form h γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e g δ C r _ hn exists_unique_adic_variable_lift filtered_piece_le_homogeneous_image hsum hcs hδ hC hr
  have hG := hL.1
  have hN : 𝒜.W.natDegree ≤ g := hcs.2.1.1
  have hM : ∀ f, (𝒜.β f).natDegree ≤ g ∧ ∀ i, (𝒜.z f i).natDegree ≤ g :=
    fun f => ⟨(hcs.2.2.2 f).1, fun i => (hcs.2.2.1 f i).1⟩
  obtain ⟨E, k', h_loc_8860, hE, hk, form⟩ := form 𝒜.W.natDegree g n k hn
  obtain ⟨τ, h_loc_21296, hτ⟩ := sum 𝒜.W.natDegree E
  have hτ₁ : EffectiveForm_1.Bounded_1 (g + g + G (𝒜.W.natDegree + E + k')) τ :=
    effective_form_bound_mono h_loc_21296 ((hG.1 (by omega : 𝒜.W.natDegree + E ≤ 𝒜.W.natDegree + E + k')).trans (by omega))
  obtain ⟨ℬ, hℬs, hℬ⟩ := base γ σ ν ζ φ 𝒜 g (g + g + G (𝒜.W.natDegree + E + k')) τ (by omega)
    (genus_condition_mono hcs (by omega)) hτ₁
  set g₁ := g + g + G (𝒜.W.natDegree + E + k') with hg₁
  have et' : ℬ.IsIntegralPlanePresentation I := fun S _ c x Θ _ _ _ => by simp [hℬ.trivial, eval_polynomial_mv_polynomial]
  have h_loc_12718 : ℬ.lift_compatibility I n k' e := fun p _ hp c hc => by
    obtain ⟨m, Q, A, R, exists_mvpolynomial_of_bivariate, h₀, he, hg, hR⟩ := filtered_piece_le_homogeneous_image p (hk.trans_lt hp) c hc
    choose R' h₁ h₂ using fun i f => form γ σ ν ζ φ 𝒜 I τ ℬ rfl hM exists_unique_adic_variable_lift hτ hℬ p c f (Q i) hc
      fun S _ _ _ x hD => ⟨R i f, ((hR i).2 f).1, fun Θ β Z => ((hR i).2 f).2 S x Θ β Z hD⟩
    exact ⟨m, Q, A, R', exists_mvpolynomial_of_bivariate, h₀, he, hg, fun i =>
      ⟨mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 (hR i).1 a ha).trans (Nat.cast_le.2 hk), fun f => ⟨h₁ i f, h₂ i f⟩⟩⟩
  have hk₁ : k' ≤ G (𝒜.W.natDegree + E + k') := (hG.weight_lt_of_boundary_bound _).le.trans' (by omega)
  have hsq := shifted_square_le_growth hG g₁
  have hζ : (card ζ + 1) * (g + 1) ≤ (g + 1) * (g + 1) := Nat.mul_le_mul_right _ (by omega)
  have hcard : n + k' + e + card γ + card σ + card (Option ν) + card (Base 𝒜.W.natDegree g ζ) + card φ ≤
      G g₁ := by
    simp only [Base, Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_unit]
    refine le_trans ?_ hsq
    nlinarith [hg₁]
  have hgg : g ≤ G g₁ := le_trans (by omega) (hG.weight_lt_of_boundary_bound g₁).le
  obtain ⟨ρ, hρ, h_loc_21646⟩ := h γ σ (Option ν) (Base 𝒜.W.natDegree g ζ) φ ℬ I n k' e (G g₁) δ C r
    (by simp [hℬ.trivial]) hn et' h_loc_12718 hcard hℬs (one_le_mul_of_nat_le hgg hδ)
    (hC.trans (Nat.cast_le.2 hgg)) (one_le_mul_of_nat_le hgg hr)
  have h₄ : 𝒜.W.natDegree + E + k' ≤ G^[4] g := by
    have h₀ : g ≤ G^[0] g := le_rfl
    have h₂ : 𝒜.W.natDegree + g + n + k ≤ G^[2] g :=
      (hG.lev_100 (hG.lev_100 h₀ h₀) (hG.lev_100 h₀ h₀)).trans' (by omega)
    have h₃ : E + k' ≤ G^[3] g := h_loc_8860.trans (hG.apply_le_iterate_succ h₂)
    exact (hG.lev_100 (hG.up h₀ (by omega : 0 ≤ 3)) h₃).trans' (by omega)
  have h₆ : g₁ ≤ G^[6] g := by
    have h₀ : g ≤ G^[0] g := le_rfl
    exact hG.lev_100 (hG.up (hG.lev_100 h₀ h₀) (by omega)) (hG.apply_le_iterate_succ h₄)
  have h₈ : G (G g₁) ≤ G' g := hL.le (hG.apply_le_iterate_succ (hG.apply_le_iterate_succ h₆)) (by omega)
  exact ⟨ρ, one_le_mul_of_nat_le h₈ hρ,
    lift γ σ ν ζ φ 𝒜 I g E τ ℬ e (G' g) δ C r ρ hE exists_unique_adic_variable_lift hτ hℬ (invariant_family_estimate_mono exists_bihomogeneous_coordinates h₈ h_loc_21646)⟩

end w_arith.AllDegreesForm_1.height_bound_with_error.ExplicitInequalities_1
