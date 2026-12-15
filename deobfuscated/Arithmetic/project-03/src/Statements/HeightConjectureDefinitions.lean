import Statements.HeightConjecture
import P.StableUnderBaseChangedEndomorphism_M02850

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1600000

noncomputable section
namespace HeightConjecture_1
open CategoryTheory AlgebraicGeometry

abbrev toA {F : Type} [Field F] (A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety F) : _root_.w_arith.AbelianHeights_1.AbelianVariety_1 F :=
  ⟨A.toOver, A.grp, A.proper, A.integral⟩

abbrev to_lang_silverman_variety {F : Type} [Field F] (A : _root_.w_arith.AbelianHeights_1.AbelianVariety_1 F) : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety F :=
  ⟨A.toOver, A.grp, A.proper, A.integral⟩

abbrev toM {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (m : HeightConjecture.Arithmetic.AbelianHeights.TopFormModel L K g) :
    _root_.w_arith.AbelianHeights_1.AffineFunctionFieldModel L K g :=
  ⟨m.ring, m.ring_fg, m.isFractionRing, m.coord, m.isTranscendenceBasis, m.coeff, m.coeff_ne_zero⟩

abbrev ofM {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ} (m : _root_.w_arith.AbelianHeights_1.AffineFunctionFieldModel L K g) :
    HeightConjecture.Arithmetic.AbelianHeights.TopFormModel L K g :=
  ⟨m.ring, m.algebra_map_compatibility, m.isFractionRing, m.coord, m.isTranscendenceBasis, m.coeff, m.coeff_ne_zero⟩

abbrev toN {L : Type} [Field L] {A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety L} {R : Type} [CommRing R] [Algebra R L]
    (N : HeightConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A R) : _root_.w_arith.AbelianHeights_1.Neron_1.SmoothSeparatedModel (toA A) R :=
  ⟨N.left, N.hom, N.smooth, N.separated, N.quasiCompact, N.generic, N.isPullback⟩

abbrev to_smooth_model {L : Type} [Field L] {A : _root_.w_arith.AbelianHeights_1.AbelianVariety_1 L} {R : Type} [CommRing R] [Algebra R L]
    (N : _root_.w_arith.AbelianHeights_1.Neron_1.SmoothSeparatedModel A R) : HeightConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel (to_lang_silverman_variety A) R :=
  ⟨N.left, N.hom, N.smooth, N.separated, N.quasi_compact, N.tangent_finrank_eq_trdeg_of_adjoin_eq_top, N.isPullback⟩

abbrev toF {K : Type} [Field K] {A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety K}
    (m : HeightConjecture.Arithmetic.AbelianHeights.TopFormModel K A.functionField A.dim) :
    _root_.w_arith.AbelianHeights_1.AffineFunctionFieldModel K (toA A).coordinate_field_of_two_families (toA A).dim := (toM m :)

abbrev variety_top_form_model {K : Type} [Field K] {A : _root_.w_arith.AbelianHeights_1.AbelianVariety_1 K}
    (m : _root_.w_arith.AbelianHeights_1.AffineFunctionFieldModel K A.coordinate_field_of_two_families A.dim) :
    HeightConjecture.Arithmetic.AbelianHeights.TopFormModel K (to_lang_silverman_variety A).functionField (to_lang_silverman_variety A).dim := (ofM m :)

theorem inverse {F : Type} [Field F] : (∀ A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety F, to_lang_silverman_variety (toA A) = A) ∧
    ∀ A : _root_.w_arith.AbelianHeights_1.AbelianVariety_1 F, toA (to_lang_silverman_variety A) = A := ⟨fun _ => rfl, fun _ => rfl⟩

theorem definitions_eq_2 :
    @HeightConjecture.Arithmetic.AbelianHeights.IsCompositum = @_root_.w_arith.AbelianHeights_1.IsCompositum_1 ∧
    @HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety.IsInertiaAt = @_root_.w_arith.AbelianHeights_1.AbelianVariety_1.IsInertiaAt_1 ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.RegularOn = @_root_.w_arith.AbelianHeights_1.Neron_1.RegularOn_1 ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.IsSmoothPlace = @_root_.w_arith.AbelianHeights_1.Neron_1.IsSmoothPlace_1 ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.smoothMultipliers = @_root_.w_arith.AbelianHeights_1.Neron_1.smoothMultipliers_1 ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Neron.Eventually = @_root_.w_arith.AbelianHeights_1.Neron_1.Eventually_1 ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.splitTorus = @_root_.w_arith.AbelianHeights_1.WeierstrassModelHeights.affine_group_element ∧
    @HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.IsTorus = @_root_.w_arith.AbelianHeights_1.WeierstrassModelHeights.affine_group_height_predicate :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem map_aeval_eq_aeval_map_of_compatible {k : Type} [Field k] (G : _root_.w_arith.AbelianHeights_1.WeierstrassModelHeights.affine_group_type k) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.IsSemiabelian G ↔ _root_.w_arith.AbelianHeights_1.WeierstrassModelHeights.affine_group_height_condition_1 G := by
  constructor
  · rintro ⟨T, B, i, p, h⟩
    exact ⟨T, toA B, i, p, h⟩
  · rintro ⟨T, B, i, p, h⟩
    exact ⟨T, to_lang_silverman_variety B, i, p, h⟩

theorem comp {k : Type} [Field k] (G : _root_.w_arith.AbelianHeights_1.WeierstrassModelHeights.affine_group_type k) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.HasSemiabelianComponent G ↔ _root_.w_arith.AbelianHeights_1.WeierstrassModelHeights.affine_group_height_condition G := by
  constructor
  · rintro ⟨G₀, j, h₁, h₂⟩
    exact ⟨G₀, j, h₁, (map_aeval_eq_aeval_map_of_compatible G₀).1 h₂⟩
  · rintro ⟨G₀, j, h₁, h₂⟩
    exact ⟨G₀, j, h₁, (map_aeval_eq_aeval_map_of_compatible G₀).2 h₂⟩

theorem smooth_model_height_implication {k : Type} [Field k] {R : Type} [CommRing R] [Algebra R k] {A : HeightConjecture.Arithmetic.AbelianHeights.AbelianVariety k}
    (N : HeightConjecture.Arithmetic.AbelianHeights.Neron.SmoothModel A R) (h : HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.HasSemiabelianReduction N) :
    _root_.w_arith.AbelianHeights_1.WeierstrassModelHeights.smooth_model_condition (toN N) := by
  obtain ⟨law, h₁, h₂⟩ := h
  exact ⟨law, h₁, fun κ _ e he => (comp _).1 (h₂ κ e he)⟩

theorem weierstrass_height_implication {k : Type} [Field k] {R : Type} [CommRing R] [Algebra R k] {A : _root_.w_arith.AbelianHeights_1.AbelianVariety_1 k}
    (N : _root_.w_arith.AbelianHeights_1.Neron_1.SmoothSeparatedModel A R) (h : _root_.w_arith.AbelianHeights_1.WeierstrassModelHeights.smooth_model_condition N) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.HasSemiabelianReduction (to_smooth_model N) := by
  obtain ⟨law, h₁, h₂⟩ := h
  exact ⟨law, h₁, fun κ _ e he => (comp _).2 (h₂ κ e he)⟩

theorem height (C : ℕ → ℕ → ℕ → ℕ) :
    HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.StableHeightWith C ↔ _root_.w_arith.AbelianHeights_1.WeierstrassModelHeights.height_conjecture_bound C := by
  constructor
  · intro h n K _ A S hS m hm
    exact h n K (to_lang_silverman_variety A) S hS (variety_top_form_model m) hm
  · intro h n K _ A S hS m hm
    exact h n K (toA A) S hS (toF m) hm

theorem base_change_of_pullback (C : ℕ → ℕ → ℕ → ℕ) :
    HeightConjecture.Arithmetic.AbelianHeights.Dual.StableNeronHeightWith C ↔ _root_.w_arith.AbelianHeights_1.Dual.uniform_degree_condition_3 C := by
  constructor
  · intro h n K _ A S hS m hm
    obtain ⟨L₁, f₁, f₂, a, H⟩ := h n K (to_lang_silverman_variety A) S hS (variety_top_form_model m) hm
    refine ⟨L₁, f₁, f₂, a, ?_⟩
    intro L' g₁ g₂ b A' alg hc N hN
    exact @H L' g₁ g₂ b (to_lang_silverman_variety A') alg hc (to_smooth_model N) hN
  · intro h n K _ A S hS m hm
    obtain ⟨L₁, f₁, f₂, a, H⟩ := h n K (toA A) S hS (toF m) hm
    refine ⟨L₁, f₁, f₂, a, ?_⟩
    intro L' g₁ g₂ b A' alg hc N hN
    exact @H L' g₁ g₂ b (toA A') alg hc (toN N) hN

theorem degree : HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.DegreeIsStable ↔ _root_.w_arith.AbelianHeights_1.WeierstrassModelHeights.affine_height_conjecture := by
  constructor
  · intro h K L f₁ f₂ A m b A' alg hm hc G N hG hN H
    exact @h K L f₁ f₂ (to_lang_silverman_variety A) (variety_top_form_model m) b (to_lang_silverman_variety A') alg hm hc (to_smooth_model G) (to_smooth_model N) (weierstrass_height_implication G hG)
      (hN.elim (fun x => Or.inl x) fun x => Or.inr (congrArg to_smooth_model x)) H
  · intro h K L f₁ f₂ A m b A' alg hm hc G N hG hN H
    exact @h K L f₁ f₂ (toA A) (toF m) b (toA A') alg hm hc (toN G) (toN N) (smooth_model_height_implication G hG)
      (hN.elim (fun x => Or.inl x) fun x => Or.inr (congrArg toN x)) H

theorem slope : HeightConjecture.Arithmetic.AbelianHeights.Semiabelian.SlopeSharp ↔ _root_.w_arith.AbelianHeights_1.WeierstrassModelHeights.group_height_conjecture := by
  constructor
  · intro h K _ g a C hg ha
    obtain ⟨A, S, m, H⟩ := h K g a C hg ha
    exact ⟨toA A, S, toF m, H⟩
  · intro h K _ g a C hg ha
    obtain ⟨A, S, m, H⟩ := h K g a C hg ha
    exact ⟨to_lang_silverman_variety A, S, variety_top_form_model m, H⟩

theorem dedekind_norm_condition_of_witt_hypotheses : HeightConjecture.Arithmetic.AbelianHeights.Dual.AllVarietiesOccurInFamilies ↔ _root_.w_arith.AbelianHeights_1.Dual.height_bound_conjecture := by
  constructor
  · intro h K _ A
    obtain ⟨hS, m, hm, H⟩ := h K (to_lang_silverman_variety A)
    exact ⟨hS, toF m, hm, fun m' => H (variety_top_form_model m')⟩
  · intro h K _ A
    obtain ⟨hS, m, hm, H⟩ := h K (toA A)
    exact ⟨hS, variety_top_form_model m, hm, fun m' => H (toF m')⟩

theorem iff : HeightConjecture.Statement ↔
    (_root_.w_arith.AbelianHeights_1.WeierstrassModelHeights.height_conjecture_bound (fun g n d => ack 28 (g + n + d + 5)) ∧
    _root_.w_arith.AbelianHeights_1.Dual.uniform_degree_condition_3 (fun g n d => ack 28 (g + n + d + 5)) ∧
    _root_.w_arith.AbelianHeights_1.WeierstrassModelHeights.affine_height_conjecture ∧ _root_.w_arith.AbelianHeights_1.WeierstrassModelHeights.group_height_conjecture ∧
    _root_.w_arith.AbelianHeights_1.Dual.height_bound_conjecture) :=
  and_congr (height _) (and_congr (base_change_of_pullback _) (and_congr degree (and_congr slope dedekind_norm_condition_of_witt_hypotheses)))

end HeightConjecture_1
end
