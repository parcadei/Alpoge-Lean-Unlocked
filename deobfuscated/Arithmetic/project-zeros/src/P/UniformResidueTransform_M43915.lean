module
public import P.SiegelUniformizationResidueBox_M78387
public import P.CombineResidueFamilies_M10520
public import P.SiegelUniformizationFstOfProd_M67785
public import P.EquivariantBijectionTransfer_M27969

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

def translate_residue_coordinates {σ : Type} {N : ℕ} {Δ : Type} (t : Δ → σ × Fin N → ℤ) {Q : σ × Fin N → ℕ}
    (X : ∀ k, ZMod (Q k)) (d : Δ) : ∀ k, ZMod (Q k) :=
  fun k => X k + ((t d k : ℤ) : ZMod (Q k))

def residue_box_translate {σ : Type} [DecidableEq σ] {N : ℕ} (ch : Finset σ) {Q P : σ × Fin N → ℕ}
    (B : ∀ k, ZMod (Q k)) (X : ∀ k, ZMod (P k)) : ∀ k, ZMod (Q k) :=
  fun k => if k.1 ∈ ch then B k else B k + ((X k).val : ZMod (Q k))

namespace ResidueDistribution_7

open Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

section arithmetic_scheme_data

theorem cast_val_add_int {m n : ℕ} [NeZero m] (hmn : m = n) (x : ZMod m) (z : ℤ) :
    (((x + (z : ZMod m)).val : ℕ) : ZMod n) = ((x.val : ℕ) : ZMod n) + (z : ZMod n) := by
  subst hmn
  simp only [ZMod.natCast_zmod_val]

theorem val_cast_val {m n : ℕ} [NeZero m] (hmn : m = n) (x : ZMod m) :
    (((x.val : ℕ) : ZMod n)).val = x.val := by
  subst hmn
  simp only [ZMod.natCast_zmod_val]

theorem translate_coordinates_bijective {σ : Type} {N : ℕ} {Δ : Type} (t : Δ → σ × Fin N → ℤ) {Q : σ × Fin N → ℕ}
    (d : Δ) : Function.Bijective fun X : (∀ k, ZMod (Q k)) => translate_residue_coordinates t X d := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun X k => X k - ((t d k : ℤ) : ZMod (Q k)), fun X => ?_, fun X => ?_⟩ <;>
  · funext k
    simp [translate_residue_coordinates]

theorem bijective_residue_splice {σ : Type} [DecidableEq σ] {N : ℕ} (ch : Finset σ) {Q P : σ × Fin N → ℕ}
    (X : ∀ k, ZMod (P k)) : Function.Bijective fun B : (∀ k, ZMod (Q k)) => residue_box_translate ch B X := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun B k => if k.1 ∈ ch then B k else B k - ((X k).val : ZMod (Q k)), fun B => ?_, fun B => ?_⟩ <;>
  · funext k
    by_cases hk : k.1 ∈ ch <;> simp [residue_box_translate, hk]

end arithmetic_scheme_data

section Box

variable (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ) (q q' bounded_range_condition : σ → ℕ)

def reduce_residue_family (p : (∀ k : σ × Fin N, ZMod (complex_region N ch q q' k)) × prime_measure_space_1 N ch q bounded_range_condition) :
    ∀ k : σ × Fin N, ZMod (q k.1) :=
  lift_residue_coordinates N ch q q' bounded_range_condition (p.2, assemble_residue_box N ch q q' p.1)

def residue_measure_space {Δ : Type} (t : Δ → σ × Fin N → ℤ)
    (p : (∀ k : σ × Fin N, ZMod (complex_region N ch q q' k)) × prime_measure_space_1 N ch q bounded_range_condition) (d : Δ) :
    (∀ k : σ × Fin N, ZMod (complex_region N ch q q' k)) × prime_measure_space_1 N ch q bounded_range_condition :=
  (translate_residue_coordinates t p.1 d, p.2)

theorem residue_lift_shift {Δ : Type} (t : Δ → σ × Fin N → ℤ) (ht : ∀ d k, k.1 ∈ ch → t d k = 0)
    [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (p : (∀ k : σ × Fin N, ZMod (complex_region N ch q q' k)) × prime_measure_space_1 N ch q bounded_range_condition) (d : Δ) :
    reduce_residue_family N ch q q' bounded_range_condition (residue_measure_space N ch q q' bounded_range_condition t p d) = translate_residue_coordinates t (reduce_residue_family N ch q q' bounded_range_condition p) d := by
  funext k
  by_cases hk : k.1 ∈ ch
  · simp [reduce_residue_family, residue_measure_space, lift_residue_coordinates, assemble_residue_box, translate_residue_coordinates, hk, ht d k hk]
  · simp only [reduce_residue_family, residue_measure_space, lift_residue_coordinates, assemble_residue_box, translate_residue_coordinates, dif_neg hk]
    exact cast_val_add_int (by simp [complex_region, hk]) _ _

theorem splice_residue_lift [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {Q : σ × Fin N → ℕ}
    (a : ∀ k, ZMod (Q k)) (p : (∀ k : σ × Fin N, ZMod (complex_region N ch q q' k)) × prime_measure_space_1 N ch q bounded_range_condition) :
    residue_box_translate ch a (reduce_residue_family N ch q q' bounded_range_condition p) = residue_box_translate ch a p.1 := by
  funext k
  by_cases hk : k.1 ∈ ch
  · simp [residue_box_translate, hk]
  · simp only [residue_box_translate, hk, if_false, reduce_residue_family, lift_residue_coordinates, dif_neg hk, assemble_residue_box]
    rw [val_cast_val (by simp [complex_region, hk]) (p.1 k)]

variable [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (bounded_range_condition α)]

theorem uniform_residue_transform (X : characteristic_locus → (∀ k : σ × Fin N, ZMod (complex_region N ch q q' k)) × prime_measure_space_1 N ch q bounded_range_condition)
    (hX : siegel_uniformization_1 X) : siegel_uniformization_1 fun o => reduce_residue_family N ch q q' bounded_range_condition (X o) := by
  have hX' : siegel_uniformization_1 (exi_114 (fun o => (X o).1) (fun o => (X o).2)) := hX
  obtain ⟨h1, h2, h3⟩ := uniform_pair_iff.mp hX'
  have hi : Indep (fun o => (X o).2) (fun o => assemble_residue_box N ch q q' (X o).1) :=
    h3.symm.mono (random_variable_relation_refl _) (fun a b hab => congrArg (assemble_residue_box N ch q q') hab)
  have hp : siegel_uniformization_1 (exi_114 (fun o => (X o).2) (fun o => assemble_residue_box N ch q q' (X o).1)) :=
    uniform_pair_iff.mpr ⟨h2, siegel_uniformization_residue_box N ch q q' _ h1, hi⟩
  exact uniformization_residue_transform N ch q q' bounded_range_condition _ hp

def prime_region_product_space {w : FlatUltrafilterModel} (y : Inv_100 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    Inv_100 w ((∀ k : σ × Fin N, ZMod (complex_region N ch q q' k)) × prime_measure_space_1 N ch q bounded_range_condition) :=
  FiniteIndexData.add (y.exi_108 (reduce_residue_family N ch q q' bounded_range_condition) (uniform_residue_transform N ch q q' bounded_range_condition))
    (FiniteIndexData.square_corner_bounds_map ρ Prod.snd FiniteIndexData.exists_bounded_local_ideal_expansion)

theorem push_family_apply {w : FlatUltrafilterModel} (y : Inv_100 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0)
    (Z : characteristic_locus → ∀ k : σ × Fin N, ZMod (complex_region N ch q q' k)) (int_109 : siegel_uniformization_1 Z) :
    (FiniteIndexData.push (prime_region_product_space N ch q q' bounded_range_condition y ρ)).Y Z = (lift_residue_family N ch q q' bounded_range_condition y ρ).Y Z := by
  obtain ⟨U, hU, h_le_1128⟩ := exists_independent_subset_rank_bound (prime_measure_space_1 N ch q bounded_range_condition) (show Loc Z ∧ _ from int_109).1
  have hex : ∃ U : characteristic_locus → prime_measure_space_1 N ch q bounded_range_condition, siegel_uniformization_1 (exi_114 Z U) :=
    ⟨U, uniform_pair_iff.mpr ⟨int_109, hU, h_le_1128.symm⟩⟩
  have hs : siegel_uniformization_1 (exi_114 hex.choose Z) := by
    obtain ⟨h1, h2, h3⟩ := uniform_pair_iff.mp hex.choose_spec
    exact uniform_pair_iff.mpr ⟨h2, h1, h3.symm⟩
  rw [uniform_trace_estimate_2 N ch q q' bounded_range_condition y ρ hex.choose Z hs]
  show FiniteIndexData.siegel_family_projection (prime_region_product_space N ch q q' bounded_range_condition y ρ) Z = _
  unfold FiniteIndexData.siegel_family_projection
  rw [dif_pos hex]
  show filtration_level_condition_bounded_filtration_map Z (y.Y (fun o => reduce_residue_family N ch q q' bounded_range_condition (Z o, hex.choose o)) ⊞₂
    ((0 : w.A.M.F) ⊞₂ ρ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => hex.choose o)) = _
  rw [zero_box_add_1]
  rfl

theorem residue_approximation_zero {w : FlatUltrafilterModel} (y : Inv_100 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) :
    FiniteIndexData.SquareCornerBounds (FiniteIndexData.push (prime_region_product_space N ch q q' bounded_range_condition y ρ)) (lift_residue_family N ch q q' bounded_range_condition y ρ) 0 := by
  intro Z int_109
  rw [push_family_apply N ch q q' bounded_range_condition y ρ Z int_109, dist_self]

end Box

end ResidueDistribution_7

theorem mixed_modulus_family {w : FlatUltrafilterModel} (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ)
    (q q' bounded_range_condition : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (bounded_range_condition α)]
    (y : Inv_100 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) {Δ : Type} [Fintype Δ] (η : Inv_100 w Δ)
    (t : Δ → σ × Fin N → ℤ) (ht : ∀ d k, k.1 ∈ ch → t d k = 0) (δ : ℝ)
    (h : Le (translate_residue_coordinates t) y η δ) : Le (translate_residue_coordinates t) (lift_residue_family N ch q q' bounded_range_condition y ρ) η δ := by
  have hb : ∀ d : Δ, Function.Bijective fun a => ResidueDistribution_7.residue_measure_space N ch q q' bounded_range_condition t a d :=
    fun d => (ResidueDistribution_7.translate_coordinates_bijective t d).prodMap Function.bijective_id
  have hF : Le (ResidueDistribution_7.residue_measure_space N ch q q' bounded_range_condition t)
      (y.exi_108 (ResidueDistribution_7.reduce_residue_family N ch q q' bounded_range_condition) (ResidueDistribution_7.uniform_residue_transform N ch q q' bounded_range_condition)) η δ := by
    refine ⟨hb, fun A X h_le_5470 => ?_⟩
    obtain ⟨hA, hX, hi⟩ := uniform_pair_iff.mp h_le_5470
    have hgA : siegel_uniformization_1 (exi_114 (fun o => ResidueDistribution_7.reduce_residue_family N ch q q' bounded_range_condition (A o)) X) :=
      uniform_pair_iff.mpr ⟨ResidueDistribution_7.uniform_residue_transform N ch q q' bounded_range_condition A hA, hX,
        hi.mono (fun a b hab => congrArg (ResidueDistribution_7.reduce_residue_family N ch q q' bounded_range_condition) hab)
          (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.random_variable_relation_refl X)⟩
    have h_loc_24996 : (fun o => ResidueDistribution_7.reduce_residue_family N ch q q' bounded_range_condition (ResidueDistribution_7.residue_measure_space N ch q q' bounded_range_condition t (A o) (X o))) =
        fun o => translate_residue_coordinates t (ResidueDistribution_7.reduce_residue_family N ch q q' bounded_range_condition (A o)) (X o) :=
      funext fun o => ResidueDistribution_7.residue_lift_shift N ch q q' bounded_range_condition t ht (A o) (X o)
    have hy := h.2 _ X hgA
    show dist (y.Y (fun o => ResidueDistribution_7.reduce_residue_family N ch q q' bounded_range_condition (A o)) ⊞₂ η.Y X)
      (y.Y (fun o => ResidueDistribution_7.reduce_residue_family N ch q q' bounded_range_condition (ResidueDistribution_7.residue_measure_space N ch q q' bounded_range_condition t (A o) (X o))) ⊞₂
        η.Y X) ≤ δ
    rw [h_loc_24996]
    exact hy
  have hP : Le (ResidueDistribution_7.residue_measure_space N ch q q' bounded_range_condition t)
      (FiniteIndexData.square_corner_bounds_map ρ Prod.snd (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w ((∀ k : σ × Fin N, ZMod (complex_region N ch q q' k)) ×
        prime_measure_space_1 N ch q bounded_range_condition))) (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w Δ) 0 :=
    FiniteIndexData.FiniteModelMeasure.invariant_family_comparison_zero hb ρ Prod.snd (fun _ _ => rfl)
  have hn : FiniteIndexData.SquareCornerBounds (FiniteIndexData.add η FiniteIndexData.exists_bounded_local_ideal_expansion) η 0 := by
    intro X _
    show dist (η.Y X ⊞₂ (0 : w.A.M.F)) (η.Y X) ≤ 0
    rw [box_zero_eq_top, dist_self]
  have hH := FiniteIndexData.le_of_square_corner_bounds (FiniteIndexData.lintegral_le_of_exceptional_set hF hP) hn
  have h_loc_12400 := FiniteIndexData.invariant_product_action (h_loc_16278 := translate_residue_coordinates t) (fun d => ResidueDistribution_7.translate_coordinates_bijective t d)
    (fun _ _ => rfl) hH
  exact FiniteIndexData.family_le_mono (FiniteIndexData.action_bound_of_square_error h_loc_12400 (ResidueDistribution_7.residue_approximation_zero N ch q q' bounded_range_condition y ρ)) (by norm_num)

theorem invariant_product_family_bound {w : FlatUltrafilterModel} (N : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ] (ch : Finset σ)
    (q q' bounded_range_condition : σ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (bounded_range_condition α)]
    (y : Inv_100 w (∀ k : σ × Fin N, ZMod (q k.1))) (ρ : ℝ≥0) {Q : σ × Fin N → ℕ} [∀ k, NeZero (Q k)]
    (ξ : Inv_100 w (∀ k, ZMod (Q k))) (δ : ℝ) (h : Le (residue_box_translate ch) ξ y δ) :
    Le (residue_box_translate ch) ξ (lift_residue_family N ch q q' bounded_range_condition y ρ) δ := by
  have hb : ∀ p : (∀ k : σ × Fin N, ZMod (complex_region N ch q q' k)) × prime_measure_space_1 N ch q bounded_range_condition,
      Function.Bijective fun a : (∀ k, ZMod (Q k)) => residue_box_translate ch a p.1 :=
    fun p => ResidueDistribution_7.bijective_residue_splice ch p.1
  have hF : Le (fun (a : ∀ k, ZMod (Q k))
      (p : (∀ k : σ × Fin N, ZMod (complex_region N ch q q' k)) × prime_measure_space_1 N ch q bounded_range_condition) => residue_box_translate ch a p.1) ξ
      (y.exi_108 (ResidueDistribution_7.reduce_residue_family N ch q q' bounded_range_condition) (ResidueDistribution_7.uniform_residue_transform N ch q q' bounded_range_condition)) δ := by
    refine ⟨hb, fun A X h_le_5470 => ?_⟩
    obtain ⟨hA, hX, hi⟩ := uniform_pair_iff.mp h_le_5470
    have h_le_6348 : siegel_uniformization_1 (exi_114 A fun o => ResidueDistribution_7.reduce_residue_family N ch q q' bounded_range_condition (X o)) :=
      uniform_pair_iff.mpr ⟨hA, ResidueDistribution_7.uniform_residue_transform N ch q q' bounded_range_condition X hX,
        hi.mono (Ari_102.PrimeLocalAnalysis.FiniteMeasureModels.random_variable_relation_refl A)
          (fun a b hab => congrArg (ResidueDistribution_7.reduce_residue_family N ch q q' bounded_range_condition) hab)⟩
    have h_loc_24996 : (fun o => residue_box_translate ch (A o) (X o).1) =
        fun o => residue_box_translate ch (A o) (ResidueDistribution_7.reduce_residue_family N ch q q' bounded_range_condition (X o)) :=
      funext fun o => (ResidueDistribution_7.splice_residue_lift N ch q q' bounded_range_condition (A o) (X o)).symm
    have hy := h.2 A _ h_le_6348
    show dist (ξ.Y A ⊞₂ y.Y (fun o => ResidueDistribution_7.reduce_residue_family N ch q q' bounded_range_condition (X o)))
      (ξ.Y (fun o => residue_box_translate ch (A o) (X o).1) ⊞₂ y.Y (fun o => ResidueDistribution_7.reduce_residue_family N ch q q' bounded_range_condition (X o))) ≤ δ
    rw [h_loc_24996]
    exact hy
  have hP : Le (fun (a : ∀ k, ZMod (Q k))
      (p : (∀ k : σ × Fin N, ZMod (complex_region N ch q q' k)) × prime_measure_space_1 N ch q bounded_range_condition) => residue_box_translate ch a p.1)
      (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w (∀ k, ZMod (Q k)))
      (FiniteIndexData.square_corner_bounds_map ρ Prod.snd (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w ((∀ k : σ × Fin N, ZMod (complex_region N ch q q' k)) ×
        prime_measure_space_1 N ch q bounded_range_condition))) 0 :=
    ⟨hb, fun _ _ _ => le_of_eq (dist_self _)⟩
  have hn : FiniteIndexData.SquareCornerBounds (FiniteIndexData.add ξ FiniteIndexData.exists_bounded_local_ideal_expansion) ξ 0 := by
    intro X _
    show dist (ξ.Y X ⊞₂ (0 : w.A.M.F)) (ξ.Y X) ≤ 0
    rw [box_zero_eq_top, dist_self]
  have hH := FiniteIndexData.action_bound_of_square_error (FiniteIndexData.lintegral_le_of_exceptional_set hF hP) hn
  have h_loc_12400 := FiniteIndexData.le_push_of_le (h_loc_16278 := residue_box_translate ch) (fun _ _ => rfl) hH
  exact FiniteIndexData.family_le_mono (FiniteIndexData.le_of_square_corner_bounds h_loc_12400 (ResidueDistribution_7.residue_approximation_zero N ch q q' bounded_range_condition y ρ)) (by norm_num)

end ExtendedRiemannHypothesis_1
