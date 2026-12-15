module
public import P.LargeScaleUniformEstimate_M53687
public import P.PairCoordinateInjective_M82874
public import P.ConstantSquareCornerBounds_M88703
public import P.ValuationDataSum_M37671
public import P.SubgradientEstimateOfAntitone_M74261

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ModularBlockMeasures

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeMeasure_12

variable {w : com_125.FlatUltrafilterModel}

def pointwise_sum_mem {ι : Type} (l : List ι) (p : ι → w.A.M.F) : w.A.M.F := (l.map p).foldr (· ⊞₂ ·) 0

theorem pointwise_sum_nil {ι : Type} (p : ι → w.A.M.F) : pointwise_sum_mem [] p = 0 := rfl

theorem pointwise_sum_cons {ι : Type} (a : ι) (l : List ι) (p : ι → w.A.M.F) : pointwise_sum_mem (a :: l) p = p a ⊞₂ pointwise_sum_mem l p := rfl

theorem projection_sum_eq_zero {ι : Type} (l : List ι) (p : ι → w.A.M.F) (hp : ∀ i ∈ l, (p i).mul_volume_ball_le_lintegral_of_circle_average = 0) :
    (pointwise_sum_mem l p).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
  induction l with
  | nil => exact Mri_100.projection_eq_zero_of_galois
  | cons a l ih =>
    rw [pointwise_sum_cons, Mri_100.filtration_sum_projection, hp a List.mem_cons_self, ih fun i hi => hp i (List.mem_cons_of_mem a hi), add_zero]

theorem bounded_parameter_pointwise_sum {ι Γ : Type} (Z : characteristic_locus → Γ) (l : List ι) (p : ι → w.A.M.F) (hp : ∀ i ∈ l, bou_100 Z (p i)) :
    bou_100 Z (pointwise_sum_mem l p) :=
  ExtendedRiemannHypothesis_1.MatrixVolume.list_mem_constraint_locus Z p l hp

theorem bounded_parameter_comparison_1 {Γ Δ : Type} {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') {x x' y y' : w.A.M.F}
    (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (hx' : x'.mul_volume_ball_le_lintegral_of_circle_average = 0) (fx : bou_100 Z x) (fx' : bou_100 Z x') (exists_map_of_commuting_action : bou_100 Z' y) (h_loc_5030 : bou_100 Z' y') :
    (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') :=
  (polar_cone_of_indep (W := w.A.toNormalizedMeasureAction) h (mem_polar_cone_of_action_eq_zero hx) (mem_polar_cone_of_action_eq_zero hx')
    (mem_polar_cone_of_action_eq_zero (by rw [Mri_100.filtration_sum_projection, hx, hx', add_zero])) fx fx' exists_map_of_commuting_action h_loc_5030).2.2

theorem norm_sq_add {Γ Δ : Type} {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') {x y : w.A.M.F}
    (hx : x.mul_volume_ball_le_lintegral_of_circle_average = 0) (fx : bou_100 Z x) (exists_map_of_commuting_action : bou_100 Z' y) : isi_100 (x ⊞₂ y) ^ 2 = isi_100 x ^ 2 + isi_100 y ^ 2 := by
  have h0 : (0 : w.A.M.F).mul_volume_ball_le_lintegral_of_circle_average = 0 := Mri_100.projection_eq_zero_of_galois
  have h1 := (polar_cone_of_indep (W := w.A.toNormalizedMeasureAction) h (mem_polar_cone_of_action_eq_zero hx) (mem_polar_cone_of_action_eq_zero h0)
    (mem_polar_cone_of_action_eq_zero (by rw [Mri_100.filtration_sum_projection, hx, h0, add_zero])) fx (ProjectiveKobayashiChain.bounded_parameter_set_at_zero Z) exists_map_of_commuting_action (ProjectiveKobayashiChain.bounded_parameter_set_at_zero Z')).1
  rw [box_zero_eq_top] at h1
  simpa [isi_100] using h1

theorem bounded_parameter_sum {ι Γ Δ : Type} (l : List ι) (p : ι → w.A.M.F) (c : ι → Prop) [DecidablePred c]
    {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (h : Indep Z Z') (hm : ∀ i ∈ l, (p i).mul_volume_ball_le_lintegral_of_circle_average = 0)
    (combine_arithmetic_bounds : ∀ i ∈ l, c i → bou_100 Z (p i)) (hout : ∀ i ∈ l, ¬ c i → bou_100 Z' (p i)) :
    pointwise_sum_mem l p = pointwise_sum_mem (l.filter fun i => decide (c i)) p ⊞₂ pointwise_sum_mem (l.filter fun i => !decide (c i)) p := by
  induction l with
  | nil => simp [pointwise_sum_nil, box_zero_eq_top]
  | cons a l ih =>
    have hm' : ∀ i ∈ l, (p i).mul_volume_ball_le_lintegral_of_circle_average = 0 := fun i hi => hm i (List.mem_cons_of_mem a hi)
    have h_le_115 : ∀ i ∈ l, c i → bou_100 Z (p i) := fun i hi => combine_arithmetic_bounds i (List.mem_cons_of_mem a hi)
    have h_loc_11528 : ∀ i ∈ l, ¬ c i → bou_100 Z' (p i) := fun i hi => hout i (List.mem_cons_of_mem a hi)
    have parabolic_automorphism_and_mul_inv : (pointwise_sum_mem (l.filter fun i => decide (c i)) p).mul_volume_ball_le_lintegral_of_circle_average = 0 :=
      projection_sum_eq_zero _ p fun i hi => hm' i (List.mem_of_mem_filter hi)
    have hfc : bou_100 Z (pointwise_sum_mem (l.filter fun i => decide (c i)) p) :=
      bounded_parameter_pointwise_sum Z _ p fun i hi => h_le_115 i (List.mem_of_mem_filter hi) (by simpa using (List.mem_filter.mp hi).2)
    have pairing_neg_left : bou_100 Z' (pointwise_sum_mem (l.filter fun i => !decide (c i)) p) :=
      bounded_parameter_pointwise_sum Z' _ p fun i hi => h_loc_11528 i (List.mem_of_mem_filter hi) (by simpa using (List.mem_filter.mp hi).2)
    rw [pointwise_sum_cons, ih hm' h_le_115 h_loc_11528]
    by_cases hc : c a
    · simp only [List.filter_cons, hc, decide_true, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, pointwise_sum_cons]
      have e := bounded_parameter_comparison_1 h (hm a List.mem_cons_self) parabolic_automorphism_and_mul_inv (combine_arithmetic_bounds a List.mem_cons_self hc) hfc
        (ProjectiveKobayashiChain.bounded_parameter_set_at_zero Z') pairing_neg_left
      simpa only [box_zero_eq_top, zero_box_add_1] using e
    · simp only [List.filter_cons, hc, decide_false, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, pointwise_sum_cons]
      have e := bounded_parameter_comparison_1 h Mri_100.projection_eq_zero_of_galois parabolic_automorphism_and_mul_inv (ProjectiveKobayashiChain.bounded_parameter_set_at_zero Z) hfc
        (hout a List.mem_cons_self hc) pairing_neg_left
      simpa only [box_zero_eq_top, zero_box_add_1] using e

theorem vanishing_family_sum_estimate {ι κ : Type} [DecidableEq κ] {A B : κ → Type} (p : ι → w.A.M.F) (b : ι → κ)
    (h_loc_14164 : ∀ k, characteristic_locus → A k) (h_arg_3761 : ∀ k, characteristic_locus → B k) (hind : ∀ k, Indep (h_loc_14164 k) (h_arg_3761 k))
    (hm : ∀ i, (p i).mul_volume_ball_le_lintegral_of_circle_average = 0) (combine_arithmetic_bounds : ∀ k i, b i = k → bou_100 (h_loc_14164 k) (p i))
    (hout : ∀ k i, b i ≠ k → bou_100 (h_arg_3761 k) (p i)) :
    ∀ (K : List κ), K.Nodup → ∀ l : List ι, (∀ i ∈ l, b i ∈ K) →
      pointwise_sum_mem l p = pointwise_sum_mem K fun k => pointwise_sum_mem (l.filter fun i => decide (b i = k)) p := by
  intro K
  induction K with
  | nil =>
    intro _ l hl
    have : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun i hi => by simpa using hl i hi
    subst this
    rfl
  | cons k K ih =>
    intro hK l hl
    have h_le_8571 : k ∉ K := (List.nodup_cons.mp hK).1
    rw [bounded_parameter_sum l p (fun i => b i = k) (hind k) (fun i _ => hm i) (fun i _ hi => combine_arithmetic_bounds k i hi)
      (fun i _ hi => hout k i hi), pointwise_sum_cons]
    congr 1
    rw [ih (List.nodup_cons.mp hK).2 _ (fun i hi => by
      have h1 := List.mem_filter.mp hi
      have h2 := hl i h1.1
      have h3 : b i ≠ k := by simpa using h1.2
      simpa [h3] using h2)]
    unfold pointwise_sum_mem
    congr 1
    apply List.map_congr_left
    intro k' hk'
    have eva_108 : k' ≠ k := fun h => h_le_8571 (h ▸ hk')
    have hq : (List.filter (fun a => decide (b a = k') && !decide (b a = k)) l) =
        List.filter (fun i => decide (b i = k')) l := by
      apply List.filter_congr
      intro i _
      by_cases h : b i = k'
      · simp [h, eva_108]
      · simp [h]
    rw [List.filter_filter, hq]

theorem pointwise_sum_pair {ι : Type} [DecidableEq ι] {l : List ι} (hl : l.Nodup) {a c : ι} (hac : a ≠ c)
    (hmem : ∀ i, i ∈ l ↔ i = a ∨ i = c) (p : ι → w.A.M.F) : pointwise_sum_mem l p = p a ⊞₂ p c := by
  have hf : l.toFinset = {a, c} := by
    ext i
    simp [hmem]
  have hlen : l.length = 2 := by
    rw [← List.toFinset_card_of_nodup hl, hf, Finset.card_pair hac]
  obtain ⟨x, y, rfl⟩ := List.length_eq_two.mp hlen
  have hxy : x ≠ y := by simpa using hl
  have hx := (hmem x).mp (by simp)
  have hy := (hmem y).mp (by simp)
  rw [pointwise_sum_cons, pointwise_sum_cons, pointwise_sum_nil, box_zero_eq_top]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact binary_sum_comm _ _
  · exact absurd rfl hxy

theorem pointwise_sum_singleton {ι : Type} [DecidableEq ι] {l : List ι} (hl : l.Nodup) {a : ι} (hmem : ∀ i, i ∈ l ↔ i = a)
    (p : ι → w.A.M.F) : pointwise_sum_mem l p = p a := by
  have hf : l.toFinset = {a} := by
    ext i
    simp [hmem]
  have hlen : l.length = 1 := by
    rw [← List.toFinset_card_of_nodup hl, hf, Finset.card_singleton]
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hlen
  have hx := (hmem x).mp (by simp)
  subst hx
  rw [pointwise_sum_cons, pointwise_sum_nil, box_zero_eq_top]

theorem pointwise_sum_congr {ι : Type} (l : List ι) {p q : ι → w.A.M.F} (h : ∀ i ∈ l, p i = q i) : pointwise_sum_mem l p = pointwise_sum_mem l q := by
  unfold pointwise_sum_mem
  rw [List.map_congr_left h]

theorem bounded_list_of_coordinates {κ : Type} [Fintype κ] [DecidableEq κ] {Γ : κ → Type} [∀ k, Fintype (Γ k)]
    {X : characteristic_locus → ∀ k, Γ k} (hX : siegel_uniformization_1 X) (q : κ → w.A.M.F) (hm : ∀ k, (q k).mul_volume_ball_le_lintegral_of_circle_average = 0)
    (hf : ∀ k, bou_100 (fun o => X o k) (q k)) :
    ∀ l : List κ, l.Nodup → isi_100 (pointwise_sum_mem l q) ^ 2 = (l.map fun k => isi_100 (q k) ^ 2).sum := by
  intro l
  induction l with
  | nil => intro _; simp [pointwise_sum_nil, isi_100]
  | cons a l ih =>
    intro hl
    have dependent_of_height_axioms : a ∉ l := (List.nodup_cons.mp hl).1
    have hsplit : siegel_uniformization_1 (exi_114 (fun o => X o a) fun o (β : {β // β ≠ a}) => X o β) :=
      FiniteIndexData.uniformization_comp_1 (FiniteIndexData.uniform_fibers_of_equiv (Equiv.piSplitAt a Γ)) X hX
    have hind := siegel_uniformization_1.alg_100 hsplit
    have hfl : bou_100 (fun o (β : {β // β ≠ a}) => X o β) (pointwise_sum_mem l q) := by
      apply bounded_parameter_pointwise_sum
      intro k hk
      have hka : k ≠ a := fun h => dependent_of_height_axioms (h ▸ hk)
      refine bou_100.mono (hf k) ?_
      intro ω ω' h
      exact congrFun h ⟨k, hka⟩
    rw [pointwise_sum_cons, norm_sq_add hind (hm a) (hf a) hfl, ih (List.nodup_cons.mp hl).2, List.map_cons,
      List.sum_cons]

end ExtendedRiemannHypothesis_1.ModularBlockMeasures
