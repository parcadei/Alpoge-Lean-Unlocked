import P.LiftCompatibilityOfIntertwining_M34988

noncomputable section
namespace w_arith.distance_configuration_condition
open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.LevelSeven_1

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D E : Derivation K F F} {u θ η : Fin 4 → F}
  {B : Set F} {T : (F → F) → (F → F) → Set F} {C : RootedValuationFamily D B T} {m : Fin 4} {w v : Valuation F Γ}
def AffineRelationSystem (u : Fin 4 → F) (m : Fin 4) (w : Valuation F Γ) : Prop := ∀ i, i ≠ m → w (u i) = n746359 w u
def WeightedIrreducibilityBounds (u : Fin 4 → F) (m : Fin 4) (w : Valuation F Γ) : Prop := w (u m) < n746359 w u
def PeriodIsogenyData (u : Fin 4 → F) (w : Valuation F Γ) : Prop := ∀ i, w (u i) = n746359 w u
theorem valuation_le_coordinate_bound (w : Valuation F Γ) (u : Fin 4 → F) (i : Fin 4) : w (u i) ≤ n746359 w u :=
  Finset.le_sup (f := fun i => w (u i)) (Finset.mem_univ i)
theorem isogeny_or_irreducibility (w : Valuation F Γ) (u : Fin 4 → F) : PeriodIsogenyData u w ∨ ∃ m, WeightedIrreducibilityBounds u m w :=
  (Classical.em _).symm.imp (fun h i => le_antisymm (valuation_le_coordinate_bound w u i) (le_of_not_gt fun z => h ⟨i, z⟩)) id
theorem PeriodIsogenyData.projective_chart_valuation_estimate (h : PeriodIsogenyData u w) (m : Fin 4) : AffineRelationSystem u m w := fun i _ => h i
theorem valuation_pos_of_ne_zero (w : Valuation F Γ) {x : F} (h : x ≠ 0) : 0 < w x := zero_lt_iff.2 (w.ne_zero_iff.2 h)
theorem permuted_index_ne_base {i : Fin 4} (h : i ≠ 0) : derivation_bound_of_galois m id i ≠ m := fun z => derivation_coordinates_pairwise_distinct m i 0 h (z.trans (identity_index_at_zero m).symm)
theorem AffineRelationSystem.bilinear_mem_span_of_mem_span (h : AffineRelationSystem u m w) (i : Fin 4) : w (bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) i) = w (u (derivation_bound_of_galois m id i)) / n746359 w u := by
  rw [distance_configuration_condition.bilinear_mem_span_of_mem_span, map_div₀, Valuation.map_neg, reindex_apply_2 u m i, reindex_apply_2 u m 3, h _ (permuted_index_ne_base (i := 3) (by decide))]
theorem valuation_max_pos_of_generic (hu : ∀ i, u i ≠ 0) (w : Valuation F Γ) : 0 < n746359 w u := (valuation_pos_of_ne_zero w (hu 0)).trans_le (valuation_le_coordinate_bound w u 0)
theorem AffineRelationSystem.pow_ratio_bounds_of_mul_eq (h : AffineRelationSystem u m w) (hu : ∀ i, u i ≠ 0) {i : Fin 4} (hi : i ≠ 0) : w (distance_configuration_condition.bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) i) = 1 := by
  rw [h.bilinear_mem_span_of_mem_span, h _ (permuted_index_ne_base hi), div_self (valuation_max_pos_of_generic hu w).ne']
theorem AffineRelationSystem.symmetric_shear_conjugation (h : AffineRelationSystem u m w) (hu : ∀ i, u i ≠ 0) :
    w (distance_configuration_condition.bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0) ≤ 1 ∧ (w (distance_configuration_condition.bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0) < 1 ↔ WeightedIrreducibilityBounds u m w) := by
  rw [h.bilinear_mem_span_of_mem_span, identity_index_at_zero, div_le_one₀ (valuation_max_pos_of_generic hu w), div_lt_one₀ (valuation_max_pos_of_generic hu w)]
  exact ⟨valuation_le_coordinate_bound _ _ _, Iff.rfl⟩
theorem PeriodIsogenyData.symmetric_shear_conjugation (h : PeriodIsogenyData u w) (hu : ∀ i, u i ≠ 0) (m : Fin 4) : w (bilinear_mem_span_of_mem_span (derivation_bound_of_galois m u) 0) = 1 :=
  le_antisymm ((h.projective_chart_valuation_estimate m).symmetric_shear_conjugation hu).1 (le_of_not_gt fun z => (((h.projective_chart_valuation_estimate m).symmetric_shear_conjugation hu).2.1 z).ne (h m))
theorem linear_action_coordinate_identity (m i j : Fin 4) : zero_free_polydisc_iff_ring_bifiltration E (derivation_bound_of_galois m u) (derivation_bound_of_galois m θ) i j = zero_free_polydisc_iff_ring_bifiltration E u θ (derivation_bound_of_galois m id i) (derivation_bound_of_galois m id j) := by
  rw [zero_free_polydisc_iff_ring_bifiltration, zero_free_polydisc_iff_ring_bifiltration, mul_vec_mem_valuation_ring, mul_vec_mem_valuation_ring, reindex_apply_2 u m i, reindex_apply_2 u m j, reindex_apply_2 θ m i, reindex_apply_2 θ m j]
theorem differential_dehomogenization (S : DirectionalValuationData 2 K F D) (d : S.Dir) {i : Fin 4} (h : S.w d (u i) = n746359 (S.w d) u) : S.wei_121 (u i) = n746359 S.wei_121 u :=
  valuation_max_four_eq.2 fun j => DirectionalValuationData.weight_gap_mono S d (valuation_max_four_eq.1 h j)
theorem AffineRelationSystem.up {S : DirectionalValuationData 2 K F D} {d : S.Dir} (h : AffineRelationSystem u m (S.w d)) : AffineRelationSystem u m S.wei_121 := fun i hi => differential_dehomogenization S d (h i hi)
theorem WeightedIrreducibilityBounds.exi_145 {S : DirectionalValuationData 2 K F D} (h : WeightedIrreducibilityBounds u m S.wei_121) (d : S.Dir) : WeightedIrreducibilityBounds u m (S.w d) :=
  (valuation_le_coordinate_bound _ _ _).lt_of_ne fun z => h.ne (differential_dehomogenization S d z)
theorem weight_lt_of_forall_direction_lt (S : DirectionalValuationData 2 K F D) (d : S.Dir) {g : F} {Y : Γ} (hY : sum_109 Y = 0) (h : ∀ d, S.w d g < Y) : S.wei_121 g < Y :=
  (mem_102 S d hY (h d).le).lt_of_ne fun z => by
    have n : g ≠ 0 := fun c => by simpa [c, ← z] using h d
    refine (h d).ne ((power_series_map_of_derivations S d (generic_relations_of_coeff_bounds S d fun c => ?_)).trans z)
    have := (h c).le
    rw [← z, weight_le_of_valuation_le (by simpa) (by simpa), S.size, S.sum_compl_eq_zero_1] at this
    exact (this.resolve_left (lt_irrefl _)).2
theorem sta_101 {f : F} {Y : Γ} (h : Y < w f) : w (f - f) < w f := by rw [sub_self, map_zero]; exact zero_le'.trans_lt h
theorem maximizer_of_ratio_comparison (hu : ∀ i, u i ≠ 0) (h : ∀ i j, w (u i / u j) ≤ 1 → v (u i / u j) ≤ 1) {j : Fin 4}
    (hj : w (u j) = n746359 w u) : v (u j) = n746359 v u := valuation_max_four_eq.2 fun i => by
  have := h i j (by rw [map_div₀, div_le_one₀ (valuation_pos_of_ne_zero w (hu j))]; exact valuation_max_four_eq.1 hj i)
  rwa [map_div₀, div_le_one₀ (valuation_pos_of_ne_zero v (hu j))] at this

variable (C u) in
structure UnitRatioConditions : Prop where
  ne : ∀ i, u i ≠ 0
  definable_coordinate_bounds : ∀ e i j, u i / u j ∈ IsTerm C e
  not_countable_image_ball : ∀ e m, WeightedIrreducibilityBounds u m (W C e) → AffineRelationSystem u m (W C e)
  mv : ∃ e : DualDerivationBasis C, TranslatedFrame u (C.S e.1)
namespace UnitRatioConditions
variable (h : UnitRatioConditions u C)
include h
theorem differentiable_on_fderiv_apply (x : C.V) : Nonempty (C.S x).Dir :=
  have ⟨e, _⟩ := h.mv
  C.eventually_transfer_to_alg_closed_fields (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨e.2⟩ x
theorem bounded_doubled_coordinates {x : C.V} (a : TranslatedFrame u (C.S x)) : PeriodIsogenyData u (C.S x).wei_121 := (isogeny_or_irreducibility _ _).resolve_right fun ⟨m, b⟩ =>
  not_translated_of_uniform_max h.ne _ (fun d => h.not_countable_image_ball ⟨x, d⟩ m (b.exi_145 d) _ (permuted_index_ne_base (i := 1) (by decide))) a
theorem top {e e' : DualDerivationBasis C} (he : C.Edge e e') {i : Fin 4} (a : W C e (u i) = n746359 (W C e) u) :
    W C e' (u i) = n746359 (W C e') u := valuation_max_four_eq.2 fun j => (directional_le_iff_of_ratio_mem C he (h.ne i) (h.definable_coordinate_bounds e j i)).1 (valuation_max_four_eq.1 a j)
theorem weighted_irreducibility_bounds_1 {x : C.V} (nb : ¬ TranslatedFrame u (C.S x)) {d : (C.S x).Dir} (a : WeightedIrreducibilityBounds u m ((C.S x).w d)) : WeightedIrreducibilityBounds u m (C.S x).wei_121 :=
  (valuation_le_coordinate_bound _ _ _).lt_of_ne fun z => a.ne (directional_max_of_base_max h.ne _ nb z d)
theorem translated_boundary_closed_flags (m : Fin 4) : BoundaryClosedFlags C (fun x => TranslatedFrame u (C.S x)) fun e => WeightedIrreducibilityBounds u m (W C e) :=
  ⟨fun _ _ he a => (valuation_le_coordinate_bound _ _ _).lt_of_ne fun z => a.ne (h.top (C.symm _ _ he) z),
    fun _ nb _ d' a => (h.weighted_irreducibility_bounds_1 nb a).exi_145 d', h.mv⟩
theorem translated_frame_opposed_flags : BoundaryClosedFlags C (fun x => TranslatedFrame u (C.S x)) fun e => PeriodIsogenyData u (W C e) :=
  ⟨fun _ _ he a i => h.top he (a i), fun _ nb d d' a i => directional_max_of_base_max h.ne _ nb (differential_dehomogenization _ d (a i)) d', h.mv⟩
theorem paired_splitting_comparison {e : DualDerivationBasis C} {m' : Fin 4} (a : WeightedIrreducibilityBounds u m (W C e)) (b : WeightedIrreducibilityBounds u m' (W C e)) : m' = m :=
  by_contra fun z => b.ne (h.not_countable_image_ball e m a m' z)
omit h in
theorem weighted_irreducibility_cases {x : C.V} (a : AffineRelationSystem u m (C.S x).wei_121) : PeriodIsogenyData u (C.S x).wei_121 ∨ WeightedIrreducibilityBounds u m (C.S x).wei_121 :=
  (isogeny_or_irreducibility _ _).imp_right fun ⟨k, b⟩ => (by_contra fun z => b.ne (a k z) : k = m) ▸ b
theorem local_sq_error_cutoff_estimate (f : Fin 4 → F) (g : F) {Y : Γ} (pol_105 : Y ≠ 0) (hY : sum_109 Y = 0) (hT : ∀ e m, f m ∈ IsTerm C e ∧ g ∈ IsTerm C e)
    (hC : ∀ x m, PeriodIsogenyData u (C.S x).wei_121 → Y < (C.S x).wei_121 (f m) ∨ Y < (C.S x).wei_121 g → (C.S x).wei_121 (f m - g) < (C.S x).wei_121 g)
    (hS : ∀ e m, WeightedIrreducibilityBounds u m (W C e) → (∃ e', C.Edge e e') ∨ 0 ≤ sum_109 (W C e (f m)))
    (hU : ∀ e, PeriodIsogenyData u (W C e) → (∃ e', C.Edge e e') ∨ 0 ≤ sum_109 (W C e g)) :
    ((∀ e m, WeightedIrreducibilityBounds u m (W C e) → W C e (f m) ≤ Y) ∧ ∀ x m, AffineRelationSystem u m (C.S x).wei_121 → (C.S x).wei_121 (f m) ≤ Y) ∨
      ∀ e m, WeightedIrreducibilityBounds u m (W C e) → f m ≠ 0 ∧ sum_109 (W C e (f m)) = 0 := by
  obtain ⟨p, p1, p2⟩ : ∃ p : DualDerivationBasis C → F, (∀ e m, WeightedIrreducibilityBounds u m (W C e) → p e = f m) ∧ ∀ e, PeriodIsogenyData u (W C e) → p e = g :=
    ⟨fun e => if a : ∃ m, WeightedIrreducibilityBounds u m (W C e) then f a.choose else g,
      fun e m a => (dif_pos ⟨m, a⟩).trans (congrArg f (h.paired_splitting_comparison a (Exists.choose_spec (⟨m, a⟩ : ∃ m, WeightedIrreducibilityBounds u m (W C e))))),
      fun e a => dif_neg fun ⟨m, b⟩ => b.ne (a m)⟩
  have key : ∀ e : DualDerivationBasis C, PeriodIsogenyData u (C.S e.1).wei_121 → Y < (C.S e.1).wei_121 (p e) ∨ Y < (C.S e.1).wei_121 g →
      (C.S e.1).wei_121 (p e - g) < (C.S e.1).wei_121 g := fun e a b => by
    rcases isogeny_or_irreducibility (W C e) u with c | ⟨m, c⟩
    · rw [p2 e c] at b ⊢; exact sta_101 (b.elim id id)
    · rw [p1 e m c] at b ⊢; exact hC _ m a b
  refine (dual_basis_valuation_bound C p pol_105 hY (fun e => Or.inr ?_) (fun e e' he => ?_) (fun x d d' a => ?_) fun e => ?_).imp
    (fun a => ⟨fun e m b => p1 e m b ▸ a e, fun x m b => ?_⟩) fun a e m b => ?_
  · rcases isogeny_or_irreducibility (W C e) u with c | ⟨m, c⟩
    exacts [(p2 e c).symm ▸ (hT e 0).2, (p1 e m c).symm ▸ (hT e m).1]
  · rcases isogeny_or_irreducibility (W C e) u with c | ⟨m, c⟩
    exacts [(p2 e' (h.translated_frame_opposed_flags.edge _ _ he c)).trans (p2 e c).symm, (p1 e' m ((h.translated_boundary_closed_flags m).edge _ _ he c)).trans (p1 e m c).symm]
  · rcases isogeny_or_irreducibility (C.S x).wei_121 u with c | ⟨m, c⟩
    · have shifted_commutator_sandwich_eq_zero := key ⟨x, d⟩ c (Or.inl a)
      have mul_106 := (C.S x).wei_121.map_eq_of_sub_lt shifted_commutator_sandwich_eq_zero
      have := (C.S x).wei_121.map_sub_lt (key ⟨x, d'⟩ c (Or.inr (a.trans_eq mul_106))) shifted_commutator_sandwich_eq_zero
      rwa [sub_sub_sub_cancel_right, ← mul_106] at this
    · rw [p1 ⟨x, d'⟩ m (c.exi_145 d'), ← p1 ⟨x, d⟩ m (c.exi_145 d)]; exact sta_101 a
  · rcases isogeny_or_irreducibility (W C e) u with c | ⟨m, c⟩
    exacts [(p2 e c).symm ▸ hU e c, (p1 e m c).symm ▸ hS e m c]
  · obtain ⟨d⟩ := h.differentiable_on_fderiv_apply x
    have com_109 := mem_102 _ d hY (a ⟨x, d⟩)
    rcases weighted_irreducibility_cases b with c | c
    · refine le_of_not_gt fun z => ?_
      have shifted_commutator_sandwich_eq_zero := z.trans_eq ((C.S x).wei_121.map_eq_of_sub_lt (hC x m c (Or.inl z)))
      exact com_109.not_gt (shifted_commutator_sandwich_eq_zero.trans_eq ((C.S x).wei_121.map_eq_of_sub_lt (key ⟨x, d⟩ c (Or.inr shifted_commutator_sandwich_eq_zero))).symm)
    · exact p1 ⟨x, d⟩ m (c.exi_145 d) ▸ com_109
  · rw [← p1 e m b]
    exact ⟨fun z => by simpa [z] using (a e).1, (a e).2⟩
end UnitRatioConditions

end w_arith.distance_configuration_condition
