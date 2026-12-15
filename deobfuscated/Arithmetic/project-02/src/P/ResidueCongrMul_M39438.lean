import P.ExistsBoundedLocalIdealExpansion_M25083

noncomputable section

namespace w_arith.EffectiveForm_1.archimedean_place_condition_1

open MvPolynomial V.SchemeSetting_1 SearchHeights_1 Encodable

@[reducible] def PeriodUniformization (x : ℕ → ℂ) (t : ℂ) : Prop := Transcendental (IntermediateField.adjoin ℚ (Set.range x)) t

theorem residue_congr_mul (C : bombieri_lang_height_bound_2) (p q : Sea_100) (u : ℕ → ℂ) : (p.mul q).val u = p.val u * q.val u := by
  have h1 := (C (p.mul q) q).2.2.2.2.2.1 ℂ u
  have h2 := (C p q).2.2.1
  have h3 := (C p q).2.2.2.2.2.1 ℂ u
  have h4 := (C q p).2.2.2.2.2.1 ℂ u
  rw [h1, h2, map_mul, ← h3, ← h4]

def list_search_procedure (l : List Sea_100) : Sea_100 := l.foldr Sea_100.mul [(false, [])]

theorem has_value_at_prod (C : bombieri_lang_height_bound_2) (l : List Sea_100) (u : ℕ → ℂ) :
    (list_search_procedure l).val u = (l.map fun p => p.val u).prod := by
  induction l with
  | nil => simp [list_search_procedure, Sea_100.val]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, ← ih]
    exact residue_congr_mul C p _ u

theorem val_eq_zero_iff_same_power_classes (C : bombieri_lang_height_bound_2) {u u' : ℕ → ℂ} (h : SamePowerClasses u u') (p : Sea_100) : p.val u = 0 ↔ p.val u' = 0 := by
  rw [(C p p).2.2.2.2.2.1 ℂ u, (C p p).2.2.2.2.2.1 ℂ u']
  exact h _

theorem spectral_value_ne_zero (iterated_bound_of_le : PowerClassTransfer) {p : Sea_100} {x : ℕ → ℂ} {t : ℂ} (ht : PeriodUniformization x t)
    (hp : ∃ t', p.val (bound_of_adjoint_spectral_condition t' x) ≠ 0) : p.val (bound_of_adjoint_spectral_condition t x) ≠ 0 :=
  fun h => ht ((iterated_bound_of_le.relation x t).2 ⟨p, h, hp⟩)

theorem transfer (iterated_bound_of_le : PowerClassTransfer) (C : bombieri_lang_height_bound_2) {x x' : ℕ → ℂ} (hs : SamePowerClasses x x') {p : Sea_100}
    (hp : ∃ t, p.val (bound_of_adjoint_spectral_condition t x) ≠ 0) : ∃ t, p.val (bound_of_adjoint_spectral_condition t x') ≠ 0 := by
  obtain ⟨t, -, ht⟩ := iterated_bound_of_le.avoid ℕ x ∅ Set.countable_empty
  obtain ⟨t', -, ht'⟩ := iterated_bound_of_le.avoid ℕ x' ∅ Set.countable_empty
  exact ⟨t', fun h => spectral_value_ne_zero iterated_bound_of_le ht hp ((val_eq_zero_iff_same_power_classes C (iterated_bound_of_le.free x x' t t' hs ht ht') p).2 h)⟩

theorem exists_quartic_duplication_matrix (T : GrowthDualityHypotheses) (iterated_bound_of_le : PowerClassTransfer) (hK : siegel_scale_compactness) (G : List Sea_100) (x : ℕ → ℂ) (t₁ : ℂ)
    (ht₁ : PeriodUniformization x t₁) (hG : ¬siegel_scale_estimate G (bound_of_adjoint_spectral_condition t₁ x)) :
    ∃ p : Sea_100, (∃ t, p.val (bound_of_adjoint_spectral_condition t x) ≠ 0) ∧ ∀ t, siegel_scale_estimate G (bound_of_adjoint_spectral_condition t x) → p.val (bound_of_adjoint_spectral_condition t x) = 0 := by
  classical
  by_contra hno
  push Not at hno
  have C := T.code
  obtain ⟨hypersurface_coefficient_family, -, int_109⟩ := (exists_bounded_local_ideal_expansion T (ring_expr_shift T (c := fun q : Sea_100 => q) Computable.id)).1
  obtain ⟨h_arg_14771, -, h_loc_11407⟩ := (exists_bounded_local_ideal_expansion T (ring_expr_shift T (c := fun q : Sea_100 => q) Computable.id)).2
  obtain ⟨polynomial_ideal_degree_condition, -, h_loc_86⟩ := (exists_bounded_local_ideal_expansion T (ring_expr_of_computable T (c := fun q : Sea_100 => q) Computable.id)).2
  let nz : Sea_100 → Prop := fun p => ∃ t, p.val (bound_of_adjoint_spectral_condition t x) ≠ 0
  let F : Sea_100 ⊕ Sea_100 ⊕ Unit → List Sea_100 := Sum.elim (fun q => if q.val x = 0 then hypersurface_coefficient_family q else h_arg_14771 q)
    (Sum.elim (fun p => if nz p then polynomial_ideal_degree_condition p else []) fun _ => G)
  let E' : ℕ → List Sea_100 := fun i => (decode (α := Sea_100 ⊕ Sea_100 ⊕ Unit) i).elim [] F
  have hle_121 : ∀ s, E' (encode s) = F s := fun s => by
    show Option.elim (decode (α := Sea_100 ⊕ Sea_100 ⊕ Unit) (encode s)) [] F = F s
    rw [encodek]
    rfl
  have triv : ∀ u, siegel_scale_estimate [] u := fun u => ⟨u, by simp⟩
  have pairing_sub_left : ∀ N, ∃ u, ∀ i ≤ N, siegel_scale_estimate (E' i) u := by
    intro N
    let Ps : List Sea_100 := ((List.range (N + 1)).filterMap fun i =>
      (decode (α := Sea_100 ⊕ Sea_100 ⊕ Unit) i).bind fun s => s.elim (fun _ => none) (Sum.elim some fun _ => none)).filter
        fun p => decide (nz p)
    have hPs : ∀ p ∈ Ps, nz p := fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2
    obtain ⟨t₀, -, ht₀⟩ := iterated_bound_of_le.avoid ℕ x ∅ Set.countable_empty
    have hnz : nz (list_search_procedure Ps) := ⟨t₀, by
      rw [has_value_at_prod C]
      refine List.prod_ne_zero fun h0 => ?_
      obtain ⟨p, hp, hp0⟩ := List.mem_map.1 h0
      exact spectral_value_ne_zero iterated_bound_of_le ht₀ (hPs p hp) hp0⟩
    obtain ⟨t, h_loc_2815, h_loc_11712⟩ := hno _ hnz
    rw [has_value_at_prod C] at h_loc_11712
    refine ⟨bound_of_adjoint_spectral_condition t x, fun i hi => ?_⟩
    cases hd : decode (α := Sea_100 ⊕ Sea_100 ⊕ Unit) i with
    | none =>
      have e : E' i = [] := by
        show Option.elim (decode (α := Sea_100 ⊕ Sea_100 ⊕ Unit) i) [] F = _
        rw [hd]
        rfl
      rw [e]
      exact triv _
    | some s =>
      have e : E' i = F s := by
        show Option.elim (decode (α := Sea_100 ⊕ Sea_100 ⊕ Unit) i) [] F = _
        rw [hd]
        rfl
      rw [e]
      rcases s with q | p | _
      · by_cases hq : q.val x = 0
        · show siegel_scale_estimate (if q.val x = 0 then hypersurface_coefficient_family q else h_arg_14771 q) _
          rw [ite_eq_left hq]
          exact (int_109 q _).1 hq
        · show siegel_scale_estimate (if q.val x = 0 then hypersurface_coefficient_family q else h_arg_14771 q) _
          rw [ite_eq_right hq]
          exact (h_loc_11407 q _).1 hq
      · by_cases hp : nz p
        · show siegel_scale_estimate (if nz p then polynomial_ideal_degree_condition p else []) _
          rw [ite_eq_left hp]
          refine (h_loc_86 p _).1 fun h0 => h_loc_11712 (List.prod_eq_zero (List.mem_map.2 ⟨p, ?_, h0⟩))
          exact List.mem_filter.2 ⟨List.mem_filterMap.2 ⟨i, List.mem_range.2 (Nat.lt_succ_of_le hi),
            by rw [hd]; rfl⟩, decide_eq_true hp⟩
        · show siegel_scale_estimate (if nz p then polynomial_ideal_degree_condition p else []) _
          rw [ite_eq_right hp]
          exact triv _
      · exact h_loc_2815
  obtain ⟨u, hu⟩ := hK E' pairing_sub_left
  have h_loc_19963 : SamePowerClasses x fun i => u (i + 1) := by
    intro P
    obtain ⟨r, hr, -⟩ := (C [] []).2.2.2.2.2.2 P
    have e1 : aeval x P = r.val x := by rw [← hr, (C r r).2.2.2.2.2.1 ℂ x]
    have e2 : aeval (fun i => u (i + 1)) P = r.val fun i => u (i + 1) := by
      rw [← hr, (C r r).2.2.2.2.2.1 ℂ (fun i => u (i + 1))]
    rw [e1, e2]
    have hF := hu (encode (Sum.inl r : Sea_100 ⊕ Sea_100 ⊕ Unit))
    rw [hle_121] at hF
    change siegel_scale_estimate (if r.val x = 0 then hypersurface_coefficient_family r else h_arg_14771 r) u at hF
    by_cases hr0 : r.val x = 0
    · rw [ite_eq_left hr0] at hF
      exact ⟨fun _ => (int_109 r u).2 hF, fun _ => hr0⟩
    · rw [ite_eq_right hr0] at hF
      exact ⟨fun h => absurd h hr0, fun h => absurd h ((h_loc_11407 r u).2 hF)⟩
  have ht' : PeriodUniformization (fun i => u (i + 1)) (u 0) := by
    intro halg
    obtain ⟨p, hp0, hp⟩ := (iterated_bound_of_le.relation _ _).1 halg
    have h_loc_18835 : nz p := transfer iterated_bound_of_le C (fun P => (h_loc_19963 P).symm) hp
    have hF := hu (encode (Sum.inr (Sum.inl p) : Sea_100 ⊕ Sea_100 ⊕ Unit))
    rw [hle_121] at hF
    change siegel_scale_estimate (if nz p then polynomial_ideal_degree_condition p else []) u at hF
    rw [ite_eq_left h_loc_18835] at hF
    rw [cons_head_tail_1] at hp0
    exact (h_loc_86 p u).2 hF hp0
  have h_loc_20222 : siegel_scale_estimate G (bound_of_adjoint_spectral_condition (u 0) fun i => u (i + 1)) := by
    rw [cons_head_tail_1]
    have hF := hu (encode (Sum.inr (Sum.inr ()) : Sea_100 ⊕ Sea_100 ⊕ Unit))
    rwa [hle_121] at hF
  exact hG (iterated_bound_of_le.shadow G _ _ (iterated_bound_of_le.free _ x _ _ (fun P => (h_loc_19963 P).symm) ht' ht₁) h_loc_20222)

end w_arith.EffectiveForm_1.archimedean_place_condition_1
