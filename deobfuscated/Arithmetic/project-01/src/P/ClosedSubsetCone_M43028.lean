import Mathlib
import P.ExistsIntermediateFieldWithIndepGenera_M07519
set_option autoImplicit false

namespace SiegelGeometry.F

variable {A : Type} {X : Set A} {𝓕 : Set (A → ℂ)}

private lemma closed_subset_cone {W : Set A} (hW : Closed_1 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := hW
  exact fun τ hτ => hτ.1

private lemma closed_inter {Y Z : Set A} (hY : Closed_1 X 𝓕 Y) (int_109 : Closed_1 X 𝓕 Z) :
    Closed_1 X 𝓕 (Y ∩ Z) := by
  obtain ⟨T, hT, rfl⟩ := hY
  obtain ⟨U, hU, rfl⟩ := int_109
  refine ⟨T ∪ U, Set.union_subset hT hU, ?_⟩
  ext τ
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨⟨hX, hT⟩, -, hU⟩
    exact ⟨hX, fun f hf => hf.elim (hT f) (hU f)⟩
  · rintro ⟨hX, h⟩
    exact ⟨⟨hX, fun f hf => h f (Or.inl hf)⟩, hX, fun f hf => h f (Or.inr hf)⟩

private lemma closed_sunion_and_capture (hN : NoetherianHeightHypotheses X 𝓕) (𝒞 : Set (Set A))
    (h𝒞 : 𝒞.Finite) (hc : ∀ Y ∈ 𝒞, Closed_1 X 𝓕 Y) :
    Closed_1 X 𝓕 (⋃₀ 𝒞) ∧ ∀ W, matrix_domain_condition X 𝓕 W → W ⊆ ⋃₀ 𝒞 → ∃ Y ∈ 𝒞, W ⊆ Y := by
  obtain ⟨t, rfl⟩ := h𝒞.exists_finset_coe
  clear h𝒞
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using hN.empty, fun W hW hsub => ?_⟩
    obtain ⟨x, hx⟩ := hW.2.1
    simpa using hsub hx
  | insert a t ha ih =>
    simp only [Finset.coe_insert, Set.mem_insert_iff, forall_eq_or_imp] at hc ⊢
    obtain ⟨nonvanishing_on_closed_ball_of_frequently, hsub⟩ := ih hc.2
    rw [Set.sUnion_insert]
    refine ⟨hN.union _ _ hc.1 nonvanishing_on_closed_ball_of_frequently, fun W hW h_loc_15165 => ?_⟩
    rcases hW.2.2 _ _ hc.1 nonvanishing_on_closed_ball_of_frequently h_loc_15165 with h | h
    · exact ⟨a, Or.inl rfl, h⟩
    · obtain ⟨Y, hY, hWY⟩ := hsub W hW h
      exact ⟨Y, Or.inr hY, hWY⟩

private lemma exists_finite_domain_cover (hN : NoetherianHeightHypotheses X 𝓕) (W : Set A) (hW : Closed_1 X 𝓕 W) :
    ∃ 𝒟 : Set (Set A), 𝒟.Finite ∧ (∀ D ∈ 𝒟, matrix_domain_condition X 𝓕 D ∧ D ⊆ W) ∧ W = ⋃₀ 𝒟 := by
  by_contra eva_108
  obtain ⟨Y, ⟨h_exists_169, hY⟩, stable_subspace_of_commuting_span⟩ := hN.wf
    {Y | Closed_1 X 𝓕 Y ∧ ¬ ∃ 𝒟 : Set (Set A), 𝒟.Finite ∧ (∀ D ∈ 𝒟, matrix_domain_condition X 𝓕 D ∧ D ⊆ Y) ∧
      Y = ⋃₀ 𝒟} ⟨W, hW, eva_108⟩ (fun Y hY => hY.1)
  apply hY
  rcases Y.eq_empty_or_nonempty with rfl | h_ne_zero_726
  · exact ⟨∅, Set.finite_empty, by simp, by simp⟩
  by_cases hirr : ∀ Y₁ Y₂, Closed_1 X 𝓕 Y₁ → Closed_1 X 𝓕 Y₂ → Y ⊆ Y₁ ∪ Y₂ → Y ⊆ Y₁ ∨ Y ⊆ Y₂
  · refine ⟨{Y}, Set.finite_singleton Y, fun D hD => ?_, (Set.sUnion_singleton Y).symm⟩
    rw [Set.mem_singleton_iff.mp hD]
    exact ⟨⟨h_exists_169, h_ne_zero_726, hirr⟩, le_rfl⟩
  push Not at hirr
  obtain ⟨Y₁, Y₂, h₁, h₂, hsub, hn₁, hn₂⟩ := hirr
  have cover : ∀ Z, Closed_1 X 𝓕 Z → ¬ Y ⊆ Z → ∃ 𝒟 : Set (Set A), 𝒟.Finite ∧
      (∀ D ∈ 𝒟, matrix_domain_condition X 𝓕 D ∧ D ⊆ Y ∩ Z) ∧ Y ∩ Z = ⋃₀ 𝒟 := by
    intro Z int_109 h_loc_1991
    by_contra hno
    have hle := stable_subspace_of_commuting_span ⟨closed_inter h_exists_169 int_109, hno⟩ Set.inter_subset_left
    exact h_loc_1991 fun x hx => (hle hx).2
  obtain ⟨analytic_matrix_bounds, hf₁, h_le_6526, he₁⟩ := cover Y₁ h₁ hn₁
  obtain ⟨h_arg_43, hf₂, h_loc_679, he₂⟩ := cover Y₂ h₂ hn₂
  refine ⟨analytic_matrix_bounds ∪ h_arg_43, hf₁.union hf₂, ?_, ?_⟩
  · rintro D (hD | hD)
    · exact ⟨(h_le_6526 D hD).1, (h_le_6526 D hD).2.trans Set.inter_subset_left⟩
    · exact ⟨(h_loc_679 D hD).1, (h_loc_679 D hD).2.trans Set.inter_subset_left⟩
  · rw [Set.sUnion_union, ← he₁, ← he₂, ← Set.inter_union_distrib_left,
      Set.inter_eq_left.mpr hsub]

private lemma finite_maximal_domains_cover (hN : NoetherianHeightHypotheses X 𝓕) (W : Set A) (hW : Closed_1 X 𝓕 W) :
    {Y | Maximal (fun Y => matrix_domain_condition X 𝓕 Y ∧ Y ⊆ W) Y}.Finite ∧
      W = ⋃₀ {Y | Maximal (fun Y => matrix_domain_condition X 𝓕 Y ∧ Y ⊆ W) Y} := by
  obtain ⟨𝒟, hf, hD, he⟩ := exists_finite_domain_cover hN W hW
  have nonvanishing_on_closed_ball_of_frequently : ∀ D ∈ 𝒟, Closed_1 X 𝓕 D := fun D hD' => (hD D hD').1.1
  have key : ∀ M, Maximal (· ∈ 𝒟) M → Maximal (fun Y => matrix_domain_condition X 𝓕 Y ∧ Y ⊆ W) M := by
    intro M hM
    refine ⟨hD M hM.1, fun Y hY h_le_7617 => ?_⟩
    obtain ⟨D, hD', h_loc_5800⟩ := (closed_sunion_and_capture hN 𝒟 hf nonvanishing_on_closed_ball_of_frequently).2 Y hY.1
      (he ▸ hY.2)
    exact h_loc_5800.trans (hM.2 hD' (h_le_7617.trans h_loc_5800))
  refine ⟨hf.subset fun M hM => ?_, ?_⟩
  · obtain ⟨D, hD', h_loc_17268⟩ := (closed_sunion_and_capture hN 𝒟 hf nonvanishing_on_closed_ball_of_frequently).2 M hM.1.1
      (he ▸ hM.1.2)
    have h_loc_17611 : D ⊆ M := hM.2 (hD D hD') h_loc_17268
    exact (Set.Subset.antisymm h_loc_17268 h_loc_17611) ▸ hD'
  · refine Set.Subset.antisymm (fun x hx => ?_) (Set.sUnion_subset fun M hM => hM.1.2)
    rw [he] at hx
    obtain ⟨D, hD', hxD⟩ := hx
    obtain ⟨M, h_loc_17611, hM⟩ := hf.exists_le_maximal hD'
    exact ⟨M, key M hM, h_loc_17611 hxD⟩

private lemma interpolation_values_bdd_above (hN : NoetherianHeightHypotheses X 𝓕) (W : Set A) : BddAbove (exists_convex_interpolation_data X 𝓕 W) :=
by
  refine BddAbove.mono ?_ hN.bdd
  rintro _ ⟨c, hc, h_loc_17032⟩
  exact ⟨c, hc, fun i => ⟨(h_loc_17032 i).1, closed_subset_cone (h_loc_17032 i).1.1⟩⟩

private lemma dimension_mono (hN : NoetherianHeightHypotheses X 𝓕) {W W' : Set A} (h : W ⊆ W') : dim X 𝓕 W ≤ dim X 𝓕 W' :=
  csSup_le_csSup' (interpolation_values_bdd_above hN W') fun _ ⟨c, hc, h_loc_17032⟩ =>
    ⟨c, hc, fun i => ⟨(h_loc_17032 i).1, (h_loc_17032 i).2.trans h⟩⟩

private lemma dim_is_greatest (hN : NoetherianHeightHypotheses X 𝓕) {W : Set A} (hW : matrix_domain_condition X 𝓕 W) :
    IsGreatest (exists_convex_interpolation_data X 𝓕 W) (dim X 𝓕 W) := by
  have eva_108 : (exists_convex_interpolation_data X 𝓕 W).Nonempty :=
    ⟨0, fun _ => W, fun i j hij => absurd hij (by omega), fun _ => ⟨hW, le_rfl⟩⟩
  exact ⟨Nat.sSup_mem eva_108 (interpolation_values_bdd_above hN W), fun _ hm => le_csSup (interpolation_values_bdd_above hN W) hm⟩

private lemma succ_mem_of_domain_ssubset {W W' : Set A} {n : ℕ} (hn : n ∈ exists_convex_interpolation_data X 𝓕 W)
    (hW' : matrix_domain_condition X 𝓕 W') (h : W ⊂ W') : n + 1 ∈ exists_convex_interpolation_data X 𝓕 W' := by
  obtain ⟨c, hc, h_loc_17032⟩ := hn
  let c' : Fin (n + 2) → Set A := Fin.snoc (α := fun _ => Set A) c W'
  refine ⟨c', fun i j hij => ?_, fun i => ?_⟩
  · induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (lt_irrefl _)
      | cast k => simpa [c'] using Set.ssubset_of_subset_of_ssubset (h_loc_17032 k).2 h
    | cast k =>
      induction i using Fin.lastCases with
      | last => exact absurd hij (not_lt.mpr (Fin.le_last _))
      | cast l => simpa [c'] using hc (Fin.castSucc_lt_castSucc_iff.mp hij)
  · induction i using Fin.lastCases with
    | last => simpa [c'] using hW'
    | cast k => simpa [c'] using ⟨(h_loc_17032 k).1, (h_loc_17032 k).2.trans h.subset⟩

private lemma dim_lt_of_domain_ssubset (hN : NoetherianHeightHypotheses X 𝓕) {W W' : Set A} (hW : matrix_domain_condition X 𝓕 W)
    (hW' : matrix_domain_condition X 𝓕 W') (h : W ⊂ W') : dim X 𝓕 W < dim X 𝓕 W' :=
  Nat.lt_of_succ_le
    (le_csSup (interpolation_values_bdd_above hN W') (succ_mem_of_domain_ssubset (dim_is_greatest hN hW).1 hW' h))

theorem exists_symplectic_action_with_shift_holds : exists_symplectic_action_with_shift := by
  intro A X 𝓕 hN
  exact ⟨fun _ _ => closed_inter, finite_maximal_domains_cover hN,
    closed_sunion_and_capture hN, fun _ _ => dimension_mono hN,
    fun _ hW => ⟨dim_is_greatest hN hW, fun _ hW' => dim_lt_of_domain_ssubset hN hW hW'⟩⟩

end SiegelGeometry.F
