import P.ModelLiftingPrinciples_M96740

open Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace

variable {d : ℕ}

private noncomputable def selected_root_indices (R : OrderedRootData d) (a : ℝ) (b : Isn_100 d) : Finset (Fin d) :=
  {i | (R.y b i).re < a}

private lemma mem_of_lt_mem_initial_segment (R : OrderedRootData d) (a : ℝ) (b : Isn_100 d) {p q : Fin d}
    (hp : p ∈ selected_root_indices R a b) (hqp : q < p) : q ∈ selected_root_indices R a b := by
  simp only [selected_root_indices, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  have h := (Prod.Lex.lt_iff' (α := ℝ) (β := ℝ)).1 (R.sorted b hqp)
  exact lt_of_le_of_lt h.1 hp

private lemma initial_segments_eq_of_card_eq {S T : Finset (Fin d)}
    (hS : ∀ p ∈ S, ∀ q, q < p → q ∈ S) (hT : ∀ p ∈ T, ∀ q, q < p → q ∈ T)
    (hc : S.card = T.card) : S = T := by
  have h_le_3987 : S ⊆ T ∨ T ⊆ S := by
    by_contra h
    simp only [not_or, Finset.not_subset] at h
    obtain ⟨⟨s, hsS, h_loc_23778⟩, ⟨t, htT, htS⟩⟩ := h
    rcases lt_trichotomy s t with hst | rfl | polynomial_criterion_of_level_bounds
    · exact h_loc_23778 (hT t htT s hst)
    · exact h_loc_23778 htT
    · exact htS (hS s hsS t polynomial_criterion_of_level_bounds)
  rcases h_le_3987 with h | h
  · exact Finset.eq_of_subset_of_card_le h hc.ge
  · exact (Finset.eq_of_subset_of_card_le h hc.le).symm

private lemma eventually_map_eq (R : OrderedRootData d) (x : ℝ → Isn_100 d) (a : ℝ)
    (hx : Continuous x) (ha : ∀ θ i, (R.y (x θ) i).re ≠ a) (θ : ℝ) :
    ∀ᶠ θ' in 𝓝 θ, (selected_root_indices R a (x θ)).map (R.π (x θ) (x θ')).toEmbedding =
      selected_root_indices R a (x θ') := by
  have hi : ∀ i, ∀ᶠ θ' in 𝓝 θ,
      ((R.y (x θ) i).re < a ↔ (R.y (x θ') (R.π (x θ) (x θ') i)).re < a) := by
    intro i
    have ht : Tendsto (fun θ' => (R.y (x θ') (R.π (x θ) (x θ') i)).re) (𝓝 θ)
        (𝓝 (R.y (x θ) i).re) :=
      (Complex.continuous_re.tendsto _).comp ((R.mab_100 (x θ) i).comp (hx.tendsto θ))
    rcases (ha θ i).lt_or_gt with h | h
    · filter_upwards [ht.eventually_lt_const h] with θ' h'
      exact iff_of_true h h'
    · filter_upwards [ht.eventually_const_lt h] with θ' h'
      exact iff_of_false (not_lt.2 h.le) (not_lt.2 h'.le)
  filter_upwards [Filter.eventually_all.2 hi] with θ' h
  ext j
  rw [Finset.mem_map_equiv]
  simp only [selected_root_indices, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [h, Equiv.apply_symm_apply]

private lemma index_set_eq_at_zero (R : OrderedRootData d) (x : ℝ → Isn_100 d) (a : ℝ)
    (hx : Continuous x) (ha : ∀ θ i, (R.y (x θ) i).re ≠ a) (θ : ℝ) :
    selected_root_indices R a (x θ) = selected_root_indices R a (x 0) := by
  have hlc : IsLocallyConstant fun θ => selected_root_indices R a (x θ) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro θ
    filter_upwards [eventually_map_eq R x a hx ha θ] with θ' h
    refine initial_segments_eq_of_card_eq (fun p hp q hq => mem_of_lt_mem_initial_segment R a _ hp hq)
      (fun p hp q hq => mem_of_lt_mem_initial_segment R a _ hp hq) ?_
    rw [← h, Finset.card_map]
  exact hlc.apply_eq_of_preconnectedSpace θ 0

private lemma path_action_fixed (R : OrderedRootData d) (x : ℝ → Isn_100 d) (f : ℝ → MulAut (Order.DirectionalValuationData d))
    (c : Order.DirectionalValuationData d) (hf : kernel_compatibility R.K x f) (h0 : f 0 = 1)
    (hK : ∀ θ, ∀ᶠ θ' in 𝓝 θ, R.K (x θ) (x θ') c = c) (θ : ℝ) : f θ c = c := by
  have hlc : IsLocallyConstant fun θ => (f θ c = c) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro θ
    filter_upwards [hf θ, hK θ] with θ' h1 h2
    rw [h1, MulAut.mul_apply]
    exact propext ⟨fun h => (R.K _ _).injective (h.trans h2.symm), fun h => by rw [h, h2]⟩
  have := hlc.apply_eq_of_preconnectedSpace θ 0
  rw [this, h0]
  rfl

theorem indexed_coordinate_data : IndexedCoordinateData := by
  intro d R x a g hx ha hg
  obtain ⟨f, hf, h0, h2π⟩ := hg
  subst h2π
  refine ⟨path_action_fixed R x f _ hf h0 (fun θ => Filter.Eventually.of_forall fun θ' => ?_) _,
    path_action_fixed R x f _ hf h0 (fun θ => ?_) _⟩
  · rw [R.low _ _ Finset.univ (fun p _ q hq => absurd (Finset.mem_univ q) hq),
      Finset.map_univ_equiv]
  · filter_upwards [eventually_map_eq R x a hx ha θ] with θ' h
    have hθ := index_set_eq_at_zero R x a hx ha θ
    have h_loc_10794 := index_set_eq_at_zero R x a hx ha θ'
    have e : ({i | (R.y (x 0) i).re < a} : Finset (Fin d)) = selected_root_indices R a (x θ) := hθ.symm
    rw [e, R.low _ _ _ (fun p hp q hq hqp => absurd (mem_of_lt_mem_initial_segment R a _ hp hqp) hq), h,
      h_loc_10794, hθ]

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace
