import P.Curves_M28213

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition
open BoxMeasureSpace

private lemma interval_index_mono {a : ℕ → ℝ} (ha : StrictMono a) {x x' : ℝ} {c c' : ℕ} (hx : x ∈ Ioo (a c) (a (c + 1)))
    (hx' : x' ∈ Ioo (a c') (a (c' + 1))) (h : x ≤ x') : c ≤ c' := by
  by_contra hc
  have : a (c' + 1) ≤ a c := ha.monotone (by omega)
  linarith [hx.1, hx'.2]

private lemma eq_of_mem_consecutive_intervals {a : ℕ → ℝ} (ha : StrictMono a) {x : ℝ} {c c' : ℕ} (hx : x ∈ Ioo (a c) (a (c + 1)))
    (hx' : x ∈ Ioo (a c') (a (c' + 1))) : c = c' :=
  le_antisymm (interval_index_mono ha hx hx' le_rfl) (interval_index_mono ha hx' hx le_rfl)

private lemma tendsto_matrix_family_estimate {D L : ℕ} {a : ℕ → ℝ} (ha : StrictMono a) (y : Fin D → ℂ)
    (hy : Monotone fun p => (y p).re) (h : ∀ p, ∃ t < L, (y p).re ∈ Ioo (a t) (a (t + 1))) :
    ∃ col, colored_interpolation_condition y L a col := by
  choose col hcol hmem using h
  exact ⟨col, fun p q hpq => interval_index_mono ha (hmem p) (hmem q) (hy hpq), fun p => ⟨hcol p, hmem p⟩⟩

private lemma column_eq_of_mem_open_intervals {D : ℕ} {a : ℕ → ℝ} (ha : StrictMono a) {y : Fin D → ℂ} {col col' : Fin D → ℕ}
    (h : ∀ p, (y p).re ∈ Ioo (a (col p)) (a (col p + 1))) (h' : ∀ p, (y p).re ∈ Ioo (a (col' p)) (a (col' p + 1))) :
    col = col' :=
  funext fun p => eq_of_mem_consecutive_intervals ha (h p) (h' p)

private lemma monotone_real_coordinate {D : ℕ} (R : OrderedRootData D) (b : Isn_100 D) : Monotone fun p => (R.y b p).re := by
  intro p q hpq
  rcases hpq.lt_or_eq with h | h
  · have := R.sorted b h
    rcases Prod.Lex.lt_iff.1 this with h₁ | ⟨h₁, -⟩
    · exact h₁.le
    · exact h₁.le
  · rw [h]

theorem integer_filter_condition : coordinate_bound_condition_1 := by
  intro exists_bounded_integral_vectors k d n Q u₀ L a β h_loc_11894
  obtain ⟨h_arg_2798, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := h_loc_11894
  obtain ⟨ha, hβ, -⟩ := id h_arg_2798
  choose tm htm h_mem_307 using exists_ad_nilpotent_eigenvector_of_row_pairings
  obtain ⟨-, O₁, h_loc_11790, h_loc_18314⟩ := exists_bounded_integral_vectors.polynomial_finset_spec k d Q.toNormalLevelSubgroup u₀.1 L a β h_arg_2798
  set O₂ : Set (analytic_family_type k (d + 2) n) := ⋂ i, (fun w : analytic_family_type k (d + 2) n => (w.2 i).1.re) ⁻¹'
    Ioo (a (tm i)) (a (tm i + 1))
  have h_loc_14502 : IsOpen O₂ := isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (by fun_prop)
  have h_mem_1062 : u₀ ∈ O₂ := mem_iInter.2 fun i => by
    rw [mem_preimage, h_mem_307 i]; exact hβ _ (htm i)
  refine ⟨Prod.fst ⁻¹' O₁ ∩ O₂, inter_mem (continuous_fst.continuousAt.preimage_mem_nhds h_loc_11790)
    (h_loc_14502.mem_nhds h_mem_1062), fun u hu => ?_⟩
  obtain ⟨h_arg_13898, ⟨-, h_arg_7128⟩, hc₀⟩ := h_loc_18314 u.has_100 hu.1
  have h_mem_44 : ∀ i, (Q.R'.y (Q.all u) (Q.m u i)).re ∈ Ioo (a (tm i)) (a (tm i + 1)) := fun i => by
    rw [(Q.point u i).1]; exact mem_iInter.1 hu.2 i
  refine ⟨tendsto_matrix_family_estimate ha _ (monotone_real_coordinate _ _) fun p => ?_, fun col ⟨hmono, hcol⟩ => ?_⟩
  · by_cases hp : p ∈ range (Q.j u)
    · obtain ⟨i, rfl⟩ := hp
      refine ⟨h_arg_13898 i, (h_arg_7128 i).1, ?_⟩
      rw [Q.branch]; exact (h_arg_7128 i).2
    · obtain ⟨i, rfl⟩ := (Q.cover u p).1 hp
      exact ⟨tm i, htm i, h_mem_44 i⟩
  have hj : prime_window_condition_2 Q.R u.has_100 L a (col ∘ Q.j u) :=
    ⟨hmono.comp (Q.j u).monotone, fun i => ⟨(hcol _).1, by
      have := (hcol (Q.j u i)).2; rwa [Q.branch] at this⟩⟩
  have heq : col ∘ Q.j u = h_arg_13898 := column_eq_of_mem_open_intervals ha (fun i => hj.2 i |>.2) fun i => (h_arg_7128 i).2
  refine ⟨hj, fun i => ?_, fun t ht => ?_⟩
  · rw [eq_of_mem_consecutive_intervals ha (hcol _).2 (h_mem_44 i)]; exact (h_mem_307 i).symm
  · have := (hc₀ t ht).2.2
    rw [this]
    simp only [← heq, Function.comp_apply]

end w_arith.PolynomialLinearAlgebra_1.valuation_operator_compatibility.endpoint_order_condition
