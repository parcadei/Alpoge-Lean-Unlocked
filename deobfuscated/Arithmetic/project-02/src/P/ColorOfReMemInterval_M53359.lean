import P.ModelLiftingPrinciples_M96740

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.PolynomialSupport_5
open _root_.w_arith.PolynomialLinearAlgebra_1.Order _root_.w_arith.PolynomialLinearAlgebra_1.FiniteGroupBounds Complex

variable {k d : ℕ}

private theorem color_of_re_mem_interval (Q : NormalLevelSubgroup k (d + 2)) (w : Num_100 k (d + 2)) (L : ℕ) (a : ℕ → ℝ)
    (col : Fin (d + 2) → ℕ) (t : ℕ) (ha : StrictMono a) (hcol : prime_window_condition_2 Q.R w L a col) (i : Fin (d + 2))
    (hi : (Q.R.y w.exists_integral_polynomial_simple_root i).re ∈ Ioo (a t) (a (t + 1))) : col i = t := by
  obtain ⟨h₁, h₂⟩ := (hcol.2 i).2
  rcases lt_trichotomy (col i) t with hlt | heq | hgt
  · have : a (col i + 1) ≤ a t := ha.monotone (by omega)
    linarith [hi.1]
  · exact heq
  · have : a (t + 1) ≤ a (col i) := ha.monotone (by omega)
    linarith [hi.2]

theorem ordered_column_relation (group_bound_data : CarryLiftHypotheses) (continuous_polynomial_law : exists_locally_constant_label_extension) (Q : NormalLevelSubgroup k (d + 2))
    (w : Num_100 k (d + 2)) (L : ℕ) (a : ℕ → ℝ) (col : Fin (d + 2) → ℕ) (t : ℕ) (h' : ℝ) (ha : StrictMono a)
    (hcol : prime_window_condition_2 Q.R w L a col)
    (h_mem_439 : ∀ v, ∀ g ∈ fg_adjoin_and_is_transcendence_basis {i | col i = t}, ∃ n : ℕ,
      paired_branch_step (Q.ε w) v g = paired_branch_step (Q.ε w) v (card_le_of_derivative_lower_bound {i | col i = t} ^ n))
    (hat : Q.R.at w {T | T.re ∈ Ioo (a t) (a (t + 1)) ∧ T.im < h'} = {i | col i = t})
    (hadm : SmallRangeSequence w.1 (a t) (a (t + 1)) h') (j₀ : Fin k) :
    ∃ e : ℂ × ℂ → ℂ, (∀ z ∈ w.1.has_100 {T | T.re ∈ Ioo (a t) (a (t + 1))},
        ‖e z‖ ≤ 1 ∧ ∀ᶠ z' in 𝓝[w.1.has_100 univ] z, e z' = e z) ∧
      ∀ x ∈ Ioo (a t) (a (t + 1)), (∀ y, EquivariantDomainMap w.1 x y) → ∀ y j,
        e (⟨x, y⟩, Q.S.Y j (w.1, x, y)) = if (Q.S.M w.1 (a t) (a (t + 1)) h').SameCycle j₀ j then 1 else 0 := by
  classical
  set σ := Q.S.M w.1 (a t) (a (t + 1)) h' with hσ
  set c : Order.DirectionalValuationData (d + 2) := card_le_of_derivative_lower_bound {i | col i = t} with hc
  have hmul : ∀ v g g', paired_branch_step (Q.ε w) v (g * g') = paired_branch_step (Q.ε w) (paired_branch_step (Q.ε w) v g) g' := fun v g g' =>
    (((group_bound_data.translation_bound_of_steps d (Fin k) (Q.ε w) v).2.2.2.2 g).1 g').1
  have bounded_field_representation_one : ∀ v, paired_branch_step (Q.ε w) v 1 = v := fun v => (group_bound_data.translation_bound_of_steps d (Fin k) (Q.ε w) v).2.1
  have h_loc_18718 : Q.R.at w {T | T.re ∈ Ioo (a t) (a (t + 1)) ∧ T.im < h'} = ({i | col i = t} : Finset (Fin (d + 2))) := by
    ext i
    simpa using Set.ext_iff.1 hat i
  have exists_square_parameter_configuration : ∀ v, σ v = paired_branch_step (Q.ε w) v c := fun v => by
    rw [hσ, (Q.edges w).2.2 _ _ _ v hadm, h_loc_18718]
  have ten_101 : ∀ (n : ℕ) v, paired_branch_step (Q.ε w) v (c ^ n) = (σ ^ n) v := by
    intro n
    induction n with
    | zero => intro v; simp [bounded_field_representation_one]
    | succ n ih => intro v; rw [pow_succ, hmul, ih, pow_succ', Perm.mul_apply, exists_square_parameter_configuration]
  set l : Fin k → ℂ := fun j => if σ.SameCycle j₀ j then 1 else 0 with hl
  have hinv : ∀ a' b' h j, a t < a' → b' < a (t + 1) → SmallRangeSequence w.1 a' b' h → l (Q.S.M w.1 a' b' h j) = l j := by
    intro a' b' h j ha' hb' h_loc_13090
    set P := Q.R.at w {T | T.re ∈ Ioo a' b' ∧ T.im < h} with hP
    have hsub : card_le_of_derivative_lower_bound P ∈ fg_adjoin_and_is_transcendence_basis {i | col i = t} := by
      unfold card_le_of_derivative_lower_bound exists_eventual_affine_exponent
      apply Subgroup.list_prod_mem
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
      have h_mem_676 : i ∈ P := by simpa using (List.mem_filter.1 hi).2
      have twisted_real_part_cosine_bound : (Q.R.y w.exists_integral_polynomial_simple_root i).re ∈ Ioo a' b' := by
        simp only [hP, OrderedRootData.at, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h_mem_676
        exact h_mem_676.1
      have h_lt_320 : col i = t := color_of_re_mem_interval Q w L a col t ha hcol i ⟨ha'.trans twisted_real_part_cosine_bound.1, twisted_real_part_cosine_bound.2.trans hb'⟩
      exact Subgroup.subset_closure ⟨i, by simpa using h_lt_320, rfl⟩
    obtain ⟨n, hn⟩ := h_mem_439 j _ hsub
    rw [(Q.edges w).2.2 _ _ _ j h_loc_13090, ← hP, hn, ten_101]
    simp only [hl, Perm.sameCycle_pow_right]
  obtain ⟨e, he₁, he₂⟩ := continuous_polynomial_law k (d + 2) Q.S w.1 (a t) (a (t + 1)) l Q.pos hinv
  refine ⟨e, fun z hz => ⟨?_, (he₁ z hz).2⟩, fun x hx hreg y j => he₂ x hx hreg y j⟩
  obtain ⟨j, hj⟩ := (he₁ z hz).1
  rw [← hj, hl]
  dsimp only
  split_ifs <;> simp

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.PolynomialSupport_5
