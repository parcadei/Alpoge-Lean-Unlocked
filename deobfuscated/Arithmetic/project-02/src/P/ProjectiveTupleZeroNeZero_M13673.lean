import P.PointTransferHypotheses_M36082
import P.MemCompositeValuationIff_M41888
import P.SpecializationFiniteSet_M87936
import P.IsAlgebraicOverAdjoinTranscendenceBasi_M42664

noncomputable section

open MvPolynomial w_arith.V w_arith.V.SchemeSetting_1 NumberField Module Height

namespace w_arith.dyadic_derivation_condition.AlgebraicPoint

theorem projective_tuple_zero_ne_zero {k K : Type} [Field k] [Field K] [Algebra k K] {Y : ProjectiveImageCriterion k K} {Δ : GradedEquationFamily Y} {p m : ℕ}
    {τ : Fin p → K} {f : Fin (p + 1) → K} (h : Δ.projective_tuple_condition_1 m τ f) : f 0 ≠ 0 := by
  intro h0
  exact h.2.1.1 (by simp [exists_joint_modular_model, h0])

theorem log_abs_number_field_discr_nonneg_1 (E : Type) [Field E] [NumberField E] : 0 ≤ Real.log |(discr E : ℝ)| := by
  apply Real.log_nonneg
  have := discr_ne_zero E
  exact_mod_cast Int.one_le_abs this

end w_arith.dyadic_derivation_condition.AlgebraicPoint

namespace w_arith.dyadic_derivation_condition

open AlgebraicPoint FinitePlaces_1

theorem number_field_valuation_condition_131 : point_transfer_number_field_valuation_condition := by
  intro height_data_reindex h_arg_5768 alg rel normalized_coordinates_of_degree_bound k K _ _ _ _ Y Δ p m e τ f q c hk hlo_133 hc hq
  classical
  have eq_zero_of_rat_mul_integral : f 0 ≠ 0 := projective_tuple_zero_ne_zero hlo_133
  obtain ⟨r, t, ht⟩ := exists_fin_transcendence_basis_of_fg hk
  obtain ⟨GradedFractionGenerators, period_function_space, hne_106, hrel⟩ := rel k K Y Δ p m r τ f t hk ht hlo_133
  let h_loc_18727 : Finset K := GradedFractionGenerators ∪ GradedFractionGenerators.image (·⁻¹) ∪ period_function_space ∪ Finset.univ.image (fun i => (Y.x i)⁻¹)
  obtain ⟨extend_with_witnesses, g1, continuous_matrix_eq, h_arg_13176, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := h_arg_5768 k K Y h_loc_18727
  refine ⟨extend_with_witnesses * q 0, g1 + e, continuous_matrix_eq.mul (hq 0).1, ?_, ?_⟩
  · rw [map_mul, (hq 0).2]
    exact mul_ne_zero h_arg_13176 (mul_ne_zero hc eq_zero_of_rat_mul_integral)
  intro F _ _ T hF
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have h_loc_3372 := fg_top_trans hk hF
  obtain ⟨r', t', ht'⟩ := exists_fin_transcendence_basis_of_fg h_loc_3372
  obtain ⟨h, hypersurface_complexity_bound_1, log_height_linear_family, hA⟩ := alg F (Fin r') t' (T ∪ Finset.univ.image (fun i => algebraMap k F (t i)))
    (fun a _ => is_algebraic_over_adjoin_transcendence_basis ht' a)
  choose ValuationPullbackBounds h_loc_1261 using hrel
  let B : ℕ → ℝ := fun d => max hypersurface_complexity_bound_1 0 * (d + 1)
  let C : ℕ → ℝ := fun d => max (max (ValuationPullbackBounds d) 0 * (1 + (r + T.card) * B d)) (B d)
  let ι := {a // a ∈ period_function_space} ⊕ ({c // c ∈ T} ⊕ (Fin r ⊕ Unit))
  have hfin := normalized_coordinates_of_degree_bound F ι r' t' C h_loc_3372 ht'
  have h_loc_20583 : ∀ i : Fin p, f i.succ / f 0 ∈ period_function_space := fun i => hne_106 i.succ
  refine (hfin.image (fun σ i => σ (Sum.inl ⟨f i.succ / f 0, h_loc_20583 i⟩))).subset ?_
  rintro v ⟨y, hyp, h_loc_7876, h_arg_13142, wed_100⟩
  rw [map_mul] at h_loc_7876
  have h_ne_zero_550 : aeval y extend_with_witnesses ≠ 0 := left_ne_zero_of_mul h_loc_7876
  have h_ne_zero_279 : aeval y (q 0) ≠ 0 := right_ne_zero_of_mul h_loc_7876
  obtain ⟨s, h_loc_23778, hsk, hsx⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings F y hyp h_ne_zero_550
  have hy0 : y 0 ≠ 0 := by
    intro h0
    apply hyp.1
    funext i
    rw [(hsx i).2, h0, zero_mul, Pi.zero_apply]
  have h_mem_2016 : ∀ a ∈ GradedFractionGenerators, a ∈ s.A ∧ a⁻¹ ∈ s.A := fun a ha =>
    ⟨h_loc_23778 a (by simp [h_loc_18727, ha]), h_loc_23778 _ (by
      simp only [h_loc_18727, Finset.mem_union, Finset.mem_image]
      exact Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩)))⟩
  have h_mem_678 : ∀ a ∈ period_function_space, a ∈ s.A := fun a ha => h_loc_23778 a (by simp [h_loc_18727, ha])
  have h_mem_2192 : ∀ i, (Y.x i)⁻¹ ∈ s.A := fun i => h_loc_23778 _ (by simp [h_loc_18727])
  have h_loc_14388 : ∀ j, aeval y (q j) = y 0 ^ e * s.val (c * f j) := fun j => by
    rw [← (hq j).2]
    exact (specialization_scaled_coordinates s hsk Y.x y hsx (hq j).1).2
  have h_mem_1694 : ∀ j, c * f j ∈ s.A := fun j => by
    rw [← (hq j).2]
    exact (specialization_scaled_coordinates s hsk Y.x y hsx (hq j).1).1
  let σ : ι → F := fun
    | Sum.inl a => s.val a.1
    | Sum.inr (Sum.inl c') => c'.1
    | Sum.inr (Sum.inr (Sum.inl i)) => algebraMap k F (t i)
    | Sum.inr (Sum.inr (Sum.inr _)) => (aeval t' h)⁻¹
  refine ⟨σ, ?_, ?_⟩
  · intro E _ _ π hπ h_arg_12037 h_loc_5308 i
    have hL := log_abs_number_field_discr_nonneg_1 E
    set L := Real.log |(discr E : ℝ)|
    set d := finrank ℚ E
    set H := ∑ j, logHeight₁ (π.val (t' j))
    have hH : 0 ≤ H := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
    have hinv : (aeval t' h)⁻¹ ∈ π.A := h_loc_5308 (Sum.inr (Sum.inr (Sum.inr ())))
    have hB0 : 0 ≤ B d := mul_nonneg (le_max_right _ _) (by positivity)
    have hB : ∀ X, X ≤ hypersurface_complexity_bound_1 * (d + H) → X ≤ B d * (1 + L + H) := by
      intro X hX
      have h1 : hypersurface_complexity_bound_1 * (d + H) ≤ max hypersurface_complexity_bound_1 0 * (d + H) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 : (d : ℝ) + H ≤ (d + 1) * (1 + L + H) := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (le_max_right hypersurface_complexity_bound_1 0)
      calc X ≤ max hypersurface_complexity_bound_1 0 * (d + H) := hX.trans h1
        _ ≤ max hypersurface_complexity_bound_1 0 * ((d + 1) * (1 + L + H)) := h3
        _ = B d * (1 + L + H) := by simp only [B]; ring
    have halg : ∀ a ∈ T ∪ Finset.univ.image (fun i => algebraMap k F (t i)), a ∈ π.A →
        logHeight₁ (π.val a) ≤ B d * (1 + L + H) := fun a ha h_arg_398 =>
      hB _ (hA E π h_arg_12037 hinv a (Set.mem_insert_of_mem _ ha) h_arg_398)
    have hBC : B d * (1 + L + H) ≤ C d * (1 + L + H) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    rcases i with ⟨a, ha⟩ | ⟨c', hc'⟩ | i | ⟨⟩
    · have h_mem_292 : ∀ c ∈ T, c ∈ π.A := fun c hc => h_loc_5308 (Sum.inr (Sum.inl ⟨c, hc⟩))
      have key := h_loc_1261 d E (comp π s) (T.image π.val) rfl
        (fun a ha => mem_comp_or_inverse_vanishes hπ (h_mem_2016 a ha).1 (h_mem_2016 a ha).2)
        (fun a ha => mem_composite_valuation_iff.2 ⟨h_mem_678 a ha, h_loc_5308 (Sum.inl ⟨a, ha⟩)⟩) (rat_cast_mem_comp hπ hsk)
        (fun w hw => specialization_finite_set height_data_reindex Δ s hπ y T hsk hsx hy0 h_mem_2192 h_mem_292 h_arg_13142 w
          (fun c hc => hw _ (Finset.mem_image_of_mem _ hc))) a ha
      simp only [comp_val_apply, hsk] at key
      have hS1 : ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) ≤ r * (B d * (1 + L + H)) := by
        have := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
          halg (algebraMap k F (t i)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (h_loc_5308 (Sum.inr (Sum.inr (Sum.inl i))))
        simpa using this
      have hS2 : ∑ c ∈ T.image π.val, logHeight₁ c ≤ T.card * (B d * (1 + L + H)) := by
        refine (Finset.sum_image_le_of_nonneg fun _ _ => zero_le_logHeight₁ _).trans ?_
        have := Finset.sum_le_sum (s := T) fun c hc => halg c (Finset.mem_union_left _ hc) (h_mem_292 c hc)
        simpa using this
      have hW : 1 + L ≤ 1 + L + H := by linarith
      have hK : 0 ≤ ((r : ℝ) + T.card) * B d := mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hB0
      have hX : 1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) + ∑ c ∈ T.image π.val, logHeight₁ c ≤
          (1 + (r + T.card) * B d) * (1 + L + H) := by nlinarith
      have hS : 0 ≤ 1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) +
          ∑ c ∈ T.image π.val, logHeight₁ c := by positivity
      calc logHeight₁ (π.val (s.val a)) ≤ ValuationPullbackBounds d * (1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := key
        _ ≤ max (ValuationPullbackBounds d) 0 * (1 + L + ∑ i, logHeight₁ (π.val (algebraMap k F (t i))) +
            ∑ c ∈ T.image π.val, logHeight₁ c) := mul_le_mul_of_nonneg_right (le_max_left _ _) hS
        _ ≤ max (ValuationPullbackBounds d) 0 * ((1 + (r + T.card) * B d) * (1 + L + H)) :=
            mul_le_mul_of_nonneg_left hX (le_max_right _ _)
        _ = max (ValuationPullbackBounds d) 0 * (1 + (r + T.card) * B d) * (1 + L + H) := by ring
        _ ≤ C d * (1 + L + H) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · exact (halg c' (Finset.mem_union_left _ hc') (h_loc_5308 (Sum.inr (Sum.inl ⟨c', hc'⟩)))).trans hBC
    · exact (halg _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (h_loc_5308 (Sum.inr (Sum.inr (Sum.inl i))))).trans hBC
    · exact (hB _ (hA E π h_arg_12037 hinv _ (Set.mem_insert _ _) hinv)).trans hBC
  · funext i
    have h1 := wed_100 i
    rw [h_loc_14388, h_loc_14388] at h1
    have hmem : f i.succ / f 0 ∈ s.A := h_mem_678 _ (h_loc_20583 i)
    have h2 : c * f i.succ = c * f 0 * (f i.succ / f 0) := by field_simp
    rw [h2, residue_congr_mul s (h_mem_1694 0) hmem] at h1
    have eva_108 : y 0 ^ e * s.val (c * f 0) ≠ 0 := by
      rw [← h_loc_14388]
      exact h_ne_zero_279
    exact mul_right_cancel₀ eva_108 (by rw [h1]; ring)

end w_arith.dyadic_derivation_condition
