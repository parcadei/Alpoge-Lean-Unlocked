module
public import P.LocalFactorCongruence_M41602
public import P.FinCastInjective_M09900
public import P.SeparatedValuationCoordinateCriterion_M70502
public import P.AevalAevalEqAevalEval_M75771
public import P.DegreeSubTwoPoints_M85791

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Mie_100 k L]

theorem divisor_span_degree_estimate {io : Type} [Fintype io] {A : Isr_100 k L} {n n₀ c : ℕ} (hA : A.degree = n)
    (hg : 2 * prime_matrix_condition_of_siegel_geometry k L + 1 ≤ n) (hc : polynomial_ring_condition k c) (uniform_point_valuation_bound : n₀ * n + n ≤ c) {e : io → L}
    (he : Submodule.span k (Set.range e) = galois_double_theta_translate A) (T : Finset (PadicComplexValuation k L)) (hT : T.Nonempty)
    (hcard : T.card ≤ n₀) {s₀ : L} (hs₀ : s₀ ∈ galois_double_theta_translate A) (hex : ∀ P ∈ T, derivation_regular_at A s₀ P) :
    ∃ (la₁ la₂ : io → Fin (c + 1)) (G : k[X][Y]),
      SmoothPlanePresentation A ![s₀, labelled_family_value e la₁, labelled_family_value e la₂] G ∧
        ∀ P ∈ T, iterated_derivative_bound (labelled_family_value e la₁ / s₀) (labelled_family_value e la₂ / s₀) G P := by
  classical
  have h_loc_20630 : 2 * (prime_matrix_condition_of_siegel_geometry k L : ℤ) + 1 ≤ A.degree := by rw [hA]; exact_mod_cast hg
  obtain ⟨P₀, hP₀⟩ := hT
  have hs0 : s₀ ≠ 0 := (hex P₀ hP₀).local_factor_congruence
  have hmem : ∀ la : io → Fin (c + 1), labelled_family_value e la ∈ galois_double_theta_translate A := fun la => he ▸ labelled_value_mem_span e la
  have hlt : ∀ {P : PadicComplexValuation k L} {f : L}, derivation_regular_at A s₀ P → P.1 f < 1 →
      P.1 (f * s₀) < WithZero.exp (A P) := fun h hf => by
    rw [map_mul, h]
    exact mul_lt_of_lt_one_left (zero_lt_iff.2 WithZero.exp_ne_zero) hf
  have hle : ∀ {P : PadicComplexValuation k L} {t : L}, derivation_regular_at A s₀ P → t ∈ galois_double_theta_translate A → P.1 (t / s₀) ≤ 1 := by
    intro P t h ht
    have := mem_divisor_space_iff.1 ht P
    rw [← h, ← div_mul_cancel₀ t hs0, map_mul] at this
    exact (mul_le_iff_le_one_left (zero_lt_iff.2 (by rw [h]; exact WithZero.exp_ne_zero))).1 this
  have hsub : ∀ {D : Isr_100 k L} {P : PadicComplexValuation k L} {f : L}, f ∈ galois_double_theta_translate D → P.1 f < WithZero.exp (D P) →
      f ∈ galois_double_theta_translate (D - field_range_le_of_ratios_generate P) := fun hf h => by
    by_contra h'
    exact h.ne ((regular_at_iff_not_mem_theta hf).2 h')
  have height_ratio_le : ∀ (t : L) (b : k), t - b • s₀ = (t / s₀ - algebraMap k L b) * s₀ := fun t b => by
    rw [Algebra.smul_def, sub_mul, div_mul_cancel₀ t hs0]
  have aeval_smul_of_homogeneous_2 : ∀ b : k, b • s₀ ∈ (k ∙ s₀) := fun b =>
    Submodule.smul_mem _ b (Submodule.mem_span_singleton_self s₀)
  have hsup : ∀ P Q : PadicComplexValuation k L, ¬galois_double_theta_translate A ≤ (k ∙ s₀) ⊔ galois_double_theta_translate (A - field_range_le_of_ratios_generate P - field_range_le_of_ratios_generate Q) := fun P Q h => by
    have h1 := Submodule.finrank_mono h
    have h2 := Submodule.finrank_add_le_finrank_add_finrank (k ∙ s₀) (galois_double_theta_translate (A - field_range_le_of_ratios_generate P - field_range_le_of_ratios_generate Q))
    have h3 := degree_sub_two_points h_loc_20630 P Q
    rw [finrank_span_singleton hs0] at h2
    unfold lie_residual_commutes at h3
    omega
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ Q : PadicComplexValuation k L, ¬galois_double_theta_translate A ≤ galois_double_theta_translate (A - field_range_le_of_ratios_generate Q) := fun Q h => by
    have h1 := Submodule.finrank_mono h
    have hQ : (field_range_le_of_ratios_generate Q : Isr_100 k L).degree = 1 := Finsupp.degree_single Q 1
    have h2 := riemann_roch_identity (D := A) (by omega)
    have h3 := riemann_roch_identity (D := A - field_range_le_of_ratios_generate Q) (by rw [map_sub]; omega)
    rw [map_sub] at h3
    unfold lie_residual_commutes at h2 h3
    omega
  obtain ⟨Z₀, h_arg_9413, h_le_8020⟩ := exists_exceptional_set_card_le_degree hs₀ hs0
  have hn₀ : n₀ ≤ n₀ * n := Nat.le_mul_of_pos_right n₀ (by omega)
  obtain ⟨la₁, h_arg_7355⟩ := exists_avoiding_submodules hc e (Z₀.disjSum T)
    (by rw [Finset.card_disjSum]; omega)
    (Sum.elim (fun Q => galois_double_theta_translate (A - field_range_le_of_ratios_generate Q)) fun P => (k ∙ s₀) ⊔ galois_double_theta_translate (A - field_range_le_of_ratios_generate P - field_range_le_of_ratios_generate P))
    (by rintro (Q | P) - <;> rw [he]; exacts [exists_ad_nilpotent_eigenvector_of_row_pairings Q, hsup P P])
  set s₁ := labelled_family_value e la₁
  have h_loc_24037 : ∀ P ∈ T, s₁ ∉ (k ∙ s₀) ⊔ galois_double_theta_translate (A - field_range_le_of_ratios_generate P - field_range_le_of_ratios_generate P) := fun P hP =>
    h_arg_7355 (.inr P) (Finset.inr_mem_disjSum.2 hP)
  have hme_109 : ∀ P, derivation_regular_at A s₀ P ∨ derivation_regular_at A s₁ P := fun P => by
    by_cases h : derivation_regular_at A s₀ P
    · exact .inl h
    · exact .inr ((regular_at_iff_not_mem_theta (hmem la₁)).2
        (h_arg_7355 (.inl P) (Finset.inl_mem_disjSum.2 ((h_le_8020 P).2 h))))
  set a : PadicComplexValuation k L → k := fun P => P.ev (s₁ / s₀)
  have hd : ∀ P, s₁ - a P • s₀ ∈ galois_double_theta_translate A := fun P => sub_mem (hmem la₁) (Submodule.smul_mem _ _ hs₀)
  have has_matrix_derivative_at_ratio : ∀ P ∈ T, s₁ - a P • s₀ ≠ 0 := fun P hP h => h_loc_24037 P hP <| by
    rw [sub_eq_zero.1 h]
    exact Submodule.mem_sup_left (aeval_smul_of_homogeneous_2 _)
  have hx1 : ∀ P ∈ T, P.valuation_pow_degree_le_of_total_degree_le (s₁ / s₀ - algebraMap k L (a P)) = 1 := fun P hP => by
    have h_lt_625 : P.1 (s₁ - a P • s₀) < WithZero.exp (A P) := by
      rw [height_ratio_le]
      exact hlt (hex P hP) (P.from_spec_eval_of_is_affine_open (hle (hex P hP) (hmem la₁)))
    have hnot : s₁ - a P • s₀ ∉ galois_double_theta_translate (A - field_range_le_of_ratios_generate P - field_range_le_of_ratios_generate P) := fun h => h_loc_24037 P hP <|
      Submodule.mem_sup.2 ⟨_, aeval_smul_of_homogeneous_2 (a P), _, h, add_sub_cancel _ _⟩
    have h := (regular_at_iff_order_eq (has_matrix_derivative_at_ratio P hP)).1 (valuation_eq_exp_divisor (hsub (hd P) h_lt_625) hnot)
    have eva_108 : s₁ / s₀ - algebraMap k L (a P) ≠ 0 := fun h' => has_matrix_derivative_at_ratio P hP (by rw [height_ratio_le, h', zero_mul])
    rw [height_ratio_le, P.valuation_exponent_mul eva_108 hs0, (regular_at_iff_order_eq hs0).1 (hex P hP)] at h
    simp at h
    omega
  have : ∀ P, ∃ Z : Finset (PadicComplexValuation k L), P ∈ T →
      (Z.card : ℤ) ≤ A.degree ∧ ∀ Q, Q ∈ Z ↔ ¬derivation_regular_at A (s₁ - a P • s₀) Q := fun P =>
    if hP : P ∈ T then (exists_exceptional_set_card_le_degree (hd P) (has_matrix_derivative_at_ratio P hP)).imp fun _ int_109 _ => int_109
    else ⟨∅, fun h => (hP h).elim⟩
  choose Z int_109 using this
  obtain ⟨la₂, h_arg_3457⟩ := exists_avoiding_submodules hc e (T.sigma Z)
    (by
      have h := Finset.sum_le_card_nsmul T (fun P => (Z P).card) n fun P hP => by
        have := (int_109 P hP).1; omega
      rw [Finset.card_sigma]
      have := Nat.mul_le_mul_right n hcard
      rw [smul_eq_mul] at h
      omega)
    (fun j => (k ∙ s₀) ⊔ galois_double_theta_translate (A - field_range_le_of_ratios_generate j.1 - field_range_le_of_ratios_generate j.2)) fun j _ => by rw [he]; exact hsup _ _
  set s₂ := labelled_family_value e la₂
  set b : PadicComplexValuation k L → k := fun P => P.ev (s₂ / s₀)
  have hy1 : ∀ P ∈ T, P.1 (s₂ / s₀ - algebraMap k L (b P)) < 1 := fun P hP =>
    P.from_spec_eval_of_is_affine_open (hle (hex P hP) (hmem la₂))
  have hsep : ∀ P ∈ T, ∀ Q : PadicComplexValuation k L, Q.1 (s₁ / s₀ - algebraMap k L (a P)) < 1 →
      Q.1 (s₂ / s₀ - algebraMap k L (b P)) < 1 → Q = P := by
    intro P hP Q hx hy
    by_contra hQP
    have h_ne_zero_368 : derivation_regular_at A s₀ Q := by
      rcases hme_109 Q with h | h
      · exact h
      have hle₁ : Q.1 (s₁ / s₀) ≤ 1 := by
        rw [← sub_add_cancel (s₁ / s₀) (algebraMap k L (a P))]
        exact Q.1.map_add_le hx.le ((Q.valuation_exponent_nonneg _).1 (Q.order_constant_eq_zero _).ge)
      have : Q.1 s₁ ≤ Q.1 s₀ := by
        rw [← div_mul_cancel₀ s₁ hs0, map_mul]
        exact mul_le_of_le_one_left' hle₁
      exact le_antisymm (mem_divisor_space_iff.1 hs₀ Q) (h.symm.trans_le this)
    have h_loc_17510 : Q ∈ Z P := ((int_109 P hP).2 Q).2 fun h => (hlt h_ne_zero_368 hx).ne (by rw [← height_ratio_le]; exact h)
    refine h_arg_3457 ⟨P, Q⟩ (Finset.mem_sigma.2 ⟨hP, h_loc_17510⟩) <|
      Submodule.mem_sup.2 ⟨_, aeval_smul_of_homogeneous_2 (b P), _, ?_, add_sub_cancel _ _⟩
    have hP' := hsub (sub_mem (hmem la₂) (Submodule.smul_mem _ (b P) hs₀))
      (by rw [height_ratio_le]; exact hlt (hex P hP) (hy1 P hP))
    refine hsub hP' ?_
    rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hQP, sub_zero, height_ratio_le]
    exact hlt h_ne_zero_368 hy
  have hX : triple_invariant ![s₀, s₁, s₂] = s₁ / s₀ := rfl
  have h_loc_84 : AnalyticGroupCoordinatesAtOne A ![s₀, s₁, s₂] :=
    { mem := fun i => by fin_cases i <;> simp [hs₀] <;> exact hmem _
      free := hme_109
      transcendental := transcendental_iff_not_mem_range.2 fun ⟨c', hc'⟩ => by
        have h := hx1 P₀ hP₀
        rw [← hX, ← hc', ← map_sub, PadicComplexValuation.order_constant_eq_zero] at h
        exact zero_ne_one h
      adjoin_eq_top_of_consecutive_orders := separated_valuation_coordinate_criterion  P₀ (hx1 P₀ hP₀) (hy1 P₀ hP₀) (hsep P₀ hP₀) }
  obtain ⟨G, hG⟩ := h_loc_84.exists_smooth_plane_presentation_1 (by
    rw [hA, Int.cast_natCast]
    exact hc n (by omega) (by omega))
  exact ⟨la₁, la₂, G, hG, fun P hP =>
    hG.energy_gap_le_perturbed_norm_sq.plane_valuation_separation_criterion P (hx1 P hP) (hy1 P hP) (hsep P hP)⟩

end w_arith.scalar_extension_condition_1
