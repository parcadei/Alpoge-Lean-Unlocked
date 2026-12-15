module

public import P.AevalMapSubring_M08949
public import P.IndexedInvariantPairBound_M43637
public import P.ConcatenateIntervalsShift_M24226
public import P.ScaledMeasureReindex_M97641

@[expose] public section

namespace ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition

open com_125 com_125.Field.Quantitative_1
open scoped NNReal

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem finite_family_error_transfer {w : FlatUltrafilterModel L} {σ : Type} [Fintype σ] [DecidableEq σ] {sc : RationalUltrascale} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {J : ∀ α, w.scaled_measure_family sc (q α) (a α)}
    {R R' D D' ε ε' : ℝ} (blo_104 : scaled_measure_bound w J R D ε) (hR : R ≤ R') (hD : D ≤ D') (hε : ε ≤ ε') :
    scaled_measure_bound w J R' D' ε' := by
  intro X hX
  obtain ⟨y, hy, hd⟩ := blo_104 X hX
  exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono hR, hy.ht.trans hD⟩,
    hd.trans (mul_le_mul_of_nonneg_right hε (Real.sqrt_nonneg _))⟩

noncomputable def galois_scale_error (h η : ℝ) (K s h_loc_4083 : ℕ) : ℝ :=
  h * Real.exp ((((K : ℤ) - s - h_loc_4083 : ℤ) : ℝ) * η)

theorem root_enumeration_reindex {K s h_loc_4083 : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (G : ℤ → ℕ)
    (hG : ∀ k, G k ≠ 0 → 0 ≤ k ∧ k < h_loc_4083) (hs : s + h_loc_4083 ≤ K) :
    RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (integer_index_bound_3 K s (aeval_map_subring h_loc_4083 G))) h η =
      RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation G) (galois_scale_error h η K s h_loc_4083) η := by
  have e : aeval_map_subring h_loc_4083 G = fun j : ℕ => G ((h_loc_4083 : ℤ) - 1 - j) := rfl
  rw [e, integer_index_reverse_shift K s h_loc_4083 G hG hs, galois_scale_error, ← concatenate_intervals_shift (RootEnumerationCertificate.exists_refined_invariant_approximation G) hh hη]
  rfl

theorem root_data_support_bound (D : IndexedGrowthParameters F) (e : ι → F) (num start : ι → ℕ) (scaled_pair_sum : ι → (L ≃ₐ[ℚ] L))
    {K h_loc_4083 : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < h_loc_4083) (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < h_loc_4083)
    (hs : ∀ k, start k + h_loc_4083 ≤ K) (k : ι) (a : F) (r : Fin (D.Q (num k)))
    (ν : Fin (D.is_admissible_complex_vector (num k)) ⊕ Fin (D.Int_101 (num k))) (τ' : L ≃ₐ[ℚ] L) :
    RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (integer_index_bound_3 K (start k) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083 ⟨k, a, r, ν⟩ τ'))) h η =
      RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (extend_galois_weights L (D.g (num k)) (D.g' (num k)) (scaled_pair_sum k) ν τ'))
        (galois_scale_error h η K (start k) h_loc_4083) η := by
  have hG : ∀ i, extend_galois_weights L (D.g (num k)) (D.g' (num k)) (scaled_pair_sum k) ν τ' i ≠ 0 → 0 ≤ i ∧ i < h_loc_4083 := by
    intro i hi
    rcases ν with t | t
    · simp only [extend_galois_weights] at hi
      split_ifs at hi with hτ
      · exact hg _ _ _ hi
      · exact absurd rfl hi
    · exact hg' _ _ _ _ hi
  have blo_104 : galois_exponent_profile L D num scaled_pair_sum h_loc_4083 ⟨k, a, r, ν⟩ τ' =
      aeval_map_subring h_loc_4083 (extend_galois_weights L (D.g (num k)) (D.g' (num k)) (scaled_pair_sum k) ν τ') := by
    rcases ν with t | t
    · simp only [galois_exponent_profile, extend_galois_weights]
      split_ifs <;> rfl
    · rfl
  rw [blo_104]
  exact root_enumeration_reindex hh hη _ hG (hs k)

def sum_index_equiv (D : IndexedGrowthParameters F) (num : ι → ℕ) :
    (Σ b : (Σ k : ι, F × Fin (D.Q (num k))), Fin (D.is_admissible_complex_vector (num b.1)) ⊕ Fin (D.Int_101 (num b.1))) ≃ growth_parameter_space D num where
  toFun p := ⟨p.1.1, p.1.2.1, p.1.2.2, p.2⟩
  invFun n := ⟨⟨n.1, n.2.1, n.2.2.1⟩, n.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem scaled_measure_property_transfer {w : FlatUltrafilterModel L} {σ : Type} [Fintype σ] [DecidableEq σ] {sc : RationalUltrascale} {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a a' : σ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (idempotent_1 : a = a') {R D ε : ℝ}
    (hP : ∀ J' : ∀ α, w.scaled_measure_family sc (q α) (a' α), scaled_measure_bound w J' R D ε) (J : ∀ α, w.scaled_measure_family sc (q α) (a α)) :
    scaled_measure_bound w J R D ε := by
  subst idempotent_1
  exact hP J

theorem galois_growth_support_bound (D : IndexedGrowthParameters F) (e : ι → F) (num start : ι → ℕ) (scaled_pair_sum : ι → (L ≃ₐ[ℚ] L))
    {K h_loc_4083 : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (hg : ∀ n t k, D.g n t k ≠ 0 → 0 ≤ k ∧ k < h_loc_4083) (hg' : ∀ n t b k, D.g' n t b k ≠ 0 → 0 ≤ k ∧ k < h_loc_4083)
    (hs : ∀ k, start k + h_loc_4083 ≤ K) (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (q : ℕ) [NeZero q] {R ε : ℝ}
    (bidegree_component_1 : ι → ℝ)
    (hcol : ∀ k, ∀ J : ∀ ν : Fin (D.is_admissible_complex_vector (num k)) ⊕ Fin (D.Int_101 (num k)), w.scaled_measure_family sc ((fun _ => q) ν)
        fun τ' => RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (extend_galois_weights L (D.g (num k)) (D.g' (num k)) (scaled_pair_sum k) ν τ'))
          (galois_scale_error h η K (start k) h_loc_4083) η,
      scaled_measure_bound w J R (bidegree_component_1 k) ε)
    (hR : 1 ≤ R) (hε : 0 ≤ ε)
    (hRT : (Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) : ℝ) * R ≤ sc.T)
    (hN : (Fintype.card (growth_parameter_space D num) : ℝ) ≤ sc.T) (extension_size_le : w.extension_set_of_finset ^ 10 ≤ sc.T)
    (hΛ : sc.T ^ 40 ≤ sc.ω.Λ)
    (J : ∀ n : growth_parameter_space D num, w.scaled_measure_family sc ((fun _ => q) n) fun τ' =>
      RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation (integer_index_bound_3 K (start n.1) (galois_exponent_profile L D num scaled_pair_sum h_loc_4083 n τ'))) h η) :
    scaled_measure_bound w J (2 * w.extension_set_of_finset * Fintype.card (Σ k : ι, F × Fin (D.Q (num k))) * R + 1)
      (∑ k, (Fintype.card F * D.Q (num k) : ℕ) * bidegree_component_1 k + w.extension_set_of_finset * sc.T ^ 3)
      (4 * w.extension_set_of_finset * (ε + 1 / sc.T)) := by
  have hb : ∀ b : (Σ k : ι, F × Fin (D.Q (num k))),
      scaled_measure_bound w (fun ν : Fin (D.is_admissible_complex_vector (num b.1)) ⊕ Fin (D.Int_101 (num b.1)) => J (sum_index_equiv D num ⟨b, ν⟩)) R (bidegree_component_1 b.1) ε := by
    rintro ⟨k, x, r⟩
    refine scaled_measure_property_transfer L (a' := fun ν τ' => RootEnumerationCertificate.concatenate_intervals (RootEnumerationCertificate.exists_refined_invariant_approximation
      (extend_galois_weights L (D.g (num k)) (D.g' (num k)) (scaled_pair_sum k) ν τ')) (galois_scale_error h η K (start k) h_loc_4083) η) ?_ (hcol k) _
    funext ν τ'
    exact root_data_support_bound L D e num start scaled_pair_sum hh hη hg hg' hs k x r ν τ'
  have hN' : (Fintype.card (Σ b : (Σ k : ι, F × Fin (D.Q (num k))),
      Fin (D.is_admissible_complex_vector (num b.1)) ⊕ Fin (D.Int_101 (num b.1))) : ℝ) ≤ sc.T := by
    rw [Fintype.card_congr (sum_index_equiv D num)]
    exact hN
  have hS := indexed_invariant_pair_bound w (fun b ν => J (sum_index_equiv D num ⟨b, ν⟩)) (fun b => bidegree_component_1 b.1) hR hε hRT hN' extension_size_le hΛ hb
  have hsum : ∑ b : (Σ k : ι, F × Fin (D.Q (num k))), bidegree_component_1 b.1 =
      ∑ k, ((Fintype.card F * D.Q (num k) : ℕ) : ℝ) * bidegree_component_1 k := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum] at hS
  exact GaloisAction_7.scaled_measure_reindex (sum_index_equiv D num) J hS

end ExtendedRiemannHypothesis_1.siegel_family_valued_extension_condition
