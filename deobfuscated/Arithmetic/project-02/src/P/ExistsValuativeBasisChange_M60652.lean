import P.CommonValuationCriteria_M26430
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.ValuedFieldTower_1

open IntermediateField Module
open scoped NNReal

section Local

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']
  {r s : ℕ}

def product_frame (e : Fin r → V) (e' : Fin s → V') : Fin (r + s) → V × V' :=
  Fin.append (fun i => (e i, 0)) (fun j => (0, e' j))

theorem sum_smul_product_basis (e : Fin r → V) (e' : Fin s → V') (a : Fin (r + s) → Ω) :
    ∑ k, a k • product_frame e e' k =
      (∑ i, a (Fin.castAdd s i) • e i, ∑ j, a (Fin.natAdd r j) • e' j) := by
  rw [Fin.sum_univ_add]
  simp [product_frame, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]

theorem sup_fin_add (f : Fin (r + s) → ℝ≥0) :
    Finset.univ.sup f = (Finset.univ.sup fun i => f (Fin.castAdd s i)) ⊔
      Finset.univ.sup fun j => f (Fin.natAdd r j) := by
  apply le_antisymm
  · refine Finset.sup_le fun k _ => ?_
    induction k using Fin.addCases with
    | left i => exact le_sup_of_le_left (Finset.le_sup (f := fun i => f (Fin.castAdd s i)) (Finset.mem_univ i))
    | right j => exact le_sup_of_le_right (Finset.le_sup (f := fun j => f (Fin.natAdd r j)) (Finset.mem_univ j))
  · exact sup_le (Finset.sup_le fun i _ => Finset.le_sup (Finset.mem_univ _))
      (Finset.sup_le fun j _ => Finset.le_sup (Finset.mem_univ _))

theorem valued_family_prod {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0} {e : Fin r → V}
    {e' : Fin s → V'} (he : valued_family_condition b ν e) (lie_bracket_eq_zero_of_ne : valued_family_condition b ν' e') :
    valued_family_condition b (fun p : V × V' => ν p.1 ⊔ ν' p.2) (product_frame e e') := by
  intro a
  rw [sum_smul_product_basis, sup_fin_add]
  exact congrArg₂ (· ⊔ ·) (he _) (lie_bracket_eq_zero_of_ne _)

theorem linear_independent_product_family {e : Fin r → V} {e' : Fin s → V'} (he : LinearIndependent Ω e)
    (lie_bracket_eq_zero_of_ne : LinearIndependent Ω e') : LinearIndependent Ω (product_frame e e') := by
  rw [Fintype.linearIndependent_iff] at he lie_bracket_eq_zero_of_ne ⊢
  intro g hg k
  rw [sum_smul_product_basis, Prod.mk_eq_zero] at hg
  induction k using Fin.addCases with
  | left i => exact he _ hg.1 i
  | right j => exact lie_bracket_eq_zero_of_ne _ hg.2 j

theorem span_product_family {e : Fin r → V} {e' : Fin s → V'} {W : Submodule Ω V} {W' : Submodule Ω V'}
    (hs : Submodule.span Ω (Set.range e) = W) (hs' : Submodule.span Ω (Set.range e') = W') :
    Submodule.span Ω (Set.range (product_frame e e')) = W.prod W' := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_prod]
    induction k using Fin.addCases with
    | left i =>
      rw [product_frame, Fin.append_left, ← hs]
      exact ⟨Submodule.subset_span (Set.mem_range_self i), Submodule.zero_mem _⟩
    | right j =>
      rw [product_frame, Fin.append_right, ← hs']
      exact ⟨Submodule.zero_mem _, Submodule.subset_span (Set.mem_range_self j)⟩
  · rintro ⟨x, y⟩ hp
    rw [Submodule.mem_prod, ← hs, ← hs'] at hp
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp.1
    obtain ⟨a', ha'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp.2
    have h := sum_smul_product_basis e e' (Fin.append a a')
    simp only [Fin.append_left, Fin.append_right, ha, ha'] at h
    rw [← h]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

theorem exists_valuative_basis_change {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {W : Submodule Ω V} (hW : PeriodPairCorrespondence b ν W)
    {n : ℕ} {e : Fin n → V} (he : LinearIndependent Ω e) (hs : Submodule.span Ω (Set.range e) = W) :
    ∃ (f : Fin n → V) (g : Matrix (Fin n) (Fin n) Ω), valued_family_condition b ν f ∧ g.det ≠ 0 ∧
      e = fun i => ∑ j, g i j • f j := by
  obtain ⟨m, f, hf, h_loc_1051⟩ := hW
  have hm : m = n := by
    rw [← PeriodPairCorrespondence.linear_independent_smul_generator h_loc_1051 hf, ← hs, finrank_span_eq_card he, Fintype.card_fin]
  subst hm
  have hmem : ∀ i, ∃ c : Fin m → Ω, e i = ∑ j, c j • f j := fun i => by
    have hi : e i ∈ Submodule.span Ω (Set.range f) := by
      rw [hf, ← hs]; exact Submodule.subset_span (Set.mem_range_self i)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hi
    exact ⟨c, hc.symm⟩
  choose g hg using hmem
  refine ⟨f, Matrix.of g, h_loc_1051, fun h0 => ?_, funext hg⟩
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hc0
  have hsum : ∑ i, c i • e i = ∑ j, (Matrix.vecMul c (Matrix.of g)) j • f j := by
    simp only [hg, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Matrix.of_apply,
      Finset.sum_smul]
    exact Finset.sum_comm
  rw [hc] at hsum
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hsum
  exact funext (Fintype.linearIndependent_iff.mp he c hsum)

theorem product_pair_correspondence (hN : valuation_extension_criterion) {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {ν' : V' → ℝ≥0}
    {W : Submodule Ω V} {W' : Submodule Ω V'} (hW : PeriodPairCorrespondence b ν W) (hW' : PeriodPairCorrespondence b ν' W')
    {e : Fin r → V} {e' : Fin s → V'} (he : LinearIndependent Ω e) (lie_bracket_eq_zero_of_ne : LinearIndependent Ω e')
    (hs : Submodule.span Ω (Set.range e) = W) (hs' : Submodule.span Ω (Set.range e') = W') :
    eta_100 (compact_chart_density_gluing Ω (fun p : V × V' => ν p.1 ⊔ ν' p.2) (product_frame e e')) =
      eta_100 (compact_chart_density_gluing Ω ν e) + eta_100 (compact_chart_density_gluing Ω ν' e') := by
  obtain ⟨f, g, hf, hg, rfl⟩ := exists_valuative_basis_change hW he hs
  obtain ⟨f', g', hf', hg', rfl⟩ := exists_valuative_basis_change hW' lie_bracket_eq_zero_of_ne hs'
  set G : Matrix (Fin (r + s)) (Fin (r + s)) Ω :=
    Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks g 0 0 g') with h_loc_7129
  have hG : product_frame (fun i => ∑ j, g i j • f j) (fun i => ∑ j, g' i j • f' j) =
      fun k => ∑ l, G k l • product_frame f f' l := by
    funext k
    rw [sum_smul_product_basis]
    induction k using Fin.addCases with
    | left i => simp [h_loc_7129, product_frame]
    | right j => simp [h_loc_7129, product_frame]
  rw [hG, (hN Ω (V × V') V b).log_derivative_eq_derivative_mul_inv_prod _ _ _ G (valued_family_prod hf hf'),
    (hN Ω V V b).log_derivative_eq_derivative_mul_inv_prod _ _ _ g hf, (hN Ω V' V' b).log_derivative_eq_derivative_mul_inv_prod _ _ _ g' hf', h_loc_7129,
    Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, map_mul,
    val_131 ((Valuation.ne_zero_iff b).mpr hg) ((Valuation.ne_zero_iff b).mpr hg')]

end Local

section absolute_value_sum_dedekind_condition

variable {L Ω V V' : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V]
  [AddCommGroup V'] [Module Ω V'] {t : Ω} {r s : ℕ}

theorem adapted_family_transfer {N N' : IterateUpperBound L t} (h : N.1 ≤ N'.1) {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {e : Fin r → V}
    (hr : is_adapted_family N ν e) : is_adapted_family N' ν e := by
  intro γ b b' hm a
  exact hr (AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) fun x => γ.commutes ⟨x, h x.2⟩) b b' hm a

theorem adapted_family_product {N : IterateUpperBound L t} {ν : AbsoluteValueExtensionPoint L t → V → ℝ≥0} {ν' : AbsoluteValueExtensionPoint L t → V' → ℝ≥0}
    {e : Fin r → V} {e' : Fin s → V'} (h : is_adapted_family N ν e) (h' : is_adapted_family N ν' e') :
    is_adapted_family N (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (product_frame e e') := by
  intro γ b b' hm a
  rw [sum_smul_product_basis, sum_smul_product_basis]
  exact congrArg₂ (· ⊔ ·) (h γ b b' hm _) (h' γ b b' hm _)

end absolute_value_sum_dedekind_condition

end ValuedFieldTower_1

open ValuedFieldTower_1 in
theorem valuation_intermediate_field_condition_3 : common_valuation_independence_condition := by
  intro hN hM hB L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' W W' hν hν'
  have hML := hM L Ω t hb
  have : FiniteDimensional Ω W := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  have : FiniteDimensional Ω W' := by
    obtain ⟨-, N, r, e, hs, -, -⟩ := hν'
    rw [← hs]
    exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)
  obtain ⟨hi, commuting_matrix_polynomial_relation⟩ := adapted_coordinates_span W
  obtain ⟨hi', h_loc_15016⟩ := adapted_coordinates_span W'
  obtain ⟨hs1, exists_normalized_moment_derivative, ⟨N₁, hr1⟩, h_le_1058⟩ :=
    hB L Ω t hb V V' V'' ν _ (exists_valuation_adapted_coordinates W) (by rw [commuting_matrix_polynomial_relation]; exact hν) hi
  obtain ⟨det_eq_weight_two_minor, has_deriv_at_linear_mul_difference, ⟨N₂, rea_104⟩, h_loc_17390⟩ :=
    hB L Ω t hb V' V' V'' ν' _ (exists_valuation_adapted_coordinates W') (by rw [h_loc_15016]; exact hν') hi'
  rw [commuting_matrix_polynomial_relation] at exists_normalized_moment_derivative
  rw [h_loc_15016] at has_deriv_at_linear_mul_difference
  have hlo_136 := span_product_family commuting_matrix_polynomial_relation h_loc_15016
  have hA : is_bounded_subspace (fun b (p : V × V') => ν b p.1 ⊔ ν' b p.2) (W.prod W') := by
    refine ⟨fun b => ?_, ?_⟩
    · obtain ⟨r, e, hs, he⟩ := hν.1 b
      obtain ⟨r', e', hs', lie_bracket_eq_zero_of_ne⟩ := hν'.1 b
      exact ⟨r + r', product_frame e e', span_product_family hs hs', valued_family_prod he lie_bracket_eq_zero_of_ne⟩
    · have := N₁.2
      have := N₂.2
      let N : IterateUpperBound L t := ⟨N₁.1 ⊔ N₂.1, inferInstance⟩
      refine ⟨N, _, product_frame (exists_valuation_adapted_coordinates W) (exists_valuation_adapted_coordinates W'), hlo_136,
        adapted_family_product (adapted_family_transfer (N' := N) le_sup_left hr1)
          (adapted_family_transfer (N' := N) le_sup_right rea_104), ?_⟩
      obtain ⟨a, ha, hp⟩ := hML.both _ _ h_le_1058 h_loc_17390
      exact ⟨a, ha, fun b hb => valued_family_prod (hp b hb).1 (hp b hb).2⟩
  refine ⟨hA, ?_⟩
  obtain ⟨-, hlo_173, -, -⟩ := hB L Ω t hb (V × V') V' V'' _ _ (product_frame (exists_valuation_adapted_coordinates W) (exists_valuation_adapted_coordinates W'))
    (by rw [hlo_136]; exact hA) (linear_independent_product_family hi hi')
  rw [hlo_136] at hlo_173
  rw [hlo_173, exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference, ← hML.valuation_extension_condition_77.add _ _ hs1 det_eq_weight_two_minor]
  congr 1
  funext b
  exact product_pair_correspondence hN (hν.1 b) (hν'.1 b) hi hi' commuting_matrix_polynomial_relation h_loc_15016

end w_arith.IntermediateFieldIndependence_2
