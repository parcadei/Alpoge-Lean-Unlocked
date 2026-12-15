import P.CommonValuationCriteria_M26430
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.ValuationIndependence

open Module
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0}

theorem gram_form_injective {m : ℕ} {F : Fin m → V} (hF : LinearIndependent Ω F) {a a' : Fin m → Ω}
    (h : ∑ j, a j • F j = ∑ j, a' j • F j) : a = a' := by
  funext j
  have := Fintype.linearIndependent_iff.mp hF (a - a')
    (by simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, h, sub_self])
  exact sub_eq_zero.mp (this j)

theorem matrix_mul_smul_sum {m : ℕ} (F : Fin m → V) (g N : Matrix (Fin m) (Fin m) Ω) (i : Fin m) :
    ∑ j, g i j • ∑ k, N j k • F k = ∑ k, (g * N) i k • F k := by
  simp only [Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

theorem det_ne_zero_of_independent_rows {m : ℕ} {F u : Fin m → V} (h : Matrix (Fin m) (Fin m) Ω)
    (hu : LinearIndependent Ω u) (hh : ∀ i, u i = ∑ k, h i k • F k) : h.det ≠ 0 := by
  intro h0
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  apply hw0
  have hs : ∑ i, w i • u i = 0 := by
    have : ∑ i, w i • u i = ∑ k, (Matrix.vecMul w h) k • F k := by
      simp only [hh, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
      exact Finset.sum_comm
    rw [this, hw]
    simp
  funext i
  exact Fintype.linearIndependent_iff.mp hu w hs i

theorem spanning_family_valuation_comparison {m : ℕ} (h_arg_12820 : valued_family_determinant_formula) {ν ν' : V → ℝ≥0} {W : Submodule Ω V} {E F : Fin m → V}
    (hE : valued_family_condition b ν E) (hF : valued_family_condition b ν' F) (h_mem_2178 : Submodule.span Ω (Set.range E) = W)
    (hFs : Submodule.span Ω (Set.range F) = W) (N : Matrix (Fin m) (Fin m) Ω)
    (hN : ∀ i, E i = ∑ j, N i j • F j) (u : Fin m → V) (hu : ∀ i, u i ∈ W)
    (hli : LinearIndependent Ω u) :
    eta_100 (compact_chart_density_gluing Ω ν u) - eta_100 (compact_chart_density_gluing Ω ν' u) + eta_100 (b N.det) = 0 ∧ N.det ≠ 0 := by
  have h_loc_2252 : ∀ i, ∃ a : Fin m → Ω, u i = ∑ j, a j • E j := fun i =>
    valued_family_condition.mem_span_of_valuation_tests (u i) (h_mem_2178 ▸ hu i)
  have constantH_1 : ∀ i, ∃ a : Fin m → Ω, u i = ∑ j, a j • F j := fun i =>
    valued_family_condition.mem_span_of_valuation_tests (u i) (hFs ▸ hu i)
  choose g hg using h_loc_2252
  choose h hh using constantH_1
  have h_loc_23285 : Matrix.of h = Matrix.of g * N := by
    funext i
    apply gram_form_injective hF.integral_extension_map
    rw [← matrix_mul_smul_sum F (Matrix.of g) N i]
    simp only [Matrix.of_apply]
    rw [← hh i, hg i]
    simp only [hN]
  have h_le_3177 : compact_chart_density_gluing Ω ν u = b (Matrix.of g).det := by
    rw [← h_arg_12820 Ω V b ν m E (Matrix.of g) hE]
    congr 1
    funext i
    exact hg i
  have h_loc_12629 : compact_chart_density_gluing Ω ν' u = b (Matrix.of h).det := by
    rw [← h_arg_12820 Ω V b ν' m F (Matrix.of h) hF]
    congr 1
    funext i
    exact hh i
  have hd : (Matrix.of h).det ≠ 0 := det_ne_zero_of_independent_rows (Matrix.of h) hli hh
  have hm : (Matrix.of h).det = (Matrix.of g).det * N.det := by
    rw [h_loc_23285, Matrix.det_mul]
  rw [hm] at hd
  have hg0 : b (Matrix.of g).det ≠ 0 := (Valuation.ne_zero_iff b).mpr (left_ne_zero_of_mul hd)
  have lie_103 : b N.det ≠ 0 := (Valuation.ne_zero_iff b).mpr (right_ne_zero_of_mul hd)
  refine ⟨?_, right_ne_zero_of_mul hd⟩
  rw [h_le_3177, h_loc_12629, hm, map_mul, val_131 hg0 lie_103]
  ring

theorem valued_spanning_family_comparison {m : ℕ} (h_arg_12820 : valued_family_determinant_formula) {ν ν' : V → ℝ≥0} {W : Submodule Ω V} {E F : Fin m → V}
    (hE : valued_family_condition b ν E) (hF : valued_family_condition b ν' F) (h_mem_2178 : Submodule.span Ω (Set.range E) = W)
    (hFs : Submodule.span Ω (Set.range F) = W) (N : Matrix (Fin m) (Fin m) Ω)
    (hN : ∀ i, E i = ∑ j, N i j • F j) : drop ν ν' W + eta_100 (b N.det) = 0 ∧ N.det ≠ 0 := by
  have hk : finrank Ω W = m := PeriodPairCorrespondence.linear_independent_smul_generator hE h_mem_2178
  have : FiniteDimensional Ω W := PeriodPairCorrespondence.finite_dimensional_of_algebraic_subextension ⟨m, E, h_mem_2178, hE⟩
  obtain ⟨hli, -⟩ := adapted_coordinates_span W
  have hmem := adapted_coordinate_mem W
  unfold drop
  revert hli hmem
  generalize exists_valuation_adapted_coordinates W = u
  revert u
  rw [hk]
  intro u hli hmem
  exact spanning_family_valuation_comparison h_arg_12820 hE hF h_mem_2178 hFs N hN u hmem hli

theorem valued_family_append_left_1 {r s : ℕ} {ν : V → ℝ≥0} {e : Fin r → V} {e' : Fin s → V}
    (h : valued_family_condition b ν (Fin.append e e')) : valued_family_condition b ν e := by
  intro a
  have h1 := h (Fin.append a 0)
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul,
    Finset.sum_const_zero, add_zero] at h1
  rw [h1]
  apply le_antisymm
  · apply Finset.sup_le
    intro k _
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp only [Fin.append_left]
      exact Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
    · simp
  · apply Finset.sup_le
    intro i _
    have := Finset.le_sup (f := fun k => b (Fin.append a (0 : Fin s → Ω) k))
      (Finset.mem_univ (Fin.castAdd s i))
    simpa using this

theorem valuation_det_le_mul_prod {s : ℕ} (A : Matrix (Fin s) (Fin s) Ω) (C : ℝ≥0) (h : ∀ i j, b (A i j) ≤ C) :
    b A.det ≤ C ^ s := by
  rw [Matrix.det_apply]
  apply Valuation.map_sum_le
  intro σ _
  have hp : b (∏ i, A (σ i) i) ≤ C ^ s := by
    rw [map_prod]
    simpa using Finset.prod_le_pow_card Finset.univ (fun i => b (A (σ i) i)) C fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul, Valuation.map_neg]; exact hp

end w_arith.IntermediateFieldIndependence_2.ValuationIndependence

namespace w_arith.IntermediateFieldIndependence_2

open Module ValuationIndependence
open scoped NNReal

theorem valuation_extension_criterion_14 : local_degree_formula := by
  intro hSub h_arg_12820 _ _ Ω V _ _ _ b ν ν' W W' c hν hν' hle hc hcmp
  obtain ⟨r, s, e, e', he, hE, h_loc_19788⟩ := hSub Ω V b ν W W' hν hle
  obtain ⟨r₁, s₁, f, f', hf, hF, h_arg_6950⟩ := hSub Ω V b ν' W W' hν' hle
  have h_loc_2502 := valued_family_append_left_1 h_loc_19788
  have h_loc_14804 := valued_family_append_left_1 h_arg_6950
  have hr : r₁ = r := by
    rw [← PeriodPairCorrespondence.linear_independent_smul_generator h_loc_14804 hf, PeriodPairCorrespondence.linear_independent_smul_generator h_loc_2502 he]
  subst hr
  have hs : r₁ + s₁ = r₁ + s := by
    rw [← PeriodPairCorrespondence.linear_independent_smul_generator h_arg_6950 hF, PeriodPairCorrespondence.linear_independent_smul_generator h_loc_19788 hE]
  have hs' : s₁ = s := by omega
  subst hs'
  set E := Fin.append e e' with h_loc_18443
  set F := Fin.append f f' with h_loc_13165
  have hx : ∀ i, ∃ a : Fin (r₁ + s₁) → Ω, E i = ∑ j, a j • F j := fun i =>
    valued_family_condition.mem_span_of_valuation_tests (E i) (by rw [hF, ← hE]; exact Submodule.subset_span ⟨i, rfl⟩)
  choose N₀ hN using hx
  let N : Matrix (Fin (r₁ + s₁)) (Fin (r₁ + s₁)) Ω := Matrix.of N₀
  have hN : ∀ i, E i = ∑ j, N i j • F j := hN
  have lie_103 : ∀ i j, N (Fin.castAdd s₁ i) (Fin.natAdd r₁ j) = 0 := by
    intro i j
    obtain ⟨a, ha⟩ := valued_family_condition.mem_span_of_valuation_tests (e i) (hf ▸ he ▸ Submodule.subset_span ⟨i, rfl⟩ :
      e i ∈ Submodule.span Ω (Set.range f))
    have h1 : N (Fin.castAdd s₁ i) = Fin.append a 0 := by
      apply gram_form_injective h_arg_6950.integral_extension_map
      rw [← hN]
      simp only [h_loc_18443, h_loc_13165, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.zero_apply,
        zero_smul, Finset.sum_const_zero, add_zero]
      exact ha
    rw [h1]
    simp
  let P := Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm N
  let A := P.toBlocks₁₁
  let D := P.toBlocks₂₂
  have hP : P = Matrix.fromBlocks A 0 P.toBlocks₂₁ D := by
    rw [← Matrix.fromBlocks_toBlocks P]
    congr 1
    funext i j
    show N (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) = 0
    simpa [N] using lie_103 i j
  have dif_105 : N.det = A.det * D.det := by
    rw [← Matrix.det_fromBlocks_zero₁₂, ← hP, Matrix.det_reindex_self]
  have hA : ∀ i, e i = ∑ j, A i j • f j := by
    intro i
    have h1 := hN (Fin.castAdd s₁ i)
    simp only [h_loc_18443, h_loc_13165, Fin.sum_univ_add, Fin.append_left, Fin.append_right, lie_103, zero_smul,
      Finset.sum_const_zero, add_zero] at h1
    exact h1
  obtain ⟨hW, hd⟩ := valued_spanning_family_comparison h_arg_12820 h_loc_19788 h_arg_6950 hE hF N hN
  obtain ⟨hW', -⟩ := valued_spanning_family_comparison h_arg_12820 h_loc_2502 h_loc_14804 he hf A hA
  rw [dif_105] at hd hW
  have h_ne_zero_861 : b A.det ≠ 0 := (Valuation.ne_zero_iff b).mpr (left_ne_zero_of_mul hd)
  have hD0 : b D.det ≠ 0 := (Valuation.ne_zero_iff b).mpr (right_ne_zero_of_mul hd)
  rw [map_mul, val_131 h_ne_zero_861 hD0] at hW
  have h_loc_576 : ∀ i j, b (D i j) ≤ c⁻¹ := by
    intro i j
    have hmem : e' i ∈ W := hE ▸ Submodule.subset_span ⟨Fin.natAdd r₁ i, by simp [h_loc_18443]⟩
    have h1 := hcmp (e' i) hmem
    have h2 : ν (e' i) = 1 := by simpa [h_loc_18443] using h_loc_19788.apply (Fin.natAdd r₁ i)
    have h3 : ν' (e' i) = Finset.univ.sup fun k => b (N (Fin.natAdd r₁ i) k) := by
      have := hN (Fin.natAdd r₁ i)
      simp only [h_loc_18443, Fin.append_right] at this
      rw [this]
      exact h_arg_6950 _
    have h4 : b (D i j) ≤ ν' (e' i) := by
      rw [h3]
      have := Finset.le_sup (f := fun k => b (N (Fin.natAdd r₁ i) k)) (Finset.mem_univ (Fin.natAdd r₁ j))
      exact this
    rw [h2] at h1
    rw [NNReal.le_inv_iff_mul_le hc.ne']
    calc b (D i j) * c = c * b (D i j) := mul_comm _ _
      _ ≤ c * ν' (e' i) := by gcongr
      _ ≤ 1 := h1
  have noe_100 : eta_100 (c⁻¹ ^ s₁) ≤ eta_100 (b D.det) := fin_104 (pos_iff_ne_zero.mpr hD0) (valuation_det_le_mul_prod D _ h_loc_576)
  rw [matrix_bounds_of_pow, val_102] at noe_100
  rw [PeriodPairCorrespondence.linear_independent_smul_generator h_loc_19788 hE, PeriodPairCorrespondence.linear_independent_smul_generator h_loc_2502 he]
  push_cast
  linarith

end w_arith.IntermediateFieldIndependence_2
