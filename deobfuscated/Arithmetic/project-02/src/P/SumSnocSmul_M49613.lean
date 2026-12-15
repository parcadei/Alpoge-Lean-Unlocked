import P.CommonValuationCriteria_M26430
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.WeightedLinearIndependence

open Module Matrix
open scoped NNReal

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0}

theorem sum_snoc_smul {n : ℕ} (e : Fin (n + 1) → V) (a : Fin n → Ω) (y : Ω) :
    ∑ i, (Fin.snoc a y : Fin (n + 1) → Ω) i • e i = ∑ i, a i • e i.castSucc + y • e (Fin.last n) := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem valued_family_of_snoc {n : ℕ} {E : Fin n → V} {x : V} (h : valued_family_condition b ν (Fin.snoc E x : Fin (n + 1) → V)) :
    valued_family_condition b ν E := by
  intro a
  have h1 := h (Fin.snoc a 0)
  have hs : ∑ i, (Fin.snoc a 0 : Fin (n + 1) → Ω) i • (Fin.snoc E x : Fin (n + 1) → V) i =
      ∑ i, a i • E i := by
    rw [sum_snoc_smul]
    simp
  rw [hs] at h1
  rw [h1]
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp only [Fin.snoc_castSucc]
      exact Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ j)
  · apply Finset.sup_le
    intro j _
    have := Finset.le_sup (f := fun i => b ((Fin.snoc a 0 : Fin (n + 1) → Ω) i))
      (Finset.mem_univ j.castSucc)
    simpa using this

theorem exists_valued_basis_extension (hN : ∀ ν : V → ℝ≥0, ∀ W W' : Submodule Ω V, PeriodPairCorrespondence b ν W → W' ≤ W →
      ∃ (r s : ℕ) (e : Fin r → V) (e' : Fin s → V), Submodule.span Ω (Set.range e) = W' ∧
        Submodule.span Ω (Set.range (Fin.append e e')) = W ∧ valued_family_condition b ν (Fin.append e e'))
    (hV : ∀ (ν : V → ℝ≥0) (r : ℕ) (e : Fin r → V) (g : Matrix (Fin r) (Fin r) Ω), valued_family_condition b ν e →
      compact_chart_density_gluing Ω ν (fun i => ∑ j, g i j • e j) = b g.det)
    {n : ℕ} (e : Fin (n + 1) → V) (he : LinearIndependent Ω e)
    (hl : PeriodPairCorrespondence b ν (Submodule.span Ω (Set.range e))) :
    ∃ β : ℝ≥0, 0 < β ∧ 0 < compact_chart_density_gluing Ω ν (fun i => e i.castSucc) ∧
      compact_chart_density_gluing Ω ν e = compact_chart_density_gluing Ω ν (fun i => e i.castSucc) * β ∧
      (∀ (a : Fin n → Ω) (y : Ω), β * b y ≤ ν (∑ i, a i • e i.castSucc + y • e (Fin.last n))) ∧
      ∃ a : Fin n → Ω, ν (∑ i, a i • e i.castSucc + e (Fin.last n)) = β := by
  classical
  set e' : Fin n → V := fun i => e i.castSucc with h_arg_10577
  have hsn : (Fin.snoc e' (e (Fin.last n)) : Fin (n + 1) → V) = e := Fin.snoc_init_self e
  have hli := he
  rw [← hsn, linearIndependent_finSnoc] at hli
  obtain ⟨h_linIndep_29, hnot⟩ := hli
  have hle : Submodule.span Ω (Set.range e') ≤ Submodule.span Ω (Set.range e) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨i.castSucc, rfl⟩)
  obtain ⟨r₁, s₁, E, E', hE, h_loc_108, h_loc_1051⟩ := hN ν _ _ hl hle
  have h_linIndep_23 : LinearIndependent Ω E := by
    have h := h_loc_1051.integral_extension_map.comp (Fin.castAdd s₁) (Fin.castAdd_injective _ _)
    simpa [Function.comp_def, Fin.append_left] using h
  have hr₁ : r₁ = n := by
    have h1 := finrank_span_eq_card h_linIndep_23
    have h2 := finrank_span_eq_card h_linIndep_29
    rw [hE] at h1
    simpa using h1.symm.trans h2
  subst hr₁
  have hs₁ : s₁ = 1 := by
    have h1 := finrank_span_eq_card h_loc_1051.integral_extension_map
    have h2 := finrank_span_eq_card he
    rw [h_loc_108] at h1
    simp only [Fintype.card_fin] at h1 h2
    omega
  subst hs₁
  rw [Fin.append_right_eq_snoc] at h_loc_108 h_loc_1051
  set F : Fin (r₁ + 1) → V := Fin.snoc E (E' 0) with h_loc_13165
  have h_loc_19788 : valued_family_condition b ν E := valued_family_of_snoc h_loc_1051
  have hA : ∀ k, ∃ c : Fin r₁ → Ω, ∑ j, c j • E j = e' k := fun k =>
    (Submodule.mem_span_range_iff_exists_fun Ω).mp (hE ▸ Submodule.subset_span ⟨k, rfl⟩)
  choose A₀ hA₀ using hA
  set A : Matrix (Fin r₁) (Fin r₁) Ω := Matrix.of A₀ with h_arg_14139
  have hA : ∀ k, ∑ j, A k j • E j = e' k := fun k => by simpa [h_arg_14139] using hA₀ k
  obtain ⟨c, hc⟩ : ∃ c : Fin (r₁ + 1) → Ω, ∑ j, c j • F j = e (Fin.last r₁) :=
    (Submodule.mem_span_range_iff_exists_fun Ω).mp (h_loc_108 ▸ Submodule.subset_span ⟨_, rfl⟩)
  have h_mem_1830 : ∀ d : Fin (r₁ + 1) → Ω,
      ∑ j, d j • F j = ∑ j, d j.castSucc • E j + d (Fin.last r₁) • E' 0 := by
    intro d
    rw [Fin.sum_univ_castSucc]
    simp [h_loc_13165, Fin.snoc_castSucc, Fin.snoc_last]
  have nonvanishing_on_closed_ball_of_frequently : c (Fin.last r₁) ≠ 0 := by
    intro h0
    apply hnot
    rw [← hc, h_mem_1830, h0, zero_smul, add_zero, ← hE]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have dif_105 : A.det ≠ 0 := by
    intro h0
    obtain ⟨w, hw, hw0⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
    apply hw
    have hsum : ∑ k, w k • e' k = 0 := by
      calc ∑ k, w k • e' k = ∑ j, (w ᵥ* A) j • E j := by
            simp only [← hA, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
            exact Finset.sum_comm
        _ = 0 := by simp [hw0]
    exact funext ((Fintype.linearIndependent_iff.mp h_linIndep_29) w hsum)
  let G : Matrix (Fin (r₁ + 1)) (Fin (r₁ + 1)) Ω :=
    Fin.snoc (α := fun _ => Fin (r₁ + 1) → Ω) (fun k => Fin.snoc (A k) 0) c
  have hG : (fun i => ∑ j, G i j • F j) = e := by
    funext i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [G, Fin.snoc_last]
      exact hc
    · simp only [G, Fin.snoc_castSucc]
      rw [h_mem_1830]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, zero_smul, add_zero]
      exact hA k
  have h_le_3674 : G.det = Matrix.det A * c (Fin.last r₁) := by
    have hsub : G.submatrix (Fin.last r₁).succAbove (Fin.last r₁).succAbove = A := by
      ext k j
      rw [Matrix.submatrix_apply, Fin.succAbove_last]
      simp only [G, Fin.snoc_castSucc]
    have hcol : ∀ k : Fin r₁, G k.castSucc (Fin.last r₁) = 0 := by
      intro k
      simp [G]
    have hll : G (Fin.last r₁) (Fin.last r₁) = c (Fin.last r₁) := by simp [G]
    rw [Matrix.det_succ_column G (Fin.last r₁), Fin.sum_univ_castSucc, hsub, hll]
    simp only [hcol, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
    have ten_101 : ((-1 : Ω) ^ ((Fin.last r₁ : ℕ) + (Fin.last r₁ : ℕ))) = 1 := by
      rw [← two_mul, pow_mul]
      simp
    rw [ten_101, one_mul, mul_comm]
  have hvol : compact_chart_density_gluing Ω ν e = b A.det * b (c (Fin.last r₁)) := by
    rw [← hG, hV ν _ F G h_loc_1051, h_le_3674, map_mul]
  have h_loc_7899 : compact_chart_density_gluing Ω ν e' = b A.det := by
    have h := hV ν _ E A h_loc_19788
    have hf : (fun i => ∑ j, A i j • E j) = e' := funext hA
    rw [hf] at h
    exact h
  refine ⟨b (c (Fin.last r₁)), (Valuation.pos_iff b).mpr nonvanishing_on_closed_ball_of_frequently, ?_, ?_, ?_, ?_⟩
  · rw [h_loc_7899]
    exact (Valuation.pos_iff b).mpr dif_105
  · rw [hvol, h_loc_7899]
  ·
    intro a y
    have hrep : ∑ i, a i • e' i + y • e (Fin.last r₁) = ∑ j,
        (Fin.snoc (fun j => (a ᵥ* A) j + y * c j.castSucc) (y * c (Fin.last r₁)) :
          Fin (r₁ + 1) → Ω) j • F j := by
      rw [h_mem_1830, ← hc, h_mem_1830]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, ← hA, Finset.smul_sum, smul_add, smul_smul,
        add_smul, Finset.sum_add_distrib, Matrix.vecMul, dotProduct, Finset.sum_smul]
      rw [Finset.sum_comm]
      abel
    rw [hrep, h_loc_1051]
    have := Finset.le_sup (f := fun j => b ((Fin.snoc (fun j => (a ᵥ* A) j + y * c j.castSucc)
      (y * c (Fin.last r₁)) : Fin (r₁ + 1) → Ω) j)) (Finset.mem_univ (Fin.last r₁))
    simp only [Fin.snoc_last, map_mul] at this
    rw [mul_comm]
    exact this
  ·
    have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr dif_105
    refine ⟨-((fun j => c j.castSucc) ᵥ* A⁻¹), ?_⟩
    have hrep : ∑ i, (-((fun j => c j.castSucc) ᵥ* A⁻¹)) i • e' i + e (Fin.last r₁) =
        (c (Fin.last r₁)) • E' 0 := by
      have h1 : ∑ i, (-((fun j => c j.castSucc) ᵥ* A⁻¹)) i • e' i =
          ∑ j, ((-((fun j => c j.castSucc) ᵥ* A⁻¹)) ᵥ* A) j • E j := by
        simp only [← hA, Finset.smul_sum, smul_smul, Matrix.vecMul, dotProduct, Finset.sum_smul]
        exact Finset.sum_comm
      rw [h1, Matrix.neg_vecMul, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu,
        Matrix.vecMul_one, ← hc, h_mem_1830]
      simp [Finset.sum_neg_distrib, neg_smul]
    have dimension_eq : (c (Fin.last r₁)) • E' 0 = ∑ j,
        (Fin.snoc (0 : Fin r₁ → Ω) (c (Fin.last r₁)) : Fin (r₁ + 1) → Ω) j • F j := by
      rw [h_mem_1830]
      simp
    rw [hrep, dimension_eq, h_loc_1051]
    apply le_antisymm
    · apply Finset.sup_le
      intro j _
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simp
      · simp
    · have := Finset.le_sup (f := fun j => b ((Fin.snoc (0 : Fin r₁ → Ω) (c (Fin.last r₁)) :
        Fin (r₁ + 1) → Ω) j)) (Finset.mem_univ (Fin.last r₁))
      simpa using this

end w_arith.IntermediateFieldIndependence_2.WeightedLinearIndependence
