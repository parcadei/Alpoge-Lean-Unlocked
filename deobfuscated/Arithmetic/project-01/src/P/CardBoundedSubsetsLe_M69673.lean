import P.ModelLiftingPrinciples_M89658

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open NumberField translated_modular_norm

private theorem card_bounded_subsets_le (r : ℕ) : ∀ j : ℕ,
    (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j).card ≤ (r + 1) ^ j
  | 0 => by
    calc _ ≤ ({∅} : Finset (Finset (Fin r))).card := by
          apply Finset.card_le_card
          intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero,
            Finset.card_eq_zero] at hI
          simp [hI]
      _ = (r + 1) ^ 0 := by simp
  | j + 1 => by
    have hsub : (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j + 1) ⊆
        (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j) ∪
          Finset.powersetCard (j + 1) Finset.univ := by
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      rcases Nat.lt_or_ge I.card (j + 1) with h | h
      · apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Finset.mem_union_right
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (r + 1) ^ j + r ^ (j + 1) := by
          gcongr
          · exact card_bounded_subsets_le r j
          · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_pow _ _
      _ ≤ (r + 1) ^ (j + 1) := by
          calc (r + 1) ^ j + r ^ (j + 1) = (r + 1) ^ j + r * r ^ j := by ring
            _ ≤ (r + 1) ^ j + r * (r + 1) ^ j := by gcongr; omega
            _ = (r + 1) ^ (j + 1) := by ring

private theorem card_multiindices_le (m r : ℕ) : Fintype.card (linear_independence_data m r) ≤ (r + 1) ^ m := by
  calc Fintype.card (linear_independence_data m r)
        ≤ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ m).card := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    _ ≤ _ := card_bounded_subsets_le r m

private theorem sum_update_add_old {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (f : ι → ℕ) (i : ι) (k : ℕ) (φ : ℕ → ι → M) :
    ∑ x, φ (Function.update f i k x) x + φ (f i) i = ∑ x, φ (f x) x + φ k i := by
  have h : ∑ x ∈ Finset.univ.erase i, φ (Function.update f i k x) x =
      ∑ x ∈ Finset.univ.erase i, φ (f x) x :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h, Function.update_self]
  abel

private theorem sum_subtype_le_sum {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℕ) : ∑ x : {x // p x}, f x.1 ≤ ∑ x, f x := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) f]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

set_option maxHeartbeats 1000000 in
theorem prime_extension_of_place_comparison : core_compatibility_condition_6 := by
  intro h_arg_5255 h_arg_5375 h_arg_12437 A n L hL H T G c₀ hF j hj
  have h_loc_270 : 100 ≤ L.U := hL.hundred_le_u_of_scale_separation.1
  have hn : 0 < n := hL.hundred_le_u_of_scale_separation.2.1
  have hxU : (L.U : ℝ) ≤ L.x := hL.size.2.2.2
  have h_le_1965 : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have h_le_664 : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J := hL.size.1
  have h_le_8722 : 4 * H ≤ L.J := hF.size.1
  have h_ne_zero_134 : 0 ≤ G.ℓ := G.weight.1
  have h_loc_7648 : G.ℓ * G.r ≤ H := G.weight.2
  have h_loc_20465 : 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n ≤ L.U := hF.count.2
  have hN : 2 * 2 ^ G.r + 2 ≤ L.N := hF.count.1
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h_loc_270
  have dedekind_valuation : (1 : ℝ) ≤ L.U := by linarith
  have hx0 : 0 ≤ L.x := by linarith
  have h_ne_zero_173 : 0 ≤ H := le_trans (mul_nonneg h_ne_zero_134 (Nat.cast_nonneg _)) h_loc_7648
  have hP1 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have h_loc_13194 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn.ne' _
  have h_loc_1105 : (G.r + 1) ^ j ≤ (G.r + 1) ^ n := Nat.pow_le_pow_right (by omega) hj
  have hK : Fintype.card (linear_independence_data j G.r) ≤ (G.r + 1) ^ n :=
    (card_multiindices_le j G.r).trans h_loc_1105
  have h_le_4630 : G.r + 1 ≤ L.U :=
    calc G.r + 1 ≤ (G.r + 1) ^ n := h_loc_13194
      _ ≤ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ L.U := h_loc_20465
  have h_loc_5218 : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast h_le_4630
  have h_le_6114 : 24 * n * (G.r + 1) ^ n ≤ L.U := by
    refine le_trans ?_ h_loc_20465
    have h1 : n ≤ n ^ 2 * (c₀ + 1) := by nlinarith
    nlinarith
  have h_loc_7566 : 100 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := by
    calc 100 * (L.U : ℝ) ≤ L.U * L.U := by nlinarith
      _ = (L.U : ℝ) ^ 2 := by ring
      _ ≤ (L.U : ℝ) ^ 15 := pow_le_pow_right₀ dedekind_valuation (by norm_num)
  have h_loc_9561 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 30 := by
    calc 100 * (L.U : ℝ) ^ 15 ≤ L.U * (L.U : ℝ) ^ 15 := by gcongr
      _ = (L.U : ℝ) ^ 16 := by ring
      _ ≤ (L.U : ℝ) ^ 30 := pow_le_pow_right₀ dedekind_valuation (by norm_num)
  have h_loc_499 : 100 * (L.U : ℝ) ^ 30 ≤ (L.U : ℝ) ^ 36 := by
    calc 100 * (L.U : ℝ) ^ 30 ≤ L.U * (L.U : ℝ) ^ 30 := by gcongr
      _ = (L.U : ℝ) ^ 31 := by ring
      _ ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ dedekind_valuation (by norm_num)
  have hJx : (L.U : ℝ) ^ 36 * L.x ≤ L.J := by
    have h1 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := by positivity
    have h2 : (L.U : ℝ) ^ 36 * (L.H + L.x) = (L.U : ℝ) ^ 36 * L.H + (L.U : ℝ) ^ 36 * L.x := by
      ring
    linarith
  have h_le_2650 : 100 * (L.U * L.x) ≤ (L.U : ℝ) ^ 15 * L.x := by
    have := mul_le_mul_of_nonneg_right h_loc_7566 hx0; linarith
  have h_loc_8623 : 100 * ((L.U : ℝ) ^ 15 * L.x) ≤ (L.U : ℝ) ^ 30 * L.x := by
    have := mul_le_mul_of_nonneg_right h_loc_9561 hx0; linarith
  have h_loc_3381 : 100 * ((L.U : ℝ) ^ 30 * L.x) ≤ (L.U : ℝ) ^ 36 * L.x := by
    have := mul_le_mul_of_nonneg_right h_loc_499 hx0; linarith
  have hrx : (4 * (G.r : ℝ) + 6) * L.x ≤ 5 * (L.U * L.x) := by
    have := mul_le_mul_of_nonneg_right (by linarith : 4 * (G.r : ℝ) + 6 ≤ 5 * L.U) hx0
    linarith
  have hme_102 : (Finset.univ : Finset (Fin G.r)).card = G.r := by simp
  have tree := h_arg_5255 L hL G c₀ hF Finset.univ 0 j (by rw [hme_102]; omega) hj
  rw [hme_102] at tree
  simp only [Nat.cast_zero, mul_zero, sub_zero] at tree

  let exists_complementary_rank_minor : Unit ⊕ linear_independence_data j G.r → {I : Finset (Fin G.r) // I ⊆ Finset.univ} :=
    Sum.elim (fun _ => ⟨∅, Finset.empty_subset _⟩) fun B => ⟨B.1, Finset.subset_univ _⟩
  have hrows : Function.Injective exists_complementary_rank_minor := by
    rintro (⟨⟩ | B) (⟨⟩ | B') h
    · rfl
    · have h' := congrArg (fun I => I.1.card) h
      have := B'.2.1
      simp only [exists_complementary_rank_minor, Sum.elim_inl, Sum.elim_inr, Finset.card_empty] at h'
      omega
    · have h' := congrArg (fun I => I.1.card) h
      have := B.2.1
      simp only [exists_complementary_rank_minor, Sum.elim_inl, Sum.elim_inr, Finset.card_empty] at h'
      omega
    · have h' : B.1 = B'.1 :=
        congrArg (fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => I.1) h
      exact congrArg Sum.inr (Subtype.ext h')
  have house_zero_2 : ∀ I : {I : Finset (Fin G.r) // I ⊆ Finset.univ}, I ∉ Set.range exists_complementary_rank_minor →
      j - I.1.card = 0 := by
    intro I hI
    by_contra h
    apply hI
    by_cases h0 : I.1.card = 0
    · refine ⟨Sum.inl (), Subtype.ext ?_⟩
      simp [exists_complementary_rank_minor, Finset.card_eq_zero.1 h0]
    · exact ⟨Sum.inr ⟨I.1, by omega, by omega⟩, rfl⟩
  have height_bihomogeneous_le := ((h_arg_12437 L hL _ _ _ _ _).2 tree).2.2.2.1 exists_complementary_rank_minor hrows house_zero_2
  let vars : Finset (Fin G.r) → {I : Finset (Fin G.r) // I ⊆ Finset.univ} :=
    fun I => ⟨I, Finset.subset_univ I⟩
  let twm_100 : Unit ⊕ linear_independence_data j G.r → Finset (Fin G.r) → A.Pol_101 := fun β J => phased_period_coordinate G.s (exists_complementary_rank_minor β).1 J
  let S₀ : ℕ := ∑ I : linear_independence_data j G.r, (j - I.1.card)
  have h_loc_5334 : S₀ ≤ n * (G.r + 1) ^ n := by
    calc S₀ ≤ ∑ _I : linear_independence_data j G.r, j := Finset.sum_le_sum fun I _ => Nat.sub_le _ _
      _ = Fintype.card (linear_independence_data j G.r) * j := by simp
      _ ≤ (G.r + 1) ^ n * n := Nat.mul_le_mul hK hj
      _ = n * (G.r + 1) ^ n := Nat.mul_comm _ _
  have h_loc_4651 : ∑ β, ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ exists_complementary_rank_minor) β
      = j + S₀ := by
    simp [Fintype.sum_sum_type, exists_complementary_rank_minor, S₀]
  have hcard : Fintype.card {I : Finset (Fin G.r) // I ⊆ Finset.univ} ≤ L.N := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_finset, Fintype.card_fin]
    omega
  have h_loc_15676 : ∀ I : Finset (Fin G.r), L.x ≤ eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have hI : (I.card : ℝ) ≤ G.r := by
      have := Finset.card_le_univ I
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h1 : G.ℓ * I.card ≤ H := le_trans (mul_le_mul_of_nonneg_left hI h_ne_zero_134) h_loc_7648
    have h2 : L.x * I.card ≤ L.U * L.x := by nlinarith
    unfold eventually_filtration_succ_eq
    nlinarith
  have h_loc_8305 := ((h_arg_12437 L hL _ _ _ _ _).2 height_bihomogeneous_le).2.2.2.2.1 vars twm_100
    (fun I I' h => congrArg Subtype.val h)
    (fun β v => by
      unfold gram_form_eq_quadratic_of_sum
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun I => Finset.subset_univ I) _ _
        fun _ => rfl)
    (fun I => h_loc_15676 I.1) hcard (fun β => (Nat.sub_le _ _).trans hj)
    (by rw [h_loc_4651]; nlinarith)

  let fl := G.flag j hj
  let ConvexEquivariantParametrization : Matrix (Unit ⊕ linear_independence_data j G.r) (Unit ⊕ linear_independence_data j G.r) A.Pol_101 :=
    Matrix.fromBlocks 1 0 0 fl.g
  have dif_105 : ConvexEquivariantParametrization.det = fl.g.det := by
    simp [ConvexEquivariantParametrization, Matrix.det_fromBlocks_zero₂₁]
  have h_loc_2247 : ConvexEquivariantParametrization.det ≠ 0 := by rw [dif_105]; exact fl.unit.ne_zero
  have h_loc_16021 : 0 ≤ L.J := by linarith
  have h_le_4400 : log_residue_norm ConvexEquivariantParametrization.det ≤ L.J := by
    rw [dif_105]
    have hu : IsUnit (Algebra.norm ℤ fl.g.det) := fl.unit.map _
    have h1 : derivation_finset_prod (Algebra.norm ℤ fl.g.det) = 0 := by
      rcases Int.isUnit_iff.1 hu with h | h <;> simp [derivation_finset_prod, h]
    simp only [log_residue_norm, h1, zero_div]
    exact h_loc_16021
  have h_ne_zero_805 : ∀ β β', ConvexEquivariantParametrization β β' ≠ 0 →
      ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ exists_complementary_rank_minor) β ≤
        ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ exists_complementary_rank_minor) β' := by
    rintro (⟨⟩ | I) (⟨⟩ | I') h
    · exact le_rfl
    · simp [ConvexEquivariantParametrization] at h
    · simp [ConvexEquivariantParametrization] at h
    · have := fl.adapted I I' (by simpa [ConvexEquivariantParametrization] using h)
      simp only [Function.comp, exists_complementary_rank_minor, Sum.elim_inr]
      omega
  have h_loc_22205 := ((h_arg_12437 L hL _ _ _ _ _).2 h_loc_8305).2.2.1 ConvexEquivariantParametrization (fun β => (Nat.sub_le _ _).trans hj)
    h_loc_2247 h_le_4400 h_ne_zero_805 h_loc_15676 (by rw [Fintype.card_finset, Fintype.card_fin]; omega)

  let W := ConvexEquivariantParametrization * Matrix.of twm_100
  let adjoint_conjugate_bracket_coordinates : Finset (Fin G.r) → ℝ := eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x)
  have h_ne_zero_699 : ∀ J, W (Sum.inl ()) J = phased_period_coordinate G.s ∅ J := by
    intro J
    simp [W, ConvexEquivariantParametrization, twm_100, exists_complementary_rank_minor, Matrix.mul_apply, Fintype.sum_sum_type]
  have hWl : ∀ v, gram_form_eq_quadratic_of_sum W (Sum.inl ()) v = value_1 G.s v := by
    intro v
    simp only [gram_form_eq_quadratic_of_sum, value_1, h_ne_zero_699]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hWr : ∀ I v, gram_form_eq_quadratic_of_sum W (Sum.inr I) v = weighted_matrix_entry G.s fl.g I v := by
    intro I v
    simp only [gram_form_eq_quadratic_of_sum, weighted_matrix_entry, W, ConvexEquivariantParametrization, twm_100, exists_complementary_rank_minor, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, Matrix.of_apply, Sum.elim_inr, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

  let M : ℕ := Finset.univ.sup fl.rank + 1
  have hM : ∀ I, fl.rank I < M := fun I =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fl.rank) (Finset.mem_univ I))
  let rk : Unit ⊕ linear_independence_data j G.r → ℕ := Sum.elim (fun _ => M) fl.rank
  let ord : (linear_independence_data j G.r → ℕ) → Unit ⊕ linear_independence_data j G.r → ℕ := fun o => Sum.elim (fun _ => j) o
  let E₀ : ℝ := ∑ I : linear_independence_data j G.r, ((j : ℝ) - I.1.card) * (fl.wt I - G.ℓ * I.1.card)
  let h_loc_10283 : (linear_independence_data j G.r → ℕ) → ℝ :=
    fun o => j * L.J + E₀ + ∑ I, (o I : ℝ) * (L.J - fl.wt I)
  let c₁ : ℕ := (c₀ + 3) * (G.r + 1) ^ j - 3 + 1 + 1
  let inverse_cube_at_none : (linear_independence_data j G.r → ℕ) → ℕ := fun o => c₁ + 8 * (S₀ - ∑ I, o I)
  have hcard0 : ∀ I : linear_independence_data j G.r, (I.1.card : ℝ) ≤ G.r := by
    intro I
    have := Finset.card_le_univ I.1
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have h_loc_10429 : 24 * ((n * (G.r + 1) ^ n : ℕ) : ℝ) ≤ L.U := by
    exact_mod_cast (by nlinarith : 24 * (n * (G.r + 1) ^ n) ≤ L.U)
  have h_loc_1734 : (n : ℝ) ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right _ (by omega)
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj
  have h_loc_16118 : |E₀| ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (2 * H) := by
    calc |E₀| ≤ ∑ I : linear_independence_data j G.r, |((j : ℝ) - I.1.card) * (fl.wt I - G.ℓ * I.1.card)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _I : linear_independence_data j G.r, (n : ℝ) * (2 * H) := by
          refine Finset.sum_le_sum fun I _ => ?_
          have hI : (I.1.card : ℝ) < j := by exact_mod_cast I.2.2
          have h1 : |(j : ℝ) - I.1.card| ≤ n := abs_le.2 ⟨by linarith, by linarith⟩
          have hw := abs_le.1 (fl.finsupp_weight_bound I)
          have h3 : G.ℓ * I.1.card ≤ H := le_trans (mul_le_mul_of_nonneg_left (hcard0 I) h_ne_zero_134) h_loc_7648
          have h4 : 0 ≤ G.ℓ * I.1.card := mul_nonneg h_ne_zero_134 (Nat.cast_nonneg _)
          have h2 : |fl.wt I - G.ℓ * I.1.card| ≤ 2 * H := abs_le.2 ⟨by linarith, by linarith⟩
          rw [abs_mul]
          exact mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg _)
      _ = (Fintype.card (linear_independence_data j G.r) : ℝ) * ((n : ℝ) * (2 * H)) := by simp
      _ ≤ ((G.r + 1) ^ n : ℕ) * ((n : ℝ) * (2 * H)) := by gcongr
      _ = ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (2 * H) := by push_cast; ring
  have h_loc_12200 : ∀ o : linear_independence_data j G.r → ℕ, ∑ I, o I ≤ S₀ → 4 * |h_loc_10283 o| ≤ L.U * L.J := by
    intro o ho
    have h_ne_zero_368 : 0 ≤ ∑ I, (o I : ℝ) * (L.J - fl.wt I) := Finset.sum_nonneg fun I _ =>
      mul_nonneg (Nat.cast_nonneg _) (by linarith [(abs_le.1 (fl.finsupp_weight_bound I)).2])
    have h_loc_3705 : ∑ I, (o I : ℝ) * (L.J - fl.wt I) ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (L.J + H) := by
      calc ∑ I, (o I : ℝ) * (L.J - fl.wt I) ≤ ∑ I, (o I : ℝ) * (L.J + H) :=
            Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
              (by linarith [(abs_le.1 (fl.finsupp_weight_bound I)).1]) (Nat.cast_nonneg _)
        _ = ((∑ I, o I : ℕ) : ℝ) * (L.J + H) := by push_cast; rw [Finset.sum_mul]
        _ ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (L.J + H) := by
            gcongr
            exact_mod_cast ho.trans h_loc_5334
    have hE := abs_le.1 h_loc_16118
    have hJ1 : (j : ℝ) * L.J ≤ n * L.J := mul_le_mul_of_nonneg_right hjn h_loc_16021
    have hj0 : 0 ≤ (j : ℝ) * L.J := mul_nonneg (Nat.cast_nonneg _) h_loc_16021
    have hk : ((n * (G.r + 1) ^ n : ℕ) : ℝ) * H ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (L.J / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have valuation_condition_of_analytic_hypotheses : (n : ℝ) * L.J ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J :=
      mul_le_mul_of_nonneg_right h_loc_1734 h_loc_16021
    have prime_measure_eq_4 : 24 * ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J ≤ L.U * L.J :=
      mul_le_mul_of_nonneg_right h_loc_10429 h_loc_16021
    have height_linear_forms_le : h_loc_10283 o ≤ L.U * L.J / 4 := by simp only [h_loc_10283]; linarith
    have hlo : -(L.U * L.J / 4) ≤ h_loc_10283 o := by simp only [h_loc_10283]; linarith
    have := abs_le.2 ⟨hlo, height_linear_forms_le⟩
    linarith

  have h_loc_743 : ∀ (a : ℕ) (o : linear_independence_data j G.r → ℕ), ∑ I, o I ≤ S₀ →
      ∑ β : {β // a ≤ rk β}, ord o β.1 ≤ j + S₀ := by
    intro a o ho
    refine (sum_subtype_le_sum (fun β => a ≤ rk β) (ord o)).trans ?_
    simp only [Fintype.sum_sum_type, ord, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton]
    omega
  have tangent_size_one_of_height_axioms : (c₀ + 3) * (G.r + 1) ^ j ≤ 3 * ((c₀ + 1) * (G.r + 1) ^ n) := by nlinarith
  have rat_norm_inv_two_le_one : 3 ≤ (c₀ + 3) * (G.r + 1) ^ j := by
    have : 1 ≤ (G.r + 1) ^ j := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hq3 : n * (G.r + 1) ^ n ≤ n * ((c₀ + 1) * (G.r + 1) ^ n) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  have hq4 : (c₀ + 1) * (G.r + 1) ^ n ≤ n * ((c₀ + 1) * (G.r + 1) ^ n) :=
    Nat.le_mul_of_pos_left _ hn
  have h_le_6170 : c₁ + 8 * S₀ + 10 ≤ L.U := by
    have h2 : 1 ≤ (c₀ + 1) * (G.r + 1) ^ n := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h5 : 100 * (n * (n * ((c₀ + 1) * (G.r + 1) ^ n))) ≤ L.U := by
      refine le_trans (le_of_eq ?_) h_loc_20465; ring
    have abv_100 : n * ((c₀ + 1) * (G.r + 1) ^ n) ≤ n * (n * ((c₀ + 1) * (G.r + 1) ^ n)) :=
      Nat.le_mul_of_pos_left _ hn
    simp only [c₁]
    omega
  have h_loc_2028 : ∀ (a : ℕ) (o : linear_independence_data j G.r → ℕ), (∀ I, o I ≤ j) → ∑ I, o I ≤ S₀ →
      L.FiniteMeasureScaleBounds adjoint_conjugate_bracket_coordinates (fun β : {β // a ≤ rk β} => ord o β.1) (h_loc_10283 o) (inverse_cube_at_none o) := by
    intro a o hle ho
    refine ⟨?_, h_loc_15676, ?_, ?_, h_loc_12200 o ho, ?_⟩
    · rw [Fintype.card_finset, Fintype.card_fin]; omega
    · rintro ⟨⟨⟩ | I, _⟩
      · exact hj
      · exact (hle I).trans hj
    · have := h_loc_743 a o ho
      nlinarith
    · have : inverse_cube_at_none o ≤ c₁ + 8 * S₀ := by simp only [inverse_cube_at_none]; omega
      omega

  have exists_square_parameter_configuration : ∀ (a : ℕ) (I : linear_independence_data j G.r) (o : linear_independence_data j G.r → ℕ), fl.rank I = a → o I ≠ 0 →
      (∀ I', fl.rank I' < a → o I' = 0) → (∀ I', o I' ≤ j) → ∑ I', o I' ≤ S₀ →
      L.weighted_order_bound adjoint_conjugate_bracket_coordinates (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord o β.1) (h_loc_10283 o) (inverse_cube_at_none o) →
      L.weighted_order_bound adjoint_conjugate_bracket_coordinates (fun β : {β // a ≤ rk β} => W β.1)
        (fun β => ord (Function.update o I (o I - 1)) β.1)
        (h_loc_10283 (Function.update o I (o I - 1))) (inverse_cube_at_none (Function.update o I (o I - 1))) := by
    intro a I o h_integrable_69 hI0 hei_109 hle hsum hS
    let α : {β // a ≤ rk β} := ⟨Sum.inr I, show a ≤ fl.rank I by omega⟩
    have hw := abs_le.1 (fl.finsupp_weight_bound I)
    have h_le_6454 : (L.U : ℝ) ^ 15 * L.x ≤ L.J - fl.wt I - (4 * G.r + 6) * L.x := by linarith
    have h_le_5442 : 0 ≤ (4 * (G.r : ℝ) + 6) * L.x := by positivity
    have h_le_5311 : L.J - fl.wt I - (4 * G.r + 6) * L.x ≤ 2 * L.J := by linarith
    have hlh : lie_hom_of_commutator (fl.step I) ≤ L.J := by
      have h1 : lie_hom_of_commutator (fl.step I) ≤ H := by
        unfold translated_modular_norm.lie_hom_of_commutator
        rw [Real.log_le_iff_le_exp (by positivity)]
        exact max_le (Real.one_le_exp h_ne_zero_173) (fl.frame_ne_succ_vanishing I).2
      linarith
    have h_loc_3923 : ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp (L.J - fl.wt I - (4 * G.r + 6) * L.x) →
        ∃ F : Finset (Fin G.r) → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (adjoint_conjugate_bracket_coordinates l)) ∧
          ∀ β : {β // a ≤ rk β}, gram_form_eq_quadratic_of_sum (fun β : {β // a ≤ rk β} => W β.1) β F =
            if α = β then N * fl.step I else 0 := by
      intro N hN
      obtain ⟨c, com_102, complex_function_pairing, h_loc_13721, h_arg_14808⟩ := fl.shift I N
      refine ⟨c, fun l => ?_, fun β => ?_⟩
      · have hB : |(N : ℝ)| * Real.exp (fl.wt I) + Real.exp H ≤
            Real.exp (L.J - (4 * G.r + 5) * L.x) := by
          have h1 : |(N : ℝ)| * Real.exp (fl.wt I) ≤ Real.exp (L.J - (4 * G.r + 6) * L.x) := by
            calc |(N : ℝ)| * Real.exp (fl.wt I)
                ≤ Real.exp (L.J - fl.wt I - (4 * G.r + 6) * L.x) * Real.exp (fl.wt I) := by
                  gcongr
              _ = Real.exp (L.J - (4 * G.r + 6) * L.x) := by rw [← Real.exp_add]; ring_nf
          have h2 : Real.exp H ≤ Real.exp (L.J - (4 * G.r + 6) * L.x) :=
            Real.exp_le_exp.2 (by linarith)
          have h3 : (2 : ℝ) ≤ Real.exp L.x := by linarith [Real.add_one_le_exp L.x]
          calc |(N : ℝ)| * Real.exp (fl.wt I) + Real.exp H
              ≤ 2 * Real.exp (L.J - (4 * G.r + 6) * L.x) := by linarith
            _ ≤ Real.exp L.x * Real.exp (L.J - (4 * G.r + 6) * L.x) := by gcongr
            _ = Real.exp (L.J - (4 * G.r + 5) * L.x) := by rw [← Real.exp_add]; ring_nf
        have hl : (l.card : ℝ) ≤ G.r := by
          have := Finset.card_le_univ l
          rw [Fintype.card_fin] at this
          exact_mod_cast this
        have h_le_2154 : L.x * l.card ≤ L.x * G.r := mul_le_mul_of_nonneg_left hl hx0
        calc |(c l : ℝ)| * Real.exp (5 * L.x)
            = |(c l : ℝ)| * Real.exp (G.ℓ * l.card) * Real.exp (5 * L.x - G.ℓ * l.card) := by
              rw [mul_assoc, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp (L.J - (4 * G.r + 5) * L.x) * Real.exp (5 * L.x - G.ℓ * l.card) := by
              gcongr
              exact (h_arg_14808 l).trans hB
          _ = Real.exp (L.J - (4 * G.r + 5) * L.x + (5 * L.x - G.ℓ * l.card)) :=
              (Real.exp_add _ _).symm
          _ ≤ Real.exp (adjoint_conjugate_bracket_coordinates l) := by
              refine Real.exp_le_exp.2 ?_
              simp only [adjoint_conjugate_bracket_coordinates, eventually_filtration_succ_eq]
              nlinarith
      · rcases β with ⟨⟨⟩ | I', hβ⟩
        · have eva_108 : α ≠ ⟨Sum.inl (), hβ⟩ := fun h => by
            have := congrArg Subtype.val h
            simp [α] at this
          simp only [eva_108, ↓reduceIte]
          change gram_form_eq_quadratic_of_sum W (Sum.inl ()) c = 0
          rw [hWl, com_102]
        · change gram_form_eq_quadratic_of_sum W (Sum.inr I') c = _
          rw [hWr]
          by_cases h_loc_18809 : I' = I
          · subst h_loc_18809
            simp [α, complex_function_pairing]
          · have eva_108 : α ≠ ⟨Sum.inr I', hβ⟩ := fun h => by
              have := congrArg Subtype.val h
              simp only [α, Sum.inr.injEq] at this
              exact h_loc_18809 this.symm
            simp only [eva_108, ↓reduceIte]
            refine h_loc_13721 I' (lt_of_le_of_ne ?_ fun h => h_loc_18809 (fl.rank_inj h).symm)
            have : a ≤ fl.rank I' := hβ
            omega
    have h_loc_20768 := h_arg_5375 L hL hF.base.1 adjoint_conjugate_bracket_coordinates (fun β : {β // a ≤ rk β} => W β.1)
      (fun β => ord o β.1) α (fl.step I) (L.J - fl.wt I - (4 * G.r + 6) * L.x) (h_loc_10283 o) (inverse_cube_at_none o)
      (h_loc_2028 a o hle hsum) (by rw [Fintype.card_finset, Fintype.card_fin]; omega)
      (by have := h_loc_743 a o hsum; nlinarith) hI0 (fl.frame_ne_succ_vanishing I).1 hlh h_le_6454 h_le_5311 h_loc_3923 hS
    have h_loc_20222 := ((h_arg_12437 L hL _ _ _ _ _).2 h_loc_20768).2.1
    have h_loc_11950 : Function.update (fun β : {β // a ≤ rk β} => ord o β.1) α
        ((fun β : {β // a ≤ rk β} => ord o β.1) α - 1) =
        fun β => ord (Function.update o I (o I - 1)) β.1 := by
      funext ⟨β, hβ⟩
      rcases β with ⟨⟩ | I'
      · have eva_108 : (⟨Sum.inl (), hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
          have := congrArg Subtype.val h
          simp [α] at this
        rw [Function.update_of_ne eva_108]
        rfl
      · by_cases h_loc_18809 : I' = I
        · subst h_loc_18809
          simp [α, ord]
        · have eva_108 : (⟨Sum.inr I', hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
            have := congrArg Subtype.val h
            simp only [α, Sum.inr.injEq] at this
            exact h_loc_18809 this
          rw [Function.update_of_ne eva_108]
          simp [ord, Function.update_of_ne h_loc_18809]
    rw [h_loc_11950] at h_loc_20222
    have hs1 := sum_update_add_old o I (o I - 1) (fun k _ => k)
    have det_eq_weight_two_minor := sum_update_add_old o I (o I - 1) (fun k I' => (k : ℝ) * (L.J - fl.wt I'))
    have hcast : ((o I - 1 : ℕ) : ℝ) = (o I : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast] at det_eq_weight_two_minor
    refine ((h_arg_12437 L hL _ _ _ _ _).2 h_loc_20222).1 _ _ ?_ ?_
    · simp only [h_loc_10283]
      linarith
    · simp only [inverse_cube_at_none]
      omega
  let Inv : ℕ → (linear_independence_data j G.r → ℕ) → Prop := fun a o =>
    (∀ I', fl.rank I' < a → o I' = 0) ∧ (∀ I', o I' ≤ j) ∧ ∑ I', o I' ≤ S₀ ∧
      L.weighted_order_bound adjoint_conjugate_bracket_coordinates (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord o β.1) (h_loc_10283 o) (inverse_cube_at_none o)
  have h_loc_11900 : ∀ a I o, fl.rank I = a → o I ≠ 0 → Inv a o →
      Inv a (Function.update o I (o I - 1)) := by
    rintro a I o h_integrable_69 hI0 ⟨hei_109, hle, hsum, hS⟩
    refine ⟨fun I' hI' => ?_, fun I' => ?_, ?_, exists_square_parameter_configuration a I o h_integrable_69 hI0 hei_109 hle hsum hS⟩
    · by_cases h : I' = I
      · subst h
        omega
      · rw [Function.update_of_ne h]
        exact hei_109 I' hI'
    · by_cases h : I' = I
      · subst h
        rw [Function.update_self]
        exact (Nat.sub_le _ _).trans (hle _)
      · rw [Function.update_of_ne h]
        exact hle I'
    · have := sum_update_add_old o I (o I - 1) (fun k _ => k)
      omega
  have h_loc_11490 : ∀ a I (k : ℕ) o, fl.rank I = a → o I = k → Inv a o →
      Inv a (Function.update o I 0) := by
    intro a I k
    induction k with
    | zero =>
      intro o _ hk h
      rwa [Function.update_eq_self_iff.2 hk.symm]
    | succ k ih =>
      intro o h_integrable_69 hk h
      have h1 := h_loc_11900 a I o h_integrable_69 (by omega) h
      have h2 := ih _ h_integrable_69 (by simp [hk]) h1
      rwa [Function.update_idem] at h2

  let h_loc_9763 : linear_independence_data j G.r → ℕ := fun I => j - I.1.card
  have hD0 : ∑ x : {I : Finset (Fin G.r) // I ⊆ Finset.univ},
      ((j - x.1.card : ℕ) : ℝ) * eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x) x.1 ≤ h_loc_10283 h_loc_9763 := by
    rw [← Fintype.sum_of_injective exists_complementary_rank_minor hrows
      (fun β => ((j - (exists_complementary_rank_minor β).1.card : ℕ) : ℝ) * eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x) (exists_complementary_rank_minor β).1) _
      (fun x hx => by simp [house_zero_2 x hx]) (fun _ => rfl)]
    have hinl : ∑ u : Unit, ((j - (exists_complementary_rank_minor (Sum.inl u)).1.card : ℕ) : ℝ) *
        eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x) (exists_complementary_rank_minor (Sum.inl u)).1 = j * L.J := by
      simp [exists_complementary_rank_minor, eventually_filtration_succ_eq]
    rw [Fintype.sum_sum_type, hinl]
    simp only [h_loc_10283, E₀, h_loc_9763]
    rw [add_assoc, ← Finset.sum_add_distrib]
    refine add_le_add le_rfl (Finset.sum_le_sum fun I _ => ?_)
    have hI : I.1.card ≤ j := I.2.2.le
    have hI' : (I.1.card : ℝ) ≤ j := by exact_mod_cast hI
    have h0 : 0 ≤ ((j : ℝ) - I.1.card) * (L.x * I.1.card) :=
      mul_nonneg (by linarith) (mul_nonneg hx0 (Nat.cast_nonneg _))
    simp only [exists_complementary_rank_minor, Sum.elim_inr, eventually_filtration_succ_eq]
    rw [Nat.cast_sub hI]
    nlinarith
  have init : Inv 0 h_loc_9763 := by
    refine ⟨fun I h => absurd h (Nat.not_lt_zero _), fun I => Nat.sub_le _ _, le_rfl, ?_⟩
    have h0 := ((h_arg_12437 L hL _ _ _ _ _).2 h_loc_22205).2.2.2.1 (Subtype.val : {β // 0 ≤ rk β} → _)
      Subtype.val_injective (fun β hβ => absurd ⟨⟨β, Nat.zero_le _⟩, rfl⟩ hβ)
    have h_loc_11950 : ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ exists_complementary_rank_minor) ∘
        (Subtype.val : {β // 0 ≤ rk β} → _) = fun β => ord h_loc_9763 β.1 := by
      funext ⟨β, _⟩
      rcases β with ⟨⟩ | I <;> simp [exists_complementary_rank_minor, ord, h_loc_9763]
    rw [h_loc_11950] at h0
    refine ((h_arg_12437 L hL _ _ _ _ _).2 h0).1 _ _ hD0 ?_
    change _ ≤ c₁ + 8 * (S₀ - S₀)
    rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  have hout : ∀ a, a ≤ M → ∃ o, Inv a o := by
    intro a
    induction a with
    | zero => exact fun _ => ⟨h_loc_9763, init⟩
    | succ a ih =>
      intro ha
      obtain ⟨o, ho⟩ := ih (by omega)
      obtain ⟨o', ho', hzero'⟩ : ∃ o', Inv a o' ∧ ∀ I, fl.rank I = a → o' I = 0 := by
        by_cases hex : ∃ I, fl.rank I = a
        · obtain ⟨I, hI⟩ := hex
          refine ⟨_, h_loc_11490 a I _ o hI rfl ho, fun I' hI' => ?_⟩
          have : I' = I := fl.rank_inj (hI'.trans hI.symm)
          subst this
          simp
        · exact ⟨o, ho, fun I hI => absurd ⟨I, hI⟩ hex⟩
      obtain ⟨hei_109, hle, hsum, hS⟩ := ho'
      refine ⟨o', fun I hI => ?_, hle, hsum, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hI with h | h
        · exact hei_109 I h
        · exact hzero' I h
      · let f : {β // a + 1 ≤ rk β} → {β // a ≤ rk β} := fun β => ⟨β.1, by have := β.2; omega⟩
        have hf : Function.Injective f := fun β β' h => Subtype.ext (congrArg Subtype.val h :)
        refine ((h_arg_12437 L hL _ _ _ _ _).2 hS).2.2.2.1 f hf ?_
        rintro ⟨⟨⟩ | I, hβ⟩ hn
        · exact absurd ⟨⟨Sum.inl (), show a + 1 ≤ M by omega⟩, rfl⟩ hn
        · by_cases h : a + 1 ≤ fl.rank I
          · exact absurd ⟨⟨Sum.inr I, h⟩, rfl⟩ hn
          · have : a ≤ fl.rank I := hβ
            exact hzero' I (by omega)
  obtain ⟨o, hei_109, hle, hsum, hS⟩ := hout M le_rfl
  have h_le_1001 : ∀ I, o I = 0 := fun I => hei_109 I (hM I)
  let f : Unit → {β // M ≤ rk β} := fun _ => ⟨Sum.inl (), le_rfl⟩
  have hfin := ((h_arg_12437 L hL _ _ _ _ _).2 hS).2.2.2.1 f (fun _ _ _ => rfl) (by
    rintro ⟨⟨⟩ | I, hβ⟩ hn
    · exact absurd ⟨(), rfl⟩ hn
    · exact h_le_1001 I)
  have h_loc_18679 : (fun β : {β // M ≤ rk β} => W β.1) ∘ f = fun _ : Unit => phased_period_coordinate G.s ∅ := by
    funext _ J
    exact h_ne_zero_699 J
  rw [h_loc_18679] at hfin
  refine ((h_arg_12437 L hL _ _ _ _ _).2 hfin).1 _ _ ?_ ?_
  · simp only [h_loc_10283, h_le_1001, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    linarith [fl.total]
  · have h1 : inverse_cube_at_none o ≤ c₁ + 8 * S₀ := by simp only [inverse_cube_at_none]; omega
    have h2 : 12 * n * (c₀ + 1) * (G.r +     1) ^ n = 12 * (n * ((c₀ + 1) * (G.r + 1) ^ n)) := by
      ring
    simp only [c₁] at h1
    omega

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
