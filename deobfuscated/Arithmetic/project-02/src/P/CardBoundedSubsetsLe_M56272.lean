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

private theorem block_sum_weights_left_left {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ) (l : 𝒜) : block_sum_weights w w' (.inl α) (.inl l) = w α l := rfl

private theorem block_sum_weights_left_right {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ) (l : 𝒜') : block_sum_weights w w' (.inl α) (.inr l) = 0 := rfl

private theorem block_weights_inr_inl {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ') (l : 𝒜) : block_sum_weights w w' (.inr α) (.inl l) = 0 := rfl

private theorem block_weights_inr_inr {R 𝒜 𝒜' σ σ' : Type} [Zero R] (w : σ → 𝒜 → R)
    (w' : σ' → 𝒜' → R) (α : σ') (l : 𝒜') : block_sum_weights w w' (.inr α) (.inr l) = w' α l := rfl

private theorem coefficient_matrix_mul_eq_weighted_entry {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F}
    {ℓ H T : ℝ} (Φ : AdaptedUnimodularMatrix s m ℓ H T) (I : arithmetic_growth_condition Φ) (N : ℤ) (c : Finset (Fin r) → ℤ) :
    ∑ J, square_matrix_of_coefficients Φ I J * ((N * c J : ℤ) : 𝓞 F) = N * weighted_matrix_entry s Φ.g I.1 c := by
  simp only [square_matrix_of_coefficients, weighted_matrix_entry, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 1000000 in
theorem finite_arithmetic_principle : comparison_hypothesis_12 := by
  intro h_arg_5375 h_arg_12437 A n L hL H T G c₀ hF j hj C iC h_arg_10160 ω z o c D h_loc_10562 hz ho hD hc hS
  have h_loc_270 : 100 ≤ L.U := hL.hundred_le_u_of_scale_separation.1
  have hn : 0 < n := hL.hundred_le_u_of_scale_separation.2.1
  have hxU : (L.U : ℝ) ≤ L.x := hL.size.2.2.2
  have h_le_1965 : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have h_le_664 : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J := hL.size.1
  have h_le_8722 : 4 * H ≤ L.J := hF.size.1
  have h_ne_zero_134 : 0 ≤ G.ℓ := G.weight.1
  have h_loc_7648 : G.ℓ * G.r ≤ H := G.weight.2
  have h_loc_20465 : 100 * (n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n) ≤ L.U :=
    le_trans (le_of_eq (by ring)) hF.count.2
  have hc' : c ≤ 40 * (n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n) := le_trans hc (le_of_eq (by ring))
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h_loc_270
  have dedekind_valuation : (1 : ℝ) ≤ L.U := by linarith
  have hx0 : 0 ≤ L.x := by linarith
  have h_ne_zero_173 : 0 ≤ H := le_trans (mul_nonneg h_ne_zero_134 (Nat.cast_nonneg _)) h_loc_7648
  have hP0 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have h_loc_13194 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn.ne' _
  have h_le_6114 : (G.r + 1) ^ n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ hn
  have h_le_3938 : n ≤ n * (G.r + 1) ^ n := Nat.le_mul_of_pos_right _ (by omega)
  have hQ : n * (G.r + 1) ^ n ≤ n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := by
    have h1 : n * (G.r + 1) ^ n ≤ n * (G.r + 1) ^ n * (n * (c₀ + 1)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    exact h1.trans (le_of_eq (by ring))
  have hlo_156 : 10 * n * (G.r + 1) ^ n = 10 * (n * (G.r + 1) ^ n) := by ring
  have hK : Fintype.card (linear_independence_data (j + 1) G.r) ≤ (G.r + 1) ^ n :=
    (card_multiindices_le (j + 1) G.r).trans (Nat.pow_le_pow_right (by omega) hj)
  have h_le_4630 : G.r + 1 ≤ L.U := by omega
  have h_loc_5218 : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast h_le_4630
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
    nlinarith
  have hx1 : L.x ≤ L.U * L.x := by nlinarith
  have h_le_2650 : 100 * (L.U * L.x) ≤ (L.U : ℝ) ^ 15 * L.x := by
    have := mul_le_mul_of_nonneg_right h_loc_7566 hx0; linarith
  have h_loc_8623 : 100 * ((L.U : ℝ) ^ 15 * L.x) ≤ (L.U : ℝ) ^ 30 * L.x := by
    have := mul_le_mul_of_nonneg_right h_loc_9561 hx0; linarith
  have h_loc_3381 : 100 * ((L.U : ℝ) ^ 30 * L.x) ≤ (L.U : ℝ) ^ 36 * L.x := by
    have := mul_le_mul_of_nonneg_right h_loc_499 hx0; linarith
  have h_loc_16021 : 0 ≤ L.J := by linarith
  set Φ := G.flag j hj with hΦ
  set transfer_invariant_valuation_predicate : Finset (Fin G.r) → ℝ := eventually_filtration_succ_eq L.J (G.ℓ + 4 * L.x) with h_arg_9702
  have hgr : ∀ I : Finset (Fin G.r), 5 * L.x + (L.U : ℝ) ^ 15 * L.x ≤ transfer_invariant_valuation_predicate I ∧ transfer_invariant_valuation_predicate I ≤ L.J := by
    intro I
    have hI : (I.card : ℝ) ≤ G.r := by
      have := Finset.card_le_univ I
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h1 : G.ℓ * I.card ≤ H := le_trans (mul_le_mul_of_nonneg_left hI h_ne_zero_134) h_loc_7648
    have h2 : L.x * I.card ≤ L.x * L.U :=
      mul_le_mul_of_nonneg_left (by linarith) hx0
    have h3 : 0 ≤ G.ℓ * I.card := mul_nonneg h_ne_zero_134 (Nat.cast_nonneg _)
    have h4 : 0 ≤ L.x * I.card := mul_nonneg hx0 (Nat.cast_nonneg _)
    have he : transfer_invariant_valuation_predicate I = L.J - G.ℓ * I.card - 4 * (L.x * I.card) := by
      simp only [h_arg_9702, eventually_filtration_succ_eq]; ring
    rw [he]
    constructor <;> nlinarith
  have h_le_3108 : 5 * L.x ≤ L.J := by
    have := (hgr ∅).1; have := (hgr ∅).2; nlinarith
  set W : arithmetic_growth_condition Φ ⊕ Unit → Finset (Fin G.r) ⊕ C → A.Pol_101 := block_sum_weights (square_matrix_of_coefficients Φ) fun _ : Unit => ω
    with hW
  set adjoint_conjugate_bracket_coordinates : Finset (Fin G.r) ⊕ C → ℝ := Sum.elim transfer_invariant_valuation_predicate z with h_loc_20426
  have h_loc_15676 : ∀ l, L.x ≤ adjoint_conjugate_bracket_coordinates l := by
    rintro (I | b)
    · have := (hgr I).1
      have : 0 ≤ (L.U : ℝ) ^ 15 * L.x := by positivity
      show L.x ≤ transfer_invariant_valuation_predicate I
      linarith
    · exact hz b
  have h_le_7549 : Fintype.card (Finset (Fin G.r) ⊕ C) + 2 ≤ L.N := by
    rw [Fintype.card_sum, Fintype.card_finset, Fintype.card_fin]; omega
  let M : ℕ := Finset.univ.sup (fun I : arithmetic_growth_condition Φ => Φ.rank I.1) + 1
  have hM : ∀ I : arithmetic_growth_condition Φ, Φ.rank I.1 < M := fun I =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun I : arithmetic_growth_condition Φ => Φ.rank I.1) (Finset.mem_univ I))
  let rk : arithmetic_growth_condition Φ ⊕ Unit → ℕ := Sum.elim (fun I => Φ.rank I.1) fun _ => M
  let ord : (arithmetic_growth_condition Φ → ℕ) → arithmetic_growth_condition Φ ⊕ Unit → ℕ := fun p => Sum.elim p fun _ => o
  let S₀ : ℕ := ∑ I : arithmetic_growth_condition Φ, prime_index_1 Φ I
  have h_loc_5334 : S₀ ≤ n * (G.r + 1) ^ n := by
    calc S₀ ≤ ∑ _I : arithmetic_growth_condition Φ, n := Finset.sum_le_sum fun I _ =>
          (Nat.sub_le _ _).trans (Nat.succ_le_of_lt hj)
      _ = Fintype.card (arithmetic_growth_condition Φ) * n := by simp
      _ ≤ (G.r + 1) ^ n * n := Nat.mul_le_mul ((Fintype.card_subtype_le _).trans hK) le_rfl
      _ = n * (G.r + 1) ^ n := Nat.mul_comm _ _
  let h_loc_10283 : (arithmetic_growth_condition Φ → ℕ) → ℝ := fun p =>
    D + ∑ I, (p I : ℝ) * (transfer_invariant_valuation_predicate I.1.1 - 5 * L.x) + 5 * L.x * (S₀ : ℝ)
  let inverse_cube_at_none : (arithmetic_growth_condition Φ → ℕ) → ℕ := fun p => c + 7 * (S₀ - ∑ I, p I)
  have h_loc_743 : ∀ (a : ℕ) (p : arithmetic_growth_condition Φ → ℕ), ∑ I, p I ≤ S₀ →
      ∑ β : {β // a ≤ rk β}, ord p β.1 ≤ S₀ + o := by
    intro a p hp
    refine (sum_subtype_le_sum (fun β => a ≤ rk β) (ord p)).trans ?_
    simp only [Fintype.sum_sum_type, ord, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton]
    omega
  have h_loc_12200 : ∀ p : arithmetic_growth_condition Φ → ℕ, ∑ I, p I ≤ S₀ → 4 * |h_loc_10283 p| ≤ L.U * L.J := by
    intro p hp
    have adj_101 : 0 ≤ ∑ I, (p I : ℝ) * (transfer_invariant_valuation_predicate I.1.1 - 5 * L.x) := Finset.sum_nonneg fun I _ =>
      mul_nonneg (Nat.cast_nonneg _) (by
        have := (hgr I.1.1).1
        have : 0 ≤ (L.U : ℝ) ^ 15 * L.x := by positivity
        linarith)
    have pol_110 : ∑ I, (p I : ℝ) * (transfer_invariant_valuation_predicate I.1.1 - 5 * L.x) ≤ (S₀ : ℝ) * L.J := by
      calc ∑ I, (p I : ℝ) * (transfer_invariant_valuation_predicate I.1.1 - 5 * L.x) ≤ ∑ I, (p I : ℝ) * L.J :=
            Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
              (by linarith [(hgr I.1.1).2]) (Nat.cast_nonneg _)
        _ = ((∑ I, p I : ℕ) : ℝ) * L.J := by push_cast; rw [Finset.sum_mul]
        _ ≤ (S₀ : ℝ) * L.J := by gcongr
    have polynomial_relation_iff : 5 * L.x * (S₀ : ℝ) ≤ L.J * S₀ := mul_le_mul_of_nonneg_right h_le_3108 (Nat.cast_nonneg _)
    have hnum : ((4 * n + 8 * S₀ : ℕ) : ℝ) * L.J ≤ L.U * L.J :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : 4 * n + 8 * S₀ ≤ L.U)) h_loc_16021
    push_cast at hnum
    have h_loc_21159 := abs_le.1 hD
    have height_linear_forms_le : h_loc_10283 p ≤ L.U * L.J / 4 := by simp only [h_loc_10283]; nlinarith
    have hlo : -(L.U * L.J / 4) ≤ h_loc_10283 p := by simp only [h_loc_10283]; nlinarith
    have := abs_le.2 ⟨hlo, height_linear_forms_le⟩
    linarith
  have h_loc_2028 : ∀ (a : ℕ) (p : arithmetic_growth_condition Φ → ℕ), (∀ I, p I ≤ n) → ∑ I, p I ≤ S₀ →
      L.FiniteMeasureScaleBounds adjoint_conjugate_bracket_coordinates (fun β : {β // a ≤ rk β} => ord p β.1) (h_loc_10283 p) (inverse_cube_at_none p) := by
    intro a p hle hp
    refine ⟨by omega, h_loc_15676, ?_, ?_, h_loc_12200 p hp, ?_⟩
    · rintro ⟨I | ⟨⟩, _⟩
      · exact hle I
      · exact ho
    · have := h_loc_743 a p hp
      omega
    · have : inverse_cube_at_none p ≤ c + 7 * S₀ := by simp only [inverse_cube_at_none]; omega
      omega
  have bounded_field_representation_one : lie_hom_of_commutator (1 : A.Pol_101) ≤ L.J := by
    have h : lie_hom_of_commutator (1 : 𝓞 A.F) = 0 := by
      unfold translated_modular_norm.lie_hom_of_commutator
      have h1 : ((1 : 𝓞 A.F) : A.F) = ((1 : ℤ) : A.F) := by simp
      rw [h1, house_intCast]
      simp
    rw [h]; exact h_loc_16021
  have exists_square_parameter_configuration : ∀ (a : ℕ) (I : arithmetic_growth_condition Φ) (p : arithmetic_growth_condition Φ → ℕ), Φ.rank I.1 = a → p I ≠ 0 →
      (∀ I', Φ.rank I'.1 < a → p I' = 0) → (∀ I', p I' ≤ n) → ∑ I', p I' ≤ S₀ →
      L.weighted_order_bound adjoint_conjugate_bracket_coordinates (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord p β.1) (h_loc_10283 p) (inverse_cube_at_none p) →
      L.weighted_order_bound adjoint_conjugate_bracket_coordinates (fun β : {β // a ≤ rk β} => W β.1)
        (fun β => ord (Function.update p I (p I - 1)) β.1)
        (h_loc_10283 (Function.update p I (p I - 1))) (inverse_cube_at_none (Function.update p I (p I - 1))) := by
    intro a I p h_integrable_69 hI0 hei_109 hle hsum hSp
    let α : {β // a ≤ rk β} := ⟨Sum.inl I, show a ≤ Φ.rank I.1 by omega⟩
    have h_le_6454 : (L.U : ℝ) ^ 15 * L.x ≤ transfer_invariant_valuation_predicate I.1.1 - 5 * L.x := by linarith [(hgr I.1.1).1]
    have h_le_5311 : transfer_invariant_valuation_predicate I.1.1 - 5 * L.x ≤ 2 * L.J := by linarith [(hgr I.1.1).2]
    have h_loc_3923 : ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp (transfer_invariant_valuation_predicate I.1.1 - 5 * L.x) →
        ∃ F : Finset (Fin G.r) ⊕ C → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (adjoint_conjugate_bracket_coordinates l)) ∧
          ∀ β : {β // a ≤ rk β}, gram_form_eq_quadratic_of_sum (fun β : {β // a ≤ rk β} => W β.1) β F =
            if α = β then (N : A.Pol_101) * 1 else 0 := by
      intro N hN
      obtain ⟨commuting_span_involution_bound, -, h_loc_20640, h_loc_13721, h_le_1258⟩ := Φ.shift I.1
      refine ⟨Sum.elim (fun J => N * commuting_span_involution_bound J) fun _ => 0, ?_, ?_⟩
      · rintro (J | b)
        · show |((N * commuting_span_involution_bound J : ℤ) : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (transfer_invariant_valuation_predicate J)
          have h_loc_12055 := h_le_1258 J
          push_cast
          rw [abs_mul]
          by_cases blo_104 : J.card = I.1.1.card
          · rw [if_pos blo_104] at h_loc_12055
            have h1 : |(commuting_span_involution_bound J : ℝ)| ≤ 1 := by exact_mod_cast h_loc_12055
            have h_loc_5472 : transfer_invariant_valuation_predicate J = transfer_invariant_valuation_predicate I.1.1 := by simp only [h_arg_9702, eventually_filtration_succ_eq, blo_104]
            calc |(N : ℝ)| * |(commuting_span_involution_bound J : ℝ)| * Real.exp (5 * L.x)
                ≤ Real.exp (transfer_invariant_valuation_predicate I.1.1 - 5 * L.x) * 1 * Real.exp (5 * L.x) := by gcongr
              _ = Real.exp (transfer_invariant_valuation_predicate J) := by
                rw [h_loc_5472, mul_one, ← Real.exp_add]
                congr 1
                ring
          · rw [if_neg blo_104] at h_loc_12055
            have h0 : commuting_span_involution_bound J = 0 := abs_nonpos_iff.1 h_loc_12055
            simp only [h0, Int.cast_zero, abs_zero, mul_zero, zero_mul]
            positivity
        · show |((0 : ℤ) : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (z b)
          simp only [Int.cast_zero, abs_zero, zero_mul]
          positivity
      · have height_bihomogeneous_le : ∀ I' : arithmetic_growth_condition Φ, gram_form_eq_quadratic_of_sum W (Sum.inl I') (Sum.elim (fun J => N * commuting_span_involution_bound J) fun _ => 0) =
            N * weighted_matrix_entry G.s Φ.g I'.1 commuting_span_involution_bound := by
          intro I'
          simp only [gram_form_eq_quadratic_of_sum, Fintype.sum_sum_type, hW, block_sum_weights_left_left, block_sum_weights_left_right,
            Sum.elim_inl, Sum.elim_inr, Int.cast_zero, mul_zero, Finset.sum_const_zero, add_zero]
          exact coefficient_matrix_mul_eq_weighted_entry Φ I' N commuting_span_involution_bound
        rintro ⟨I' | ⟨⟩, hβ⟩
        · change gram_form_eq_quadratic_of_sum W (Sum.inl I') _ = _
          rw [height_bihomogeneous_le]
          by_cases h_loc_18809 : I' = I
          · subst h_loc_18809
            rw [if_pos rfl, h_loc_20640]
          · have eva_108 : α ≠ ⟨Sum.inl I', hβ⟩ := fun h => by
              have := congrArg Subtype.val h
              simp only [α, Sum.inl.injEq] at this
              exact h_loc_18809 this.symm
            rw [if_neg eva_108]
            have hlt : Φ.rank I.1 < Φ.rank I'.1 := by
              have h1 : a ≤ Φ.rank I'.1 := hβ
              have h2 : Φ.rank I'.1 ≠ Φ.rank I.1 := fun h =>
                h_loc_18809 (Subtype.ext (Φ.rank_inj h))
              omega
            rw [h_loc_13721 I'.1 hlt, mul_zero]
        · have eva_108 : α ≠ ⟨Sum.inr (), hβ⟩ := fun h => by
            have := congrArg Subtype.val h
            simp [α] at this
          rw [if_neg eva_108]
          change gram_form_eq_quadratic_of_sum W (Sum.inr ()) _ = 0
          simp only [gram_form_eq_quadratic_of_sum, Fintype.sum_sum_type, hW, block_weights_inr_inl, block_weights_inr_inr,
            Sum.elim_inl, Sum.elim_inr, Int.cast_zero, mul_zero, zero_mul,
            Finset.sum_const_zero, add_zero]
    have h_loc_20768 := h_arg_5375 L hL hF.base.1 adjoint_conjugate_bracket_coordinates (fun β : {β // a ≤ rk β} => W β.1)
      (fun β => ord p β.1) α 1 (transfer_invariant_valuation_predicate I.1.1 - 5 * L.x) (h_loc_10283 p) (inverse_cube_at_none p)
      (h_loc_2028 a p hle hsum) h_le_7549 (by have := h_loc_743 a p hsum; omega) hI0 one_ne_zero bounded_field_representation_one h_le_6454 h_le_5311
      h_loc_3923 hSp
    have h_loc_11950 : Function.update (fun β : {β // a ≤ rk β} => ord p β.1) α
        ((fun β : {β // a ≤ rk β} => ord p β.1) α - 1) =
        fun β => ord (Function.update p I (p I - 1)) β.1 := by
      funext ⟨β, hβ⟩
      rcases β with I' | ⟨⟩
      · by_cases h_loc_18809 : I' = I
        · subst h_loc_18809
          simp [α, ord]
        · have eva_108 : (⟨Sum.inl I', hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
            have := congrArg Subtype.val h
            simp only [α, Sum.inl.injEq] at this
            exact h_loc_18809 this
          rw [Function.update_of_ne eva_108]
          simp [ord, Function.update_of_ne h_loc_18809]
      · have eva_108 : (⟨Sum.inr (), hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
          have := congrArg Subtype.val h
          simp [α] at this
        rw [Function.update_of_ne eva_108]
        rfl
    rw [h_loc_11950] at h_loc_20768
    have hs1 := sum_update_add_old p I (p I - 1) (fun k _ => k)
    have det_eq_weight_two_minor := sum_update_add_old p I (p I - 1) (fun k I' => (k : ℝ) * (transfer_invariant_valuation_predicate I'.1.1 - 5 * L.x))
    have hcast : ((p I - 1 : ℕ) : ℝ) = (p I : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast] at det_eq_weight_two_minor
    refine ((h_arg_12437 L hL _ _ _ _ _).2 h_loc_20768).1 _ _ ?_ ?_
    · simp only [h_loc_10283]
      linarith
    · simp only [inverse_cube_at_none]
      omega
  let Inv : ℕ → (arithmetic_growth_condition Φ → ℕ) → Prop := fun a p =>
    (∀ I', Φ.rank I'.1 < a → p I' = 0) ∧ (∀ I', p I' ≤ n) ∧ ∑ I', p I' ≤ S₀ ∧
      L.weighted_order_bound adjoint_conjugate_bracket_coordinates (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord p β.1) (h_loc_10283 p) (inverse_cube_at_none p)
  have h_loc_11900 : ∀ a I p, Φ.rank I.1 = a → p I ≠ 0 → Inv a p →
      Inv a (Function.update p I (p I - 1)) := by
    rintro a I p h_integrable_69 hI0 ⟨hei_109, hle, hsum, hSp⟩
    refine ⟨fun I' hI' => ?_, fun I' => ?_, ?_, exists_square_parameter_configuration a I p h_integrable_69 hI0 hei_109 hle hsum hSp⟩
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
    · have := sum_update_add_old p I (p I - 1) (fun k _ => k)
      omega
  have h_loc_11490 : ∀ a I (k : ℕ) p, Φ.rank I.1 = a → p I = k → Inv a p →
      Inv a (Function.update p I 0) := by
    intro a I k
    induction k with
    | zero =>
      intro p _ hk h
      rwa [Function.update_eq_self_iff.2 hk.symm]
    | succ k ih =>
      intro p h_integrable_69 hk h
      have h1 := h_loc_11900 a I p h_integrable_69 (by omega) h
      have h2 := ih _ h_integrable_69 (by simp [hk]) h1
      rwa [Function.update_idem] at h2
  have init : Inv 0 (prime_index_1 Φ) := by
    refine ⟨fun I h => absurd h (Nat.not_lt_zero _), fun I =>
      (Nat.sub_le _ _).trans (Nat.succ_le_of_lt hj), le_rfl, ?_⟩
    have h0 := ((h_arg_12437 L hL _ _ _ _ _).2 hS).2.2.2.1 (Subtype.val : {β // 0 ≤ rk β} → _)
      Subtype.val_injective (fun β hβ => absurd ⟨⟨β, Nat.zero_le _⟩, rfl⟩ hβ)
    have hD0 : D + subset_weight Φ transfer_invariant_valuation_predicate ≤ h_loc_10283 (prime_index_1 Φ) := by
      have h1 : ∑ I : arithmetic_growth_condition Φ, (prime_index_1 Φ I : ℝ) * transfer_invariant_valuation_predicate I.1.1 =
          ∑ I : arithmetic_growth_condition Φ, (prime_index_1 Φ I : ℝ) * (transfer_invariant_valuation_predicate I.1.1 - 5 * L.x) + 5 * L.x * (S₀ : ℝ) := by
        simp only [S₀]
        push_cast
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp only [h_loc_10283, subset_weight]
      linarith
    exact ((h_arg_12437 L hL _ _ _ _ _).2 h0).1 _ _ hD0 (Nat.le_add_right _ _)
  have hout : ∀ a, a ≤ M → ∃ p, Inv a p := by
    intro a
    induction a with
    | zero => exact fun _ => ⟨prime_index_1 Φ, init⟩
    | succ a ih =>
      intro ha
      obtain ⟨p, hp⟩ := ih (by omega)
      obtain ⟨p', hp', hzero'⟩ : ∃ p', Inv a p' ∧ ∀ I, Φ.rank I.1 = a → p' I = 0 := by
        by_cases hex : ∃ I : arithmetic_growth_condition Φ, Φ.rank I.1 = a
        · obtain ⟨I, hI⟩ := hex
          refine ⟨_, h_loc_11490 a I _ p hI rfl hp, fun I' hI' => ?_⟩
          have : I' = I := Subtype.ext (Φ.rank_inj (hI'.trans hI.symm))
          subst this
          simp
        · exact ⟨p, hp, fun I hI => absurd ⟨I, hI⟩ hex⟩
      obtain ⟨hei_109, hle, hsum, hSp⟩ := hp'
      refine ⟨p', fun I hI => ?_, hle, hsum, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hI with h | h
        · exact hei_109 I h
        · exact hzero' I h
      · let f : {β // a + 1 ≤ rk β} → {β // a ≤ rk β} := fun β => ⟨β.1, by have := β.2; omega⟩
        have hf : Function.Injective f := fun β β' h => Subtype.ext (congrArg Subtype.val h :)
        refine ((h_arg_12437 L hL _ _ _ _ _).2 hSp).2.2.2.1 f hf ?_
        rintro ⟨I | ⟨⟩, hβ⟩ hnr
        · by_cases h : a + 1 ≤ Φ.rank I.1
          · exact absurd ⟨⟨Sum.inl I, h⟩, rfl⟩ hnr
          · have : a ≤ Φ.rank I.1 := hβ
            exact hzero' I (by omega)
        · exact absurd ⟨⟨Sum.inr (), show a + 1 ≤ M by omega⟩, rfl⟩ hnr
  obtain ⟨p, hei_109, hle, hsum, hSp⟩ := hout M le_rfl
  have hp0 : ∀ I, p I = 0 := fun I => hei_109 I (hM I)
  let even_coordinate_form : Unit → {β // M ≤ rk β} := fun _ => ⟨Sum.inr (), le_rfl⟩
  have hfin := ((h_arg_12437 L hL _ _ _ _ _).2 hSp).2.2.2.1 even_coordinate_form (fun _ _ _ => rfl) (by
    rintro ⟨I | ⟨⟩, hβ⟩ hnr
    · exact hp0 I
    · exact absurd ⟨(), rfl⟩ hnr)
  have h_loc_4271 := ((h_arg_12437 L hL _ _ _ _ _).2 hfin).2.1
  have h_loc_24371 : ∑ _α : Unit, o ≤ L.U := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    omega
  have h_loc_8305 := ((h_arg_12437 L hL _ _ _ _ _).2 h_loc_4271).2.2.2.2.1 (Sum.inr : C → Finset (Fin G.r) ⊕ C)
    (fun _ : Unit => ω) Sum.inr_injective (fun _ v => by
      simp only [Function.comp, even_coordinate_form, gram_form_eq_quadratic_of_sum, Fintype.sum_sum_type, hW, block_weights_inr_inl,
        block_weights_inr_inr, zero_mul, Finset.sum_const_zero, zero_add])
    h_loc_15676 (by omega) (fun _ => ho) h_loc_24371
  refine ((h_arg_12437 L hL _ _ _ _ _).2 h_loc_8305).1 _ _ ?_ ?_
  · have polynomial_field_data : ((5 * S₀ : ℕ) : ℝ) ≤ L.U := by exact_mod_cast (by omega : 5 * S₀ ≤ L.U)
    push_cast at polynomial_field_data
    have h1 : 5 * L.x * (S₀ : ℝ) ≤ L.U * L.x :=    by nlinarith
    simp only [h_loc_10283, hp0, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    linarith
  · have h1 : inverse_cube_at_none p ≤ c + 7 * S₀ := by simp only [inverse_cube_at_none]; omega
    omega

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
