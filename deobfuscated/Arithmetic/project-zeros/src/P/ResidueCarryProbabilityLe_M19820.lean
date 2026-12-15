module
public import P.SiegelScaleEstimate_M48164
public import P.EventFunctionalMono_M01626

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.ResidueIntervals
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

private theorem cast_val_eq_of_add_multiple {n m : ℕ} [NeZero m] {a : ZMod n} {f : ZMod m} {k : ℕ}
    (h : (a.val : ℤ) = (f.val : ℤ) + (m : ℤ) * (k : ℤ)) : ((a.val : ℤ) : ZMod m) = f := by
  rw [h]
  push_cast
  simp

private theorem frame_probability_mono {A B : characteristic_locus → Prop} (h : ∀ o, A o → B o) : thi_100 A ≤ thi_100 B :=
  measureReal_mono fun o ho => h o ho

private theorem frame_matrix_mul_add_four {A B C D : characteristic_locus → Prop} (h : ∀ o, A o → B o ∨ C o ∨ D o) :
    thi_100 A ≤ thi_100 B + thi_100 C + thi_100 D := by
  unfold thi_100
  calc IntegralFieldRealization.real {o | A o} ≤ IntegralFieldRealization.real ({o | B o} ∪ {o | C o} ∪ {o | D o}) :=
        measureReal_mono fun o ho => by rcases h o ho with h | h | h <;> simp [h]
    _ ≤ IntegralFieldRealization.real ({o | B o} ∪ {o | C o}) + IntegralFieldRealization.real {o | D o} := measureReal_union_le _ _
    _ ≤ _ := add_le_add (measureReal_union_le _ _) le_rfl

private theorem card_add_overflow_bound {Q q : ℕ} (h_loc_1783 : q ≤ Q) :
    ((Finset.range Q ×ˢ Finset.range q).filter fun c : ℕ × ℕ => Q ≤ c.1 + c.2).card * 2 ≤ q * q := by
  rw [Finset.card_filter, Finset.sum_product_right]
  have hj : ∀ j ∈ Finset.range q, (∑ i ∈ Finset.range Q, if Q ≤ i + j then 1 else 0) = j := by
    intro j hj
    rw [Finset.mem_range] at hj
    rw [← Finset.card_filter]
    have e : (Finset.range Q).filter (fun i => Q ≤ i + j) = Finset.Ico (Q - j) Q := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [e, Nat.card_Ico]
    omega
  rw [Finset.sum_congr rfl hj, Finset.sum_range_id_mul_two]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

private theorem residue_carry_probability_le {Q q : ℕ} [NeZero Q] [NeZero q] (h_loc_1783 : q ≤ Q) {Z : characteristic_locus → ZMod Q × ZMod q}
    (int_109 : siegel_uniformization_1 Z) : thi_100 (fun o => Q ≤ (Z o).1.val + (Z o).2.val) ≤ (q : ℝ) / (2 * Q) := by
  set f : ZMod Q × ZMod q → ℕ × ℕ := fun p => (p.1.val, p.2.val) with hf
  have hs : ∀ o, (f ∘ Z) o ∈ Finset.range Q ×ˢ Finset.range q := fun o => by
    simp only [Function.comp, hf, Finset.mem_product, Finset.mem_range]
    exact ⟨ZMod.val_lt _, ZMod.val_lt _⟩
  have e := FiniteMeasureModels.frame_predicate_rename (int_109.1.comp f) (fun c : ℕ × ℕ => Q ≤ c.1 + c.2) hs
  rw [Finset.filter_congr_decidable] at e
  have h_ne_zero_368 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have tan_101 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hc : ∀ c ∈ Finset.range Q ×ˢ Finset.range q, thi_100 (fun o => (f ∘ Z) o = c) = 1 / ((Q : ℝ) * q) := by
    rintro ⟨i, j⟩ hc
    simp only [Finset.mem_product, Finset.mem_range] at hc
    rw [FiniteMeasureModels.frame_matrix_congr (B := fun o => Z o = ((i : ZMod Q), (j : ZMod q))), int_109.2, Fintype.card_prod,
      ZMod.card, ZMod.card]
    · push_cast; rfl
    · intro o
      simp only [Function.comp, hf, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2⟩
        refine Prod.ext ?_ ?_
        · rw [← h1, ZMod.natCast_zmod_val]
        · rw [← h2, ZMod.natCast_zmod_val]
      · intro h
        rw [h]
        exact ⟨ZMod.val_cast_of_lt hc.1, ZMod.val_cast_of_lt hc.2⟩
  refine (le_of_eq e).trans ?_
  rw [Finset.sum_congr rfl fun c hc' => hc c (Finset.mem_filter.1 hc').1, Finset.sum_const, nsmul_eq_mul]
  have hk : ((((Finset.range Q ×ˢ Finset.range q).filter fun c : ℕ × ℕ => Q ≤ c.1 + c.2).card : ℕ) : ℝ) * 2 ≤
      (q : ℝ) * q := by exact_mod_cast card_add_overflow_bound h_loc_1783
  have h_loc_19535 : (q : ℝ) ≤ Q := by exact_mod_cast h_loc_1783
  have key : ((((Finset.range Q ×ˢ Finset.range q).filter fun c : ℕ × ℕ => Q ≤ c.1 + c.2).card : ℕ) : ℝ) *
      (1 / ((Q : ℝ) * q)) ≤ (q : ℝ) / (2 * Q) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  exact key

theorem uniform_pair_residue_bound {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
    [∀ α, NeZero (q α)] {A : characteristic_locus → ∀ α, ZMod (Q α)} {X : characteristic_locus → ∀ α, ZMod (q α)} (hU : siegel_uniformization_1 (exi_114 A X))
    {m : ℕ} [NeZero m] {τ : ℝ} (hτ : τ ≤ 1) (hm : ∀ α, 10 * (m : ℝ) ≤ τ * q α)
    (hQ : ∀ α, (q α : ℝ) ≤ τ * Q α) :
    ∃ E E' : characteristic_locus → σ → ZMod m, siegel_uniformization_1 (exi_114 E E') ∧
      (∀ α, thi_100 (fun o => E o α ≠ derivation_residue_set m (fun o' => ((A o' α).val : ℤ)) o) ≤ τ) ∧
      (∀ α, thi_100 (fun o => E' o α ≠ derivation_residue_set m (fun o' => ((X o' α).val : ℤ)) o) ≤ τ) ∧
      ∀ α, thi_100 (fun o => E o α + E' o α ≠ derivation_residue_set m (fun o' => ((combine_residue_families_1 (A o') (X o') α).val : ℤ)) o) ≤ τ := by
  classical
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have tan_101 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_ne_zero_368 : ∀ α, (0 : ℝ) < Q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
  have h_le_4907 : ∀ α, 0 < τ := fun α => by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (tan_101 α).le
    linarith [hm α]
  have parabolic_lie_automorphism_iff_real : ∀ α, (m : ℝ) ≤ q α := fun α => by nlinarith [hm α, tan_101 α, h_le_4907 α]
  have h_loc_1783 : ∀ α, (q α : ℝ) ≤ Q α := fun α => by nlinarith [hQ α, h_ne_zero_368 α, h_le_4907 α]
  have h_le_2770 : ∀ α, m ≤ q α := fun α => by exact_mod_cast parabolic_lie_automorphism_iff_real α
  have h_le_1144 : ∀ α, q α ≤ Q α := fun α => by exact_mod_cast h_loc_1783 α
  have hbq : ∀ α, (m : ℝ) / q α ≤ τ / 10 := fun α => by
    rw [div_le_iff₀ (tan_101 α)]; linarith [hm α]
  have h_loc_24222 : ∀ α, (m : ℝ) / Q α ≤ τ / 10 := fun α =>
    (div_le_div_of_nonneg_left (by positivity) (tan_101 α) (h_loc_1783 α)).trans (hbq α)
  obtain ⟨F, F', K, K', double_le_scaled_pow, hA, hX⟩ :=
    MatrixSplittingConditions.exists_residue_quotient_decomposition hU (m := m) (fun α => (h_le_2770 α).trans (h_le_1144 α)) h_le_2770
  obtain ⟨h_monic_23, h_mem_618, hI⟩ := uniform_pair_iff.1 double_le_scaled_pow
  have hP : siegel_uniformization_1 (exi_114 F F') := uniform_pair_iff.2 ⟨FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_monic_23, FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_mem_618,
    hI.mono (FiniteMeasureModels.observable_relation_prime_power_zero_one F K) (FiniteMeasureModels.observable_relation_prime_power_zero_one F' K')⟩
  have hw : ∀ α, thi_100 (fun o => Q α ≤ (A o α).val + (X o α).val) ≤ τ / 2 := by
    intro α
    let g : ((∀ α, ZMod (Q α)) × ∀ α, ZMod (q α)) →+ ZMod (Q α) × ZMod (q α) :=
      (Pi.evalAddMonoidHom (fun α => ZMod (Q α)) α).prodMap (Pi.evalAddMonoidHom (fun α => ZMod (q α)) α)
    have hg : Function.Surjective g := by
      rintro ⟨a, x⟩
      exact ⟨(Pi.single α a, Pi.single α x), by simp [g]⟩
    have int_109 : siegel_uniformization_1 (fun o => (A o α, X o α)) := siegel_uniformization_1.comp hU (prime_condition_of_surjective g hg)
    refine (residue_carry_probability_le (h_le_1144 α) int_109).trans ?_
    rw [div_le_iff₀ (by linarith [h_ne_zero_368 α])]
    nlinarith [hQ α]
  refine ⟨F, F', hP, fun α => ?_, fun α => ?_, fun α => ?_⟩
  · refine (frame_probability_mono ?_).trans ((hA α).trans ((h_loc_24222 α).trans (by linarith [h_le_4907 α])))
    intro o ho he
    have lie_bracket_eq_zero_of_ne : ((A o α).val : ℤ) = ((F o α).val : ℤ) + (m : ℤ) * ((K o α : ℕ) : ℤ) := he
    exact ho (cast_val_eq_of_add_multiple lie_bracket_eq_zero_of_ne).symm
  · refine (frame_probability_mono ?_).trans ((hX α).trans ((hbq α).trans (by linarith [h_le_4907 α])))
    intro o ho he
    have lie_bracket_eq_zero_of_ne : ((X o α).val : ℤ) = ((F' o α).val : ℤ) + (m : ℤ) * ((K' o α : ℕ) : ℤ) := he
    exact ho (cast_val_eq_of_add_multiple lie_bracket_eq_zero_of_ne).symm
  · refine (frame_matrix_mul_add_four (B := fun o => exists_uniform_adjoint_residual_bound (fun o => A o α) o ≠ exists_uniform_adjoint_residual_bound (fun o => F o α) o + (m : ℤ) * ((K o α : ℕ) : ℤ))
      (C := fun o => exists_uniform_adjoint_residual_bound (fun o => X o α) o ≠ exists_uniform_adjoint_residual_bound (fun o => F' o α) o + (m : ℤ) * ((K' o α : ℕ) : ℤ))
      (D := fun o => Q α ≤ (A o α).val + (X o α).val) ?_).trans ?_
    · intro o ho
      by_contra hn
      simp only [not_or, ne_eq, not_not, not_le] at hn
      obtain ⟨h1, h2, h3⟩ := hn
      have h_loc_21736 : ((A o α).val : ℤ) = ((F o α).val : ℤ) + (m : ℤ) * ((K o α : ℕ) : ℤ) := h1
      have h2' : ((X o α).val : ℤ) = ((F' o α).val : ℤ) + (m : ℤ) * ((K' o α : ℕ) : ℤ) := h2
      have hxv : ((((X o α).val : ℕ) : ZMod (Q α))).val = (X o α).val :=
        ZMod.val_cast_of_lt (lt_of_lt_of_le (ZMod.val_lt _) (h_le_1144 α))
      have wed_100 : (combine_residue_families_1 (A o) (X o) α).val = (A o α).val + (X o α).val := by
        show (A o α + (((X o α).val : ℕ) : ZMod (Q α))).val = _
        rw [ZMod.val_add_of_lt (by rw [hxv]; exact h3), hxv]
      apply ho
      show F o α + F' o α = ((((combine_residue_families_1 (A o) (X o) α).val : ℕ) : ℤ) : ZMod m)
      rw [wed_100, Nat.cast_add, Int.cast_add, cast_val_eq_of_add_multiple h_loc_21736, cast_val_eq_of_add_multiple h2']
    · linarith [hA α, hX α, hw α, h_loc_24222 α, hbq α, h_le_4907 α]

end ExtendedRiemannHypothesis_1.Full_1.ResidueIntervals
