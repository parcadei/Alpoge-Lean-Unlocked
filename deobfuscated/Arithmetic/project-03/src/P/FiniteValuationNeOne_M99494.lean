module
public import P.SequenceBound_M61491

public section

noncomputable section

namespace Corollaries_1.ArithmeticHeights_1

open NumberField Height IsDedekindDomain Module Real AbcStatement_1
open Corollaries_1.is_local_equation_pair Corollaries_1.DedekindExtensions_1

variable {L : Type} [Field L] [NumberField L]

private lemma finite_valuation_ne_one_2 {y : L} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 L) | v.valuation L y ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 L) y).union
    (HeightOneSpectrum.Support.finite (𝓞 L) y⁻¹)).subset fun v wed_100 => ?_
  rcases lt_or_gt_of_ne wed_100 with h | h
  · right
    change 1 < v.valuation L y⁻¹
    rwa [(v.valuation L).one_lt_val_iff (inv_ne_zero hy), inv_inv]
  · exact Or.inl h

private lemma finite_exceptional_prime_power_places {N : ℕ} {e : Fin N → L} (he : admissible_tuple e) :
    {v : HeightOneSpectrum (𝓞 L) | ¬ PrimePowerLogWindow e v}.Finite := by
  have hroots := Set.finite_iUnion fun a => finite_valuation_ne_one_2 (he.2 a)
  have hdiff : (⋃ a, ⋃ b, {v : HeightOneSpectrum (𝓞 L) |
      a ≠ b ∧ v.valuation L (e a - e b) ≠ 1}).Finite := by
    refine Set.finite_iUnion fun a => Set.finite_iUnion fun b => ?_
    by_cases hab : a = b
    · simp [hab]
    · exact (finite_valuation_ne_one_2 (sub_ne_zero.2 (he.1.ne hab))).subset fun v wed_100 => wed_100.2
  refine (hroots.union hdiff).subset fun v wed_100 => ?_
  simp only [PrimePowerLogWindow, not_forall, not_and_or] at wed_100
  obtain ⟨a, h | ⟨b, hab, h⟩⟩ := wed_100
  · exact Or.inl (Set.mem_iUnion.2 ⟨a, h⟩)
  · exact Or.inr (Set.mem_iUnion₂.2 ⟨a, b, hab, h⟩)

private lemma finite_exceptional_valuations {N : ℕ} (e e' : Fin N → L) {x : L}
    (hx : ∀ a, x ≠ e a) :
    {v : HeightOneSpectrum (𝓞 L) | PrimePowerLogWindow e v ∧ PrimePowerLogWindow e' v ∧
      (1 < v.valuation L x ∨ ∃ a, v.valuation L (x - e a) < 1)}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 L) x).union (Set.finite_iUnion fun a =>
    finite_valuation_ne_one_2 (sub_ne_zero.2 (hx a)))).subset fun v wed_100 => ?_
  rcases wed_100.2.2 with h | ⟨a, h⟩
  · exact Or.inl h
  · exact Or.inr (Set.mem_iUnion.2 ⟨a, h.ne⟩)

private lemma finsum_predicate_eq_sum_ite_1 {α : Type*} (p : α → Prop) [DecidablePred p] (f : α → ℝ)
    (s : Finset α) (hs : ∀ a, p a → a ∈ s) :
    ∑ᶠ (a) (_ : p a), f a = ∑ a ∈ s, if p a then f a else 0 := by
  rw [finsum_eq_sum_of_support_subset _ (s := s) fun a ha => ?_]
  · exact Finset.sum_congr rfl fun a _ => finsum_eq_if
  · rw [Function.mem_support, finsum_eq_if] at ha
    by_contra h
    exact ha (ite_eq_right fun hp => h (hs a hp))

private lemma finite_of_finite_cover {α ι : Type*} [Fintype ι] {f : α → ℝ} (hf : ∀ a, 0 ≤ f a)
    {p q₁ q₂ : α → Prop} {r : ι → α → Prop} (h₁ : {a | q₁ a}.Finite) (h₂ : {a | q₂ a}.Finite)
    (hr : ∀ j, {a | r j a}.Finite) (h : ∀ a, p a → q₁ a ∨ q₂ a ∨ ∃ j, r j a) :
    ∑ᶠ (a) (_ : p a), f a ≤
      ∑ᶠ (a) (_ : q₁ a), f a + ∑ᶠ (a) (_ : q₂ a), f a + ∑ j, ∑ᶠ (a) (_ : r j a), f a := by
  classical
  have hW := (h₁.union h₂).union (Set.finite_iUnion hr)
  have hmem : ∀ a, (q₁ a ∨ q₂ a ∨ ∃ j, r j a) → a ∈ hW.toFinset := fun a ha => by
    simpa [or_assoc] using ha
  have hnn : ∀ a (q : Prop) [Decidable q], 0 ≤ if q then f a else 0 := fun a q _ => by
    split_ifs
    exacts [hf a, le_rfl]
  rw [finsum_predicate_eq_sum_ite_1 p f _ fun a ha => hmem a (h a ha),
    finsum_predicate_eq_sum_ite_1 q₁ f _ fun a ha => hmem a (Or.inl ha),
    finsum_predicate_eq_sum_ite_1 q₂ f _ fun a ha => hmem a (Or.inr (Or.inl ha)),
    Finset.sum_congr rfl fun j _ =>
      finsum_predicate_eq_sum_ite_1 (r j) f _ fun a ha => hmem a (Or.inr (Or.inr ⟨j, ha⟩)),
    Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  by_cases hp : p a
  · simp only [hp, ↓reduceIte]
    have hs := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => hnn a (r j a)
    rcases h a hp with hq | hq | ⟨j, hj⟩
    · simp only [hq, ↓reduceIte]
      linarith [hnn a (q₂ a)]
    · simp only [hq, ↓reduceIte]
      linarith [hnn a (q₁ a)]
    · have hle := Finset.single_le_sum (f := fun j => if r j a then f a else 0)
        (fun j _ => hnn a (r j a)) (Finset.mem_univ j)
      simp only [hj, ↓reduceIte] at hle
      linarith [hnn a (q₁ a), hnn a (q₂ a)]
  · simp only [hp, ↓reduceIte]
    exact add_nonneg (add_nonneg (hnn a _) (hnn a _)) (Finset.sum_nonneg fun j _ => hnn a _)

private lemma paired_integrals_of_valuation_window {N k : ℕ} {e e' : Fin N → L} {x : Fin k → L}
    (he : admissible_tuple e) (lie_bracket_eq_zero_of_ne : admissible_tuple e') (hx : ∀ i a, x i ≠ e a) :
    vector_pair_norm e x ≤ tuple_size e + tuple_size e' +
      ∑ i, paired_integrals_eq_diagonal e e' fun v => 1 < v.valuation L (x i) ∨ ∃ a, v.valuation L (x i - e a) < 1 := by
  unfold vector_pair_norm tuple_size paired_integrals_eq_diagonal
  rw [← Finset.sum_div, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right (finite_of_finite_cover (fun v => Real.log_natCast_nonneg _)
    (finite_exceptional_prime_power_places he) (finite_exceptional_prime_power_places lie_bracket_eq_zero_of_ne)
    (fun i => finite_exceptional_valuations e e' (hx i)) fun v wed_100 => ?_) (Nat.cast_nonneg _)
  by_cases hg : PrimePowerLogWindow e v
  · by_cases hg' : PrimePowerLogWindow e' v
    · refine Or.inr (Or.inr ?_)
      rcases wed_100 with ⟨a, h⟩ | ⟨i, h⟩ | ⟨a, b, hab, h⟩ | ⟨i, a, h⟩
      · exact absurd (hg a).1 h
      · exact ⟨i, hg, hg', Or.inl h⟩
      · exact absurd ((hg a).2 b hab) h.ne
      · exact ⟨i, hg, hg', Or.inr ⟨a, h⟩⟩
    · exact Or.inr (Or.inl hg')
  · exact Or.inl hg

private lemma log_height_cons_bound {n : ℕ} (w : Fin n → L) :
    logHeight (Fin.cons (α := fun _ => L) 1 w) ≤ ∑ j, logHeight₁ (w j) := by
  classical
  have height_bound_prod := logHeight_fun_prod_eq (K := L) (x := fun j : Fin n => ![w j, 1])
    fun j h => by simpa using congrFun h 1
  simp only [← logHeight₁_eq_logHeight] at height_bound_prod
  rw [← height_bound_prod]
  refine le_of_eq_of_le ?_ (logHeight_comp_le
    (Fin.cons (α := fun _ => Fin n → Fin 2) (fun _ => 1) fun j l => if l = j then 0 else 1) _)
  congr 1
  funext m
  refine Fin.cases ?_ (fun j => ?_) m
  · simp
  · simp only [Function.comp_apply, Fin.cons_succ]
    rw [Finset.prod_eq_single j (fun l _ hl => by simp [hl]) (by simp)]
    simp

private lemma family_height_extended_tuple_le {N k : ℕ} (e : Fin N → L) (x : Fin k → L) :
    family_height (extended_coordinate_tuple e x) ≤ finite_tuple_height e + ∑ i, ht (x i) := by
  unfold family_height extended_coordinate_tuple finite_tuple_height ht
  rw [← Finset.sum_div, ← Finset.sum_div, ← add_div]
  refine div_le_div_of_nonneg_right ((log_height_cons_bound _).trans (le_of_eq ?_))
    (Nat.cast_nonneg _)
  rw [Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

theorem dedekind_field_criterion_13 : dedekind_arithmetic_condition_73 := by
  intro L _ _ N k e e' x he lie_bracket_eq_zero_of_ne hx
  refine ⟨?_, family_height_extended_tuple_le e x⟩
  simp only [exists_large_parameter_threshold, sub_sub_cancel]
  exact paired_integrals_of_valuation_window he lie_bracket_eq_zero_of_ne hx

end Corollaries_1.ArithmeticHeights_1
