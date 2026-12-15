module

public import P.AlgebraicIndependentOfAdjoinEqTop_M59505

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Mri_100.FiniteSumIntegration
variable {L : Type*} [CompleteValuedLattice L]

theorem iinf_sup_le_of_antitone {ι : Type*} [LinearOrder ι] [Nonempty ι] {u v : ι → L}
    (hu : Antitone u) (wed_100 : Antitone v) : ⨅ c, u c ⊔ v c ≤ (⨅ c, u c) ⊔ ⨅ c, v c := by
  have h1 : ⨅ c, u c ⊔ v c ≤ ⨅ c, ⨅ d, u c ⊔ v d :=
    le_iInf₂ fun c d => (iInf_le _ (max c d)).trans
      (sup_le_sup (hu (le_max_left c d)) (wed_100 (le_max_right c d)))
  refine h1.trans (le_of_eq ?_)
  simp_rw [← CompleteValuedLattice.sup_iinf_directed wed_100.directed_ge, sup_comm _ (⨅ d, v d)]
  exact (CompleteValuedLattice.sup_iinf_directed hu.directed_ge _).symm

theorem iinf_finset_sup_le_of_antitone {ι κ : Type*} [LinearOrder ι] [Nonempty ι] {u : κ → ι → L}
    (hu : ∀ k, Antitone (u k)) (s : Finset κ) :
    ⨅ c, s.sup (u · c) ≤ s.sup fun k => ⨅ c, u k c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    simp only [Finset.sup_insert]
    have hs : Antitone fun c => s.sup (u · c) := fun a b h =>
      Finset.sup_mono_fun fun j _ => hu j h
    exact (iinf_sup_le_of_antitone (hu k) hs).trans (sup_le_sup_left ih _)

structure FiltrationBreakpoints (x : Mri_100 L) {n : ℕ} (β : Fin (n + 1) → ℝ) : Prop where
  strict : StrictMono β
  top : x.step (β 0) = ⊤
  next : ∀ a, x.step a = ⊥ ∨ ∃ i, a ≤ β i ∧ x.step a = x.step (β i)
  high : ∀ a, β (Fin.last n) < a → x.step a = ⊥

theorem exists_additive_lp_isometry {x : Mri_100 L} (hx : (range x.step).Finite) :
    ∃ (n : ℕ) (β : Fin (n + 1) → ℝ), FiltrationBreakpoints x β := by
  classical
  obtain ⟨n, β, hβ, h0, hx⟩ := exists_strict_mono_step_representation hx
  refine ⟨n, β, hβ, h0, fun a => ?_, fun a ha => ?_⟩
  · by_cases h : ∃ i, a ≤ β i
    · right
      set t := Finset.univ.filter fun i => a ≤ β i
      have ht : t.Nonempty := let ⟨i, hi⟩ := h; ⟨i, by simp [t, hi]⟩
      have hm := (Finset.mem_filter.1 (t.min'_mem ht)).2
      refine ⟨t.min' ht, hm, le_antisymm ?_ (x.anti hm)⟩
      rw [hx a]
      refine iSup₂_le fun j hj => x.anti (hβ.monotone (t.min'_le j ?_))
      simp [t, hj]
    · left
      push Not at h
      rw [hx a]
      exact le_bot_iff.1 (iSup₂_le fun j hj => absurd hj (not_le.2 (h j)))
  · rw [hx a]
    refine le_bot_iff.1 (iSup₂_le fun j hj => absurd hj (not_le.2 ?_))
    exact lt_of_le_of_lt (hβ.monotone (Fin.le_last j)) ha

theorem FiltrationBreakpoints.box_parametrization_bot {x : Mri_100 L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : FiltrationBreakpoints x β) :
    ∃ a, x.step a = ⊥ :=
  ⟨β (Fin.last n) + 1, h.high _ (lt_add_one _)⟩

theorem FiltrationBreakpoints.sup_inf_step_eq_finite_sup {x : Mri_100 L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : FiltrationBreakpoints x β) (y : Mri_100 L)
    (c : ℝ) : ⨆ a, x.step a ⊓ y.step (c - a) =
      Finset.univ.sup fun i => x.step (β i) ⊓ y.step (c - β i) := by
  refine le_antisymm (iSup_le fun a => ?_)
    (Finset.sup_le fun i _ => le_iSup (fun a => x.step a ⊓ y.step (c - a)) (β i))
  rcases h.next a with h0 | ⟨i, hi, he⟩
  · simp [h0]
  · rw [he]
    refine le_trans (inf_le_inf_left _ (y.anti ?_)) 
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ i))
    linarith

theorem iinf_shifted_step_le (y : Mri_100 L) (c b : ℝ) : ⨅ c' : Iio c, y.step (c' - b) ≤ y.step (c - b) := by
  rw [y.left (c - b)]
  refine le_iInf₂ fun d hd => (iInf_le _ ⟨d + b, ?_⟩).trans (by simp)
  simp only [mem_Iio] at hd ⊢
  linarith

theorem filtration_sum_step {x : Mri_100 L} (hx : (range x.step).Finite) (y : Mri_100 L) (c : ℝ) :
    (pol_100 x y).step c = ⨆ a, x.step a ⊓ y.step (c - a) := by
  obtain ⟨n, β, h⟩ := exists_additive_lp_isometry hx
  rw [sum_split_function]
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => iSup_mono fun a =>
    inf_le_inf_left _ (y.anti (by simp only [mem_Iio] at hc'; linarith)))
  rw [h.sup_inf_step_eq_finite_sup, iInf_subtype']
  simp_rw [h.sup_inf_step_eq_finite_sup]
  have : Nonempty (Iio c) := ⟨⟨c - 1, by simp⟩⟩
  refine (iinf_finset_sup_le_of_antitone (u := fun i (c' : Iio c) => x.step (β i) ⊓ y.step (c' - β i))
    (fun i a b hab => inf_le_inf_left _ (y.anti (by
      have : (a : ℝ) ≤ b := hab
      linarith))) _).trans (Finset.sup_mono_fun fun i _ => ?_)
  exact le_inf (iInf_le_of_le ⟨c - 1, by simp⟩ inf_le_left)
    ((iInf_mono fun _ => inf_le_right).trans (iinf_shifted_step_le y c (β i)))

theorem sum_step_mem {S : Sublattice L} {x y : Mri_100 L} (hx : (range x.step).Finite)
    (hxS : ∀ a, x.step a ∈ S) (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (pol_100 x y).step c ∈ S := by
  obtain ⟨n, β, h⟩ := exists_additive_lp_isometry hx
  rw [filtration_sum_step hx, h.sup_inf_step_eq_finite_sup]
  exact S.supClosed.finsetSup_mem Finset.univ_nonempty fun i _ => S.infClosed (hxS _) (hyS _)

private theorem sup_inf_convolution_swap_le (x y : Mri_100 L) (c : ℝ) :
    ⨆ a, x.step a ⊓ y.step (c - a) ≤ ⨆ a, y.step a ⊓ x.step (c - a) :=
  iSup_le fun a => le_iSup_of_le (c - a) (by rw [sub_sub_cancel, inf_comm])

theorem filtration_sum_comm (x y : Mri_100 L) : pol_100 x y = pol_100 y x := by
  ext c
  simp only [sum_split_function]
  exact le_antisymm (iInf₂_mono fun c' _ => sup_inf_convolution_swap_le x y c')
    (iInf₂_mono fun c' _ => sup_inf_convolution_swap_le y x c')

end Ari_102.Mri_100.FiniteSumIntegration
