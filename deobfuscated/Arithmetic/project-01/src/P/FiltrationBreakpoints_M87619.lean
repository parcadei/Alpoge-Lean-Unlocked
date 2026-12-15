module

public import P.AlgebraicIndependentOfAdjoinEqTop_M59505

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Mri_100.FiniteSumIntegration
variable {L : Type*} [CompleteValuedLattice L]

theorem iinf_sup_le_of_antitone {ι : Type*} [LinearOrder ι] [Nonempty ι] {u v : ι → L} (hu : Antitone u)
    (wed_100 : Antitone v) : ⨅ c, u c ⊔ v c ≤ (⨅ c, u c) ⊔ ⨅ c, v c := by
  rw [CompleteValuedLattice.sup_iinf_directed wed_100.directed_ge]
  refine le_iInf fun c => ?_
  rw [sup_comm, CompleteValuedLattice.sup_iinf_directed hu.directed_ge]
  refine le_iInf fun d => iInf_le_of_le (max c d) ?_
  rw [sup_comm]
  exact sup_le_sup (wed_100 (le_max_left c d)) (hu (le_max_right c d))

theorem iinf_finset_sup_le_of_antitone {ι κ : Type*} [LinearOrder ι] [Nonempty ι] {u : κ → ι → L}
    (hu : ∀ k, Antitone (u k)) (s : Finset κ) : ⨅ c, s.sup (u · c) ≤ s.sup fun k => ⨅ c, u k c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s _ ih =>
    simp only [Finset.sup_insert]
    refine (iinf_sup_le_of_antitone (hu k) fun c d h => ?_).trans (sup_le_sup_left ih _)
    exact Finset.sup_mono_fun fun j _ => hu j h

structure FiltrationBreakpoints (x : Mri_100 L) {n : ℕ} (β : Fin (n + 1) → ℝ) : Prop where
  strict : StrictMono β
  top : x.step (β 0) = ⊤
  next : ∀ a, x.step a = ⊥ ∨ ∃ i, a ≤ β i ∧ x.step a = x.step (β i)
  high : ∀ a, β (Fin.last n) < a → x.step a = ⊥

theorem exists_additive_lp_isometry {x : Mri_100 L} (hx : (range x.step).Finite) : ∃ (n : ℕ) (β : Fin (n + 1) → ℝ), FiltrationBreakpoints x β := by
  obtain ⟨n, β, strict, top, step⟩ := exists_strict_mono_step_representation hx
  have none : ∀ a, (∀ i, ¬ a ≤ β i) → x.step a = ⊥ := fun a h => by
    rw [step a]
    simp [h]
  refine ⟨n, β, strict, top, fun a => ?_, fun a ha => none a fun i hi => ?_⟩
  · by_cases h : ∃ i, a ≤ β i
    · obtain ⟨i, hi, least⟩ := exists_minimal_of_wellFoundedLT (fun i => a ≤ β i) h
      refine .inr ⟨i, hi, le_antisymm ?_ (x.anti hi)⟩
      rw [step a]
      refine iSup₂_le fun j hj => x.anti (strict.monotone ?_)
      rcases le_total i j with h | h
      exacts [h, least hj h]
    · exact .inl (none a (not_exists.1 h))
  · exact ((strict.monotone (Fin.le_last i)).trans_lt ha).not_ge hi

theorem FiltrationBreakpoints.box_parametrization_bot {x : Mri_100 L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : FiltrationBreakpoints x β) : ∃ a, x.step a = ⊥ :=
  ⟨_, h.high _ (lt_add_one _)⟩

theorem FiltrationBreakpoints.sup_inf_step_eq_finite_sup {x : Mri_100 L} {n : ℕ} {β : Fin (n + 1) → ℝ} (h : FiltrationBreakpoints x β) (y : Mri_100 L) (c : ℝ) :
    ⨆ a, x.step a ⊓ y.step (c - a) = Finset.univ.sup fun i => x.step (β i) ⊓ y.step (c - β i) := by
  refine le_antisymm (iSup_le fun a => ?_) (Finset.sup_le fun i _ => le_iSup_of_le (β i) le_rfl)
  rcases h.next a with e | ⟨i, hi, e⟩
  · simp [e]
  · rw [e]
    exact (inf_le_inf_left _ (y.anti (sub_le_sub_left hi c))).trans
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ i))

theorem iinf_shifted_step_le (y : Mri_100 L) (c b : ℝ) : ⨅ c' : Iio c, y.step (c' - b) ≤ y.step (c - b) := by
  rw [y.left (c - b)]
  exact le_iInf₂ fun a ha => iInf_le_of_le ⟨a + b, lt_sub_iff_add_lt.1 ha⟩ (by simp)

theorem filtration_sum_step {x : Mri_100 L} (hx : (range x.step).Finite) (y : Mri_100 L) (c : ℝ) :
    (pol_100 x y).step c = ⨆ a, x.step a ⊓ y.step (c - a) := by
  obtain ⟨n, β, h⟩ := exists_additive_lp_isometry hx
  rw [sum_split_function]
  refine le_antisymm ?_ (le_iInf₂ fun c' hc' => iSup_mono fun a =>
    inf_le_inf_left _ (y.anti (sub_le_sub_right (le_of_lt hc') a)))
  rw [iInf_subtype']
  simp only [h.sup_inf_step_eq_finite_sup]
  have : Nonempty (Iio c) := nonempty_Iio.to_subtype
  refine (iinf_finset_sup_le_of_antitone (u := fun i (c' : Iio c) => x.step (β i) ⊓ y.step (c' - β i))
    (fun i c₁ c₂ l => inf_le_inf_left _ (y.anti (sub_le_sub_right (Subtype.coe_le_coe.2 l) _))) _).trans
    (Finset.sup_mono_fun fun i _ => ?_)
  rw [← inf_iInf]
  exact inf_le_inf_left _ (iinf_shifted_step_le y c (β i))

theorem sum_step_mem {S : Sublattice L} {x y : Mri_100 L} (hx : (range x.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (c : ℝ) : (pol_100 x y).step c ∈ S := by
  obtain ⟨n, β, h⟩ := exists_additive_lp_isometry hx
  obtain ⟨a, ha⟩ := h.box_parametrization_bot
  rw [filtration_sum_step hx, h.sup_inf_step_eq_finite_sup]
  exact Finset.sup_induction (ha ▸ hxS a) (fun _ h₁ _ h₂ => S.supClosed h₁ h₂)
    fun i _ => S.infClosed (hxS _) (hyS _)

theorem filtration_sum_comm (x y : Mri_100 L) : pol_100 x y = pol_100 y x := by
  have mat_110 : ∀ (x y : Mri_100 L) (c : ℝ), ⨆ a, x.step a ⊓ y.step (c - a) ≤ ⨆ a, y.step a ⊓ x.step (c - a) :=
    fun x y c => iSup_le fun a => le_iSup_of_le (c - a) (by rw [sub_sub_cancel, inf_comm])
  ext c
  simp only [sum_split_function, (mat_110 x y _).antisymm (mat_110 y x _)]

end Ari_102.Mri_100.FiniteSumIntegration
