module

public import P.ExistsMaximalIdealOfValuation_M49636
public import P.FiltrationBreakpoints_M87619
public import P.InsertLeastUpdate_M20270

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Mri_100.FiniteSumIntegration
variable {L : Type*} [CompleteValuedLattice L]

theorem filtration_degree_of_threshold_steps {ι : Type*} [DecidableEq ι] [Fintype ι] {deg : L → ℝ} {F : Finset ι → L} (h0 : deg (F ∅) = 0)
    (top : F Finset.univ = ⊤) {z : Mri_100 L} {f : ι → ℝ} (step : ∀ a, z.step a = F (Finset.univ.filter (a ≤ f ·))) :
    filtration_degree deg z = ∫ a, finset_functional (fun D => deg (F D)) f a := by
  have e : finset_functional (fun D => deg (F D)) f = fun a => deg (z.step a) - if a ≤ 0 then deg ⊤ else 0 := by
    funext a
    rw [finset_functional, step, top]
  have int := integrable_finset_functional (g := fun D => deg (F D)) h0 f
  rw [e] at int ⊢
  exact integral_split_at_zero int

section FiniteSetWithZeroAndFinset
variable {x y : Mri_100 L} {n m : ℕ} {β : Fin (n + 1) → ℝ} {γ : Fin (m + 1) → ℝ}

def eli_100 (x y : Mri_100 L) (β : Fin (n + 1) → ℝ) (γ : Fin (m + 1) → ℝ) (D : Finset (Fin (n + 1) × Fin (m + 1))) : L :=
  D.sup fun p => x.step (β p.1) ⊓ y.step (γ p.2)

theorem inf_step_le_elimination_bound {D : Finset (Fin (n + 1) × Fin (m + 1))} {p : Fin (n + 1) × Fin (m + 1)} (hp : p ∈ D) :
    x.step (β p.1) ⊓ y.step (γ p.2) ≤ eli_100 x y β γ D :=
  Finset.le_sup (f := fun p : Fin (n + 1) × Fin (m + 1) => x.step (β p.1) ⊓ y.step (γ p.2)) hp

theorem elimination_bound_union (D E : Finset (Fin (n + 1) × Fin (m + 1))) :
    eli_100 x y β γ (D ∪ E) = eli_100 x y β γ D ⊔ eli_100 x y β γ E := Finset.sup_union

theorem elimination_bound_inter (hx : FiltrationBreakpoints x β) (hy : FiltrationBreakpoints y γ) {D E : Finset (Fin (n + 1) × Fin (m + 1))}
    (hD : IsUpperSet (D : Set (Fin (n + 1) × Fin (m + 1)))) (hE : IsUpperSet (E : Set (Fin (n + 1) × Fin (m + 1)))) :
    eli_100 x y β γ (D ∩ E) = eli_100 x y β γ D ⊓ eli_100 x y β γ E := by
  refine le_antisymm (le_inf (Finset.sup_mono Finset.inter_subset_left) (Finset.sup_mono Finset.inter_subset_right))
    ((inf_sup_pairs_eq_sup (x.anti.comp_monotone hx.strict.monotone) (y.anti.comp_monotone hy.strict.monotone) D E).trans_le
      (Finset.sup_le fun q hq => inf_step_le_elimination_bound (p := q.1 ⊔ q.2) ?_))
  exact Finset.mem_inter.2 ⟨hD le_sup_left (Finset.mem_product.1 hq).1, hE le_sup_right (Finset.mem_product.1 hq).2⟩

theorem breakpoint_join_univ (hx : FiltrationBreakpoints x β) (hy : FiltrationBreakpoints y γ) : eli_100 x y β γ Finset.univ = ⊤ :=
  top_le_iff.1 (by simpa [hx.top, hy.top] using inf_step_le_elimination_bound (x := x) (y := y) (β := β) (γ := γ) (Finset.mem_univ (0, 0)))

theorem left_step_eq_elimination_bound (hx : FiltrationBreakpoints x β) (hy : FiltrationBreakpoints y γ) (a : ℝ) :
    x.step a = eli_100 x y β γ (Finset.univ.filter fun p => a ≤ β p.1) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_left.trans (x.anti (Finset.mem_filter.1 hp).2))
  rcases hx.next a with e | ⟨i, hi, e⟩
  · simp [e]
  · exact le_trans (by simp [e, hy.top]) (inf_step_le_elimination_bound (p := (i, 0)) (by simpa using hi))

theorem right_step_eq_elimination_bound (hx : FiltrationBreakpoints x β) (hy : FiltrationBreakpoints y γ) (a : ℝ) :
    y.step a = eli_100 x y β γ (Finset.univ.filter fun p => a ≤ γ p.2) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_right.trans (y.anti (Finset.mem_filter.1 hp).2))
  rcases hy.next a with e | ⟨j, hj, e⟩
  · simp [e]
  · exact le_trans (by simp [e, hx.top]) (inf_step_le_elimination_bound (p := (0, j)) (by simpa using hj))

theorem sum_step_eq_elimination_bound (fin : (range x.step).Finite) (hx : FiltrationBreakpoints x β) (hy : FiltrationBreakpoints y γ) (c : ℝ) :
    (pol_100 x y).step c = eli_100 x y β γ (Finset.univ.filter fun p => c ≤ β p.1 + γ p.2) := by
  rw [filtration_sum_step fin, hx.sup_inf_step_eq_finite_sup]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun p hp => ?_)
  · rcases hy.next (c - β i) with e | ⟨j, hj, e⟩
    · simp [e]
    · exact e ▸ inf_step_le_elimination_bound (p := (i, j)) (Finset.mem_filter.2 ⟨Finset.mem_univ _, sub_le_iff_le_add'.1 hj⟩)
  · exact (inf_le_inf_left _ (y.anti (sub_le_iff_le_add'.2 (Finset.mem_filter.1 hp).2))).trans
      (Finset.le_sup (f := fun i => x.step (β i) ⊓ y.step (c - β i)) (Finset.mem_univ p.1))

theorem breakpoint_join_mem {S : Sublattice L} (hx : FiltrationBreakpoints x β) (hxS : ∀ a, x.step a ∈ S) (hyS : ∀ a, y.step a ∈ S)
    (D : Finset (Fin (n + 1) × Fin (m + 1))) : eli_100 x y β γ D ∈ S := by
  obtain ⟨a, ha⟩ := hx.box_parametrization_bot
  exact Finset.sup_induction (ha ▸ hxS a) (fun _ h₁ _ h₂ => S.supClosed h₁ h₂)
    fun i _ => S.infClosed (hxS _) (hyS _)
end FiniteSetWithZeroAndFinset

theorem filtration_estimate_of_finite_range (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : Mri_100 L}
    (hx : (range x.step).Finite) (hy : (range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : filtration_degree deg x + filtration_degree deg y ≤ filtration_degree deg (pol_100 x y) := by
  obtain ⟨n, β, hβ⟩ := exists_additive_lp_isometry hx
  obtain ⟨m, γ, hγ⟩ := exists_additive_lp_isometry hy
  have bot : deg (eli_100 x y β γ ∅) = 0 := h0
  rw [filtration_degree_of_threshold_steps bot (breakpoint_join_univ hβ hγ) (left_step_eq_elimination_bound hβ hγ), filtration_degree_of_threshold_steps bot (breakpoint_join_univ hβ hγ) (right_step_eq_elimination_bound hβ hγ),
    filtration_degree_of_threshold_steps bot (breakpoint_join_univ hβ hγ) (sum_step_eq_elimination_bound hx hβ hγ)]
  refine supermodular_monotone_comparison bot (fun D E hD hE => ?_) (hβ.strict.monotone.comp monotone_fst)
    (hγ.strict.monotone.comp monotone_snd) fun p q h => ?_
  · rw [elimination_bound_union, elimination_bound_inter hβ hγ hD hE]
    exact sup _ (breakpoint_join_mem hβ hxS hyS D) _ (breakpoint_join_mem hβ hxS hyS E)
  · rcases Prod.lt_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact add_lt_add_of_lt_of_le (hβ.strict h₁) (hγ.strict.monotone h₂)
    · exact add_lt_add_of_le_of_lt (hβ.strict.monotone h₁) (hγ.strict h₂)

end Ari_102.Mri_100.FiniteSumIntegration
