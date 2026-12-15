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

theorem filtration_degree_of_threshold_steps {ι : Type*} [DecidableEq ι] [Fintype ι] {deg : L → ℝ} {F : Finset ι → L}
    (h0 : deg (F ∅) = 0) (top : F Finset.univ = ⊤) {z : Mri_100 L} {f : ι → ℝ}
    (step : ∀ a, z.step a = F (Finset.univ.filter (a ≤ f ·))) :
    filtration_degree deg z = ∫ a, finset_functional (fun D => deg (F D)) f a := by
  have e : ∀ a, finset_functional (fun D => deg (F D)) f a = deg (z.step a) - if a ≤ 0 then deg ⊤ else 0 :=
    fun a => by simp only [finset_functional, step, top]
  rw [Mri_100.filtration_degree]
  exact (integral_split_at_zero ((integrable_finset_functional h0 f).congr
    (ae_of_all _ e))).trans (integral_congr_ae (ae_of_all _ fun a => (e a).symm))

section FiniteSetWithZeroAndFinset
variable {x y : Mri_100 L} {n m : ℕ} {β : Fin (n + 1) → ℝ} {γ : Fin (m + 1) → ℝ}

def eli_100 (x y : Mri_100 L) (β : Fin (n + 1) → ℝ) (γ : Fin (m + 1) → ℝ)
    (D : Finset (Fin (n + 1) × Fin (m + 1))) : L :=
  D.sup fun p => x.step (β p.1) ⊓ y.step (γ p.2)

theorem inf_step_le_elimination_bound {D : Finset (Fin (n + 1) × Fin (m + 1))} {p : Fin (n + 1) × Fin (m + 1)}
    (hp : p ∈ D) : x.step (β p.1) ⊓ y.step (γ p.2) ≤ eli_100 x y β γ D :=
  Finset.le_sup (f := fun p => x.step (β p.1) ⊓ y.step (γ p.2)) hp

theorem elimination_bound_union (D E : Finset (Fin (n + 1) × Fin (m + 1))) :
    eli_100 x y β γ (D ∪ E) = eli_100 x y β γ D ⊔ eli_100 x y β γ E :=
  Finset.sup_union

theorem elimination_bound_inter (hx : FiltrationBreakpoints x β) (hy : FiltrationBreakpoints y γ) {D E : Finset (Fin (n + 1) × Fin (m + 1))}
    (hD : IsUpperSet (D : Set (Fin (n + 1) × Fin (m + 1))))
    (hE : IsUpperSet (E : Set (Fin (n + 1) × Fin (m + 1)))) :
    eli_100 x y β γ (D ∩ E) = eli_100 x y β γ D ⊓ eli_100 x y β γ E := by
  refine le_antisymm (le_inf (Finset.sup_mono Finset.inter_subset_left)
    (Finset.sup_mono Finset.inter_subset_right)) ((inf_sup_pairs_eq_sup (x.anti.comp_monotone
    hx.strict.monotone) (y.anti.comp_monotone hy.strict.monotone) D E).le.trans
    (Finset.sup_le fun q hq => ?_))
  obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
  exact inf_step_le_elimination_bound (p := q.1 ⊔ q.2) (Finset.mem_inter.2 ⟨hD le_sup_left h1, hE le_sup_right h2⟩)

theorem breakpoint_join_univ (hx : FiltrationBreakpoints x β) (hy : FiltrationBreakpoints y γ) : eli_100 x y β γ Finset.univ = ⊤ :=
  eq_top_iff.2 <| Finset.le_sup_of_le (Finset.mem_univ (0, 0)) (by simp [hx.top, hy.top])

theorem left_step_eq_elimination_bound (hx : FiltrationBreakpoints x β) (hy : FiltrationBreakpoints y γ) (a : ℝ) :
    x.step a = eli_100 x y β γ (Finset.univ.filter fun p => a ≤ β p.1) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_left.trans (x.anti (by simpa using hp)))
  rcases hx.next a with h | ⟨i, hi, h⟩
  · simp [h]
  · rw [h]
    exact Finset.le_sup_of_le (b := (i, 0)) (by simpa using hi) (by simp [hy.top])

theorem right_step_eq_elimination_bound (hx : FiltrationBreakpoints x β) (hy : FiltrationBreakpoints y γ) (a : ℝ) :
    y.step a = eli_100 x y β γ (Finset.univ.filter fun p => a ≤ γ p.2) := by
  refine le_antisymm ?_ (Finset.sup_le fun p hp => inf_le_right.trans (y.anti (by simpa using hp)))
  rcases hy.next a with h | ⟨j, hj, h⟩
  · simp [h]
  · rw [h]
    exact Finset.le_sup_of_le (b := (0, j)) (by simpa using hj) (by simp [hx.top])

theorem sum_step_eq_elimination_bound (fin : (range x.step).Finite) (hx : FiltrationBreakpoints x β) (hy : FiltrationBreakpoints y γ) (c : ℝ) :
    (pol_100 x y).step c = eli_100 x y β γ (Finset.univ.filter fun p => c ≤ β p.1 + γ p.2) := by
  rw [filtration_sum_step fin, hx.sup_inf_step_eq_finite_sup]
  refine le_antisymm (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun p hp => ?_)
  · rcases hy.next (c - β i) with h | ⟨j, hj, h⟩
    · simp [h]
    · rw [h]
      exact inf_step_le_elimination_bound (p := (i, j)) (by simp; linarith)
  · exact Finset.le_sup_of_le (Finset.mem_univ p.1)
      (inf_le_inf_left _ (y.anti (by simp at hp; linarith)))

theorem breakpoint_join_mem {S : Sublattice L} (hx : FiltrationBreakpoints x β) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) (D : Finset (Fin (n + 1) × Fin (m + 1))) : eli_100 x y β γ D ∈ S := by
  obtain ⟨a, ha⟩ := hx.box_parametrization_bot
  exact Finset.sup_mem (S : Set L) (ha ▸ hxS a) (fun _ h _ h' => S.sup_mem h h') D _
    fun p _ => S.inf_mem (hxS _) (hyS _)
end FiniteSetWithZeroAndFinset

theorem filtration_estimate_of_finite_range (deg : L → ℝ) (S : Sublattice L) (h0 : deg ⊥ = 0)
    (sup : ∀ a ∈ S, ∀ b ∈ S, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b)) {x y : Mri_100 L}
    (hx : (range x.step).Finite) (hy : (range y.step).Finite) (hxS : ∀ a, x.step a ∈ S)
    (hyS : ∀ a, y.step a ∈ S) : filtration_degree deg x + filtration_degree deg y ≤ filtration_degree deg (pol_100 x y) := by
  obtain ⟨n, β, hβ⟩ := exists_additive_lp_isometry hx
  obtain ⟨m, γ, hγ⟩ := exists_additive_lp_isometry hy
  have e0 : deg (eli_100 x y β γ ∅) = 0 := by simpa [eli_100] using h0
  have top := breakpoint_join_univ hβ hγ
  rw [filtration_degree_of_threshold_steps e0 top (left_step_eq_elimination_bound hβ hγ), filtration_degree_of_threshold_steps e0 top (right_step_eq_elimination_bound hβ hγ),
    filtration_degree_of_threshold_steps e0 top (sum_step_eq_elimination_bound hx hβ hγ)]
  refine supermodular_monotone_comparison e0 (fun D E hD hE => ?_)
    (hβ.strict.monotone.comp monotone_fst) (hγ.strict.monotone.comp monotone_snd) fun p q h => ?_
  · rw [elimination_bound_union, elimination_bound_inter hβ hγ hD hE]
    exact sup _ (breakpoint_join_mem hβ hxS hyS D) _ (breakpoint_join_mem hβ hxS hyS E)
  · rcases Prod.lt_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact add_lt_add_of_lt_of_le (hβ.strict h1) (hγ.strict.monotone h2)
    · exact add_lt_add_of_le_of_lt (hβ.strict.monotone h1) (hγ.strict h2)

end Ari_102.Mri_100.FiniteSumIntegration
