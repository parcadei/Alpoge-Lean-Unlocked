module
public import P.BoxPlaceTest_M92537

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1.FiniteResidueMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.BlockNormalForm

variable {Pl h_arg_11590 σ : Type} (e : endpoint_order_condition Pl h_arg_11590 σ) {N Q : σ → ℕ}

private theorem card_shift_outside_le_nat_abs (n : ℕ) (c : ℤ) :
    ((Finset.range n).filter (fun k : ℕ => (k : ℤ) + c < 0 ∨ (n : ℤ) ≤ k + c)).card ≤ c.natAbs := by
  rcases le_or_gt 0 c with hc | hc
  · have hca : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hc
    calc _ ≤ (Finset.Ico (n - c.natAbs) n).card := by
          apply Finset.card_le_card
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          simp only [Finset.mem_Ico]
          omega
      _ ≤ c.natAbs := by simp; omega
  · have hca : (c.natAbs : ℤ) = -c := by rw [Int.ofNat_natAbs_of_nonpos hc.le]
    calc _ ≤ (Finset.range c.natAbs).card := by
          apply Finset.card_le_card
          intro k hk
          simp only [Finset.mem_filter, Finset.mem_range] at hk
          simp only [Finset.mem_range]
          omega
      _ = c.natAbs := Finset.card_range _

private theorem sum_zmod_val_eq_sum_range (n : ℕ) [NeZero n] (f : ℕ → ℕ) :
    ∑ a : ZMod n, f a.val = ∑ k ∈ Finset.range n, f k := by
  obtain _ | k := n
  · exact absurd rfl (NeZero.ne 0)
  · exact Fin.sum_univ_eq_sum_range (fun i => f i) (k + 1)

private theorem card_carry_pairs_le (n m : ℕ) [NeZero n] [NeZero m] (u : ℤ) :
    (Finset.univ.filter (fun p : ZMod n × ZMod m =>
      ((p.1.val : ℤ) + u * (p.2.val : ℤ) < 0 ∨ (n : ℤ) ≤ (p.1.val : ℤ) + u * (p.2.val : ℤ)))).card ≤
      m * (u.natAbs * m) := by
  classical
  rw [Finset.card_filter, Fintype.sum_prod_type_right]
  calc _ ≤ ∑ _b : ZMod m, u.natAbs * m := by
        apply Finset.sum_le_sum
        intro b _
        have h1 := sum_zmod_val_eq_sum_range n (fun k => if ((k : ℤ) + u * (b.val : ℤ) < 0 ∨
          (n : ℤ) ≤ (k : ℤ) + u * (b.val : ℤ)) then 1 else 0)
        rw [h1, ← Finset.card_filter]
        refine (card_shift_outside_le_nat_abs n _).trans ?_
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_le_mul_left _ (ZMod.val_lt b).le
    _ = m * (u.natAbs * m) := by simp [ZMod.card]


theorem box_place_test_measure_bound [Fintype σ] [DecidableEq σ] [∀ α, NeZero (N α)] (u : ℤ) {Z : characteristic_locus → Box N} (int_109 : siegel_uniformization_1 Z)
    {PrimeToLevelData : ℝ} (blo_104 : 0 < PrimeToLevelData) (weight_difference_bound : multiplicity_scale_condition e N (|u| * PrimeToLevelData) 1) (π : Pl) :
    thi_100 (fun o => box_place_test e u (Z o) π = true) ≤ 1 / PrimeToLevelData := by
  classical
  have hab : e.up π ≠ e.lo π := by
    intro h
    have := e.injective h
    simp at this
  let f : Box N →+ ZMod (N (e.up π)) × ZMod (N (e.lo π)) :=
    { toFun := fun z => (z (e.up π), z (e.lo π))
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := by
    rintro ⟨x, y⟩
    refine ⟨Pi.single (e.up π) x + Pi.single (e.lo π) y, ?_⟩
    simp [f, hab, hab.symm]
  have hU : siegel_uniformization_1 (fun o => f (Z o)) := int_109.comp (prime_condition_of_surjective f hf)
  have hpr : thi_100 (fun o => box_place_test e u (Z o) π = true) = thi_100 (fun o => (fun p : ZMod (N (e.up π)) × ZMod (N (e.lo π)) =>
      ((p.1.val : ℤ) + u * (p.2.val : ℤ) < 0 ∨ (N (e.up π) : ℤ) ≤ (p.1.val : ℤ) + u * (p.2.val : ℤ))) (f (Z o))) :=
    FiniteMeasureModels.frame_matrix_congr fun o => by simp [box_place_test, f]
  rw [hpr]
  refine (le_of_eq (FiniteMeasureModels.uniform_event_pullback_eq hU (fun p : ZMod (N (e.up π)) × ZMod (N (e.lo π)) =>
      ((p.1.val : ℤ) + u * (p.2.val : ℤ) < 0 ∨ (N (e.up π) : ℤ) ≤ (p.1.val : ℤ) + u * (p.2.val : ℤ))))).trans ?_
  rw [complex_function_condition_2.thi_100]
  have hcard := card_carry_pairs_le (N (e.up π)) (N (e.lo π)) u
  have hn : (0 : ℝ) < N (e.up π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hm : (0 : ℝ) < N (e.lo π) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hg := weight_difference_bound π
  have hu : ((|u| : ℤ) : ℝ) = (u.natAbs : ℝ) := (Nat.cast_natAbs u).symm
  rw [hu, mul_one] at hg
  rw [Fintype.card_prod, ZMod.card, ZMod.card, div_le_div_iff₀ (by rw [Nat.cast_mul]; exact mul_pos hn hm) blo_104]
  have hc := (Nat.cast_le (α := ℝ)).mpr hcard
  rw [Finset.filter_congr_decidable]
  push_cast at hc ⊢
  nlinarith [mul_le_mul_of_nonneg_right hc blo_104.le, mul_le_mul_of_nonneg_left hg hm.le]

end ExtendedRiemannHypothesis_1.BlockNormalForm.ResidueMeasures_1.FiniteResidueMeasure_1
