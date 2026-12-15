import P.DominatedFunctional_M79335

noncomputable section
namespace w_arith.RelativeForm_1
open NumberField Module
open AbcStatement_1 (ht)

namespace relative_form_estimate_1

theorem finite_support_log_min {F : Type} [Field F] [NumberField F] {y : F} (h0 : y ≠ 0) (h1 : y ≠ 1) :
    (Function.support fun P : FinitePlace F => Real.log (min (P y) (P (1 - y)))).Finite := by
  refine ((FinitePlace.hasFiniteMulSupport h0).union
    (FinitePlace.hasFiniteMulSupport (sub_ne_zero.mpr (Ne.symm h1)))).subset ?_
  intro P hP
  by_contra hn
  simp only [Set.mem_union, Function.mem_mulSupport, not_or, not_not] at hn
  apply hP
  simp [hn.1, hn.2]

theorem finite_place_fiber_sum {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    (below : FinitePlace L → FinitePlace F) (m : FinitePlace L → ℕ) (g : FinitePlace F → ℝ)
    (hlo_133 : ∀ v, ∃ t : Finset (FinitePlace L), ∀ W, W ∈ t ↔ below W = v) (hg : (Function.support g).Finite) :
    (Function.support fun W => (m W : ℝ) * g (below W)).Finite := by
  refine (hg.preimage' (f := below) fun v _ => ?_).subset ?_
  · obtain ⟨t, ht⟩ := hlo_133 v
    exact t.finite_toSet.subset fun W hW => (ht W).mpr hW
  · intro W hW
    exact right_ne_zero_of_mul hW

end relative_form_estimate_1

open relative_form_estimate_1 in
theorem relative_form_bound : relative_form_estimate_1 := by
  intro h_loc_11310 hCS h_arg_8988 k F L _ _ _ _ _ _ _ _ s x₀ ψ local_log_height S B below m h0 h1 hS hB _ hlo_133
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  set g : FinitePlace F → ℝ := fun P => local_log_height P + Real.log (min (P x₀) (P (1 - x₀))) with h_arg_10410
  set h : InfinitePlace F → ℝ := fun v => Real.log (min (v x₀) (v (1 - x₀))) with h_loc_9194
  have h_le_3117 : (Function.support local_log_height).Finite :=
    S.finite_toSet.subset fun P hP => by_contra fun hn => hP (hS P hn)
  have h_finite_119 : (Function.support g).Finite :=
    (h_le_3117.union (finite_support_log_min h0 h1)).subset (Function.support_add _ _)
  have h_loc_10920 : ∑ᶠ P, local_log_height P = ∑ P ∈ S, local_log_height P :=
    finsum_eq_sum_of_support_subset _ fun P hP => by_contra fun hn => hP (hS P hn)
  have h_le_7669 : ∑ᶠ P, g P ≤ B + ∑ᶠ P : FinitePlace F, Real.log (min (P x₀) (P (1 - x₀))) := by
    rw [h_arg_10410, finsum_add_distrib h_le_3117 (finite_support_log_min h0 h1), h_loc_10920]
    linarith
  have hcusp := h_arg_8988 F x₀ h0 h1
  have hcol : ∀ a, (finrank ℚ F : ℝ) * (∑ᶠ W, (m a W : ℝ) * g (below a W) +
      ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom)) ≤
        finrank ℚ L * (B + finrank ℚ F * (2 - ht x₀)) := by
    intro a
    have hfin := hCS F L (below a) (m a) g (hlo_133 a) h_finite_119
    have hinf := (h_loc_11310 F L (ψ a).toRingHom).2 h
    rw [mul_add, hfin, hinf, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * h w =
        ∑ w : InfinitePlace F, w.mult * Real.log (min (w x₀) (w (1 - x₀))) := rfl
    linarith
  have hswap : ∑ᶠ W, ∑ a, (m a W : ℝ) * g (below a W) = ∑ a, ∑ᶠ W, (m a W : ℝ) * g (below a W) :=
    finsum_sum_comm _ _ fun a _ => finite_place_fiber_sum (below a) (m a) g
      (fun v => (hlo_133 a v).imp fun t ht => ht.1) h_finite_119
  have h_loc_20107 : ∑ W : InfinitePlace L, W.mult * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) =
      ∑ a, ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun W _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp [h_loc_9194, InfinitePlace.comap_apply]
  have hLHS : ∑ᶠ W, ∑ a, (m a W : ℝ) * (local_log_height (below a W) + Real.log (min (below a W x₀) (below a W (1 - x₀)))) +
      ∑ W : InfinitePlace L, W.mult * ∑ a, Real.log (min (W (ψ a x₀)) (W (1 - ψ a x₀))) =
        ∑ a, (∑ᶠ W, (m a W : ℝ) * g (below a W) + ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom)) := by
    rw [hswap, h_loc_20107, Finset.sum_add_distrib]
  rw [hLHS]
  have key : (finrank ℚ F : ℝ) * ∑ a, (∑ᶠ W, (m a W : ℝ) * g (below a W) +
      ∑ W : InfinitePlace L, W.mult * h (W.comap (ψ a).toRingHom)) ≤
        (finrank ℚ F : ℝ) * (s * finrank ℚ L * (B / finrank ℚ F + 2 - ht x₀)) := by
    rw [Finset.mul_sum]
    calc _ ≤ ∑ _a : Fin s, (finrank ℚ L : ℝ) * (B + finrank ℚ F * (2 - ht x₀)) := Finset.sum_le_sum fun a _ => hcol a
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
        ring
  exact le_of_mul_le_mul_left key hF

end w_arith.RelativeForm_1
