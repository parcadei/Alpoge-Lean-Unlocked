module

public import P.EvalEqHalfSupportIntegral_M03774
import P.ExtendedTensorApply_M85290

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteFamilies_4
open FiniteVariableFamily FiniteNorm
open Flat (half_support_integral)

theorem exp_sum_le_of_scale_le {ι : Type} [Fintype ι] {γ : ι → ℝ} {Γ g G : ℝ} (hG : 0 < G)
    (h : G ≤ g) (hs : ∑ i, Real.exp (γ i / g) ≤ Real.exp (Γ / g)) :
    ∑ i, Real.exp (γ i / G) ≤ Real.exp (Γ / G) := by
  have hg : 0 < g := hG.trans_le h
  have hd : 0 ≤ 1 / G - 1 / g := sub_nonneg.2 (one_div_le_one_div_of_le hG h)
  have hγ (i : ι) : γ i ≤ Γ := (div_le_div_iff_of_pos_right hg).1 <| Real.exp_le_exp.1 <|
    (single_le_sum (fun j _ => (Real.exp_pos (γ j / g)).le) (mem_univ i)).trans hs
  calc ∑ i, Real.exp (γ i / G) = ∑ i, Real.exp (γ i / g) * Real.exp (γ i * (1 / G - 1 / g)) :=
        sum_congr rfl fun i _ => by rw [← Real.exp_add]; ring_nf
    _ ≤ (∑ i, Real.exp (γ i / g)) * Real.exp (Γ * (1 / G - 1 / g)) := by
        rw [sum_mul]; gcongr with i; exact hγ i
    _ ≤ Real.exp (Γ / G) := by
        grw [hs]; rw [← Real.exp_add]; ring_nf; rfl

theorem constant_on_fiber_estimate (F : Flat) (a : FiniteVariableFamily) {M ι : Type} [DecidableEq M] [Fintype ι]
    (S : Finset a.V) (c : ∀ v, a.X v → M)
    (hc : ∀ x, a.T x ≠ 0 → ∀ u ∈ S, ∀ v ∈ S, c u (x u) = c v (x v)) {v₀ : a.V} (h₀ : v₀ ∈ S)
    {G : ℝ} (hG : 0 < G) (h : G ≤ half_support_integral fun v : S => a.y v) (e : ι → M)
    (hT : ∀ i, (fun x => if c v₀ (x v₀) = e i then a.T x else 0) ≠ 0)
    (he : Function.Injective e) :
    ∑ i, Real.exp ((a.restrict_ultrascale fun x => if c v₀ (x v₀) = e i then a.T x else 0).is_analytic_over_of_involution_preserving F / G) ≤
      Real.exp (a.is_analytic_over_of_involution_preserving F / G) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · rw [univ_eq_empty, sum_empty]; positivity
  have hg : 0 < F.g fun v : S => a.y v := by rw [eval_eq_half_support_integral]; exact hG.trans_le h
  have key := FiniteNorm.weighted_log_sum_estimate (S := S) (m₀ := i₀) F.toMonotoneTensorFunctional a.y hT hg
    (fun v z => a.wt v z.1)
  have hp := (canonical_tensor_functional F.toMonotoneTensorFunctional a.y).weighted_tensor_size_reindex (T := a.T) (finite_transform_ne_zero (m₀ := i₀) ⟨v₀, h₀⟩
      (T := fun i x => if c v₀ (x v₀) = e i then a.T x else 0) (hT i₀))
    (fun v z => if v ∈ S then c v z.1 = e z.2 else z.2 = i₀) (fun _ => Prod.fst) ?_ ?_ a.wt
  · have hs := (Real.log_le_iff_le_exp (sum_pos (fun i _ => Real.exp_pos _) ⟨i₀, mem_univ _⟩)).1
      ((le_div_iff₀ hg).2 (by linarith [key.trans hp]))
    have := exp_sum_le_of_scale_le hG (by rwa [eval_eq_half_support_integral]) hs
    simp only [is_analytic_over_of_involution_preserving, restrict_ultrascale, add_div, Real.exp_add, ← sum_mul]
    gcongr; exact this
  · intro z hz
    rw [extended_tensor_apply h₀]
    by_cases hx : a.T (fun v => (z v).1) = 0
    · simp [hx]
    have wed_100 (u) (hu : u ∈ S) : c u (z u).1 = e (z u).2 := by simpa [hu] using hz u
    rw [ite_eq_left ⟨fun u hu => he ((wed_100 u hu).symm.trans ((hc _ hx u hu v₀ h₀).trans (wed_100 v₀ h₀))),
      fun u hu => by simpa [hu] using hz u⟩]
    simp [wed_100 v₀ h₀]
  · intro z hz v
    rw [extended_tensor_apply h₀] at hz
    split_ifs at hz with h_arg_388 height_cons_one_le_sum <;> try exact absurd rfl hz
    split_ifs with h_mem_1658
    · rw [h_arg_388.1 v h_mem_1658, ← height_cons_one_le_sum]; exact hc _ hz v h_mem_1658 v₀ h₀
    · exact h_arg_388.2 v h_mem_1658

end Ari_102.FiniteConfigurations.FiniteFamilies_4
