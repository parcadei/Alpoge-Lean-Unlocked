module
public import P.ExistsQuarticDuplicationMatrix_M46938

@[expose] public section

noncomputable section
namespace Corollaries_1.SumProduct_1
open Finset Real
open scoped Classical

namespace AdicLiftingConditions
variable {Ω α β : Type}

private theorem component_size_eq_sum_ite (μ : AdicLiftingConditions Ω) (E : Ω → Prop) [DecidablePred E] :
    μ.analytic_component_size E = ∑ ω ∈ μ.supp, if E ω then μ.w ω else 0 := by
  unfold analytic_component_size
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun ω _ => by split_ifs <;> rfl

private theorem entropy_eq_neg_sum (μ : AdicLiftingConditions Ω) (X : Ω → α) :
    μ.exists_uniform_residue_bound X = -∑ ω ∈ μ.supp, μ.w ω * Real.log (μ.analytic_component_size fun ω' => X ω' = X ω) := by
  unfold exists_uniform_residue_bound
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_image' _ fun i _ => ?_
  have h : ∑ j ∈ μ.supp with X j = X i, -(μ.w j * Real.log (μ.analytic_component_size fun ω' => X ω' = X j)) =
      ∑ j ∈ μ.supp with X j = X i, -(μ.w j * Real.log (μ.analytic_component_size fun ω' => X ω' = X i)) :=
    Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2]
  rw [h, Finset.sum_neg_distrib, ← Finset.sum_mul, Real.negMulLog]
  simp only [analytic_component_size]
  ring

private theorem conditional_probability_eq_ratio (μ : AdicLiftingConditions Ω) (T : Ω → α) (V : Ω → β) :
    μ.joint_information T V = ∑ ω ∈ μ.supp, μ.w ω * (Real.log (μ.analytic_component_size fun ω' => V ω' = V ω) -
      Real.log (μ.analytic_component_size fun ω' => (T ω', V ω') = (T ω, V ω))) := by
  rw [joint_information, entropy_eq_neg_sum, entropy_eq_neg_sum]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

private theorem weight_le_event_mass (μ : AdicLiftingConditions Ω) (hw : ∀ ω, 0 ≤ μ.w ω) {E : Ω → Prop} {ω : Ω} (hω : ω ∈ μ.supp)
    (hE : E ω) : μ.w ω ≤ μ.analytic_component_size E :=
  Finset.single_le_sum (f := μ.w) (fun x _ => hw x) (Finset.mem_filter.2 ⟨hω, hE⟩)

private theorem component_size_mono_2 (μ : AdicLiftingConditions Ω) (hw : ∀ ω, 0 ≤ μ.w ω) {E F : Ω → Prop}
    (h : ∀ ω ∈ μ.supp, E ω → F ω) : μ.analytic_component_size E ≤ μ.analytic_component_size F :=
  Finset.sum_le_sum_of_subset_of_nonneg
    (fun ω hω => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hω).1,
      h ω (Finset.mem_filter.1 hω).1 (Finset.mem_filter.1 hω).2⟩) fun ω _ _ => hw ω

private theorem component_size_nonneg (μ : AdicLiftingConditions Ω) (hw : ∀ ω, 0 ≤ μ.w ω) (E : Ω → Prop) : 0 ≤ μ.analytic_component_size E :=
  Finset.sum_nonneg fun ω _ => hw ω

end AdicLiftingConditions

open AdicLiftingConditions in
theorem dedekind_estimate_2 : dedekind_factorization_condition_3 := by
  intro h_loc_23921 Ω α β μ T V E K γ hμ hγ hK hE
  have hw := hμ.1
  have hK0 : 0 ≤ K := (h_loc_23921 μ T V V hμ).1.trans hK
  obtain ⟨q, hq⟩ : ∃ q : Ω → ℝ, ∀ ω, q ω = μ.analytic_component_size fun ω' => V ω' = V ω := ⟨_, fun _ => rfl⟩
  obtain ⟨p, hp⟩ : ∃ p : Ω → ℝ, ∀ ω, p ω = μ.analytic_component_size fun ω' => (T ω', V ω') = (T ω, V ω) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = Real.exp (-2 * K / γ) := ⟨_, rfl⟩
  have hc0 : 0 < c := hc ▸ Real.exp_pos _
  have hwp : ∀ ω ∈ μ.supp, μ.w ω ≤ p ω := fun ω hω => (hp ω) ▸ weight_le_event_mass μ hw hω rfl
  have hpq : ∀ ω, p ω ≤ q ω := fun ω => by
    rw [hp, hq]
    exact component_size_mono_2 μ hw fun ω' _ h => (Prod.mk.inj h).2
  have tan_101 : ∀ ω, 0 ≤ q ω := fun ω => (hq ω) ▸ component_size_nonneg μ hw _
  have hp0 : ∀ ω, 0 ≤ p ω := fun ω => (hp ω) ▸ component_size_nonneg μ hw _
  have hsum : ∑ ω ∈ μ.supp, μ.w ω * (Real.log (q ω) - Real.log (p ω)) ≤ K := by
    simpa only [hq, hp, conditional_probability_eq_ratio] using hK
  have h_loc_5629 : ∀ ω ∈ μ.supp, 0 ≤ μ.w ω * (Real.log (q ω) - Real.log (p ω)) := fun ω hω => by
    rcases (hw ω).eq_or_lt with h | h
    · simp [← h]
    · have hp' : 0 < p ω := h.trans_le (hwp ω hω)
      exact mul_nonneg h.le (sub_nonneg.2 (Real.log_le_log hp' (hpq ω)))
  have h_loc_9509 : μ.analytic_component_size (fun ω => ¬ c * q ω ≤ p ω) ≤ γ / 2 := by
    by_contra hlt
    replace hlt := not_le.1 hlt
    obtain ⟨ω₁, hω₁, hG₁, hpos₁⟩ : ∃ ω ∈ μ.supp, ¬ c * q ω ≤ p ω ∧ 0 < μ.w ω := by
      by_contra hno
      have : μ.analytic_component_size (fun ω => ¬ c * q ω ≤ p ω) ≤ 0 := by
        rw [component_size_eq_sum_ite]
        refine Finset.sum_nonpos fun ω hω => ?_
        split_ifs with hG
        · exact le_rfl
        · exact not_lt.1 fun hpos => hno ⟨ω, hω, hG, hpos⟩
      linarith
    have hstrict : ∀ ω ∈ μ.supp, ¬ c * q ω ≤ p ω → 0 < μ.w ω →
        2 * K / γ < Real.log (q ω) - Real.log (p ω) := fun ω hω hG hpos => by
      have hp' : 0 < p ω := hpos.trans_le (hwp ω hω)
      have hq' : 0 < q ω := hp'.trans_le (hpq ω)
      have := Real.log_lt_log hp' (not_le.1 hG)
      rw [Real.log_mul hc0.ne' hq'.ne', hc, Real.log_exp] at this
      have e : -2 * K / γ = -(2 * K / γ) := by ring
      linarith
    have h_loc_12698 : (∑ ω ∈ μ.supp, if ¬ c * q ω ≤ p ω then μ.w ω * (2 * K / γ) else 0) <
        ∑ ω ∈ μ.supp, if ¬ c * q ω ≤ p ω then μ.w ω * (Real.log (q ω) - Real.log (p ω)) else 0 := by
      refine Finset.sum_lt_sum (fun ω hω => ?_) ⟨ω₁, hω₁, ?_⟩
      · by_cases hG : c * q ω ≤ p ω
        · simp [hG]
        · rw [ite_eq_left hG, ite_eq_left hG]
          rcases (hw ω).eq_or_lt with h | h
          · simp [← h]
          · exact (mul_lt_mul_of_pos_left (hstrict ω hω hG h) h).le
      · rw [ite_eq_left hG₁, ite_eq_left hG₁]
        exact mul_lt_mul_of_pos_left (hstrict ω₁ hω₁ hG₁ hpos₁) hpos₁
    have hsub : (∑ ω ∈ μ.supp, if ¬ c * q ω ≤ p ω then μ.w ω * (Real.log (q ω) - Real.log (p ω)) else 0) ≤
        ∑ ω ∈ μ.supp, μ.w ω * (Real.log (q ω) - Real.log (p ω)) := by
      refine Finset.sum_le_sum fun ω hω => ?_
      split_ifs <;> first | exact le_rfl | exact h_loc_5629 ω hω
    have hleft : (∑ ω ∈ μ.supp, if ¬ c * q ω ≤ p ω then μ.w ω * (2 * K / γ) else 0) =
        μ.analytic_component_size (fun ω => ¬ c * q ω ≤ p ω) * (2 * K / γ) := by
      rw [component_size_eq_sum_ite, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs <;> simp
    have h_le_1590 : K ≤ μ.analytic_component_size (fun ω => ¬ c * q ω ≤ p ω) * (2 * K / γ) := by
      have h2 : 0 ≤ 2 * K / γ := div_nonneg (by linarith) hγ.le
      have h3 : γ / 2 * (2 * K / γ) = K := by field_simp
      have h4 := mul_le_mul_of_nonneg_right hlt.le h2
      linarith
    linarith
  have h_lt_1275 : γ / 2 ≤ μ.analytic_component_size (fun ω => E ω ∧ c * q ω ≤ p ω) := by
    have : μ.analytic_component_size E ≤ μ.analytic_component_size (fun ω => E ω ∧ c * q ω ≤ p ω) + μ.analytic_component_size (fun ω => ¬ c * q ω ≤ p ω) := by
      simp only [component_size_eq_sum_ite, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun ω _ => ?_
      have := hw ω
      by_cases hle_121 : E ω <;> by_cases hG : c * q ω ≤ p ω <;> simp [hle_121, hG, this]
    linarith
  have eva_108 : μ.supp.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have : μ.analytic_component_size E = 0 := by simp [analytic_component_size, h]
    linarith
  have hmax : ∀ v : β, ∃ x ∈ μ.supp, ∀ x' ∈ μ.supp,
      μ.analytic_component_size (fun ω => E ω ∧ T ω = T x' ∧ V ω = v) ≤ μ.analytic_component_size (fun ω => E ω ∧ T ω = T x ∧ V ω = v) :=
    fun v => Finset.exists_max_image _ _ eva_108
  choose x₀ _ hx₀ using hmax
  refine ⟨fun v => T (x₀ v), ?_⟩
  show γ / 2 * Real.exp (-2 * K / γ) ≤ μ.analytic_component_size fun ω => E ω ∧ T ω = T (x₀ (V ω))
  have ha : c * μ.analytic_component_size (fun ω => E ω ∧ c * q ω ≤ p ω) ≤
      ∑ ω ∈ μ.supp, if E ω then μ.w ω / q ω * p ω else 0 := by
    rw [component_size_eq_sum_ite, Finset.mul_sum]
    refine Finset.sum_le_sum fun ω hω => ?_
    by_cases hle_121 : E ω
    · by_cases hG : c * q ω ≤ p ω
      · rw [ite_eq_left ⟨hle_121, hG⟩, ite_eq_left hle_121]
        rcases (hw ω).eq_or_lt with h | h
        · simp [← h]
        · have hq' : 0 < q ω := h.trans_le ((hwp ω hω).trans (hpq ω))
          rw [div_mul_eq_mul_div, le_div_iff₀ hq']
          nlinarith [mul_le_mul_of_nonneg_left hG (hw ω)]
      · rw [ite_eq_right fun e => hG e.2, ite_eq_left hle_121, mul_zero]
        exact mul_nonneg (div_nonneg (hw ω) (tan_101 ω)) (hp0 ω)
    · rw [ite_eq_right fun e => hle_121 e.1, ite_eq_right hle_121, mul_zero]
  have hb : (∑ ω ∈ μ.supp, if E ω then μ.w ω / q ω * p ω else 0) =
      ∑ ω' ∈ μ.supp, μ.w ω' / q ω' * μ.analytic_component_size (fun ω => E ω ∧ T ω = T ω' ∧ V ω = V ω') := by
    have lhs : ∀ ω, (if E ω then μ.w ω / q ω * p ω else 0) =
        ∑ ω' ∈ μ.supp, if E ω ∧ T ω' = T ω ∧ V ω' = V ω then μ.w ω / q ω * μ.w ω' else 0 := by
      intro ω
      rw [hp ω, component_size_eq_sum_ite, Finset.mul_sum]
      by_cases hle_121 : E ω
      · rw [ite_eq_left hle_121]
        refine Finset.sum_congr rfl fun ω' _ => ?_
        by_cases h : T ω' = T ω ∧ V ω' = V ω
        · rw [ite_eq_left (Prod.ext h.1 h.2), ite_eq_left ⟨hle_121, h⟩]
        · rw [ite_eq_right fun e => h ⟨(Prod.mk.inj e).1, (Prod.mk.inj e).2⟩, ite_eq_right fun e => h e.2, mul_zero]
      · rw [ite_eq_right hle_121]
        exact (Finset.sum_eq_zero fun ω' _ => ite_eq_right fun e => hle_121 e.1).symm
    have rhs : ∀ ω', μ.w ω' / q ω' * μ.analytic_component_size (fun ω => E ω ∧ T ω = T ω' ∧ V ω = V ω') =
        ∑ ω ∈ μ.supp, if E ω ∧ T ω = T ω' ∧ V ω = V ω' then μ.w ω' / q ω' * μ.w ω else 0 := by
      intro ω'
      rw [component_size_eq_sum_ite, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl fun ω _ => lhs ω, Finset.sum_congr rfl fun ω' _ => rhs ω', Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω' _ => Finset.sum_congr rfl fun ω _ => ?_
    by_cases h : E ω ∧ T ω' = T ω ∧ V ω' = V ω
    · have hlo_172 : q ω' = q ω := by rw [hq ω', hq ω, h.2.2]
      rw [ite_eq_left h, ite_eq_left   ⟨h.1, h.2.1.symm, h.2.2.symm⟩, hlo_172]
      ring
    · rw [ite_eq_right h, ite_eq_right fun e => h ⟨e.1, e.2.1.symm, e.2.2.symm⟩]
  have h_mem_2262 : ∑ ω' ∈ μ.supp, μ.w ω' / q ω' * μ.analytic_component_size (fun ω => E ω ∧ T ω = T ω' ∧ V ω = V ω') ≤
      ∑ ω' ∈ μ.supp, μ.w ω' / q ω' * μ.analytic_component_size (fun ω => E ω ∧ T ω = T (x₀ (V ω')) ∧ V ω = V ω') :=
    Finset.sum_le_sum fun ω' h_loc_10146 =>
      mul_le_mul_of_nonneg_left (hx₀ (V ω') ω' h_loc_10146) (div_nonneg (hw ω') (tan_101 ω'))
  have hd : ∑ ω' ∈ μ.supp, μ.w ω' / q ω' * μ.analytic_component_size (fun ω => E ω ∧ T ω = T (x₀ (V ω')) ∧ V ω = V ω') ≤
      μ.analytic_component_size (fun ω => E ω ∧ T ω = T (x₀ (V ω))) := by
    simp only [component_size_eq_sum_ite, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun ω _ => ?_
    by_cases h : E ω ∧ T ω = T (x₀ (V ω))
    · rw [ite_eq_left h]
      have h_loc_2536 : ∀ ω' ∈ μ.supp,
          μ.w ω' / q ω' * (if E ω ∧ T ω = T (x₀ (V ω')) ∧ V ω = V ω' then μ.w ω else 0) =
            μ.w ω / q ω * (if V ω' = V ω then μ.w ω' else 0) := by
        intro ω' _
        by_cases wed_100 : V ω = V ω'
        · have hlo_172 : q ω' = q ω := by rw [hq ω', hq ω, wed_100]
          rw [ite_eq_left ⟨h.1, by rw [←   wed_100]; exact h.2, wed_100⟩, ite_eq_left wed_100.symm, hlo_172]
          ring
        · rw [ite_eq_right fun e => wed_100 e.2.2, ite_eq_right fun e => wed_100 e.symm, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl h_loc_2536, ← Finset.mul_sum, ← component_size_eq_sum_ite, ← hq ω]
      rcases (tan_101 ω).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]
        exact hw ω
      · rw [div_mul_cancel₀ _ h0.ne']
    · rw [ite_eq_right h]
      refine (Finset.sum_eq_zero fun ω' _ => ?_).le
      rw [ite_eq_right, mul_zero]
      rintro ⟨hle_121, hT, wed_100⟩
      exact h ⟨hle_121, by rw [wed_100]; exact hT⟩
  calc γ / 2 * Real.exp (-2 * K / γ) = c * (γ / 2) := by rw [hc]; ring
    _ ≤ c * μ.analytic_component_size (fun ω => E ω ∧ c * q ω ≤ p ω) := mul_le_mul_of_nonneg_left h_lt_1275 hc0.le
    _ ≤ _ := ha
    _ = _ := hb
    _ ≤ _ := h_mem_2262
    _ ≤ _ := hd

end Corollaries_1.SumProduct_1
