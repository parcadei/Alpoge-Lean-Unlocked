module

public import P.ExistsGoodPointLeMeanBound_M13061
public import P.MulVolumeBallLeLintegralOfCircleAverag_M54500

@[expose] public section

open Finset

namespace Ari_102.FiniteIntegralSum
open bombieri_lang_height_hypothesis

theorem sum_eq_sum_subtype_of_support {ι M : Type} [Fintype ι] [AddCommMonoid M] (p : ι → Prop) [DecidablePred p] {f : ι → M}
    (h : ∀ j, f j ≠ 0 → p j) : ∑ j, f j = ∑ j : {j // p j}, f j := by
  rw [← sum_subtype (univ.filter p) (by simp) f, sum_filter_of_ne fun j _ => h j]

structure ResidueDerivationData (P Z Ω : Type) [Fintype Ω] where
  O : GrowthScale
  F : MonotoneTensorFunctional P
  w : Ω → ℝ
  σ : Ω → Z → P
  mod : F.dist_le_of_observable_family_close O
  nonneg : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1

namespace ResidueDerivationData
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] (D : ResidueDerivationData P Z Ω)
  {X X' : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (X' p)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

noncomputable def G : ℝ := D.F.g (id : P → P) + 1

noncomputable def φ (B : (∀ p, X p) → ℚ) : ℝ := Real.exp (D.F.val (is_term_eval_section B id) / D.G)

open Classical in
noncomputable def u (T : (∀ v, Y v) → ℚ) : ℝ := if T = 0 then 0 else Real.exp (mul_volume_ball_le_lintegral_of_circle_average D.F D.w D.σ (is_term_eval_section T id) / D.G)

omit [Fintype Z] [DecidableEq Z] in
theorem growth_constant_pos : 0 < D.G := by linarith [D.F.g_nonneg_1 (id : P → P), show D.G = D.F.g (id : P → P) + 1 from rfl]

omit [Fintype Z] [DecidableEq Z] in
theorem functional_pos (B : (∀ p, X p) → ℚ) : 0 < D.φ B := Real.exp_pos _

omit [Fintype Z] [DecidableEq Z] in
theorem map_kernel_product {B : (∀ p, X p) → ℚ} {B' : (∀ p, X' p) → ℚ} (h : B ≠ 0) (h' : B' ≠ 0) :
    D.φ (exists_bounded_integer_kernel_generators B B') = D.φ B * D.φ B' := by
  rw [φ, D.F.mul B B' id h h', add_div, Real.exp_add]
  rfl

theorem mul_bad_place_weight_le_height : D.u (0 : (∀ v, Y v) → ℚ) = 0 := by simp [u]

theorem log_weight_eq_of_ne_zero {T : (∀ v, Y v) → ℚ} (h : T ≠ 0) : D.u T = Real.exp (mul_volume_ball_le_lintegral_of_circle_average D.F D.w D.σ (is_term_eval_section T id) / D.G) := by
  simp [u, h]

theorem functional_nonneg (T : (∀ v, Y v) → ℚ) : 0 ≤ D.u T := by
  unfold u
  split_ifs
  exacts [le_rfl, (Real.exp_pos _).le]

theorem comparison_mono {S : (∀ v, Y v) → ℚ} {T : (∀ v, Y' v) → ℚ} (h : BasedComparisonFamily S T) : D.u S ≤ D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · exact D.mul_bad_place_weight_le_height.trans_le (D.functional_nonneg T)
  rw [D.log_weight_eq_of_ne_zero hS, D.log_weight_eq_of_ne_zero (h.local_factor_congruence hS), Real.exp_le_exp]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (MonotoneTensorFunctional.exists_residue_specialization _ h id) (D.nonneg ω)) D.growth_constant_pos.le

theorem weight_product_1 (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) : D.u (exists_bounded_integer_kernel_generators S T) = D.u S * D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · rw [show exists_bounded_integer_kernel_generators (0 : (∀ v, Y v) → ℚ) T = 0 from funext fun _ => zero_mul _, mul_bad_place_weight_le_height, mul_bad_place_weight_le_height, zero_mul]
  rcases eq_or_ne T 0 with rfl | hT
  · rw [show exists_bounded_integer_kernel_generators S (0 : (∀ v, Y' v) → ℚ) = 0 from funext fun _ => mul_zero _, mul_bad_place_weight_le_height, mul_bad_place_weight_le_height, mul_zero]
  rw [D.log_weight_eq_of_ne_zero (siegel_product_ne_zero hS hT), D.log_weight_eq_of_ne_zero hS, D.log_weight_eq_of_ne_zero hT, projection_action_add _ _ hS hT, add_div, Real.exp_add]

omit [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] in
theorem projection_action_section (x : IsCompatibleSplitIndex P) : mul_volume_ball_le_lintegral_of_circle_average D.F D.w D.σ (is_term_eval_section x.T (Sum.inl ∘ x.y)) = D.F.val x := by
  rw [← one_mul (D.F.val x), ← D.total, sum_mul]
  rfl

theorem push_left_value {B : (∀ p, X p) → ℚ} (h : B ≠ 0) : D.u (push Sum.inl B) = D.φ B := by
  rw [D.log_weight_eq_of_ne_zero (push_ne_zero h _), projection_coloring_push D.F D.σ (is_term_eval_section B Sum.inl), φ, ← D.projection_action_section (is_term_eval_section B id)]
  rfl

def rational_functional_bound (T : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → (∀ v, Y v) → ℚ), T = ∑ j, S j ∧ (∀ j, Integral (S j)) ∧ ∑ j, D.u (S j) ≤ r

variable {D} {T T' : (∀ v, Y v) → ℚ} {W : (∀ v, Y' v) → ℚ} {r r' : ℝ}

theorem rational_functional_bound.self (h : Integral T) : D.rational_functional_bound T (D.u T) :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩

theorem rational_functional_bound.mono (h : D.rational_functional_bound T r) (hr : r ≤ r') : D.rational_functional_bound T r' :=
  let ⟨ι, _, S, hT, hS, hu⟩ := h
  ⟨ι, _, S, hT, hS, hu.trans hr⟩

theorem rational_functional_bound.nonneg_of_invariant_approximation (h : D.rational_functional_bound T r) : 0 ≤ r :=
  let ⟨_, _, _, _, _, hu⟩ := h
  (sum_nonneg fun _ _ => D.functional_nonneg _).trans hu

theorem rational_functional_bound.finite_monomial_family_bound (h : D.rational_functional_bound T r) : Integral T := by
  obtain ⟨ι, _, S, rfl, hS, -⟩ := h
  intro x
  choose n hn using fun j => hS j x
  exact ⟨∑ j, n j, by simp [hn]⟩

theorem rational_functional_bound.add (h : D.rational_functional_bound T r) (h' : D.rational_functional_bound T' r') : D.rational_functional_bound (T + T') (r + r') := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  obtain ⟨ι', _, S', rfl, hS', hu'⟩ := h'
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim S S', by simp, Sum.forall.2 ⟨hS, hS'⟩, ?_⟩
  simpa using add_le_add hu hu'

theorem rational_functional_bound.prime_condition_mono (h : D.rational_functional_bound T r) (hW : tensor_comparison W T) : D.rational_functional_bound W r := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  obtain ⟨C, hC⟩ := hW
  have hres : ∀ j, tensor_comparison (map_sum_bilinear_columns (fun v a b => (C v a b : ℚ)) (S j)) (S j) := fun j => ⟨C, fun _ => rfl⟩
  exact ⟨ι, _, _, (funext hC).trans (bilinear_columns_sum ..), fun j => (hres j).finite_monomial_family_bound (hS j),
    (sum_le_sum fun j _ => D.comparison_mono (hres j).exists_residue_specialization).trans hu⟩

protected theorem rational_functional_bound.exists_bounded_integer_kernel_generators (h : D.rational_functional_bound T r) (hW : Integral W) : D.rational_functional_bound (exists_bounded_integer_kernel_generators T W) (r * D.u W) := by
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  refine ⟨ι, inferInstance, fun j => exists_bounded_integer_kernel_generators (S j) W, funext fun z => by simp [exists_bounded_integer_kernel_generators, sum_mul], fun j => (hS j).exists_bounded_integer_kernel_generators hW, ?_⟩
  simp only [weight_product_1, ← sum_mul]
  exact mul_le_mul_of_nonneg_right hu (D.functional_nonneg W)

variable [Nonempty P]

theorem rational_functional_bound.le {B : (∀ p, X p) → ℚ} (h : D.rational_functional_bound T r) (hB : B ≠ 0) (hle : tensor_growth_comparison D.O (push Sum.inl B) T) :
    D.φ B ≤ r := by
  classical
  obtain ⟨ι, _, S, rfl, hS, hu⟩ := h
  rw [sum_eq_sum_subtype_of_support (fun j => S j ≠ 0) fun _ h => h] at hle
  rw [sum_eq_sum_subtype_of_support (fun j => S j ≠ 0) fun _ h h0 => h (by rw [h0, mul_bad_place_weight_le_height])] at hu
  have hsum := tensor_growth_functional_bound D.mod D.nonneg D.total (σ := D.σ) hB (S := fun j : {j // S j ≠ 0} => S j)
    (fun j => ⟨hS j.1, j.2⟩) hle (G := D.G) (le_add_of_nonneg_right zero_le_one) D.growth_constant_pos
  refine hsum.trans (le_trans (sum_le_sum fun j _ => ?_) hu)
  rw [D.log_weight_eq_of_ne_zero j.2]
  rfl

theorem rational_functional_bound.exists_tensor_comparison_add {S S' : (∀ v, Y'' v) → ℚ} (h : D.rational_functional_bound T r) (h' : D.rational_functional_bound W r') (hT : T ≠ 0) (hW : W ≠ 0)
    (hS : tensor_growth_comparison D.O S T) (hS' : tensor_growth_comparison D.O S' W) :
    ∃ U : (∀ v, Σ _ : Bool, Y v × Y' v) → ℚ, tensor_growth_comparison D.O (S + S') U ∧ D.rational_functional_bound U (r + r') := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hT
  obtain ⟨y', hy'⟩ := Function.ne_iff.1 hW
  let R : Bool → (∀ v, Y v × Y' v) → ℚ := fun b z => cond b (T fun v => (z v).1) (W fun v => (z v).2)
  have h₁ : D.rational_functional_bound (R true) r := h.prime_condition_mono (tensor_comparison.sub' (fun _ => Prod.fst) fun _ => rfl)
  have h₂ : D.rational_functional_bound (R false) r' := h'.prime_condition_mono (tensor_comparison.sub' (fun _ => Prod.snd) fun _ => rfl)
  have r₁ : BasedComparisonFamily T (R true) := BasedComparisonFamily.sub' (fun v a => (a, y' v)) fun _ => rfl
  have r₂ : BasedComparisonFamily W (R false) := BasedComparisonFamily.sub' (fun v a => (y v, a)) fun _ => rfl
  have hsum := tensor_growth_comparison.tensor_growth_sum (O := D.O) (S := fun b => cond b S S') (T := R)
    (Bool.forall_bool.2 ⟨⟨h₂.finite_monomial_family_bound, r₂.local_factor_congruence hW⟩, h₁.finite_monomial_family_bound, r₁.local_factor_congruence hT⟩)
    (Bool.forall_bool.2 ⟨hS'.tensor_growth_trans h₂.finite_monomial_family_bound r₂, hS.tensor_growth_trans h₁.finite_monomial_family_bound r₁⟩)
  obtain ⟨R', hR', hres⟩ := exists_tensor_sum_decomposition (W := fun _ : Bool => fun v => Y v × Y' v) R
  rw [Fintype.sum_bool] at hsum hR'
  exact ⟨_, hsum, hR' ▸ (h₁.prime_condition_mono (hres true)).add (h₂.prime_condition_mono (hres false))⟩

end ResidueDerivationData

end Ari_102.FiniteIntegralSum
