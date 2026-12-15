module

public import P.ExistsGoodPointLeMeanBound_M13061
public import P.MulVolumeBallLeLintegralOfCircleAverag_M54500

@[expose] public section

open Finset

namespace Ari_102.FiniteIntegralSum
open bombieri_lang_height_hypothesis

theorem sum_eq_sum_subtype_of_support {ι M : Type} [Fintype ι] [AddCommMonoid M]
    (p : ι → Prop) [DecidablePred p] {f : ι → M}
    (h : ∀ j, f j ≠ 0 → p j) : ∑ j, f j = ∑ j : {j // p j}, f j :=
  (sum_filter_of_ne fun j _ => h j).symm.trans (sum_subtype _ (fun j => by simp) f)

structure ResidueDerivationData (P Z Ω : Type) [Fintype Ω] where
  O : GrowthScale
  F : MonotoneTensorFunctional P
  w : Ω → ℝ
  σ : Ω → Z → P
  mod : F.dist_le_of_observable_family_close O
  nonneg : ∀ ω, 0 ≤ w ω
  total : ∑ ω, w ω = 1

namespace ResidueDerivationData
variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  (D : ResidueDerivationData P Z Ω) {X X' : P → Type} {Y Y' Y'' : P ⊕ Z → Type} [∀ p, Fintype (X p)]
  [∀ p, Fintype (X' p)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Y' v)] [∀ v, Fintype (Y'' v)]

noncomputable def G : ℝ := D.F.g (id : P → P) + 1

noncomputable def φ (B : (∀ p, X p) → ℚ) : ℝ := Real.exp (D.F.val (is_term_eval_section B id) / D.G)

open Classical in
noncomputable def u (T : (∀ v, Y v) → ℚ) : ℝ := if T = 0 then 0 else
  Real.exp (mul_volume_ball_le_lintegral_of_circle_average D.F D.w D.σ (is_term_eval_section T id) / D.G)

omit [Fintype Z] [DecidableEq Z] in
theorem growth_constant_pos : 0 < D.G :=
  add_pos_of_nonneg_of_pos (D.F.g_nonneg_1 _) one_pos

omit [Fintype Z] [DecidableEq Z] in
theorem functional_pos (B : (∀ p, X p) → ℚ) : 0 < D.φ B :=
  Real.exp_pos _

omit [Fintype Z] [DecidableEq Z] in
theorem map_kernel_product {B : (∀ p, X p) → ℚ} {B' : (∀ p, X' p) → ℚ} (h : B ≠ 0) (h' : B' ≠ 0) :
    D.φ (exists_bounded_integer_kernel_generators B B') = D.φ B * D.φ B' := by
  simp only [φ, D.F.mul _ _ _ h h', add_div, Real.exp_add]

theorem mul_bad_place_weight_le_height : D.u (0 : (∀ v, Y v) → ℚ) = 0 :=
  if_pos rfl

theorem log_weight_eq_of_ne_zero {T : (∀ v, Y v) → ℚ} (h : T ≠ 0) :
    D.u T = Real.exp (mul_volume_ball_le_lintegral_of_circle_average D.F D.w D.σ (is_term_eval_section T id) / D.G) :=
  if_neg h

theorem functional_nonneg (T : (∀ v, Y v) → ℚ) : 0 ≤ D.u T := by
  unfold u; split_ifs <;> positivity

theorem comparison_mono {S : (∀ v, Y v) → ℚ} {T : (∀ v, Y' v) → ℚ} (h : BasedComparisonFamily S T) : D.u S ≤ D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · exact D.mul_bad_place_weight_le_height.trans_le (D.functional_nonneg T)
  rw [D.log_weight_eq_of_ne_zero hS, D.log_weight_eq_of_ne_zero (h.local_factor_congruence hS), Real.exp_le_exp, div_le_div_iff_of_pos_right D.growth_constant_pos]
  exact sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ((D.F.exi_108 _).exists_residue_specialization h id) (D.nonneg ω)

theorem weight_product_1 (S : (∀ v, Y v) → ℚ) (T : (∀ v, Y' v) → ℚ) : D.u (exists_bounded_integer_kernel_generators S T) = D.u S * D.u T := by
  rcases eq_or_ne S 0 with rfl | hS
  · simp [show exists_bounded_integer_kernel_generators (0 : (∀ v, Y v) → ℚ) T = 0 from funext fun _ => zero_mul _, mul_bad_place_weight_le_height]
  rcases eq_or_ne T 0 with rfl | hT
  · simp [show exists_bounded_integer_kernel_generators S (0 : (∀ v, Y' v) → ℚ) = 0 from funext fun _ => mul_zero _, mul_bad_place_weight_le_height]
  rw [D.log_weight_eq_of_ne_zero (siegel_product_ne_zero hS hT), D.log_weight_eq_of_ne_zero hS, D.log_weight_eq_of_ne_zero hT, projection_action_add _ _ hS hT, add_div,
    Real.exp_add]

omit [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] in
theorem projection_action_section (x : IsCompatibleSplitIndex P) : mul_volume_ball_le_lintegral_of_circle_average D.F D.w D.σ (is_term_eval_section x.T (Sum.inl ∘ x.y)) = D.F.val x := by
  show ∑ ω, D.w ω * D.F.val x = _
  rw [← sum_mul, D.total, one_mul]

theorem push_left_value {B : (∀ p, X p) → ℚ} (h : B ≠ 0) : D.u (push Sum.inl B) = D.φ B := by
  rw [D.log_weight_eq_of_ne_zero (push_ne_zero h _)]
  exact congrArg (fun a => Real.exp (a / D.G))
    ((projection_coloring_push D.F D.σ (is_term_eval_section B Sum.inl)).trans (D.projection_action_section (is_term_eval_section B id)))

def rational_functional_bound (T : (∀ v, Y v) → ℚ) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (S : ι → (∀ v, Y v) → ℚ), T = ∑ j, S j ∧
    (∀ j, Integral (S j)) ∧ ∑ j, D.u (S j) ≤ r

variable {D} {T T' : (∀ v, Y v) → ℚ} {W : (∀ v, Y' v) → ℚ} {r r' : ℝ}

theorem rational_functional_bound.self (h : Integral T) : D.rational_functional_bound T (D.u T) :=
  ⟨Unit, inferInstance, fun _ => T, by simp, fun _ => h, by simp⟩

theorem rational_functional_bound.mono (h : D.rational_functional_bound T r) (hr : r ≤ r') : D.rational_functional_bound T r' := by
  obtain ⟨ι, _, S, e, hi, hs⟩ := h
  exact ⟨ι, _, S, e, hi, hs.trans hr⟩

theorem rational_functional_bound.nonneg_of_invariant_approximation (h : D.rational_functional_bound T r) : 0 ≤ r := by
  obtain ⟨_, _, _, -, -, hs⟩ := h
  exact (sum_nonneg fun _ _ => D.functional_nonneg _).trans hs

theorem rational_functional_bound.finite_monomial_family_bound (h : D.rational_functional_bound T r) : Integral T := by
  obtain ⟨ι, _, S, rfl, hi, -⟩ := h
  choose n hn using hi
  exact fun x => ⟨∑ j, n j x, by simp [hn]⟩

theorem rational_functional_bound.add (h : D.rational_functional_bound T r) (h' : D.rational_functional_bound T' r') : D.rational_functional_bound (T + T') (r + r') := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  obtain ⟨ι', _, S', rfl, hi', hs'⟩ := h'
  exact ⟨ι ⊕ ι', inferInstance, Sum.elim S S', by simp [Fintype.sum_sum_type], Sum.rec hi hi',
    by simpa [Fintype.sum_sum_type] using add_le_add hs hs'⟩

theorem rational_functional_bound.prime_condition_mono (h : D.rational_functional_bound T r) (hW : tensor_comparison W T) : D.rational_functional_bound W r := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  obtain ⟨A, hA⟩ := hW
  refine ⟨ι, inferInstance, fun j => map_sum_bilinear_columns (fun v a b => (A v a b : ℚ)) (S j), ?_,
    fun j => tensor_comparison.finite_monomial_family_bound ⟨A, fun _ => rfl⟩ (hi j),
    (sum_le_sum fun j _ => D.comparison_mono ⟨_, fun _ => rfl⟩).trans hs⟩
  funext x
  rw [hA x, bilinear_columns_sum]

protected theorem rational_functional_bound.exists_bounded_integer_kernel_generators (h : D.rational_functional_bound T r) (hW : Integral W) :
    D.rational_functional_bound (exists_bounded_integer_kernel_generators T W) (r * D.u W) := by
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  refine ⟨ι, inferInstance, fun j => exists_bounded_integer_kernel_generators (S j) W, funext fun z => ?_, fun j => (hi j).exists_bounded_integer_kernel_generators hW, ?_⟩
  · simp [exists_bounded_integer_kernel_generators, sum_mul]
  · simpa [weight_product_1, ← sum_mul] using mul_le_mul_of_nonneg_right hs (D.functional_nonneg W)

variable [Nonempty P]

theorem rational_functional_bound.le {B : (∀ p, X p) → ℚ} (h : D.rational_functional_bound T r) (hB : B ≠ 0)
    (hle : tensor_growth_comparison D.O (push Sum.inl B) T) : D.φ B ≤ r := by
  classical
  obtain ⟨ι, _, S, rfl, hi, hs⟩ := h
  rw [sum_eq_sum_subtype_of_support _ fun j (hj : S j ≠ 0) => hj] at hle
  rw [sum_eq_sum_subtype_of_support (fun j => S j ≠ 0) (f := fun j => D.u (S j))
    fun j hj h0 => hj (h0 ▸ D.mul_bad_place_weight_le_height)] at hs
  refine (tensor_growth_functional_bound (σ := D.σ) D.mod D.nonneg D.total hB
    (fun j : {j // S j ≠ 0} => ⟨hi j, j.2⟩) hle
    (lt_add_one _).le D.growth_constant_pos).trans (Eq.trans_le ?_ hs)
  exact sum_congr rfl fun j _ => (D.log_weight_eq_of_ne_zero j.2).symm

theorem rational_functional_bound.exists_tensor_comparison_add {S S' : (∀ v, Y'' v) → ℚ} (h : D.rational_functional_bound T r) (h' : D.rational_functional_bound W r')
    (hT : T ≠ 0) (hW : W ≠ 0)
    (hS : tensor_growth_comparison D.O S T) (hS' : tensor_growth_comparison D.O S' W) :
    ∃ U : (∀ v, Σ _ : Bool, Y v × Y' v) → ℚ, tensor_growth_comparison D.O (S + S') U ∧ D.rational_functional_bound U (r + r') := by
  classical
  obtain ⟨t₀, -⟩ := Function.ne_iff.1 hT
  obtain ⟨w₀, -⟩ := Function.ne_iff.1 hW
  obtain ⟨T₁, hT₁, h_loc_7470⟩ : ∃ T₁ : (∀ v, Y v × Y' v) → ℚ, tensor_comparison T₁ T ∧ BasedComparisonFamily T T₁ :=
    ⟨_, tensor_comparison.fg_adjoin_and_is_transcendence_basis (fun v z => if z.2 = w₀ v then 1 else 0) (fun _ => Prod.fst) fun _ => rfl,
      (tensor_comparison.sub' (fun v y => (y, w₀ v)) fun y => by simp).exists_residue_specialization⟩
  obtain ⟨W₁, hW₁, coordinates_of_weight_operator⟩ : ∃ W₁ : (∀ v, Y v × Y' v) → ℚ, tensor_comparison W₁ W ∧ BasedComparisonFamily W W₁ :=
    ⟨_, tensor_comparison.fg_adjoin_and_is_transcendence_basis (fun v z => if z.1 = t₀ v then 1 else 0) (fun _ => Prod.snd) fun _ => rfl,
      (tensor_comparison.sub' (fun v y => (t₀ v, y)) fun y => by simp).exists_residue_specialization⟩
  have h_loc_19458 := hT₁.finite_monomial_family_bound h.finite_monomial_family_bound
  have coefficient_hom := hW₁.finite_monomial_family_bound h'.finite_monomial_family_bound
  obtain ⟨R, hR, h_le_1608⟩ := exists_tensor_sum_decomposition fun b => cond b T₁ W₁
  refine ⟨deriv_eq_sum_of_weighted_sum fun b => cond b T₁ W₁, ?_, ?_⟩
  · simpa using tensor_growth_comparison.tensor_growth_sum (S := fun b => cond b S S') (T := fun b => cond b T₁ W₁)
      (Bool.forall_bool.2 ⟨⟨coefficient_hom, coordinates_of_weight_operator.local_factor_congruence hW⟩, h_loc_19458, h_loc_7470.local_factor_congruence hT⟩)
      (Bool.forall_bool.2 ⟨hS'.tensor_growth_trans coefficient_hom coordinates_of_weight_operator, hS.tensor_growth_trans h_loc_19458 h_loc_7470⟩)
  · rw [hR, Fintype.sum_bool]
    exact (h.prime_condition_mono ((h_le_1608 true).trans hT₁)).add (h'.prime_condition_mono ((h_le_1608 false).trans hW₁))

end ResidueDerivationData

end Ari_102.FiniteIntegralSum
