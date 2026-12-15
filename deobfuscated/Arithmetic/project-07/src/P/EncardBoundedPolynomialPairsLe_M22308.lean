module

public import P.FgAdjoinAndIsTranscendenceBasis_M13128
public import P.TensorGrowthSum_M00329

@[expose] public section

open Finset

namespace Ari_102.transcendental_curve_parameter_spec.FiniteSums

variable {Q X A B : Type}

def encard_bounded_polynomial_pairs_le [DecidableEq Q] (a b c d : Fin 4) (x : Fin 4 → Q) : ℚ := if x a = x b ∧ x c = x d then 1 else 0

def exists_uniform_differential_point_bound [DecidableEq Q] : Bool → (Fin 4 → Q) → ℚ
  | true => encard_bounded_polynomial_pairs_le 0 1 2 3
  | false => encard_bounded_polynomial_pairs_le 0 3 1 2

section
variable [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
theorem integral_four_point_kernel (a b c d : Fin 4) : Integral (encard_bounded_polynomial_pairs_le (Q := Q) a b c d) := fun x => by
  unfold encard_bounded_polynomial_pairs_le
  split_ifs
  exacts [⟨1, by simp⟩, ⟨0, by simp⟩]

theorem eval_section_of_boolean_partition [Nonempty Q] (F : MonotoneTensorFunctional (Fin 4)) {a b c d : Fin 4} (r : Fin 4 → Bool)
    (hr : r a = true ∧ r b = true ∧ r c = false ∧ r d = false) :
    F.val (is_term_eval_section (encard_bounded_polynomial_pairs_le (Q := Q) a b c d) id) = (F.d a b + F.d c d) * Real.log (Fintype.card Q) := by
  have h : rational_weight_compatibility (encard_bounded_polynomial_pairs_le (Q := Q) a b c d) (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Q) {a, b}) (finite_product_integrality (A := Q) {c, d})) := by
    have hu : ∀ (u v : Fin 4) (x : Fin 4 → Q), finite_product_integrality {u, v} x = if x u = x v then 1 else 0 := fun u v x => by
      by_cases h : x u = x v <;> simp [finite_product_integrality, h]
    refine ⟨tensor_comparison.sub' (fun _ x => (x, x)) fun x => ?_, tensor_comparison.sub' (fun v x => cond (r v) x.1 x.2) fun x => ?_⟩ <;>
      simp only [encard_bounded_polynomial_pairs_le, exists_bounded_integer_kernel_generators, hu, hr, ite_zero_mul_ite_zero, mul_one, Bool.cond_true, Bool.cond_false]
  rw [F.congr h, F.mul _ _ _ (finite_assignment_bound _) (finite_assignment_bound _), F.pair_indicator_eq_if, F.pair_indicator_eq_if, add_mul]
  rfl

theorem tensor_bound_of_failure [Nonempty Q] {O : GrowthScale} (h : ¬ growth_scale_condition O) :
    tensor_growth_comparison O (encard_bounded_polynomial_pairs_le (Q := Q) 0 2 1 3) (deriv_eq_sum_of_weighted_sum (exists_uniform_differential_point_bound (Q := Q))) := by
  have eva_108 : exists_uniform_differential_point_bound (Q := Q) true ≠ 0 := Function.ne_iff.2 ⟨fun _ => Classical.arbitrary Q, by simp [exists_uniform_differential_point_bound, encard_bounded_polynomial_pairs_le]⟩
  refine tensor_growth_comparison.eventually_exists_subexp_index_1 (Integral.deriv_eq_sum_of_weighted_sum fun i => by cases i <;> exact integral_four_point_kernel _ _ _ _)
    ((tensor_comparison.tensor_comparison_component_sum _ true).exists_residue_specialization.local_factor_congruence eva_108) fun F hF => ?_
  have h4 : F.d 0 2 + F.d 1 3 ≤ max (F.d 0 1 + F.d 2 3) (F.d 0 3 + F.d 1 2) := not_lt.1 fun h' => h ⟨F, hF, h'⟩
  have exh_100 := Real.log_natCast_nonneg (Fintype.card Q)
  rw [eval_section_of_boolean_partition F ![true, false, true, false] (by decide)]
  rcases le_max_iff.1 h4 with h4 | h4
  · refine le_trans ?_ (F.valuation_le_section _ id true)
    rw [exists_uniform_differential_point_bound, eval_section_of_boolean_partition F ![true, true, false, false] (by decide)]
    gcongr
  · refine le_trans ?_ (F.valuation_le_section _ id false)
    rw [exists_uniform_differential_point_bound, eval_section_of_boolean_partition F ![true, false, false, true] (by decide)]
    gcongr

end

theorem multilinear_integral_expansion {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] {X : V → Type}
    [∀ v, Fintype (X v)] {W : ι → V → Type} [∀ i v, Fintype (W i v)] {l : ℕ}
    (A : ∀ v, X v → (Fin l → Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    map_sum_bilinear_columns A (exists_uniform_valuation_bound_of_is_algebraic l (deriv_eq_sum_of_weighted_sum T)) =
      ∑ ω : Fin l → ι, map_sum_bilinear_columns (fun v x y => A v x fun k => ⟨ω k, y k⟩) (family_comparison_of_pointwise fun k => T (ω k)) := by
  have h : exists_uniform_valuation_bound_of_is_algebraic l (deriv_eq_sum_of_weighted_sum T) = ∑ ω : Fin l → ι, family_comparison_of_pointwise fun k => tensor_component T (ω k) := funext fun z => by
    simp only [exists_uniform_valuation_bound_of_is_algebraic, family_comparison_of_pointwise, weighted_deriv_eq_sum, Finset.sum_apply, Fintype.prod_sum]
  rw [h, bilinear_columns_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [map_bilinear_columns_comp (Y := fun v => ∀ k, W (ω k) v) A (fun v y k => ⟨ω k, y k⟩)]
  · simp only [family_comparison_of_pointwise, sigma_extension_apply]
    rfl
  · exact fun v y y' h => funext fun k => sigma_mk_injective (β := fun i => W i v) (congrFun h k)
  · intro z hz v
    choose y hy using fun k => sigma_index_eq_of_ne_zero (prod_ne_zero_iff.1 hz k (mem_univ k)) v
    exact ⟨y, funext hy⟩

def ring [DecidableEq A] [DecidableEq B] (z : Fin 4 → A × B) : ℚ :=
  encard_bounded_polynomial_pairs_le 0 1 2 3 (fun v => (z v).1) * encard_bounded_polynomial_pairs_le 0 3 1 2 fun v => (z v).2

theorem signed_product_formula [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (T : Fin 4 → X → A × B → SignType)
    (x : Fin 4 → X) : signed_transform_bound (X := fun _ => X) T ring x = weight_bound_of_log_separation (fun v x i k => T v x (i, k)) x := by
  rw [signed_transform_bound, range_of_nonvanishing _ _ x
    (fun w : A × A × B × B => ![(w.1, w.2.2.1), (w.1, w.2.2.2), (w.2.1, w.2.2.2), (w.2.1, w.2.2.1)])]
  · simp [weight_bound_of_log_separation, Fintype.sum_prod_type, Fin.prod_univ_four, ring, encard_bounded_polynomial_pairs_le]
  · intro w w' h
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    simp_all [Prod.ext_iff]
  · intro z _ hz
    refine ⟨((z 0).1, (z 2).1, (z 0).2, (z 2).2), funext fun v => ?_⟩
    simp only [ring, encard_bounded_polynomial_pairs_le, ite_zero_mul_ite_zero, ne_eq, ite_eq_right_iff, not_forall] at hz
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hz
    fin_cases v <;> simp [Prod.ext_iff, *]

variable [Fintype Q] [DecidableEq Q] {l L : ℕ}

omit [Fintype Q] in
theorem boolean_family_identity (ω : Fin l → Bool) (z : Fin 4 → Fin l → Q) :
    family_comparison_of_pointwise (X := fun _ _ => Q) (fun k => exists_uniform_differential_point_bound (ω k)) z =
      ring fun v => Equiv.piEquivPiSubtypeProd (fun k => ω k = true) (fun _ => Q) (z v) := by
  have h : ∀ {K : Type} [Fintype K] [DecidableEq K] (a b c d : Fin 4) (y : Fin 4 → K → Q),
      encard_bounded_polynomial_pairs_le a b c d y = ∏ k, encard_bounded_polynomial_pairs_le a b c d fun v => y v k := fun a b c d y => by
    simp only [encard_bounded_polynomial_pairs_le, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff, forall_and]
  rw [family_comparison_of_pointwise, ring, h, h, ← Fintype.prod_subtype_mul_prod_subtype fun k => ω k = true]
  congr 1 <;> refine Fintype.prod_congr _ _ fun k => ?_
  · rw [k.2]
    rfl
  · rw [Bool.eq_false_iff.2 k.2]
    rfl

theorem exists_signed_representation (hQ : Fintype.card Q = 2 ^ L) (ω : Fin l → Bool)
    (T : Fin 4 → X → (Fin l → Q) → SignType) : ∃ f, DifferentialAffineModel (L * l) f ∧ ∀ x,
      signed_transform_bound (X := fun _ => X) T (family_comparison_of_pointwise (X := fun _ _ => Q) fun k => exists_uniform_differential_point_bound (ω k)) x = f x := by
  set e := Equiv.piEquivPiSubtypeProd (fun k => ω k = true) fun _ => Q with he
  refine ⟨weight_bound_of_log_separation fun v x i k => T v x (e.symm (i, k)), differential_affine_model_of_card_le _
    (p := L * Fintype.card {k // ω k = true}) (q := L * Fintype.card {k // ¬ω k = true}) ?_ ?_ ?_, fun x => ?_⟩
  · rw [← mul_add, Fintype.card_subtype_compl, Nat.add_sub_cancel' (Fintype.card_subtype_le _), Fintype.card_fin]
  · rw [Fintype.card_fun, hQ, pow_mul]
  · rw [Fintype.card_fun, hQ, pow_mul]
  · rw [← signed_product_formula fun v x w => T v x (e.symm w)]
    exact Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun z => by
      simp only [boolean_family_identity, ← he, Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply]
      rfl

theorem approximation_of_card_power (hQ : Fintype.card Q = 2 ^ L) {θ acc : ℝ} {J : ℕ}
    (h : finite_assignment_approximation θ acc J (exists_uniform_valuation_bound_of_is_algebraic l (encard_bounded_polynomial_pairs_le (Q := Q) 0 2 1 3)) (exists_uniform_valuation_bound_of_is_algebraic l (deriv_eq_sum_of_weighted_sum (exists_uniform_differential_point_bound (Q := Q))))) :
    finite_approximation_condition (Fin l → Q) (L * l) (J * 2 ^ l) θ acc := by
  obtain ⟨T, e, Z, h⟩ := h
  choose f hf com_102 using fun (j : Fin J) (ω : Fin l → Bool) =>
    exists_signed_representation hQ ω fun v x y => T j v x fun k => ⟨ω k, y k⟩
  refine ⟨Fin J × (Fin l → Bool), inferInstance, fun i => f i.1 i.2, fun i => e i.1, Z, by simp,
    fun i => hf _ _, fun x => ?_⟩
  have hc : exists_uniform_valuation_bound_of_is_algebraic l (encard_bounded_polynomial_pairs_le (Q := Q) 0 2 1 3) x = product_expansion_of_local_factors x := by
    simp only [exists_uniform_valuation_bound_of_is_algebraic, encard_bounded_polynomial_pairs_le, product_expansion_of_local_factors, prod_ite_zero, mem_univ, forall_const, prod_const_one, funext_iff, forall_and]
    split_ifs <;> simp
  have hs : ∀ j, signed_transform_bound (T j) (exists_uniform_valuation_bound_of_is_algebraic l (deriv_eq_sum_of_weighted_sum (exists_uniform_differential_point_bound (Q := Q)))) x = ∑ ω, (f j ω x : ℚ) := fun j => by
    rw [signed_transform_bound, multilinear_integral_expansion, Finset.sum_apply]
    exact sum_congr rfl fun ω _ => com_102 j ω x
  simpa only [hc, hs, Fintype.sum_prod_type, Rat.cast_sum, Rat.cast_intCast, sum_div] using h x

end Ari_102.transcendental_curve_parameter_spec.FiniteSums
