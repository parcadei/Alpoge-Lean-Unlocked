module

public import P.FgAdjoinAndIsTranscendenceBasis_M13128
public import P.TensorGrowthSum_M00329

@[expose] public section

open Finset

namespace Ari_102.transcendental_curve_parameter_spec.FiniteSums

variable {Q X A B : Type}

def encard_bounded_polynomial_pairs_le [DecidableEq Q] (a b c d : Fin 4) (x : Fin 4 → Q) : ℚ :=
  if x a = x b ∧ x c = x d then 1 else 0

def exists_uniform_differential_point_bound [DecidableEq Q] : Bool → (Fin 4 → Q) → ℚ
  | true => encard_bounded_polynomial_pairs_le 0 1 2 3
  | false => encard_bounded_polynomial_pairs_le 0 3 1 2

section
variable [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
theorem integral_four_point_kernel (a b c d : Fin 4) : Integral (encard_bounded_polynomial_pairs_le (Q := Q) a b c d) := fun x => by
  unfold encard_bounded_polynomial_pairs_le; split_ifs
  exacts [⟨1, by simp⟩, ⟨0, by simp⟩]

theorem eval_section_of_boolean_partition [Nonempty Q] (F : MonotoneTensorFunctional (Fin 4)) {a b c d : Fin 4} (r : Fin 4 → Bool)
    (hr : r a = true ∧ r b = true ∧ r c = false ∧ r d = false) :
    F.val (is_term_eval_section (encard_bounded_polynomial_pairs_le (Q := Q) a b c d) id) = (F.d a b + F.d c d) * Real.log (Fintype.card Q) := by
  have hE : rational_weight_compatibility (encard_bounded_polynomial_pairs_le (Q := Q) a b c d)
      (exists_bounded_integer_kernel_generators (finite_product_integrality (A := Q) {a, b}) (finite_product_integrality (A := Q) {c, d})) :=
    ⟨tensor_comparison.sub' (fun _ x => (x, x)) fun x => by grind [encard_bounded_polynomial_pairs_le, exists_bounded_integer_kernel_generators, finite_product_integrality],
      tensor_comparison.sub' (fun v z => cond (r v) z.1 z.2) fun z => by grind [encard_bounded_polynomial_pairs_le, exists_bounded_integer_kernel_generators, finite_product_integrality]⟩
  rw [F.congr hE, F.mul _ _ _ (finite_assignment_bound _) (finite_assignment_bound _), F.pair_indicator_eq_if, F.pair_indicator_eq_if,
    add_mul]
  rfl

theorem tensor_bound_of_failure [Nonempty Q] {O : GrowthScale} (h : ¬ growth_scale_condition O) :
    tensor_growth_comparison O (encard_bounded_polynomial_pairs_le (Q := Q) 0 2 1 3) (deriv_eq_sum_of_weighted_sum (exists_uniform_differential_point_bound (Q := Q))) := by
  obtain ⟨q⟩ := ‹Nonempty Q›
  have hs : exists_uniform_differential_point_bound (Q := Q) true ≠ 0 := fun h => by simpa [exists_uniform_differential_point_bound, encard_bounded_polynomial_pairs_le] using congrFun h fun _ => q
  refine tensor_growth_comparison.eventually_exists_subexp_index_1 (Integral.deriv_eq_sum_of_weighted_sum fun i => by cases i <;> exact integral_four_point_kernel (Q := Q) _ _ _ _)
    ((tensor_comparison.tensor_comparison_component_sum (exists_uniform_differential_point_bound (Q := Q)) true).exists_residue_specialization.local_factor_congruence hs) fun F hF => ?_
  have hle := not_lt.1 fun hlt => h ⟨F, hF, hlt⟩
  have exh_100 : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rw [eval_section_of_boolean_partition F ![true, false, true, false] (by decide)]
  rcases le_max_iff.1 hle with h1 | h1
  · exact (mul_le_mul_of_nonneg_right h1 exh_100).trans
      ((eval_section_of_boolean_partition F ![true, true, false, false] (by decide)).symm.trans_le
        (F.valuation_le_section exists_uniform_differential_point_bound id true))
  · exact (mul_le_mul_of_nonneg_right h1 exh_100).trans
      ((eval_section_of_boolean_partition F ![true, false, false, true] (by decide)).symm.trans_le
        (F.valuation_le_section exists_uniform_differential_point_bound id false))

end

theorem multilinear_integral_expansion {V ι : Type} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
    {X : V → Type} [∀ v, Fintype (X v)] {W : ι → V → Type} [∀ i v, Fintype (W i v)] {l : ℕ}
    (A : ∀ v, X v → (Fin l → Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    map_sum_bilinear_columns A (exists_uniform_valuation_bound_of_is_algebraic l (deriv_eq_sum_of_weighted_sum T)) =
      ∑ ω : Fin l → ι, map_sum_bilinear_columns (fun v x y => A v x fun k => ⟨ω k, y k⟩) (family_comparison_of_pointwise fun k => T (ω k)) := by
  have hlo_148 : exists_uniform_valuation_bound_of_is_algebraic l (deriv_eq_sum_of_weighted_sum T) =
      ∑ ω : Fin l → ι, family_comparison_of_pointwise (X := fun _ v => Σ i, W i v) fun k => tensor_component T (ω k) := by
    funext z
    simp only [exists_uniform_valuation_bound_of_is_algebraic, family_comparison_of_pointwise, weighted_deriv_eq_sum, Finset.sum_apply]
    exact Fintype.prod_sum _
  rw [hlo_148, bilinear_columns_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [map_bilinear_columns_comp A (fun v (y : ∀ k, W (ω k) v) k => (⟨ω k, y k⟩ : Σ i, W i v))
    (fun v y y' hy => funext fun k => by simpa using congrFun hy k) fun z hz v => ?_]
  · simp only [family_comparison_of_pointwise, sigma_extension_apply]; rfl
  · rw [family_comparison_of_pointwise, Finset.prod_ne_zero_iff] at hz
    choose y hy using fun k => sigma_index_eq_of_ne_zero (hz k (Finset.mem_univ _)) v
    exact ⟨y, funext hy⟩

def ring [DecidableEq A] [DecidableEq B] (z : Fin 4 → A × B) : ℚ :=
  encard_bounded_polynomial_pairs_le 0 1 2 3 (fun v => (z v).1) * encard_bounded_polynomial_pairs_le 0 3 1 2 fun v => (z v).2

theorem signed_product_formula [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (T : Fin 4 → X → A × B → SignType) (x : Fin 4 → X) :
    signed_transform_bound (X := fun _ => X) T ring x = weight_bound_of_log_separation (fun v x i k => T v x (i, k)) x := by
  rw [signed_transform_bound, range_of_nonvanishing _ _ x
    (fun p : A × A × B × B => ![(p.1, p.2.2.1), (p.1, p.2.2.2), (p.2.1, p.2.2.2), (p.2.1, p.2.2.1)])
    (fun p p' h => ?_) fun y _ hy => ?_]
  · simp [ring, encard_bounded_polynomial_pairs_le, weight_bound_of_log_separation, Fintype.sum_prod_type, Fin.prod_univ_four, mul_assoc]
  · simp_all [funext_iff, Fin.forall_fin_succ, Prod.ext_iff]
  · exact ⟨((y 0).1, (y 2).1, (y 0).2, (y 1).2), by
      simp_all [ring, encard_bounded_polynomial_pairs_le, funext_iff, Fin.forall_fin_succ, Prod.ext_iff]⟩

variable [Fintype Q] [DecidableEq Q] {l L : ℕ}

omit [Fintype Q] in
private theorem prod_upper_triangle_le_off_diagonal {K : Type} [Fintype K] (a b c d : Fin 4) (z : Fin 4 → K → Q) :
    ∏ k, encard_bounded_polynomial_pairs_le a b c d (fun v => z v k) = encard_bounded_polynomial_pairs_le (Q := K → Q) a b c d z := by
  simp [encard_bounded_polynomial_pairs_le, Finset.prod_ite_zero, funext_iff, forall_and]

omit [Fintype Q] in
theorem boolean_family_identity (ω : Fin l → Bool) (z : Fin 4 → Fin l → Q) :
    family_comparison_of_pointwise (X := fun _ _ => Q) (fun k => exists_uniform_differential_point_bound (ω k)) z =
      ring fun v => Equiv.piEquivPiSubtypeProd (fun k => ω k = true) (fun _ => Q) (z v) := by
  rw [family_comparison_of_pointwise, ← Fintype.prod_subtype_mul_prod_subtype (fun k => ω k = true)]
  simp only [ring, Equiv.piEquivPiSubtypeProd_apply, ← prod_upper_triangle_le_off_diagonal]
  congr 1 <;> refine Finset.prod_congr rfl fun k _ => ?_
  · simp only [k.2, exists_uniform_differential_point_bound]
  · simp only [Bool.eq_false_iff.2 k.2, exists_uniform_differential_point_bound]

theorem exists_signed_representation (hQ : Fintype.card Q = 2 ^ L) (ω : Fin l → Bool)
    (T : Fin 4 → X → (Fin l → Q) → SignType) : ∃ f, DifferentialAffineModel (L * l) f ∧ ∀ x,
      signed_transform_bound (X := fun _ => X) T (family_comparison_of_pointwise (X := fun _ _ => Q) fun k => exists_uniform_differential_point_bound (ω k)) x = f x := by
  set e := Equiv.piEquivPiSubtypeProd (fun k => ω k = true) (fun _ : Fin l => Q)
  refine ⟨weight_bound_of_log_separation fun v x i k => T v x (e.symm (i, k)),
    differential_affine_model_of_card_le _ (p := L * Fintype.card {k // ω k = true})
      (q := L * Fintype.card {k // ¬ω k = true}) ?_ (by simp [hQ, ← pow_mul])
      (by simp [hQ, ← pow_mul]), fun x => ?_⟩
  · rw [← mul_add, Fintype.card_subtype_compl, Fintype.card_fin,
      Nat.add_sub_cancel' (by simpa using Fintype.card_subtype_le fun k => ω k = true)]
  · rw [← signed_product_formula (fun v x w => T v x (e.symm w)) x]
    simp only [signed_transform_bound, map_sum_bilinear_columns]
    refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => e) _ _ fun y => ?_
    simp only [Equiv.piCongrRight_apply, Pi.map_apply, Equiv.symm_apply_apply, boolean_family_identity] <;> rfl

theorem approximation_of_card_power (hQ : Fintype.card Q = 2 ^ L) {θ acc : ℝ} {J : ℕ}
    (h : finite_assignment_approximation θ acc J (exists_uniform_valuation_bound_of_is_algebraic l (encard_bounded_polynomial_pairs_le (Q := Q) 0 2 1 3)) (exists_uniform_valuation_bound_of_is_algebraic l (deriv_eq_sum_of_weighted_sum (exists_uniform_differential_point_bound (Q := Q))))) :
    finite_approximation_condition (Fin l → Q) (L * l) (J * 2 ^ l) θ acc := by
  obtain ⟨A, hh, Z, hA⟩ := h
  choose f hf hfx using fun p : Fin J × (Fin l → Bool) =>
    exists_signed_representation (X := Fin l → Q) hQ p.2 fun v x y => A p.1 v x fun k => ⟨p.2 k, y k⟩
  refine ⟨Fin J × (Fin l → Bool), inferInstance, f, fun p => hh p.1, Z, by simp, hf, fun x => ?_⟩
  have hS : ((exists_uniform_valuation_bound_of_is_algebraic l (encard_bounded_polynomial_pairs_le (Q := Q) 0 2 1 3) x : ℚ) : ℝ) = (product_expansion_of_local_factors x : ℝ) := by
    rw [exists_uniform_valuation_bound_of_is_algebraic, prod_upper_triangle_le_off_diagonal]
    simp only [encard_bounded_polynomial_pairs_le, product_expansion_of_local_factors]; split_ifs <;> simp_all
  have hT : ∀ j, signed_transform_bound (A j) (exists_uniform_valuation_bound_of_is_algebraic l (deriv_eq_sum_of_weighted_sum (exists_uniform_differential_point_bound (Q := Q)))) x = ∑ ω, (f (j, ω) x : ℚ) :=
    fun j => by
    rw [signed_transform_bound, multilinear_integral_expansion, Finset.sum_apply]
    exact Finset.sum_congr rfl fun ω _ => hfx (j, ω) x
  simpa [hS, hT, Fintype.sum_prod_type, Finset.sum_div] using hA x

end Ari_102.transcendental_curve_parameter_spec.FiniteSums
