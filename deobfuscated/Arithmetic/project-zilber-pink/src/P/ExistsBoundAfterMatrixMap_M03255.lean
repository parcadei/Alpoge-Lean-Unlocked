module

public import P.PrimeDegreeBoundsMapCastIntMatrix_M11015
public import P.FlatConditionTranspose_M10269
import P.HomogeneousGradientEstimate_M92030
import P.WeightedScaleMul_M15542

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations

variable {A B ι κ : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat)

namespace Moc_101
section
theorem valuation_cover_nonneg (e : Moc_101 A) : 0 ≤ e.inv_product_pos_and_le_inv_mul_pow := Real.iSup_nonneg fun _ => norm_nonneg _
theorem norm_component_le_bound (e : Moc_101 A) (l) : ‖e.d l‖ ≤ e.inv_product_pos_and_le_inv_mul_pow := le_ciSup (f := fun l => ‖e.d l‖)
    (Finite.bddAbove_range _) l
theorem combined_cover_eq_max (e : Moc_101 A) (e' : Moc_101 B) : (e.mul e').inv_product_pos_and_le_inv_mul_pow = max e.inv_product_pos_and_le_inv_mul_pow e'.inv_product_pos_and_le_inv_mul_pow := le_antisymm
    (Real.iSup_le (Sum.forall.2 ⟨fun l => (norm_component_le_bound e l).trans (le_max_left _ _),
    fun l => (norm_component_le_bound e' l).trans (le_max_right _ _)⟩) ((valuation_cover_nonneg e).trans (le_max_left _ _)))
    (max_le (Real.iSup_le (fun l => norm_component_le_bound (e.mul e') (.inl l)) (valuation_cover_nonneg _))
      (Real.iSup_le (fun l => norm_component_le_bound (e.mul e') (.inr l)) (valuation_cover_nonneg _)))
theorem cover_product_le_sum {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, Moc_101 (A p)) : (wei_100 e).inv_product_pos_and_le_inv_mul_pow ≤ ∑ p, (e
    p).inv_product_pos_and_le_inv_mul_pow := by
  have h0 : ∀ p, 0 ≤ (e p).inv_product_pos_and_le_inv_mul_pow := fun p => Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun l => ?_) (sum_nonneg fun p _ => h0 p)
  have h1 : ‖(e l.1).d l.2‖ ≤ (e l.1).inv_product_pos_and_le_inv_mul_pow := le_ciSup (f := fun l' => ‖(e l.1).d l'‖)
      (Finite.bddAbove_range _) l.2
  exact h1.trans (single_le_sum (f := fun p => (e p).inv_product_pos_and_le_inv_mul_pow) (fun p _ => h0 p) (mem_univ l.1))
theorem cover_scale_mul (e : Moc_101 A) {t : ℝ} (ht : 0 ≤ t) : (e.eval_weighted_homogeneous_scale t).inv_product_pos_and_le_inv_mul_pow = t * e.inv_product_pos_and_le_inv_mul_pow := by
  simp only [inv_product_pos_and_le_inv_mul_pow, eval_weighted_homogeneous_scale, norm_smul, Real.norm_of_nonneg ht]
  exact (Real.mul_iSup_of_nonneg ht _).symm
theorem cover_transpose (e : Moc_101 A) : e.flat_condition_transpose.inv_product_pos_and_le_inv_mul_pow = e.inv_product_pos_and_le_inv_mul_pow := by simp [inv_product_pos_and_le_inv_mul_pow, flat_condition_transpose, dual_block,
    EuclideanSpace.norm_eq]
omit [Fintype A] in
private theorem reduction_and_atlas_hypotheses (e : Moc_101 A) : e.ReductionAndAtlasHypotheses e := fun l => .inr ⟨l, rfl⟩
omit [Fintype A] in
private theorem local_valuation_transfer_refl (e : Moc_101 A) : e.Loc e :=
  Loc.block_function_transfer id (fun l' _ _ hx => hx l' rfl) (fun _ => 1) (constant_mem_block_submonoid 1) (fun _ _ => (one_mul
      _).symm)
    fun _ _ _ => le_rfl
omit [Fintype A] [Fintype B] in
private theorem reduction_hypotheses_mul {e e' : Moc_101 A} {f f' : Moc_101 B} (h : e.ReductionAndAtlasHypotheses e') (h' : f.ReductionAndAtlasHypotheses f') :
    (e.mul f).ReductionAndAtlasHypotheses (e'.mul f') :=
  Sum.forall.2 ⟨fun l => (h l).imp_right fun ⟨l', h⟩ => ⟨.inl l', h⟩,
    fun l => (h' l).imp_right fun ⟨l', h⟩ => ⟨.inr l', h⟩⟩
omit [Fintype A] [Fintype B] in
private theorem graded_column_choice_mul {e e' : Moc_101 A} {f f' : Moc_101 B} (h : e.Loc e') (h' : f.Loc f') :
    (e.mul f).Loc (e'.mul f') := by
  obtain ⟨K, hK, hT, hw⟩ := h; obtain ⟨K', hK', hT', hw'⟩ := h'
  refine ⟨fun x x' => K (fun l => x (.inl l)) (fun l => x' (.inl l)) * K' (fun l => x (.inr l))
      (fun l => x' (.inr l)),
    block_function_mul_mem (local_coordinate_map_compatibility hK id _ _ (fun v _ _ hx => hx (.inl v) rfl) (fun v _ _ hx => hx (.inl v)
        rfl))
      (local_coordinate_map_compatibility hK' id _ _ (fun v _ _ hx => hx (.inr v) rfl) (fun v _ _ hx => hx (.inr v) rfl)),
    fun ω x => ?_, fun ω x x' h0 h1 => ?_⟩
  · exact (congrArg₂ (· * ·) (hT ω.1 _) (hT' ω.2 _)).trans ((sum_pi_sum_type_mul (X := (e'.mul f').X)
      (fun y => K _ y * e'.T ω.1 y) fun y => K' _ y * f'.T ω.2 y).symm.trans
        (sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _))
  · rw [product_family_value, product_family_value]
    exact add_le_add (hw ω.1 _ _ (left_ne_zero_of_mul h0) (left_ne_zero_of_mul h1))
      (hw' ω.2 _ _ (right_ne_zero_of_mul h0) (right_ne_zero_of_mul h1))
omit [Fintype A] in
theorem labelled_configuration_relation.exists_root_reflection_matrix (e : Moc_101 A) : e.labelled_configuration_relation e := Relation.ReflTransGen.refl
omit [Fintype A] in
theorem labelled_configuration_relation.trans {e e' e'' : Moc_101 A} (h : e.labelled_configuration_relation e') (h' : e'.labelled_configuration_relation e'') : e.labelled_configuration_relation e'' :=
    Relation.ReflTransGen.trans h h'
theorem labelled_configuration_relation.transfer_of_product_factorization {e e' : Moc_101 A} (h : e'.L → e.L) (hd : ∀ l, e'.d l = e.d (h l))
    (hn : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) (f : ∀ l, e.X l → ℚ) (r : ∀ l, e.X (h l) → e'.X l)
    (hT : ∀ ω z, e.T ω z = (∏ l, f l (z l)) * e'.T ω fun l => r l (z (h l)))
    (hw : ∀ ω z, e.T ω z ≠ 0 → e.norm_sum_le_homogeneous_card z ≤ e'.norm_sum_le_homogeneous_card fun l => r l (z (h l))) : e.labelled_configuration_relation e' := by
  refine .single (generator_step_iff.2 ⟨hn, Loc.block_function_transfer (fun x l => r l (x (h l))) ?_ (fun x => ∏ l, f l (x
      l)) ?_ hT hw⟩)
  · intro l' x₁ x₂ hx; rw [hx (h l') (hd l').symm]
  · exact block_function_prod_mem _ fun l _ => block_kernel_compatibility.pow_mul_mem_of_span_mul_le (z := e.d l) fun x₁ x₂ _ _ h1 _ => by rw [h1 l rfl]
theorem labelled_configuration_relation.exi_108 {e e' : Moc_101 A} (h : e.labelled_configuration_relation e') (f : B → A) : (e.exi_108 f).labelled_configuration_relation (e'.exi_108 f) :=
    h.lift (·.exi_108 f) fun _ _ ho ⟨K, hK, hT, hw⟩ => ⟨ho, K, hK, fun ω => hT (f ω), fun ω => hw (f
    ω)⟩
theorem labelled_configuration_relation.up {e e' : Moc_101 A} (h : e.labelled_configuration_relation e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).labelled_configuration_relation (e'.up c') :=
    (h.lift (·.up c) fun _ _ ho ⟨K, hK, hT, hw⟩ => ⟨ho, K, hK, hT, fun ω x x' h1 h2 => by
    simpa [up_apply] using hw ω x x' h1 h2⟩).trans (.single (generator_step_iff.2 ⟨reduction_and_atlas_hypotheses _, Loc.block_function_transfer id
      (fun l' _ _ hx => hx l' rfl) (fun _ => 1) (constant_mem_block_submonoid 1) (fun _ _ => (one_mul _).symm)
      fun _ x _ => by
        exact (up_apply e' c x).trans_le ((by linarith : e'.norm_sum_le_homogeneous_card x + c ≤ e'.norm_sum_le_homogeneous_card x + c').trans_eq
            (up_apply e' c' x).symm)⟩))
theorem labelled_configuration_relation.mul {e e' : Moc_101 A} {f f' : Moc_101 B} (h : e.labelled_configuration_relation e') (h' : f.labelled_configuration_relation f') : (e.mul f).labelled_configuration_relation
    (e'.mul f') := (h.lift (·.mul f) fun _ _ ho hl => ⟨reduction_hypotheses_mul ho (reduction_and_atlas_hypotheses f), graded_column_choice_mul hl
    (local_valuation_transfer_refl f)⟩).trans
    (h'.lift (e'.mul ·) fun _ _ ho hl => ⟨reduction_hypotheses_mul (reduction_and_atlas_hypotheses e') ho, graded_column_choice_mul (local_valuation_transfer_refl e') hl⟩)
theorem labelled_configuration_relation.flat_condition_transpose {e e' : Moc_101 A} (h : e.labelled_configuration_relation e') : e.flat_condition_transpose.labelled_configuration_relation e'.flat_condition_transpose := h.lift (·.flat_condition_transpose) fun _ _ ho
    ⟨K, hK, hT, hw⟩ => ⟨fun l => (ho l).imp
    (fun h => (congrArg dual_block h).trans dual_block_zero) fun ⟨l', h⟩ => ⟨l', congrArg dual_block h⟩, K,
      local_coordinate_map_compatibility hK dual_block id id (fun v _ _ hx => hx v rfl) (fun v _ _ hx => hx v rfl), hT, hw⟩
theorem labelled_configuration_relation.eval_weighted_homogeneous_scale {e e' : Moc_101 A} (h : e.labelled_configuration_relation e') {t : ℝ} (ht : 0 ≤ t) : (e.eval_weighted_homogeneous_scale t).labelled_configuration_relation (e'.eval_weighted_homogeneous_scale t)
    := h.lift (·.eval_weighted_homogeneous_scale t) fun e₁ e₂ ho ⟨K, hK, hT, hw⟩ => ⟨fun l => (ho l).imp
    (fun h => (congrArg (t • ·) h).trans (smul_zero t)) fun ⟨l', h⟩ => ⟨l', congrArg (t • ·) h⟩, K,
      local_coordinate_map_compatibility hK (t • ·) id id (fun v _ _ hx => hx v rfl) (fun v _ _ hx => hx v rfl), hT,
        fun ω x x' h1 h2 => (homogeneous_norm_scale e₁ t x).trans_le ((mul_le_mul_of_nonneg_left (hw ω x x' h1
            h2) ht).trans_eq
          (homogeneous_norm_scale e₂ t x').symm)⟩

private theorem integral_data_of_fiber_indicator (e : Moc_101 A) (hd : ∀ l, e.d l = 0) (hw : ∀ x, e.norm_sum_le_homogeneous_card x = 0) (φ : (∀ l,
    e.X l) ≃ A)
    (hT : ∀ ω x, e.T ω x = exists_bounded_eliminant_of_invariant_family (φ x = ω)) : e.Int_103 := by
  refine ⟨.single (generator_step_iff.2 ⟨fun l => .inl (hd l), Loc.block_function_transfer (fun x _ => φ x) (fun _ x₁ x₂ hx
      => ?_)
    (fun _ => 1) (constant_mem_block_submonoid 1) (fun ω x => by rw [hT, one_mul]; rfl) fun _ x _ => by rw [hw]; simp
        [norm_sum_le_homogeneous_card, finite_family_of_curried_bounds]⟩),
    .single (generator_step_iff.2 ⟨fun _ => .inl rfl, Loc.block_function_transfer (fun z => φ.symm (z ())) (fun l' z₁ z₂ hz
        => ?_)
      (fun _ => 1) (constant_mem_block_submonoid 1) (fun ω z => by rw [hT, one_mul]; erw [φ.apply_symm_apply]; rfl)
        fun _ z _ => by rw [hw]; simp [norm_sum_le_homogeneous_card, finite_family_of_curried_bounds]⟩)⟩
  · rw [funext fun l => hx l (by simp [hd, finite_family_of_curried_bounds])]
  · rw [hz () (by simp [hd, finite_family_of_curried_bounds])]

theorem integral_polynomial_data_mul : ((finite_family_of_curried_bounds A).mul (finite_family_of_curried_bounds B)).Int_103 := integral_data_of_fiber_indicator _ (Sum.forall.2 ⟨fun _ =>
    rfl, fun _ => rfl⟩)
    (fun _ => by simp only [norm_sum_le_homogeneous_card]; rw [sum_eq_zero fun l _ => by cases l <;> rfl]; simp [mul, finite_family_of_curried_bounds])
    ⟨fun x => (x (.inl ()), x (.inr ())), fun p => Sum.rec (fun _ => p.1) (fun _ => p.2),
      fun x => funext (Sum.forall.2 ⟨fun _ => rfl, fun _ => rfl⟩), fun _ => rfl⟩ fun ω x => by
    show _ = exists_bounded_eliminant_of_invariant_family ((x (.inl ()), x (.inr ())) = ω)
    simp only [mul, finite_family_of_curried_bounds, exists_bounded_eliminant_of_invariant_family, Prod.ext_iff]; split_ifs <;> simp_all [Prod.ext_iff]
theorem integral_data_product {P : Type} [Fintype P] [DecidableEq P] (A : P → Type) [∀ p, Fintype (A p)] :
    (wei_100 fun p => finite_family_of_curried_bounds (A p)).Int_103 := integral_data_of_fiber_indicator _ (fun _ => rfl) (fun _ => by simp [norm_sum_le_homogeneous_card, wei_100,
             finite_family_of_curried_bounds])
    ⟨fun x p => x ⟨p, ()⟩, fun a l => a l.1, fun _ => rfl, fun _ => rfl⟩
    fun ω x => by
      show _ = exists_bounded_eliminant_of_invariant_family ((fun p => x ⟨p, ()⟩) = ω); simp only [wei_100, finite_family_of_curried_bounds, exists_bounded_eliminant_of_invariant_family, prod_boole]
      congr 1; exact propext ⟨fun h => funext fun i => h i (mem_univ i), fun h i _ => congrFun h i⟩
theorem transpose_family_integral_polynomial_data : (finite_family_of_curried_bounds A).flat_condition_transpose.Int_103 := integral_data_of_fiber_indicator _ (fun _ => dual_block_zero) (fun _ => by
    simp [norm_sum_le_homogeneous_card, flat_condition_transpose, finite_family_of_curried_bounds]) (Equiv.funUnique Unit A)
    fun _ _ => rfl
theorem integral_polynomial_data_scale (t : ℝ) : ((finite_family_of_curried_bounds A).eval_weighted_homogeneous_scale t).Int_103 := integral_data_of_fiber_indicator _ (fun _ => smul_zero t)
    (fun _ => by simp [norm_sum_le_homogeneous_card, eval_weighted_homogeneous_scale, finite_family_of_curried_bounds])
    (Equiv.funUnique Unit A) fun _ _ => rfl
end
end Moc_101

theorem interpolate_congr {s : ℝ} {t t' u u' : Moc_101 A} (h : t.labelled_configuration_relation t') (h' : u.labelled_configuration_relation u') : (exi_114 s t u).labelled_configuration_relation
    (exi_114 s t' u') := (modular_configuration_relation h h' _).up _
theorem matrix_configuration_congr {s : ℝ} {b b' : κ → Moc_101 A} {a a' : ι → Moc_101 A} (h : ∀ k, (b k).labelled_configuration_relation (b' k))
    (h' : ∀ i, (a i).labelled_configuration_relation (a' i)) (m : Matrix κ ι ℚ) : (homogeneous_zero_of_linear_tests s b a m).labelled_configuration_relation (homogeneous_zero_of_linear_tests s b' a' m) :=
        (modular_configuration_relation (Moc_101.labelled_configuration_congr h) (Moc_101.labelled_configuration_congr h') _).up _
theorem homogeneous_test_extension_eq (e : B ≃ A) (s G : ℝ) (b : κ → Moc_101 A) (a : ι → Moc_101 A) (m : Matrix κ ι ℚ) :
    (homogeneous_zero_of_linear_tests s (fun k => (b k).exi_108 e) (fun i => (a i).exi_108 e) m).ex F G = (homogeneous_zero_of_linear_tests s b a m).ex F G
        := by
  unfold homogeneous_zero_of_linear_tests
  rw [Fintype.card_congr e]
  congr 2
  refine transfer_matrix_comparison s (Moc_101.eval_sum_elim_eq_algebra_map_mul b) (Moc_101.eval_sum_elim_eq_algebra_map_mul a) (Prod.map id e) (Prod.map id e) fun f =>
    Fintype.sum_equiv ((Equiv.refl κ).prodCongr e) _ _ fun β =>
      Fintype.sum_equiv ((Equiv.refl ι).prodCongr e) _ _ fun α => ?_
  simp only [Prod.map, id]
  congr 2
  exact propext e.injective.eq_iff.symm
theorem unit_trace_pairing_eq (s G : ℝ) (t u : Moc_101 A) :
    (homogeneous_zero_of_linear_tests s (fun _ : Unit => t) (fun _ : Unit => u) 1).ex F G = (exi_114 s t u).ex F G := by
  convert FiniteVariableFamily.expectation_eq_of_mutual_relation F G (single_matrix_related_trace (s := s) (fun _ : Unit => t) (fun _ : Unit => u)
      () () 1)
    (trace_related_single_one (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () ()) using 3
  ext ⟨⟩ ⟨⟩; simp
theorem uniform_trace_estimate_1 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) (G : ℝ) :
    (exi_114 s (Moc_101.finite_family_of_curried_bounds A) (Moc_101.finite_family_of_curried_bounds A)).ex F G = 1 := by
  classical
  let y : Unit ⊕ Unit → double_block_equiv := Sum.elim (fun _ => 0 + !₂[0, s]) fun _ => 0
  have hU (z : Unit ⊕ Unit → A) : (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover A y).T z = if z (.inl ()) = z (.inr ()) then 1 else 0 :=
    if_congr ⟨fun h => h _ _, fun h => by rintro (_ | _) (_ | _) <;> simp [h]⟩ rfl rfl
  have hL (c c' : A) : ∑ β, ∑ α, (if β = α then (1 : ℚ) else 0) * (if c = β then 1 else 0) *
      (if c' = α then 1 else 0) = if c = c' then 1 else 0 := by simp [eq_comm]
  have hV : Flat.half_support_integral y = s := by
    rw [half_support_integral_eq_of_range y ![!₂[0, s], 0] (by simp [y, Set.union_comm]), half_support_integral_pair]
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  have h0 : (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover A y).T ≠ 0 := fun h => by
    have := (hU fun _ => Classical.arbitrary A).symm.trans (congrFun h _); simp at this
    exact one_ne_zero this
  rw [exi_114, FiniteVariableFamily.ex_up_eq_int_cast, FiniteVariableFamily.expectation_eq_of_mutual_relation F G (b := FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover A y), FiniteVariableFamily.ex_eq_exp_of_ne_zero F G h0, FiniteVariableFamily.support_integral_log_card,
      hV,
    ← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
  all_goals
    refine .transfer_of_product_factorization id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id)
      (fun z => ?_) fun z _ => by rw [sum_transfer_norm_eq_add]; simp [Moc_101.norm_sum_le_homogeneous_card, Moc_101.finite_family_of_curried_bounds, FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover, FiniteVariableFamily.norm_sum_le_homogeneous_card]
  · rw [prod_const_one, one_mul]; exact Eq.symm ((hU _).trans (hL _ _).symm)
  · rw [prod_const_one, one_mul]; exact (hU _).trans (hL _ _).symm
theorem ex_homogeneous_scale (hF : F.finsupp_integer_weight_compatibility) {t : ℝ} (ht : 0 < t) (s G : ℝ) (b : κ → Moc_101 A) (a : ι → Moc_101
    A)
    (m : Matrix κ ι ℚ) : (homogeneous_zero_of_linear_tests (t * s) (fun k => (b k).eval_weighted_homogeneous_scale t) (fun i => (a i).eval_weighted_homogeneous_scale t) m).ex F
        (t * G) =
      (homogeneous_zero_of_linear_tests s b a m).ex F G := by
  rw [← FiniteVariableFamily.ex_scale F hF (homogeneous_zero_of_linear_tests s b a m) ht]
  congr 1
  have e : (!₂[0, t * s] : double_block_equiv) = t • !₂[0, s] := by ext i; fin_cases i <;> simp
  have key {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
      (homogeneous_zero_of_linear_tests s b a m).reweight_variable_family y w c = (homogeneous_zero_of_linear_tests s b a m).reweight_variable_family y' w' c' := by subst hy hw hc; rfl
  refine key (funext ?_) (funext ?_) ?_
  · rintro ((_ | l) | (_ | l))
    · show (0 : double_block_equiv) + !₂[0, t * s] = t • ((0 : double_block_equiv) + !₂[0, s]); rw [e, smul_add, smul_zero]
    · show t • _ + !₂[0, t * s] = t • (_ + !₂[0, s]); rw [e, smul_add]; rfl
    · exact (smul_zero t).symm
    · rfl
  · rintro ((_ | l) | (_ | l)) <;> first | rfl | exact funext fun o => o.rec (mul_zero t).symm fun
      _ => rfl
  · show 0 + 0 + -(t * s * _) = t * (0 + 0 + -(s * _))
    ring
omit [Fintype A] in
private theorem transpose_block_diagonal (a : ι → Moc_101 A) : (Moc_101.eval_sum_elim_eq_algebra_map_mul a).flat_condition_transpose = Moc_101.eval_sum_elim_eq_algebra_map_mul fun i => (a i).flat_condition_transpose := by
  simp only [Moc_101.eval_sum_elim_eq_algebra_map_mul, Moc_101.flat_condition_transpose]; congr 1; funext o; cases o <;> simp [Moc_101.dual_block_zero]
theorem ex_transpose {F F' : Flat} (h : flat_compatible F F') (s G : ℝ) (b : κ → Moc_101 A) (a : ι → Moc_101 A)
    (m : Matrix κ ι ℚ) : (homogeneous_zero_of_linear_tests s b a m).ex F' G =
      (homogeneous_zero_of_linear_tests s (fun i => (a i).flat_condition_transpose) (fun k => (b k).flat_condition_transpose) m.transpose).ex F G := by
  unfold homogeneous_zero_of_linear_tests
  rw [FiniteVariableFamily.ex_up_eq_int_cast, FiniteVariableFamily.ex_up_eq_int_cast, FiniteVariableFamily.ex_transpose_of_compatible h, transpose_neg_scale, transpose_block_diagonal, transpose_block_diagonal, matrix_pairing_swap, neg_neg]
  congr 3; funext α β; congr 1; exact propext eq_comm
theorem ex_homogeneous_le {s R G : ℝ} (hs : 0 ≤ s) (b : κ → Moc_101 A) (a : ι → Moc_101 A) (m : Matrix κ ι ℚ)
    (hb : ∀ k, (b k).inv_product_pos_and_le_inv_mul_pow ≤ R) (ha : ∀ i, (a i).inv_product_pos_and_le_inv_mul_pow ≤ R) (hR : 0 ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 <
        G) :
    (homogeneous_zero_of_linear_tests s b a m).ex F G ≤ ∑ k, ∑ i, (exi_114 s (b k) (a i)).ex F G := matrix_ex_le_sum F b a hs
        m hR (fun k l => (Moc_101.norm_component_le_bound _ l).trans (hb k))
    (fun i l => (Moc_101.norm_component_le_bound _ l).trans (ha i)) hG h0

variable {S C R : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]

theorem eventually_trace_bounded (𝒰 : Ultrafilter S) {s : ℝ} (hs : 0 < s) (u : C → ∀ σ, Moc_101 (𝒜 σ)) (t : R → ∀
    σ, Moc_101 (𝒜 σ))
    (hu : binary_lattice_criterion (𝒰 : Filter S) u) (ht : binary_lattice_criterion (𝒰 : Filter S) t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (exi_114 s (t r σ) (u c σ)).ex F s ≤ B) :
    ∃ r : FinitelyGeneratedRelAlgClosedBase C R, flat_valuation_transfer F 𝒰 s u t r ∧ r.MatrixNormScaling := by
  refine FiniteMatrixFamilies.binary_lattice_estimate hs hu ht
    (fun b a m => (exists_pointwise_ultrafilter_limit 𝒰 fun σ => (FiniteMatrixFamilies.exp_bound_of_based_comparison s u t b a m σ).ex F s).toNNReal) fun b a m =>
        ?_
  obtain ⟨B, hB⟩ := FiniteMatrixFamilies.eventually_exp_bound hs hu ht hb b a m
  have h := tendsto_ultrafilter_of_bounded_1 𝒰 hB
  unfold FiniteMatrixFamilies.TwoPointTestFunction
  rwa [Real.coe_toNNReal _ (ge_of_tendsto h (Eventually.of_forall fun σ => FiniteVariableFamily.ex_nonneg F s _))]

theorem flat_valuation_transfer.tendsto_of_flat_valuation_transfer {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, Moc_101 (𝒜 σ)} {t : R → ∀ σ, Moc_101 (𝒜 σ)} {r :
    FinitelyGeneratedRelAlgClosedBase C R}
    (h : flat_valuation_transfer F 𝒰 s u t r) (c : C) (k : R) :
    Tendsto (fun σ => (exi_114 s (t k σ) (u c σ)).ex F s) 𝒰 (𝓝 (r.tendsto_of_flat_valuation_transfer ⟨k, 0⟩ ⟨c, 0⟩)) := by
  have h0 : ∀ {A} (e : Moc_101 A), e.up 0 = e := fun e => by cases e; simp [Moc_101.up]
  have := h (fun _ : Unit => ⟨k, 0⟩) (fun _ : Unit => ⟨c, 0⟩) 1
  simp only [mul_zero, neg_zero, h0, unit_trace_pairing_eq] at this
  exact this

theorem flat_valuation_transfer.congr {𝒰 : Filter S} {s : ℝ} (hs : 0 < s) {u u' : C → ∀ σ, Moc_101 (𝒜 σ)} {t t' : R → ∀
    σ, Moc_101 (𝒜 σ)}
    {r : FinitelyGeneratedRelAlgClosedBase C R} (h : flat_valuation_transfer F 𝒰 s u t r) (hu : ∀ c, ∀ᶠ σ in 𝒰, (u c σ).Eqv (u' c σ))
    (ht : ∀ k, ∀ᶠ σ in 𝒰, (t k σ).Eqv (t' k σ)) : flat_valuation_transfer F 𝒰 s u' t' r := by
  intro ι κ _ _ b a m
  refine (h b a m).congr' ?_
  filter_upwards [eventually_all.2 fun i => hu (a i).c, eventually_all.2 fun k => ht (b k).c] with
      σ h1 h2
  exact FiniteVariableFamily.expectation_eq_of_mutual_relation F s (matrix_configuration_congr (fun k => (h2 k).1.up le_rfl) (fun i => (h1 i).1.up le_rfl)
      m)
    (matrix_configuration_congr (fun k => (h2 k).2.up le_rfl) (fun i => (h1 i).2.up le_rfl) m)

def Tag.map_cell_measure {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f
    h.1, h.2⟩⟩

theorem flat_valuation_transfer.pull {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, Moc_101 (𝒜 σ)} {t : R → ∀ σ, Moc_101 (𝒜 σ)} {r :
    FinitelyGeneratedRelAlgClosedBase C R}
    (h : flat_valuation_transfer F 𝒰 s u t r) {C' R' : Type} (f : C' → C) (g : R' → R) :
    flat_valuation_transfer F 𝒰 s (u ∘ f) (t ∘ g) (r.pull (Tag.map_cell_measure f) (Tag.map_cell_measure g)) := fun b a m => h (Tag.map g
        ∘ b) (Tag.map f ∘ a) m

theorem flat_valuation_transfer.flat_condition_transpose {F F' : Flat} (hm : flat_compatible F F') {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, Moc_101 (𝒜
    σ)}
    {t : R → ∀ σ, Moc_101 (𝒜 σ)} {r : FinitelyGeneratedRelAlgClosedBase C R} (h : flat_valuation_transfer F 𝒰 s u t r) :
    flat_valuation_transfer F' 𝒰 s (fun k σ => (t k σ).flat_condition_transpose) (fun c σ => (u c σ).flat_condition_transpose) r.flat_condition_transpose := by
  intro ι κ _ _ b a m
  rw [FilteredMatrixGauge.dual_norm_eq_transpose]
  refine (h (Tag.exi_106 ∘ a) (Tag.exi_106 ∘ b) m.transpose).congr fun σ => ?_
  rw [ex_transpose hm]
  simp [Tag.exi_106, MatrixRepresentation.transpose_up_1, Moc_101.edge_swap_involutive, mul_neg]

end Ari_102.FiniteConfigurations
