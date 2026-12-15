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
set_option linter.unusedSectionVars false
theorem valuation_cover_nonneg (e : Moc_101 A) : 0 ≤ e.inv_product_pos_and_le_inv_mul_pow := Real.iSup_nonneg fun _ => norm_nonneg _
theorem norm_component_le_bound (e : Moc_101 A) (l) : ‖e.d l‖ ≤ e.inv_product_pos_and_le_inv_mul_pow :=
  le_ciSup (f := fun l => ‖e.d l‖) (Finite.bddAbove_range _) l
theorem combined_cover_eq_max (e : Moc_101 A) (e' : Moc_101 B) : (e.mul e').inv_product_pos_and_le_inv_mul_pow = max e.inv_product_pos_and_le_inv_mul_pow e'.inv_product_pos_and_le_inv_mul_pow := by
  refine le_antisymm (Real.iSup_le ?_ (le_max_of_le_left e.valuation_cover_nonneg)) (max_le ?_ ?_)
  · rintro (l | l)
    exacts [le_max_of_le_left (e.norm_component_le_bound l), le_max_of_le_right (e'.norm_component_le_bound l)]
  · exact Real.iSup_le (fun l => (e.mul e').norm_component_le_bound (.inl l)) (valuation_cover_nonneg _)
  · exact Real.iSup_le (fun l => (e.mul e').norm_component_le_bound (.inr l)) (valuation_cover_nonneg _)
theorem cover_product_le_sum {P : Type} [Fintype P] {A : P → Type} (e : ∀ p, Moc_101 (A p)) : (wei_100 e).inv_product_pos_and_le_inv_mul_pow ≤ ∑ p, (e p).inv_product_pos_and_le_inv_mul_pow := by
  have h0 (p) : 0 ≤ (e p).inv_product_pos_and_le_inv_mul_pow := Real.iSup_nonneg fun _ => norm_nonneg _
  refine Real.iSup_le (fun l => le_trans ?_ (single_le_sum (fun p _ => h0 p) (mem_univ l.1)))
    (sum_nonneg fun p _ => h0 p)
  exact le_ciSup (f := fun l' => ‖(e l.1).d l'‖) (Finite.bddAbove_range _) l.2
theorem cover_scale_mul (e : Moc_101 A) {t : ℝ} (ht : 0 ≤ t) : (e.eval_weighted_homogeneous_scale t).inv_product_pos_and_le_inv_mul_pow = t * e.inv_product_pos_and_le_inv_mul_pow :=
  Eq.symm ((Real.mul_iSup_of_nonneg ht _).trans (iSup_congr fun l => (norm_smul_of_nonneg ht (e.d l)).symm))
theorem cover_transpose (e : Moc_101 A) : e.flat_condition_transpose.inv_product_pos_and_le_inv_mul_pow = e.inv_product_pos_and_le_inv_mul_pow :=
  iSup_congr fun l => show ‖dual_block (e.d l)‖ = ‖e.d l‖ by simp [dual_block, EuclideanSpace.norm_eq]
omit [Fintype A] in
theorem labelled_configuration_relation.exists_root_reflection_matrix (e : Moc_101 A) : e.labelled_configuration_relation e := Relation.ReflTransGen.refl
omit [Fintype A] in
theorem labelled_configuration_relation.trans {e e' e'' : Moc_101 A} (h : e.labelled_configuration_relation e') (h' : e'.labelled_configuration_relation e'') : e.labelled_configuration_relation e'' := Relation.ReflTransGen.trans h h'
theorem labelled_configuration_relation.transfer_of_product_factorization {e e' : Moc_101 A} (h : e'.L → e.L) (hd : ∀ l, e'.d l = e.d (h l))
    (hn : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) (f : ∀ l, e.X l → ℚ) (r : ∀ l, e.X (h l) → e'.X l)
    (hT : ∀ ω z, e.T ω z = (∏ l, f l (z l)) * e'.T ω fun l => r l (z (h l)))
    (hw : ∀ ω z, e.T ω z ≠ 0 → e.norm_sum_le_homogeneous_card z ≤ e'.norm_sum_le_homogeneous_card fun l => r l (z (h l))) : e.labelled_configuration_relation e' :=
  (Loc.block_function_transfer _ (fun l _ _ hx => congrArg (r l) (hx (h l) (hd l).symm)) _
    (block_function_prod_mem _ fun l _ => block_kernel_compatibility.pow_mul_mem_of_span_mul_le (z := e.d l) fun _ _ _ _ hx _ => congrArg (f l) (hx l rfl)) hT hw).prime_degree_bounds_map_cast_int_matrix hn
theorem labelled_configuration_relation.exi_108 {e e' : Moc_101 A} (h : e.labelled_configuration_relation e') (f : B → A) : (e.exi_108 f).labelled_configuration_relation (e'.exi_108 f) :=
  h.lift (Moc_101.exi_108 · f) fun _ _ ho hl => ⟨ho, hl.exi_108 f⟩
theorem labelled_configuration_relation.up {e e' : Moc_101 A} (h : e.labelled_configuration_relation e') {c c' : ℝ} (hc : c ≤ c') : (e.up c).labelled_configuration_relation (e'.up c') :=
  (h.lift (Moc_101.up · c) fun _ _ ho hl => ⟨ho, hl.up le_rfl⟩).trans (((Loc.exists_root_reflection_matrix e').up hc).prime_degree_bounds_map_cast_int_matrix (ReductionAndAtlasHypotheses.exists_root_reflection_matrix e'))
theorem labelled_configuration_relation.mul {e e' : Moc_101 A} {f f' : Moc_101 B} (h : e.labelled_configuration_relation e') (h' : f.labelled_configuration_relation f') : (e.mul f).labelled_configuration_relation (e'.mul f') :=
  (h.lift (Moc_101.mul · f) fun _ _ ho hl => ⟨ho.mul (ReductionAndAtlasHypotheses.exists_root_reflection_matrix f), hl.mul (Loc.exists_root_reflection_matrix f)⟩).trans
    (h'.lift e'.mul fun _ _ ho hl => ⟨(ReductionAndAtlasHypotheses.exists_root_reflection_matrix e').mul ho, (Loc.exists_root_reflection_matrix e').mul hl⟩)
theorem labelled_configuration_relation.flat_condition_transpose {e e' : Moc_101 A} (h : e.labelled_configuration_relation e') : e.flat_condition_transpose.labelled_configuration_relation e'.flat_condition_transpose :=
  h.lift Moc_101.flat_condition_transpose fun _ _ ho hl => ⟨fun l => (ho l).imp (fun h => (congrArg dual_block h).trans dual_block_zero)
    fun ⟨l', h⟩ => ⟨l', congrArg dual_block h⟩, hl.flat_condition_transpose⟩
theorem labelled_configuration_relation.eval_weighted_homogeneous_scale {e e' : Moc_101 A} (h : e.labelled_configuration_relation e') {t : ℝ} (ht : 0 ≤ t) : (e.eval_weighted_homogeneous_scale t).labelled_configuration_relation (e'.eval_weighted_homogeneous_scale t) :=
  h.lift (Moc_101.eval_weighted_homogeneous_scale · t) fun _ _ ho hl => ⟨fun l => (ho l).imp (fun h => (congrArg (t • ·) h).trans (smul_zero t))
    fun ⟨l', h⟩ => ⟨l', congrArg (t • ·) h⟩, hl.eval_weighted_homogeneous_scale ht⟩

private theorem integral_data_of_fiber_indicator (e : Moc_101 A) (hd : ∀ l, e.d l = 0) (hw : ∀ x, e.norm_sum_le_homogeneous_card x = 0) (φ : (∀ l, e.X l) ≃ A)
    (hT : ∀ ω x, e.T ω x = exists_bounded_eliminant_of_invariant_family (φ x = ω)) : e.Int_103 := by
  have hp (ω : A) (z) : (finite_family_of_curried_bounds A).T ω z = exists_bounded_eliminant_of_invariant_family (z () = ω) := (ite_eq_indicator_mul 1).trans (mul_one _)
  have hp' (z) : (finite_family_of_curried_bounds A).norm_sum_le_homogeneous_card z = 0 := (add_zero _).trans sum_const_zero
  constructor
  · exact (Loc.block_function_transfer (e' := finite_family_of_curried_bounds A) (fun x _ => φ x) (fun _ _ _ h => congrArg φ (funext fun l => h l (hd l)))
      (fun _ => 1) (constant_mem_block_submonoid 1) (fun ω x => (hT ω x).trans ((one_mul _).trans (hp ω fun _ => φ x)).symm)
      fun _ x _ => ((hw x).trans (hp' _).symm).le).prime_degree_bounds_map_cast_int_matrix fun l => Or.inl (hd l)
  · exact (Loc.block_function_transfer (e := finite_family_of_curried_bounds A) (fun x => φ.symm (x ())) (fun l _ _ h => by rw [h () (hd l).symm])
      (fun _ => 1) (constant_mem_block_submonoid 1) (fun ω x => by rw [hT, one_mul, φ.apply_symm_apply (x ())]; exact hp ω x)
      fun _ x _ => by rw [hw, hp']).prime_degree_bounds_map_cast_int_matrix fun _ => Or.inl rfl

theorem integral_polynomial_data_mul : ((finite_family_of_curried_bounds A).mul (finite_family_of_curried_bounds B)).Int_103 := by
  refine integral_data_of_fiber_indicator _ (by rintro (l | l) <;> rfl) (fun x => (product_family_value ..).trans (by simp [norm_sum_le_homogeneous_card, finite_family_of_curried_bounds]))
    ⟨fun x => (x (.inl ()), x (.inr ())), fun p => Sum.rec (fun _ => p.1) fun _ => p.2,
      fun x => funext (by rintro (l | l) <;> rfl), fun _ => rfl⟩ fun ω x => ?_
  refine (congrArg₂ (· * ·) (ite_eq_indicator_mul 1) (ite_eq_indicator_mul 1)).trans ?_
  rw [mul_one, mul_one, ← indicator_and]
  exact congrArg exists_bounded_eliminant_of_invariant_family (propext ⟨fun h => Prod.ext h.1 h.2, fun h => h ▸ ⟨rfl, rfl⟩⟩)
theorem integral_data_product {P : Type} [Fintype P] [DecidableEq P] (A : P → Type) [∀ p, Fintype (A p)] :
    (wei_100 fun p => finite_family_of_curried_bounds (A p)).Int_103 := by
  refine integral_data_of_fiber_indicator _ (fun _ => rfl) (fun x => (product_norm_sum ..).trans (by simp [norm_sum_le_homogeneous_card, finite_family_of_curried_bounds]))
    ⟨fun x p => x ⟨p, ()⟩, fun ω l => ω l.1, fun _ => rfl, fun _ => rfl⟩ fun ω x => ?_
  refine (prod_congr rfl fun p _ => (ite_eq_indicator_mul 1).trans (mul_one _)).trans ((forall_indicator_eq_prod _).symm.trans ?_)
  exact congrArg exists_bounded_eliminant_of_invariant_family (propext funext_iff.symm)
theorem transpose_family_integral_polynomial_data : (finite_family_of_curried_bounds A).flat_condition_transpose.Int_103 :=
  integral_data_of_fiber_indicator _ (fun _ => dual_block_zero) (fun _ => (add_zero _).trans sum_const_zero) (Equiv.funUnique Unit A)
    fun _ _ => (ite_eq_indicator_mul 1).trans (mul_one _)
theorem integral_polynomial_data_scale (t : ℝ) : ((finite_family_of_curried_bounds A).eval_weighted_homogeneous_scale t).Int_103 :=
  integral_data_of_fiber_indicator _ (fun _ => smul_zero t) (fun _ => (homogeneous_norm_scale ..).trans (by simp [norm_sum_le_homogeneous_card, finite_family_of_curried_bounds]))
    (Equiv.funUnique Unit A) fun _ _ => (ite_eq_indicator_mul 1).trans (mul_one _)
end
end Moc_101

theorem interpolate_congr {s : ℝ} {t t' u u' : Moc_101 A} (h : t.labelled_configuration_relation t') (h' : u.labelled_configuration_relation u') : (exi_114 s t u).labelled_configuration_relation (exi_114 s t' u') :=
  (modular_configuration_relation h h' _).up _
theorem matrix_configuration_congr {s : ℝ} {b b' : κ → Moc_101 A} {a a' : ι → Moc_101 A} (h : ∀ k, (b k).labelled_configuration_relation (b' k))
    (h' : ∀ i, (a i).labelled_configuration_relation (a' i)) (m : Matrix κ ι ℚ) : (homogeneous_zero_of_linear_tests s b a m).labelled_configuration_relation (homogeneous_zero_of_linear_tests s b' a' m) :=
  (modular_configuration_relation (Moc_101.labelled_configuration_congr h) (Moc_101.labelled_configuration_congr h') _).up _
theorem homogeneous_test_extension_eq (e : B ≃ A) (s G : ℝ) (b : κ → Moc_101 A) (a : ι → Moc_101 A) (m : Matrix κ ι ℚ) :
    (homogeneous_zero_of_linear_tests s (fun k => (b k).exi_108 e) (fun i => (a i).exi_108 e) m).ex F G = (homogeneous_zero_of_linear_tests s b a m).ex F G := by
  classical
  refine congrArg (FiniteVariableFamily.ex F G) (congrArg₂ FiniteVariableFamily.up ?_ (by rw [Fintype.card_congr e]))
  refine transfer_matrix_comparison s (Moc_101.eval_sum_elim_eq_algebra_map_mul b) (Moc_101.eval_sum_elim_eq_algebra_map_mul a) (Prod.map id e) (Prod.map id e) fun f => ?_
  refine Fintype.sum_equiv ((Equiv.refl κ).prodCongr e) _ _ fun β =>
    Fintype.sum_equiv ((Equiv.refl ι).prodCongr e) _ _ fun α => ?_
  exact congrArg (· * _) (if_congr e.injective.eq_iff.symm rfl rfl)
theorem unit_trace_pairing_eq (s G : ℝ) (t u : Moc_101 A) :
    (homogeneous_zero_of_linear_tests s (fun _ : Unit => t) (fun _ : Unit => u) 1).ex F G = (exi_114 s t u).ex F G := by
  refine FiniteVariableFamily.expectation_eq_of_mutual_relation F G ?_ ?_
  · convert single_matrix_related_trace (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () () 1
    ext
    simp
  · convert trace_related_single_one (s := s) (fun _ : Unit => t) (fun _ : Unit => u) () ()
    ext
    simp
theorem uniform_trace_estimate_1 [Nonempty A] {s : ℝ} (hs : 0 ≤ s) (G : ℝ) :
    (exi_114 s (Moc_101.finite_family_of_curried_bounds A) (Moc_101.finite_family_of_curried_bounds A)).ex F G = 1 := by
  classical
  let y : Unit ⊕ Unit → double_block_equiv := Sum.elim (fun _ => 0 + !₂[0, s]) fun _ => 0
  have hT (c c' : A) : ∑ β, ∑ α, (if β = α then (1 : ℚ) else 0) * (if c = β then 1 else 0) * (if c' = α then 1 else 0) =
      if c = c' then 1 else 0 := by simp [eq_comm]
  have hU (z : Unit ⊕ Unit → A) : (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover A y).T z = if z (.inl ()) = z (.inr ()) then 1 else 0 := by
    refine if_congr ⟨fun h => h _ _, fun h => ?_⟩ rfl rfl
    rintro (l | l) (l' | l')
    exacts [rfl, h, h.symm, rfl]
  have hw (z) : (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover A y).norm_sum_le_homogeneous_card z = 0 := (add_zero _).trans sum_const_zero
  have hw' (k z) : (matrix_relation_of_modular_compatibility s (Moc_101.finite_family_of_curried_bounds A) (Moc_101.finite_family_of_curried_bounds A) k).norm_sum_le_homogeneous_card z = 0 :=
    (sum_transfer_norm_eq_add ..).trans (by simp [Moc_101.norm_sum_le_homogeneous_card, Moc_101.finite_family_of_curried_bounds])
  have h0 : (FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover A y).T ≠ 0 := fun h =>
    one_ne_zero (((hU _).trans (ite_eq_left rfl)).symm.trans (congrFun h fun _ => Classical.arbitrary A))
  have hV : Flat.half_support_integral y = s := by
    rw [half_support_integral_eq_of_range y ![!₂[0, s], 0] (by simp [y, Set.union_comm]), half_support_integral_pair]
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]
  rw [exi_114, FiniteVariableFamily.ex_up_eq_int_cast, FiniteVariableFamily.expectation_eq_of_mutual_relation F G (b := FiniteVariableFamily.exists_adjoin_coeffs_of_valuation_cover A y), FiniteVariableFamily.ex, ite_eq_right h0, FiniteVariableFamily.support_integral_log_card, hV, ← Real.exp_add,
    neg_div, neg_add_cancel, Real.exp_zero]
  · refine FiniteVariableFamily.labelled_configuration_relation.transfer_of_product_factorization id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
      fun z _ => ((hw' _ z).trans (hw _).symm).le
    rw [prod_const_one, one_mul]
    exact Eq.symm ((hU _).trans (hT _ _).symm)
  · refine FiniteVariableFamily.labelled_configuration_relation.transfer_of_product_factorization id (fun _ => rfl) (fun _ _ => 1) (Sum.rec (fun _ => id) fun _ => id) (fun z => ?_)
      fun z _ => ((hw z).trans (hw' _ _).symm).le
    rw [prod_const_one, one_mul]
    exact (hU _).trans (hT _ _).symm
theorem ex_homogeneous_scale (hF : F.finsupp_integer_weight_compatibility) {t : ℝ} (ht : 0 < t) (s G : ℝ) (b : κ → Moc_101 A) (a : ι → Moc_101 A)
    (m : Matrix κ ι ℚ) : (homogeneous_zero_of_linear_tests (t * s) (fun k => (b k).eval_weighted_homogeneous_scale t) (fun i => (a i).eval_weighted_homogeneous_scale t) m).ex F (t * G) =
      (homogeneous_zero_of_linear_tests s b a m).ex F G := by
  refine Eq.trans (congrArg (FiniteVariableFamily.ex F (t * G)) ?_) (FiniteVariableFamily.ex_scale F hF (homogeneous_zero_of_linear_tests s b a m) ht)
  have h {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
      (homogeneous_zero_of_linear_tests s b a m).reweight_variable_family y w c = (homogeneous_zero_of_linear_tests s b a m).reweight_variable_family y' w' c' := by rw [hy, hw, hc]
  refine h (funext ?_) (funext ?_) ?_
  · have e : (!₂[0, t * s] : double_block_equiv) = t • !₂[0, s] := by
      ext i
      fin_cases i <;> simp
    rintro ((_ | l) | (_ | l))
    · exact (congrArg₂ (· + ·) (smul_zero t).symm e).trans (smul_add ..).symm
    · exact (congrArg _ e).trans (smul_add ..).symm
    · exact (smul_zero t).symm
    · rfl
  · rintro ((_ | l) | (_ | l))
    · rfl
    · exact funext fun o => o.rec (mul_zero t).symm fun _ => rfl
    · rfl
    · exact funext fun o => o.rec (mul_zero t).symm fun _ => rfl
  · change 0 + 0 + -(t * s * _) = t * (0 + 0 + -(s * _))
    ring
omit [Fintype A] in
private theorem transpose_block_diagonal (a : ι → Moc_101 A) : (Moc_101.eval_sum_elim_eq_algebra_map_mul a).flat_condition_transpose = Moc_101.eval_sum_elim_eq_algebra_map_mul fun i => (a i).flat_condition_transpose := by
  simp only [Moc_101.flat_condition_transpose, Moc_101.eval_sum_elim_eq_algebra_map_mul]
  congr 1
  funext o
  cases o
  exacts [Moc_101.dual_block_zero, rfl]
theorem ex_transpose {F F' : Flat} (h : flat_compatible F F') (s G : ℝ) (b : κ → Moc_101 A) (a : ι → Moc_101 A)
    (m : Matrix κ ι ℚ) : (homogeneous_zero_of_linear_tests s b a m).ex F' G =
      (homogeneous_zero_of_linear_tests s (fun i => (a i).flat_condition_transpose) (fun k => (b k).flat_condition_transpose) m.transpose).ex F G := by
  classical
  rw [homogeneous_zero_of_linear_tests, homogeneous_zero_of_linear_tests, FiniteVariableFamily.ex_up_eq_int_cast, FiniteVariableFamily.ex_up_eq_int_cast, FiniteVariableFamily.ex_transpose_of_compatible h, transpose_neg_scale, matrix_pairing_swap, neg_neg, transpose_block_diagonal, transpose_block_diagonal]
  congr 3
  exact funext₂ fun α β => if_congr eq_comm rfl rfl
theorem ex_homogeneous_le {s R G : ℝ} (hs : 0 ≤ s) (b : κ → Moc_101 A) (a : ι → Moc_101 A) (m : Matrix κ ι ℚ)
    (hb : ∀ k, (b k).inv_product_pos_and_le_inv_mul_pow ≤ R) (ha : ∀ i, (a i).inv_product_pos_and_le_inv_mul_pow ≤ R) (hR : 0 ≤ R) (hG : s + 4 * R ≤ G) (h0 : 0 < G) :
    (homogeneous_zero_of_linear_tests s b a m).ex F G ≤ ∑ k, ∑ i, (exi_114 s (b k) (a i)).ex F G :=
  matrix_ex_le_sum F b a hs m hR (fun k l => ((b k).norm_component_le_bound l).trans (hb k))
    (fun i l => ((a i).norm_component_le_bound l).trans (ha i)) hG h0

variable {S C R : Type} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]

theorem eventually_trace_bounded (𝒰 : Ultrafilter S) {s : ℝ} (hs : 0 < s) (u : C → ∀ σ, Moc_101 (𝒜 σ)) (t : R → ∀ σ, Moc_101 (𝒜 σ))
    (hu : binary_lattice_criterion (𝒰 : Filter S) u) (ht : binary_lattice_criterion (𝒰 : Filter S) t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in (𝒰 : Filter S), (exi_114 s (t r σ) (u c σ)).ex F s ≤ B) :
    ∃ r : FinitelyGeneratedRelAlgClosedBase C R, flat_valuation_transfer F 𝒰 s u t r ∧ r.MatrixNormScaling := by
  refine FiniteMatrixFamilies.binary_lattice_estimate hs hu ht (fun b a m => (exists_pointwise_ultrafilter_limit 𝒰 fun σ => (FiniteMatrixFamilies.exp_bound_of_based_comparison s u t b a m σ).ex F s).toNNReal)
    fun b a m => ?_
  obtain ⟨B, hB⟩ := FiniteMatrixFamilies.eventually_exp_bound hs hu ht hb b a m
  have h := tendsto_ultrafilter_of_bounded_1 𝒰 hB
  rwa [Real.coe_toNNReal _ (ge_of_tendsto' h fun _ => FiniteVariableFamily.ex_nonneg ..)]

theorem flat_valuation_transfer.tendsto_of_flat_valuation_transfer {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, Moc_101 (𝒜 σ)} {t : R → ∀ σ, Moc_101 (𝒜 σ)} {r : FinitelyGeneratedRelAlgClosedBase C R}
    (h : flat_valuation_transfer F 𝒰 s u t r) (c : C) (k : R) :
    Tendsto (fun σ => (exi_114 s (t k σ) (u c σ)).ex F s) 𝒰 (𝓝 (r.tendsto_of_flat_valuation_transfer ⟨k, 0⟩ ⟨c, 0⟩)) :=
  (h (fun _ : Unit => ⟨k, 0⟩) (fun _ : Unit => ⟨c, 0⟩) 1).congr fun σ => by simp [unit_trace_pairing_eq, trace_ex_shift]

theorem flat_valuation_transfer.congr {𝒰 : Filter S} {s : ℝ} (hs : 0 < s) {u u' : C → ∀ σ, Moc_101 (𝒜 σ)} {t t' : R → ∀ σ, Moc_101 (𝒜 σ)}
    {r : FinitelyGeneratedRelAlgClosedBase C R} (h : flat_valuation_transfer F 𝒰 s u t r) (hu : ∀ c, ∀ᶠ σ in 𝒰, (u c σ).Eqv (u' c σ))
    (ht : ∀ k, ∀ᶠ σ in 𝒰, (t k σ).Eqv (t' k σ)) : flat_valuation_transfer F 𝒰 s u' t' r := by
  have _ := hs
  intro ι κ _ _ b a m
  refine (h b a m).congr' ?_
  filter_upwards [eventually_all.2 fun i => hu (a i).c, eventually_all.2 fun k => ht (b k).c] with σ hσ hσ'
  exact FiniteVariableFamily.expectation_eq_of_mutual_relation F s (matrix_configuration_congr (fun k => (hσ' k).1.up le_rfl) (fun i => (hσ i).1.up le_rfl) m)
    (matrix_configuration_congr (fun k => (hσ' k).2.up le_rfl) (fun i => (hσ i).2.up le_rfl) m)

def Tag.map_cell_measure {C C' : Type} (f : C → C') : Tag C →o Tag C' := ⟨Tag.map f, fun _ _ h => ⟨congrArg f h.1, h.2⟩⟩

theorem flat_valuation_transfer.pull {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, Moc_101 (𝒜 σ)} {t : R → ∀ σ, Moc_101 (𝒜 σ)} {r : FinitelyGeneratedRelAlgClosedBase C R}
    (h : flat_valuation_transfer F 𝒰 s u t r) {C' R' : Type} (f : C' → C) (g : R' → R) :
    flat_valuation_transfer F 𝒰 s (u ∘ f) (t ∘ g) (r.pull (Tag.map_cell_measure f) (Tag.map_cell_measure g)) :=
  fun b a m => h (Tag.map g ∘ b) (Tag.map f ∘ a) m

theorem flat_valuation_transfer.flat_condition_transpose {F F' : Flat} (hm : flat_compatible F F') {𝒰 : Filter S} {s : ℝ} {u : C → ∀ σ, Moc_101 (𝒜 σ)}
    {t : R → ∀ σ, Moc_101 (𝒜 σ)} {r : FinitelyGeneratedRelAlgClosedBase C R} (h : flat_valuation_transfer F 𝒰 s u t r) :
    flat_valuation_transfer F' 𝒰 s (fun k σ => (t k σ).flat_condition_transpose) (fun c σ => (u c σ).flat_condition_transpose) r.flat_condition_transpose := by
  intro ι κ _ _ b a m
  rw [FilteredMatrixGauge.dual_norm_eq_transpose]
  refine (h (Tag.exi_106 ∘ a) (Tag.exi_106 ∘ b) m.transpose).congr fun σ => ?_
  rw [ex_transpose hm]
  simp only [MatrixRepresentation.transpose_up_1, Moc_101.edge_swap_involutive, Function.comp, Tag.exi_106, mul_neg, neg_neg]

end Ari_102.FiniteConfigurations
