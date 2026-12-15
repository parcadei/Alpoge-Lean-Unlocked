import Mathlib
import P.BinaryPolynomial_M57542
import P.CardCommonZerosLeOfNotDvd_M94823

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace NumberFieldPolynomials_1

open Polynomial

namespace C

section Helpers

variable {L : Type} [Field L]

noncomputable def bivariate_eval_linear_map : L[X][X] →ₗ[L] (L × L → L) where
  toFun G := NumberFieldPolynomials_1.ev G
  map_add' G H := by
    funext z
    exact evalEval_add _ _ G H
  map_smul' c G := by
    funext z
    simp [NumberFieldPolynomials_1.ev, evalEval_smul]

theorem bivariate_eval_eq (G : L[X][X]) : bivariate_eval_linear_map G = NumberFieldPolynomials_1.ev G := rfl

theorem bivariate_space_eq_map_bidegree (p q : ℕ) : NumberFieldPolynomials_1.bivariate_function_space L p q = (bidegree_submodule (L := L) p q).map bivariate_eval_linear_map := by
  unfold NumberFieldPolynomials_1.bivariate_function_space
  have : (NumberFieldPolynomials_1.ev '' (box p q : Set L[X][X])) =
      (bivariate_eval_linear_map : L[X][X] →ₗ[L] (L × L → L)) '' ((bidegree_submodule (L := L) p q : Set L[X][X])) := rfl
  rw [this, Submodule.span_image, Submodule.span_eq]

theorem mem_bivariate_space_iff {p q : ℕ} {φ : L × L → L} :
    φ ∈ NumberFieldPolynomials_1.bivariate_function_space L p q ↔ ∃ G ∈ box p q, NumberFieldPolynomials_1.ev G = φ := by
  rw [bivariate_space_eq_map_bidegree, Submodule.mem_map]
  exact Iff.rfl

theorem evaluation_rank_eq_finrank (Z : Finset (L × L)) (p q : ℕ) :
    NumberFieldPolynomials_1.exi_111 (NumberFieldPolynomials_1.bivariate_function_space L p q) Z = Module.finrank L (bidegree_evaluation_submodule (Z : Set (L × L)) p q) := by
  unfold NumberFieldPolynomials_1.exi_111
  rw [bivariate_space_eq_map_bidegree, ← Submodule.map_comp]
  rfl

theorem finrank_box_of_injective_eval (S : Set (L × L)) (p q : ℕ)
    (h : ∀ G ∈ box p q, (∀ z ∈ S, G.evalEval z.1 z.2 = 0) → G = 0) :
    Module.finrank L (bidegree_evaluation_submodule S p q) = (p + 1) * (q + 1) := by
  obtain ⟨T, hT, hrange⟩ : ∃ T : bidegree_submodule (L := L) p q →ₗ[L] (S → L),
      (∀ G, T G = place_evaluation_map S (G : L[X][X])) ∧ LinearMap.range T = bidegree_evaluation_submodule S p q :=
    ⟨(place_evaluation_map S).comp (bidegree_submodule p q).subtype, fun G => rfl, by
      rw [LinearMap.range_comp, Submodule.range_subtype]
      rfl⟩
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro G hG
    apply Subtype.ext
    exact h G (mem_bidegree_iff_box.mp G.2) (fun z hz => by
      have := congrFun hG ⟨z, hz⟩
      rw [hT] at this
      exact this)
  rw [← hrange, LinearMap.finrank_range_of_inj hinj, NumberFieldPolynomials_1.uniformized_torsion_subgroup]

theorem eval_eval_eq_swap_eval (G : L[X][X]) (x y : L) :
    G.evalEval x y = ((Bivariate.swap G).map (evalRingHom y)).eval x := by
  rw [eval_map_eval_eq_eval_eval, eval_eval_swap]

theorem nat_degree_swap_eval_le (G : L[X][X]) (y : L) :
    ((Bivariate.swap G).map (evalRingHom y)).natDegree ≤ degree_of_var_sub_const_le_one G :=
  natDegree_map_le

theorem finrank_horizontal_slice {p q : ℕ} (A : Finset L) (hA : p < A.card) (y : L) :
    Module.finrank L (bidegree_evaluation_submodule ((A ×ˢ {y} : Finset (L × L)) : Set (L × L)) p q) = p + 1 := by
  set S : Set (L × L) := ((A ×ˢ {y} : Finset (L × L)) : Set (L × L))
  obtain ⟨T, hT, hrange⟩ : ∃ T : degreeLT L (p + 1) →ₗ[L] (S → L),
      (∀ g, T g = place_evaluation_map S (C (g : L[X]))) ∧
        LinearMap.range T = (degreeLT L (p + 1)).map ((place_evaluation_map S).comp polynomial_linear_lift) :=
    ⟨((place_evaluation_map S).comp polynomial_linear_lift).comp (degreeLT L (p + 1)).subtype, fun g => rfl, by
      rw [LinearMap.range_comp, Submodule.range_subtype]⟩
  have hS : ∀ z ∈ S, z.2 = y ∧ z.1 ∈ A := by
    intro z hz
    simp only [S, Finset.coe_product, Finset.coe_singleton, Set.mem_prod, Finset.mem_coe,
      Set.mem_singleton_iff] at hz
    exact ⟨hz.2, hz.1⟩
  have heq : bidegree_evaluation_submodule S p q = (degreeLT L (p + 1)).map ((place_evaluation_map S).comp polynomial_linear_lift) := by
    apply le_antisymm
    · intro f hf
      obtain ⟨G, hG, rfl⟩ := Submodule.mem_map.mp hf
      refine Submodule.mem_map.mpr ⟨(Bivariate.swap G).map (evalRingHom y), ?_, ?_⟩
      · rw [mem_degreeLT]
        have hd : ((Bivariate.swap G).map (evalRingHom y)).natDegree ≤ p :=
          (nat_degree_swap_eval_le G y).trans (mem_bidegree_iff_box.mp hG).1
        exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hd)
      · funext z
        obtain ⟨hz2, -⟩ := hS z z.2
        show (C ((Bivariate.swap G).map (evalRingHom y))).evalEval (z : L × L).1 (z : L × L).2 =
          G.evalEval (z : L × L).1 (z : L × L).2
        rw [evalEval_C, eval_eval_eq_swap_eval G _ _, hz2]
    · intro f hf
      obtain ⟨g, hg, rfl⟩ := Submodule.mem_map.mp hf
      refine Submodule.mem_map.mpr ⟨C g, ?_, rfl⟩
      exact box_mono_2 le_rfl (Nat.zero_le q) (constant_mem_box (nat_degree_le_of_mem_degree_lt hg))
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    apply Subtype.ext
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ A
    · intro x hx
      have hxS : (x, y) ∈ S := by
        simp [S, hx]
      have := congrFun hg ⟨(x, y), hxS⟩
      rw [hT] at this
      change (C (g : L[X])).evalEval x y = 0 at this
      rwa [evalEval_C] at this
    · exact (nat_degree_le_of_mem_degree_lt g.2).trans_lt hA
  rw [heq, ← hrange, LinearMap.finrank_range_of_inj hinj,
    (Polynomial.degreeLTEquiv L (p + 1)).finrank_eq, Module.finrank_fin_fun]

end Helpers

theorem box_absolute_value_bound : NumberFieldPolynomials_1.RationalBoxApproximation.absolute_value_bound_condition := by
  intro L _ p q p' q' G H
  refine ⟨fun hG hH => tmul_mul_mem_box hG hH, fun hG hH => (bidegree_submodule p q).add_mem hG hH,
    fun c hG => (bidegree_submodule p q).smul_mem c hG, swap_mem_box_iff.symm,
    fun hG hH => ⟨first_degree_mul hG hH, bivariate_degree_mul hG hH⟩,
    ⟨fun h => ⟨h.2, coefficient_degree_le_iff.mp h.1⟩, fun h => ⟨coefficient_degree_le_iff.mpr h.2, h.1⟩⟩,
    fun z => eval_eval_swap _ _ G, first_degree_swap G, second_degree_swap G, fun m h => curve_function_field_swap_iff.mpr h, ?_,
    fun φ => mem_bivariate_space_iff⟩
  have : Submodule.span L (box p q : Set L[X][X]) = bidegree_submodule p q :=
    Submodule.span_eq (bidegree_submodule p q)
  rw [this, NumberFieldPolynomials_1.uniformized_torsion_subgroup]

theorem box_field_condition : NumberFieldPolynomials_1.RationalBoxApproximation.binary_polynomial_fiber_criterion := by
  intro L _ m characteristic_locus x h_mem_495
  classical
  have eva_108 : NumberFieldPolynomials_1.exi_113 characteristic_locus x ≠ 0 := characteristic_locus_eval_ne_zero h_mem_495 x
  refine ⟨eva_108, ?_, ?_⟩
  · unfold NumberFieldPolynomials_1.homogeneous_system_of_integral_extension
    exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)
  · intro y
    unfold NumberFieldPolynomials_1.homogeneous_system_of_integral_extension
    simp only [Multiset.mem_toFinset]
    rw [mem_roots eva_108, IsRoot.def]
    exact eval_map_eval_eq_eval_eval x y characteristic_locus ▸ Iff.rfl

theorem box_finset_condition : NumberFieldPolynomials_1.RationalBoxApproximation.absolute_value_condition_40 := by
  intro L _ p q A B hA
  refine ⟨fun hB => ⟨?_, ?_⟩, fun y => ⟨?_, ?_⟩⟩
  · intro G hG h
    exact lar_100 hG A B (by omega) (by omega)
      (fun x hx y hy => h (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩))
  · rw [evaluation_rank_eq_finrank]
    apply finrank_box_of_injective_eval
    intro G hG h
    exact lar_100 hG A B (by omega) (by omega)
      (fun x hx y hy => h (x, y) (by
        rw [Finset.mem_coe, Finset.mem_product]
        exact ⟨hx, hy⟩))
  · rw [evaluation_rank_eq_finrank]
    exact finrank_horizontal_slice A hA y
  · intro G hG h x
    have hg : (Bivariate.swap G).map (evalRingHom y) = 0 := by
      apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ A
      · intro x' hx'
        rw [← eval_eval_eq_swap_eval]
        exact h x' hx'
      · exact ((nat_degree_swap_eval_le G y).trans hG.1).trans_lt hA
    show G.evalEval x y = 0
    rw [eval_eval_eq_swap_eval, hg, eval_zero]

theorem box_submodule_condition : NumberFieldPolynomials_1.RationalBoxApproximation.number_field_absolute_value_hypothesis := by
  intro L ι _ k g g' hg hg'
  rw [bivariate_space_eq_map_bidegree, ← span_products_eq_box g g' hg hg', Submodule.map_span, ← Set.range_comp]
  congr 2
  funext a z
  simp [bivariate_eval_eq, NumberFieldPolynomials_1.ev, evalEval_mul, evalEval_C, evalEval_map_C]

end C

theorem C.exists_box_divisor_of_rational_span : NumberFieldPolynomials_1.RationalBoxApproximation.exists_dvd_of_box_dimension := by
  intro L W _ _ _ _ characteristic_locus p q ψ h_mem_495 hp hq hps hW
  refine NumberFieldPolynomials_1.exists_dvd_of_box_dimension h_mem_495 hp hq ψ hps ?_
  have hYX : (p + 1 - degree_of_var_sub_const_le_one characteristic_locus) * (q + 1 - bivariate_degree_1 characteristic_locus) ≤ (p + 1) * (q + 1) :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  generalize (p + 1) * (q + 1) = X at hW hYX ⊢
  generalize (p + 1 - degree_of_var_sub_const_le_one characteristic_locus) * (q + 1 - bivariate_degree_1 characteristic_locus) = Y at hW hYX ⊢
  generalize Module.finrank L W = F at hW ⊢
  omega

theorem C.common_zeros_bound_of_not_dvd : NumberFieldPolynomials_1.RationalBoxApproximation.card_common_zeros_le_of_not_dvd := by
  intro L _ m p q characteristic_locus G Z h_mem_495 hG hdvd int_109
  exact NumberFieldPolynomials_1.card_common_zeros_le_of_not_dvd h_mem_495 hG hdvd Z int_109

theorem C.vanishing_of_many_curve_points : NumberFieldPolynomials_1.RationalBoxApproximation.vanishing_of_many_curve_points_2 := by
  intro L _ m k characteristic_locus Z h_mem_495 hk int_109 hcard
  have h := (NumberFieldPolynomials_1.vanishing_of_many_curve_points_2 h_mem_495 (Z := (Z : Set (L × L))) (fun z hz => int_109 z hz) Z subset_rfl hcard hk).2
  have hab : degree_of_var_sub_const_le_one characteristic_locus * bivariate_degree_1 characteristic_locus ≤ (degree_of_var_sub_const_le_one characteristic_locus + bivariate_degree_1 characteristic_locus) * (k + 1) :=
    Nat.mul_le_mul (Nat.le_add_right _ _) (by have := h_mem_495.2.2.2.2; omega)
  rw [C.evaluation_rank_eq_finrank, h]
  exact Nat.sub_add_cancel hab

end NumberFieldPolynomials_1
