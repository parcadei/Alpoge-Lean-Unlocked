import Mathlib
import P.DifferentialFamilyEstimate_M15750

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ContinuousDifferentiability_1.K.ContinuousDifferential_2

open Metric Set Module Filter Topology ContinuousDerivative_3

theorem generated_degree_bound_comp {X Y : Type} {C : ScaledLaurentMonomialData X} {D : ScaledLaurentMonomialData Y} (φ : Y → X) (hU : MapsTo φ D.U C.U)
    (hG : ∀ g ∈ C.G, (fun y => g (φ y)) ∈ D.G) {d : ℕ} {f : X → ℝ} (h : GeneratedDegreeBound C d f) :
    GeneratedDegreeBound D d (fun y => f (φ y)) := by
  induction h with
  | const c => exact .const c
  | gen hg => exact .gen (hG _ hg)
  | add _ _ h1 h2 => exact .add h1 h2
  | mul _ _ h1 h2 => exact .mul h1 h2
  | mono hle _ h1 => exact .mono hle h1
  | congr he _ h1 => exact .congr (fun x hx => he _ (hU hx)) h1

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem smooth_product {C : ScaledLaurentMonomialData X} {D : ScaledLaurentMonomialData Y} (hC : Smooth_1 C) (hD : Smooth_1 D) : Smooth_1 (C.witt_filtration_finset_prod D) := by
  refine ⟨hC.1.prod hD.1, ?_⟩
  rintro h (⟨g, hg, rfl⟩ | ⟨g, hg, rfl⟩)
  · exact (hC.2 g hg).comp contDiff_fst.contDiffOn fun p hp => hp.1
  · exact (hD.2 g hg).comp contDiff_snd.contDiffOn fun p hp => hp.2

theorem smooth_ext {C : ScaledLaurentMonomialData X} (hC : Smooth_1 C) : Smooth_1 (C.ext Y) := by
  refine ⟨hC.1.prod isOpen_univ, ?_⟩
  rintro h (⟨g, hg, rfl⟩ | ⟨l, rfl⟩)
  · exact (hC.2 g hg).comp contDiff_fst.contDiffOn fun p hp => hp.1
  · exact (l.contDiff.comp contDiff_snd).contDiffOn

theorem valuation_bound_of_algebraic_relation {C : ScaledLaurentMonomialData X} (hC : Smooth_1 C) {g : X → ℝ} (hg : ContDiffOn ℝ 1 g C.U) :
    Smooth_1 (C.exists_column_choice_for_det_product g) := by
  refine ⟨hg.continuousOn.isOpen_inter_preimage hC.1 (isOpen_compl_singleton (x := (0 : ℝ))), ?_⟩
  rintro h (rfl | hh)
  · exact (hg.mono fun x hx => hx.1).inv fun x hx => hx.2
  · exact (hC.2 h hh).mono fun x hx => hx.1

theorem controlled_factorization_mono {C : ScaledLaurentMonomialData X} {α α' K : ℕ} {ξ : X → X →L[ℝ] X} {c : X → ℂ} (h : ControlledDifferentialFactorization C α ξ K c)
    (hα : α ≤ α') : ControlledDifferentialFactorization C α' ξ K c := by
  obtain ⟨μ, A, k, g, h1, h2, h3, h4, h5, abv_100⟩ := h.ex
  exact ⟨h.diff, μ, A, k, g, h1.trans hα, h2, h3, fun e => differential_order_mono_1 (h4 e) hα,
    fun i => ⟨.mono hα (h5 i).1, (h5 i).2⟩, abv_100⟩

def ope_100 (X W : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W] :
    ((X × W) × (ℂ × ℂ)) ≃L[ℝ] (((X × ℂ) × W) × ℂ) where
  toFun p := (((p.1.1, p.2.1), p.1.2), p.2.2)
  invFun q := ((q.1.1.1, q.1.2), (q.1.1.2, q.2))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

end ContinuousDifferentiability_1.K.ContinuousDifferential_2

namespace ContinuousDifferentiability_1.K

open Metric Set Module Filter Topology ContinuousDerivative_3 ContinuousDifferential_2

theorem scalar_condition_of_coordinate_field (h1 : coordinate_field) (h_loc_13632 : smooth_action_condition_2) (h2b : differential_order_extension_from_graph) (h_lt_1297 : controlled_differential_factorization_prod_map) (h7 : dominates_ackermann) : scalar_condition_1 := by
  classical
  intro X _ _ _ C D K b ξ η r g c hK hb hN hD hr hg h_loc_19305 hFI hc h_subset_84 M W _ _ _ hM V _ _ _ F hF Z int_109
  set Dg : ScaledLaurentMonomialData (ℂ × ℂ) := ⟨{p | p.1 ∈ D.U ∧ 0 < g p}, ((D.ext ℂ).exists_column_choice_for_det_product g).G⟩ with h_loc_2606
  have hSP := smooth_product hN.smooth hD
  have hS0 : Smooth_1 ((C.witt_filtration_finset_prod D).ext W) := smooth_ext hSP
  have hS1 : Smooth_1 (((C.witt_filtration_finset_prod D).ext W).ext ℂ) := smooth_ext hS0
  have hK0 : differential_valuation_family_bound ((C.witt_filtration_finset_prod D).ext W) b := (h_loc_13632 _ W (C.witt_filtration_finset_prod D) ⟨univ, ∅⟩ b).2.1 hSP h_subset_84
  have hK1 : differential_valuation_family_bound (((C.witt_filtration_finset_prod D).ext W).ext ℂ) b := (h_loc_13632 _ ℂ _ D b).2.1 hS0 hK0
  have hg1 : GeneratedDegreeBound (((C.witt_filtration_finset_prod D).ext W).ext ℂ) 2 (fun q => g (q.1.1.2, q.2)) := by
    refine generated_degree_bound_comp (C := D.ext ℂ) (D := ((C.witt_filtration_finset_prod D).ext W).ext ℂ) (fun q : ((X × ℂ) × W) × ℂ => (q.1.1.2, q.2))
      (fun q hq => ⟨hq.1.1.2, mem_univ _⟩) ?_ hg
    rintro h (⟨f, hf, rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inl ⟨_, Or.inl ⟨_, Or.inr ⟨f, hf, rfl⟩, rfl⟩, rfl⟩
    · exact Or.inr ⟨l, rfl⟩
  have hK2 := (h2b _ _ b 2 hS1).2.1 _ hg1 hK1
  have hS2 := valuation_bound_of_algebraic_relation hS1 ((h1 _ _).1 hS1 ℝ 2 _ (norm_bound_of_generated_degree h1 hg1))
  have h_loc_12515 := (h_lt_1297 X W C 30 ξ (by norm_num) hN).2.1
  obtain ⟨hN', h_arg_2462⟩ := (h_lt_1297 _ _ (C.ext W) 30 _ (by norm_num) h_loc_12515).2.2 Dg η h_loc_19305
  have hK' : differential_valuation_family_bound ((C.ext W).witt_filtration_finset_prod Dg) (fun m => b (1 * m + 2 + 3)) := by
    refine (h_loc_13632 _ _ _ ((C.ext W).witt_filtration_finset_prod Dg) _).1 (ope_100 X W) 1 le_rfl hS2 hN'.smooth.1
      (fun p hp => ⟨⟨⟨⟨hp.1.1, hp.2.1⟩, mem_univ _⟩, mem_univ _⟩, hp.2.2.ne'⟩)
      (ope_100 X W).injective.injOn (fun p _ => ⟨(ope_100 X W).differentiableAt, by
        rw [(ope_100 X W).fderiv]; exact (ope_100 X W).bijective⟩) ?_ hK2
    rintro h (⟨_, (⟨f, hf, rfl⟩ | ⟨l, rfl⟩), rfl⟩ | ⟨_, (rfl | ⟨f, hf, rfl⟩ | ⟨l, rfl⟩), rfl⟩)
    · exact ⟨_, .gen (Or.inr (Or.inl ⟨_, Or.inl ⟨_, Or.inl ⟨f, hf, rfl⟩, rfl⟩, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr (Or.inl ⟨_, Or.inr ⟨l, rfl⟩, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inl rfl), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr (Or.inl ⟨_, Or.inl ⟨_, Or.inr ⟨f, hf, rfl⟩, rfl⟩, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, .gen (Or.inr (Or.inr ⟨l, rfl⟩)), fun _ _ => rfl⟩
  have dimension_eq : differential_order_condition_1 (((C.witt_filtration_finset_prod D).ext W).exists_spanning_families_of_power_bound fun x => r x.1.2) M F := by
    intro l
    refine prime_mul_degree_le_finrank (C := (C.witt_filtration_finset_prod (D.exists_spanning_families_of_power_bound r)).ext W)
      (C' := ((C.witt_filtration_finset_prod D).ext W).exists_spanning_families_of_power_bound fun x => r x.1.2) (fun x hx => hx) ?_ (hF l)
    rintro h (⟨_, (⟨f, hf, rfl⟩ | ⟨_, (rfl | rfl | hf), rfl⟩), rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨_, Or.inl ⟨f, hf, rfl⟩, rfl⟩))
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl ⟨_, Or.inr ⟨_, hf, rfl⟩, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨l, rfl⟩))
  obtain ⟨F', hF', h_mem_1663⟩ := (h2b _ _ b M hS0).2.2 _ V F dimension_eq
  have h_loc_19734 : differential_order_condition_1 ((C.ext W).witt_filtration_finset_prod Dg) (M + 30) (fun p => F' (ope_100 X W p)) := by
    intro l
    refine .mono (by omega) (generated_degree_bound_comp (C := ((C.witt_filtration_finset_prod D).ext W).ext ℂ) (D := (C.ext W).witt_filtration_finset_prod Dg) (ope_100 X W)
      (fun p hp => ⟨⟨⟨hp.1.1, hp.2.1⟩, mem_univ _⟩, mem_univ _⟩) ?_ (hF' l))
    rintro h (⟨_, (⟨_, (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩), rfl⟩ | ⟨l, rfl⟩), rfl⟩ | ⟨l, rfl⟩)
    · exact Or.inl ⟨_, Or.inl ⟨f, hf, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, Or.inr (Or.inl ⟨f, hf, rfl⟩), rfl⟩
    · exact Or.inl ⟨_, Or.inr ⟨l, rfl⟩, rfl⟩
    · exact Or.inr ⟨_, Or.inr (Or.inr ⟨l, rfl⟩), rfl⟩
  set ι : (X × ℂ) × W → (X × W) × (ℂ × ℂ) := fun x => (ope_100 X W).symm (x, r x.1.2) with hι
  have h_inj_60 : Function.Injective ι := fun x y h =>
    congrArg Prod.fst ((ope_100 X W).symm.injective h)
  have hfr : finrank ℝ ((X × W) × (ℂ × ℂ)) = finrank ℝ ((X × ℂ) × W) + 2 := by
    simp only [finrank_prod, Complex.finrank_real_complex]; omega
  have hres := h7 _ V ((C.ext W).witt_filtration_finset_prod Dg) (M + 30) K _ _ (fun p => c p.2) (fun p => F' (ope_100 X W p))
    (Z.image ι) (by omega) hK (by rw [hfr, finrank_prod]; omega) (fun _ _ h => hb (by omega)) hK'
    (controlled_moving_frame_mono hN' (by omega)) (controlled_factorization_mono (h_arg_2462 K c hFI) (by omega)) h_loc_19734 ?_
  · rw [Finset.card_image_of_injective _ h_inj_60] at hres
    refine hres.trans (Nat.mul_le_mul_left _ (hb ?_))
    have hlo_156 : 1 ≤ (M + 30) ^ 10 := Nat.one_le_pow _ _ (by omega)
    have : 30 * (M + 30) ^ 10 ≤ (M + 30) ^ 11 := by
      rw [pow_succ' (M + 30) 10]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  intro p hp
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp
  obtain ⟨hxU, hx0, hxb⟩ := int_109 x hx
  have h_mem_1962 : x ∈ ((C.witt_filtration_finset_prod D).ext W).U := hxU
  have hz : x.1.2 ∈ D.U := hxU.1.2
  have hpU : ι x ∈ ((C.ext W).witt_filtration_finset_prod Dg).U := ⟨⟨hxU.1.1, mem_univ _⟩, hz, (hc _ hz).1⟩
  refine ⟨hpU, Prod.ext ((h_mem_1663 x h_mem_1962).symm.trans hx0) (hc _ hz).2.1, ?_⟩
  have pri_104 := (differentiable_at_of_order h1 hN'.smooth h_loc_19734 hpU).hasFDerivAt
  have bounded_polynomial_projection : DifferentiableAt ℝ (fun p : (X × W) × (ℂ × ℂ) => c p.2) (ι x) :=
    ((h_arg_2462 K c hFI).diff.differentiableOn one_ne_zero).differentiableAt (hN'.smooth.1.mem_nhds hpU)
  have bounded_complexity_of_uniform_implication : DifferentiableAt ℝ (fun y : (X × ℂ) × W => r y.1.2) x :=
    ((hr.differentiableOn one_ne_zero).differentiableAt (hD.1.mem_nhds hz)).comp x (by fun_prop)
  have h_loc_15596 : HasFDerivAt ι (((ope_100 X W).symm : _ →L[ℝ] _).comp ((ContinuousLinearMap.id ℝ _).prod
      (fderiv ℝ (fun y : (X × ℂ) × W => r y.1.2) x))) x :=
    (ope_100 X W).symm.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk bounded_complexity_of_uniform_implication.hasFDerivAt)
  have h_loc_6109 := hS0.1.mem_nhds h_mem_1962
  have e1 := ((pri_104.comp x h_loc_15596).congr_of_eventuallyEq (f₁ := F)
    (mem_of_superset h_loc_6109 fun y hy => h_mem_1663 y hy)).fderiv
  have e2 := ((bounded_polynomial_projection.hasFDerivAt.comp x h_loc_15596).congr_of_eventuallyEq (f₁ := fun _ => (0 : ℂ))
    (mem_of_superset h_loc_6109 fun y hy => (hc _ hy.1.2).2.1.symm)).unique (hasFDerivAt_const 0 x)
  have analytic_comparison_of_trace : HasFDerivAt (fun y : ℂ => (ope_100 X W).symm (x, y)) (((ope_100 X W).symm : _ →L[ℝ] _).comp
      (ContinuousLinearMap.inr ℝ ((X × ℂ) × W) ℂ)) (r x.1.2) :=
    (ope_100 X W).symm.hasFDerivAt.comp _ (hasFDerivAt_prodMk_right x _)
  have spe_100 : fderiv ℝ (fun y => c (x.1.2, y)) (r x.1.2) = _ :=
    (HasFDerivAt.comp (r x.1.2) (f := fun y : ℂ => (ope_100 X W).symm (x, y)) bounded_polynomial_projection.hasFDerivAt analytic_comparison_of_trace).fderiv
  have hinj : Function.Injective
      (fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => (F' (ope_100 X W p), c p.2)) (ι x)) := by
    rw [(pri_104.prodMk bounded_polynomial_projection.hasFDerivAt).fderiv, injective_iff_map_eq_zero]
    intro ζ hζ
    obtain ⟨⟨z, y⟩, rfl⟩ := (ope_100 X W).symm.surjective ζ
    set y' := fderiv ℝ (fun y : (X × ℂ) × W => r y.1.2) x z with hy'
    have h_mem_1416 : (ope_100 X W).symm (z, y) = (ope_100 X W).symm (z, y') + (ope_100 X W).symm (0, y - y') := by
      rw [← map_add]; simp
    have shifted_commutator_sandwich_eq_zero : fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => c p.2) (ι x) ((ope_100 X W).symm (z, y')) = 0 :=
      DFunLike.congr_fun e2 z
    have mul_106 : fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => c p.2) (ι x) ((ope_100 X W).symm (z, y)) = 0 :=
      congrArg Prod.snd hζ
    rw [h_mem_1416, map_add, shifted_commutator_sandwich_eq_zero, zero_add] at mul_106
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : y - y' = 0 := (hc _ hz).2.2.1 (by rw [spe_100, map_zero]; exact mul_106)
    have scaled_product_le_scaled_sq : y = y' := sub_eq_zero.1 ad_mul_vec_eq_inclusion_mul_ad_mul_projection
    have connected_invariant_open_comparison : z = 0 := hxb.1 (by
      rw [e1, map_zero]
      have := congrArg Prod.fst hζ
      rw [scaled_product_le_scaled_sq] at this
      exact this)
    rw [scaled_product_le_scaled_sq, hy', connected_invariant_open_comparison, map_zero]
    exact map_zero _
  have hV : finrank ℝ ((X × ℂ) × W) = finrank ℝ V :=
    (LinearEquiv.ofBijective (fderiv ℝ F x).toLinearMap hxb).finrank_eq
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (fderiv ℝ (fun p : (X × W) × (ℂ × ℂ) => (F' (ope_100 X W p), c p.2)) (ι x)).toLinearMap)
    (by rw [hfr, hV, finrank_prod, Complex.finrank_real_complex])).1 hinj⟩

end ContinuousDifferentiability_1.K
