import Mathlib
import P.AlmostEverywhereRadiusMembership_M98100
import P.ControlledDifferentialLevelEstimate_M08350

set_option autoImplicit false

namespace PolynomialMatrix_4.analytic_function_continuity_condition

open ContinuousDifferentiability_1.K ContinuousDifferentiability_1.K.ContinuousDerivative_3 ContinuousDifferentiability_1.K.DifferentialContinuity_1 ContinuousDifferentiability_1.K.DifferentiableMaps_1 Set Module MeasureTheory Filter Topology Function
open scoped ENNReal

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {κ h_ne_zero_319 μ ι : Type} [Fintype κ] [Fintype h_ne_zero_319] [Fintype μ]
  {U : Set X} {N : ℕ} {x : X}

variable [FiniteDimensional ℝ X]

variable [Fintype ι] [Nonempty ι] {C : ScaledLaurentMonomialData X} {M K : ℕ} {ξ : X → X →L[ℝ] X} {l : X → μ → ℝ} {B : Set (μ → ℝ)} {ψ : ι → X → ℝ}

theorem measure_estimate_of_continuous_graph [DecidableEq h_ne_zero_319] (hB : IsOpen B) (hd : finrank ℝ X = finrank ℝ (h_ne_zero_319 ⊕ μ → ℝ)) {g : (μ → ℝ) → h_ne_zero_319 → ℝ}
    (hg : Continuous g) (S : Finset h_ne_zero_319) {b : ℕ → ℕ} (combine_algebra_blocks : Monotone b) (hC : ControlledMovingFrame C M ξ) (hb : differential_valuation_family_bound C b)
    (h : ControlledDifferential C M ξ l B ψ K) (h2 : 2 ≤ M) (hM : finrank ℝ X ≤ M) {H : X → h_ne_zero_319 → ℝ} (hH : ∀ i, GeneratedDegreeBound C M fun x => H x i)
    (s : h_ne_zero_319 → ℝ) :
    N * volume {n | n ∈ B ∧ Sum.elim (S.piecewise (g n) s) n ∈ residue_polynomial_condition C.U (fun x => Sum.elim (H x) (l x)) N} ≤
      ((Fintype.card ι * K * (2 * K)) ^ Fintype.card μ * b ((4 * finrank ℝ X + 4) ^ S.card * M) : ℕ) := by
  classical
  induction S using Finset.induction_on generalizing C M b H s with
  | empty =>
    simpa only [Finset.piecewise_empty, Finset.card_empty, pow_zero, one_mul] using
      controlled_differential_level_estimate hC.smooth (prime_transform_of_dimension_bound hC.smooth hb M hM) h hB hd hH s
  | insert a S ha ih =>
  obtain ⟨m, m1, dot_product_singleton_words⟩ := h.group_action_of_lie_data
  have cH := cont_diff_on_of_differential_order hC.smooth (differential_order_of_coordinates hH)
  have c1 := cont_diff_on_sum_elim cH h.cd
  have hd' : finrank ℝ X = finrank ℝ ((h_ne_zero_319 → ℝ) × (μ → ℝ)) := by simp [hd]
  obtain ⟨J, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := ((coordinate_field_property X C).2.2.1 _ (M + M) (fun x => ((fderiv ℝ H x).prod
    ((m x).comp (fderiv ℝ l x))).comp (ξ x)) fun e => differential_order_closure (differential_order_directional_derivative coordinate_field_property hC (differential_order_of_coordinates hH) e)
      (differential_order_mono_1 (dot_product_singleton_words e) (M.le_add_right M))).1 hd'.symm
  have log_104 : (C.exists_column_choice_for_det_product J).U = EquivariantDomainMap C.U fun x => Sum.elim (H x) (l x) := Set.ext fun x => and_congr_right fun hx => by
    have e := fderiv_sum_elim ((cH.differentiableOn one_ne_zero).differentiableAt (hC.smooth.1.mem_nhds hx))
      ((h.cd.differentiableOn one_ne_zero).differentiableAt (hC.smooth.1.mem_nhds hx))
    rw [deriv_eq_sub_base_value, ContinuousLinearMap.coe_comp', Bijective.of_comp_iff _ (hC.bij x hx)]
    refine ⟨fun u ζ η v => u.1 ?_, fun u => bijective_of_injective_of_finrank_eq hd' fun ζ η v => u ?_⟩
    · rw [e, e, Sum.elim_eq_iff] at v
      exact Prod.ext v.1 (congrArg (m x) v.2)
    · rw [e, e]
      exact congrArg₂ Sum.elim (congrArg Prod.fst v) (m1 x hx (congrArg Prod.snd v))
  have hN := controlled_frame_of_column_choice hC derivation_coordinate_eq_sum
  have le : M ≤ M + finrank ℝ X * (M + M) + 2 := by omega
  obtain ⟨ρ, p1, -, p2⟩ := hN.homogeneous_dehomogenization_bound
  have h_loc_19357 := cont_diff_on_of_generated_degree hN.smooth p1
  have hL := log_104 ▸ domain_map_condition_of_cont_diff hd hC.smooth.1 c1
  have h_le_7456 : ∀ i, GeneratedDegreeBound (C.exists_column_choice_for_det_product J) (M + finrank ℝ X * (M + M) + 2) fun x => update (H x) a (ρ x) i := fun i => by
    by_cases e : i = a
    · simpa only [e, update_self] using p1
    · simpa only [update_of_ne e] using (generated_degree_bound_extend J (hH i)).mono le
  have cl := h.cd.mono (show (C.exists_column_choice_for_det_product J).U ⊆ C.U from fun _ h => h.1)
  have commuting_span_involution_bound : Continuous fun n => Sum.elim ((insert a S).piecewise (g n) s) n := continuous_pi (by
    rintro (i | i)
    · simp only [Sum.elim_inl, Finset.piecewise]
      split_ifs <;> fun_prop
    · exact continuous_apply i)
  let G : ℕ → Set (μ → ℝ) := fun k => B ∩ (fun n => Sum.elim ((insert a S).piecewise (g n) s) n) ⁻¹'
    residue_polynomial_condition ((C.exists_column_choice_for_det_product J).U ∩ ρ ⁻¹' Iio k) (fun x => Sum.elim (H x) (l x)) N
  have mG : Monotone G := fun k k' u n ⟨v, Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ => ⟨v, Z, map_zeta_ratio_inv_action, fun x hx => ⟨⟨⟨(determinant_product_equations_of_fintype x hx).1.1.1,
    preimage_mono (Iio_subset_Iio (Nat.cast_le.2 u)) (determinant_product_equations_of_fintype x hx).1.1.2⟩, (determinant_product_equations_of_fintype x hx).1.2⟩, (determinant_product_equations_of_fintype x hx).2⟩⟩
  refine (mul_le_mul_right (measure_mono (t := ⋃ k, G k) fun n hn => ?_) _).trans ?_
  · obtain ⟨v, Z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := hn
    obtain ⟨c, hc⟩ := (Z.finite_toSet.image ρ).bddAbove
    obtain ⟨k, hk⟩ := exists_nat_gt c
    exact mem_iUnion.2 ⟨k, v, Z, map_zeta_ratio_inv_action, fun x hx => ⟨⟨⟨log_104.ge (determinant_product_equations_of_fintype x hx).1, (hc ⟨x, hx, rfl⟩).trans_lt hk⟩, (determinant_product_equations_of_fintype x hx).1.2⟩,
      (determinant_product_equations_of_fintype x hx).2⟩⟩
  rw [mG.measure_iUnion, ENNReal.mul_iSup]
  refine iSup_le fun k => ?_
  have h_mem_741 : IsOpen (G k) := hB.inter ((is_open_regular_locus hd (h_loc_19357.continuousOn.isOpen_inter_preimage hL.1 isOpen_Iio)
    (hL.2.1.mono inter_subset_left)).preimage commuting_span_involution_bound)
  obtain ⟨R, r1, r2⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (s := Ioo (k : ℝ) (k + 1)) (by simp)
    (ae_restrict_of_ae ((Measure.ae_ae_comm (μ := volume) (ν := volume) (p := fun n R => n ∈ G k → R ∈ Ioo (k : ℝ) (k + 1) →
      update (Sum.elim ((insert a S).piecewise (g n) s) n) (.inl a) R ∈ residue_polynomial_condition (C.exists_column_choice_for_det_product J).U
        (fun x => Sum.elim (update (H x) a (ρ x)) (l x)) N)
      ((h_mem_741.preimage continuous_fst).measurableSet.imp ((isOpen_Ioo.preimage continuous_snd).measurableSet.imp
        ((is_open_regular_locus hd hL.1 (cont_diff_on_sum_elim (cont_diff_on_of_differential_order hN.smooth (differential_order_of_coordinates h_le_7456)) cl)).preimage
          ((commuting_span_involution_bound.comp continuous_fst).update _ continuous_snd)).measurableSet))).1
      (Eventually.of_forall fun n => eventually_imp_distrib_left.2 fun hn => by
        simpa only [Sum.update_elim_inl] using almost_everywhere_radius_membership hL h_loc_19357 p2 (.inl a) hn.2)))
  refine le_trans (mul_le_mul_right (measure_mono_ae (r2.mono fun n u hn => ?_)) _)
    ((ih (b := fun M' => b (M' + finrank ℝ X * (M + M) + 3)) (fun _ _ u => combine_algebra_blocks (by omega)) hN (differential_valuation_shift_bound hC.smooth derivation_coordinate_eq_sum hb)
      ⟨cl, ⟨m, fun x hx => m1 x hx.1, fun e φ => (generated_degree_bound_extend J (dot_product_singleton_words e φ)).mono le⟩, fun j => (generated_degree_bound_extend J (h.cont_diff_and_polynomial_of_linear_generators j)).mono le,
        fun x hx => h.norm_sq_mul_pow_le_sum_of_squares x hx.1⟩ (h2.trans le) (hM.trans le) h_le_7456 (update s a R)).trans
      (Nat.cast_le.2 (Nat.mul_le_mul_left _ (combine_algebra_blocks ?_))))
  · have := u hn r1
    refine ⟨hn.1, ?_⟩
    rwa [Sum.update_elim_inl, Finset.piecewise_insert, update_idem, Finset.update_piecewise_of_notMem _ _ _ ha] at this
  · rw [Finset.card_insert_of_notMem ha, pow_succ, mul_assoc]
    have : 1 ≤ (4 * finrank ℝ X + 4) ^ S.card := Nat.one_le_pow _ _ (by omega)
    generalize (4 * finrank ℝ X + 4) ^ S.card = w at *
    calc _ ≤ w * (M + finrank ℝ X * (M + M) + 2) + w * (finrank ℝ X * (M + M) + 3) :=
          (add_assoc _ _ _).le.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ this) _)
      _ ≤ _ := (mul_add _ _ _).ge.trans (Nat.mul_le_mul_left _ (by nlinarith))

end PolynomialMatrix_4.analytic_function_continuity_condition
