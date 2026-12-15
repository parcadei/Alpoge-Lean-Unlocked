module

public import P.MemExpansionSetIff_M91939
public import P.SumProdLeCardMul_M05955
public import P.RealLineMeasureFinite_M84783
public import P.MeasurableSetBoundedAdjointIndices_M24110

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.DiscreteScaleBounds

variable {p : ℕ} [Fact p.Prime] {n : ℕ}


theorem odd_sign_profile_estimate (L : Non_100 p n) {B : Set ℝ} (hB : profile_set_condition L B) {r : ℕ} (hrp : r < p) {e : ℕ} (he : Odd e)
    (N : Finset (OnePoint (ZMod p))) (hN : N.card = 3) (c : OnePoint (ZMod p) → ℕ) (δ : ℕ)
    (h_le_1425 : ∑ v ∈ N, c v + δ ≤ (3 * e - 1) / 2) :
    sign_order_distance p n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) ≤
      ∑ v ∈ N, (sign_order_distance p n (sign_order_of_weights_3 r L.a (bou_104 L.a B e) (e - c v) L.b) (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) +
          sign_order_pairing p n (sign_order_of_bounds_1 r L.a (bou_104 L.a B e) (e - c v) L.b L.c) (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e)) -
        δ * sign_order_measure p n (sign_order_data_of_real_set r L.a L.c L.Gen_100 B e) := by
  classical
  haveI : IsFiniteMeasure (rea_101 p) := com_125.polynomial_map_family_condition.real_line_measure_finite
  have h_loc_18809 : MeasurableSet (ima_100 p) := com_125.Cone.MeasureContinuity_2.measurable_imaginary_slice
  set kl := sign_order_data_of_real_set r L.a L.c L.Gen_100 B e with h_arg_3762
  have h_measurable_33 : ∀ i j, Measurable (kl i j) := fun i j => CenteredWeights.measurable_sign_order_data L hB.1 r e i j
  have h_exists_98 : ∀ i j, ∃ C : ℝ, ∀ μ ∈ ima_100 p, (kl i j μ : ℝ) ≤ C := fun i j => CenteredWeights.sign_order_data_bounded L r e i j
  have shear_error_le_max := fun v => adjoint_denominator_bounds L hB hrp he (e - c v)
  have h_loc_22616 : ∀ v i j, Measurable (sign_order_of_weights_3 r L.a (bou_104 L.a B e) (e - c v) L.b i j) := fun v i j => ((shear_error_le_max v).1 i).1 j
  have h_loc_14410 : ∀ v i j, ∃ C : ℝ, ∀ μ ∈ ima_100 p, (sign_order_of_weights_3 r L.a (bou_104 L.a B e) (e - c v) L.b i j μ : ℝ) ≤ C := fun v i j => by
    obtain ⟨-, ⟨C, hC⟩, -, -⟩ := (shear_error_le_max v).1 i
    exact ⟨C, fun μ _ => by exact_mod_cast hC j μ⟩
  have h_measurable_55 : ∀ v i j, Measurable ((sign_order_of_bounds_1 r L.a (bou_104 L.a B e) (e - c v) L.b L.c) i j) := fun v i j => ((shear_error_le_max v).2.1 i).1 j
  have h_exists_136 : ∀ v i j, ∃ C : ℝ, ∀ μ ∈ ima_100 p, ((sign_order_of_bounds_1 r L.a (bou_104 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) ≤ C := fun v i j => by
    obtain ⟨-, ⟨C, hC⟩, -, -⟩ := (shear_error_le_max v).2.1 i
    exact ⟨C, fun μ _ => by exact_mod_cast hC j μ⟩
  have hμm : Measurable fun μ : ℝ => μ.toNNReal := measurable_id.real_toNNReal
  have hμC : ∀ μ ∈ ima_100 p, ((μ.toNNReal : ℝ≥0) : ℝ) ≤ p := fun μ hμ => by
    have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := hμ
    rw [Real.coe_toNNReal _ (by linarith [hμ'.1])]
    exact hμ'.2.le
  have hIm : ∀ (f g : ℝ → ℝ≥0), Measurable f → Measurable g → (∃ C : ℝ, ∀ μ ∈ ima_100 p, (f μ : ℝ) ≤ C) →
      (∃ C : ℝ, ∀ μ ∈ ima_100 p, (g μ : ℝ) ≤ C) → Integrable (fun μ => (f μ : ℝ) * g μ) ((rea_101 p).restrict (ima_100 p)) :=
    fun f g hf hg ⟨ChainMatrixConditions, hCf⟩ ⟨ConjugatePeriodLattice, h_mem_990⟩ => CenteredWeights.integrable_weighted_product hf hg hCf h_mem_990
  have e1 := CenteredWeights.bounded_family_pairing (n := n) kl kl h_measurable_33 h_measurable_33 h_exists_98 h_exists_98
  have e2 : ∀ v, sign_order_distance p n (sign_order_of_weights_3 r L.a (bou_104 L.a B e) (e - c v) L.b) kl = ∑ j ∈ Finset.range n,
      ∫ μ in ima_100 p, ∑ i : Fin (r + 1), (sign_order_of_weights_3 r L.a (bou_104 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ ∂rea_101 p := fun v =>
    CenteredWeights.bounded_family_pairing _ _ (h_loc_22616 v) h_measurable_33 (h_loc_14410 v) h_exists_98
  have spe_100 : ∀ v, sign_order_pairing p n ((sign_order_of_bounds_1 r L.a (bou_104 L.a B e) (e - c v) L.b L.c)) kl = ∑ j ∈ Finset.range n,
      ∫ μ in ima_100 p, ∑ i : Fin (r + 1), ((sign_order_of_bounds_1 r L.a (bou_104 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ ∂rea_101 p := fun v =>
    CenteredWeights.bounded_family_pairing _ (kl ∘ Fin.rev) (h_measurable_55 v) (fun i j => h_measurable_33 _ j) (h_exists_136 v) (fun i j => h_exists_98 _ j)
  have finite_prime_condition_of_max_valuation_diff : sign_order_measure p n kl = ∑ j ∈ Finset.range n,
      ∫ μ in ima_100 p, ∑ i : Fin (r + 1), 2 * lie_representation_of_adjoint_generation r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)) ∂rea_101 p := by
    unfold sign_order_measure
    simp only [CenteredWeights.weighted_integral_restrict_eq]
    calc 2 * ∑ i : Fin (r + 1), lie_representation_of_adjoint_generation r i * ∑ j ∈ Finset.range n,
          ∫ μ in ima_100 p, (kl i j μ : ℝ) * (μ.toNNReal : ℝ) ∂rea_101 p
        = ∑ i : Fin (r + 1), ∑ j ∈ Finset.range n,
            2 * lie_representation_of_adjoint_generation r i * ∫ μ in ima_100 p, (kl i j μ : ℝ) * (μ.toNNReal : ℝ) ∂rea_101 p := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = ∑ j ∈ Finset.range n, ∑ i : Fin (r + 1),
            2 * lie_representation_of_adjoint_generation r i * ∫ μ in ima_100 p, (kl i j μ : ℝ) * (μ.toNNReal : ℝ) ∂rea_101 p := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finset_sum _ fun i _ => (hIm _ _ (h_measurable_33 i j) hμm (h_exists_98 i j) ⟨p, hμC⟩).const_mul _]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul]
  rw [e1, finite_prime_condition_of_max_valuation_diff]
  simp only [e2, spe_100]
  have hR : ∀ (X Y : OnePoint (ZMod p) → ℕ → ℝ) (D : ℕ → ℝ),
      ∑ v ∈ N, (∑ j ∈ Finset.range n, X v j + ∑ j ∈ Finset.range n, Y v j) - (δ : ℝ) * ∑ j ∈ Finset.range n, D j =
        ∑ j ∈ Finset.range n, (∑ v ∈ N, (X v j + Y v j) - δ * D j) := by
    intro X Y D
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_add_distrib.symm
  rw [hR]
  refine Finset.sum_le_sum fun j _ => ?_
  have valuation_submonoid : Integrable (fun μ => ∑ i : Fin (r + 1), (kl i j μ : ℝ) * kl i j μ) ((rea_101 p).restrict (ima_100 p)) :=
    integrable_finset_sum _ fun i _ => hIm _ _ (h_measurable_33 i j) (h_measurable_33 i j) (h_exists_98 i j) (h_exists_98 i j)
  have h_loc_7338 : ∀ v, Integrable (fun μ => ∑ i : Fin (r + 1),
      (sign_order_of_weights_3 r L.a (bou_104 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) ((rea_101 p).restrict (ima_100 p)) := fun v =>
    integrable_finset_sum _ fun i _ => hIm _ _ (h_loc_22616 v i j) (h_measurable_33 i j) (h_loc_14410 v i j) (h_exists_98 i j)
  have h_integrable_28 : ∀ v, Integrable (fun μ => ∑ i : Fin (r + 1),
      ((sign_order_of_bounds_1 r L.a (bou_104 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)
      ((rea_101 p).restrict (ima_100 p)) := fun v =>
    integrable_finset_sum _ fun i _ => hIm _ _ (h_measurable_55 v i j) (h_measurable_33 _ j) (h_exists_136 v i j) (h_exists_98 _ j)
  have chart_minor_condition : Integrable (fun μ => ∑ i : Fin (r + 1), 2 * lie_representation_of_adjoint_generation r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)))
      ((rea_101 p).restrict (ima_100 p)) :=
    integrable_finset_sum _ fun i _ => (hIm _ _ (h_measurable_33 i j) hμm (h_exists_98 i j) ⟨p, hμC⟩).const_mul _
  have function_family_condition : Integrable (fun μ => ∑ v ∈ N, ((∑ i : Fin (r + 1),
      (sign_order_of_weights_3 r L.a (bou_104 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + ∑ i : Fin (r + 1),
      ((sign_order_of_bounds_1 r L.a (bou_104 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ))
      ((rea_101 p).restrict (ima_100 p)) :=
    integrable_finset_sum _ fun v _ => (h_loc_7338 v).add (h_integrable_28 v)
  have h1 : ∫ μ in ima_100 p, ∑ v ∈ N, ((∑ i : Fin (r + 1), (sign_order_of_weights_3 r L.a (bou_104 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((sign_order_of_bounds_1 r L.a (bou_104 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂rea_101 p =
      ∑ v ∈ N, ∫ μ in ima_100 p, ((∑ i : Fin (r + 1), (sign_order_of_weights_3 r L.a (bou_104 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((sign_order_of_bounds_1 r L.a (bou_104 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂rea_101 p :=
    integral_finset_sum N fun v _ => (h_loc_7338 v).add (h_integrable_28 v)
  have h2 : ∀ v, ∫ μ in ima_100 p, ((∑ i : Fin (r + 1), (sign_order_of_weights_3 r L.a (bou_104 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((sign_order_of_bounds_1 r L.a (bou_104 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂rea_101 p =
      (∫ μ in ima_100 p, (∑ i : Fin (r + 1), (sign_order_of_weights_3 r L.a (bou_104 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) ∂rea_101 p) + ∫ μ in ima_100 p, (∑ i : Fin (r + 1), ((sign_order_of_bounds_1 r L.a (bou_104 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ) ∂rea_101 p := fun v => integral_add (h_loc_7338 v) (h_integrable_28 v)
  have h3 : ∫ μ in ima_100 p, (∑ v ∈ N, ((∑ i : Fin (r + 1), (sign_order_of_weights_3 r L.a (bou_104 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((sign_order_of_bounds_1 r L.a (bou_104 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) - (δ : ℝ) * (∑ i : Fin (r + 1), 2 * lie_representation_of_adjoint_generation r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)))) ∂rea_101 p =
      (∫ μ in ima_100 p, ∑ v ∈ N, ((∑ i : Fin (r + 1), (sign_order_of_weights_3 r L.a (bou_104 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((sign_order_of_bounds_1 r L.a (bou_104 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) ∂rea_101 p) - ∫ μ in ima_100 p, (δ : ℝ) * (∑ i : Fin (r + 1), 2 * lie_representation_of_adjoint_generation r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂rea_101 p :=
    integral_sub function_family_condition (chart_minor_condition.const_mul _)
  have h4 : ∫ μ in ima_100 p, (δ : ℝ) * (∑ i : Fin (r + 1), 2 * lie_representation_of_adjoint_generation r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂rea_101 p = (δ : ℝ) * ∫ μ in ima_100 p, (∑ i : Fin (r + 1), 2 * lie_representation_of_adjoint_generation r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂rea_101 p :=
    integral_const_mul _ _
  have h_loc_15115 : ∑ v ∈ N, ((∫ μ in ima_100 p, (∑ i : Fin (r + 1), (sign_order_of_weights_3 r L.a (bou_104 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) ∂rea_101 p) + ∫ μ in ima_100 p, (∑ i : Fin (r + 1), ((sign_order_of_bounds_1 r L.a (bou_104 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ) ∂rea_101 p) -
      (δ : ℝ) * ∫ μ in ima_100 p, (∑ i : Fin (r + 1), 2 * lie_representation_of_adjoint_generation r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ))) ∂rea_101 p =
      ∫ μ in ima_100 p, (∑ v ∈ N, ((∑ i : Fin (r + 1), (sign_order_of_weights_3 r L.a (bou_104 L.a B e) (e - c v) L.b i j μ : ℝ) * kl i j μ) + (∑ i : Fin (r + 1), ((sign_order_of_bounds_1 r L.a (bou_104 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) * kl (Fin.rev i) j μ)) - (δ : ℝ) * (∑ i : Fin (r + 1), 2 * lie_representation_of_adjoint_generation r i * ((kl i j μ : ℝ) * (μ.toNNReal : ℝ)))) ∂rea_101 p := by
    rw [h3, h4, h1]
    congr 1
    exact Finset.sum_congr rfl fun v _ => (h2 v).symm
  rw [h_loc_15115]
  refine integral_mono_ae valuation_submonoid (function_family_condition.sub (chart_minor_condition.const_mul _)) (ae_restrict_of_forall_mem h_loc_18809 fun μ hμ => ?_)
  have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := hμ
  have hμ0 : (0 : ℝ) ≤ μ := by linarith [hμ'.1]
  have h := CenteredWeights.odd_sign_profile_column_bound L hB he N hN c δ h_le_1425 j hμ (r := r)
  have h_loc_12697 : ∀ v, ∑ i : Fin (r + 1), ((sign_order_of_bounds_1 r L.a (bou_104 L.a B e) (e - c v) L.b L.c) i j μ : ℝ) *
      kl (Fin.rev i) j μ = ∑ i : Fin (r + 1), ((sign_order_of_bounds_1 r L.a (bou_104 L.a B e) (e - c v) L.b L.c) (Fin.rev i) j μ : ℝ) *
      kl i j μ := fun v => by
    rw [← Equiv.sum_comp Fin.revPerm]
    simp only [Fin.revPerm_apply, Fin.rev_rev]
  have hsq : ∑ i : Fin (r + 1), (kl i j μ : ℝ) * kl i j μ = ∑ i : Fin (r + 1), (kl i j μ : ℝ) ^ 2 :=
    Finset.sum_congr rfl fun i _ => (sq _).symm
  simp only [h_loc_12697, hsq, Real.coe_toNNReal _ hμ0]
  exact h

end ExtendedRiemannHypothesis_1.PrimePolynomialMeasure
