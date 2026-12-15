import P.ComapTrivialOrDiscrete_M85428
import P.MemBinaryPadicWeightFiltrationOfLe_M68218
import P.MemWeightFiltrationMono_M04477

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.AllDegreesForm_1
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (witt_homogeneous_scaling)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem block_constant_mem_filtration (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K)
    (v : Fin q) : (witt_block_coordinate p K r m g₀ θ v).coeff 0 ∈ weight_filtration_1 p (block_index r m) K 1 (q / p ^ m) := by
  have hu : ∀ l, (exists_universal_support_polynomial p (block_index r m) K l).coeff 0 ∈ weight_filtration_1 p (block_index r m) K 1 (1 / p ^ m) :=
      fun l => by
    simpa using w_arith.ridout_form_condition.NaturalScalarFamilyCondition.polynomial_relation_hypothesis_3.universal_support_coeff_mem (ω := 1) m l rfl 0 (Nat.zero_le m)
  have hf : ∀ u ∈ Finset.univ.erase v, (exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.exists_common_polynomial_denominator).coeff 0 -
      C ((θ u).coeff 0) * (exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform).coeff 0 ∈ weight_filtration_1 p (block_index r m) K 1
          (1 / p ^ m) :=
    fun u _ => sub_mem (hu _)
      (by simpa using mul_mem_weight_filtration_add_2 (w_arith.ridout_form_condition.NaturalScalarFamilyCondition.polynomial_relation_hypothesis_3.constant_mem_unit_weight_filtration ((θ u).coeff 0)) (hu _))
  have height_bound_prod := w_arith.ridout_form_condition.NaturalScalarFamilyCondition.polynomial_substitution_condition.prod_pow_mem_weight_filtration_1 (Finset.univ.erase v) _
      (fun _ => 1) _ hf
  simp only [pow_one, Nat.cast_one, one_mul, Finset.sum_const, nsmul_eq_mul] at height_bound_prod
  rw [← WittVector.constantCoeff_apply]
  simp only [witt_block_coordinate, map_mul, map_prod, map_sub, WittVector.constantCoeff_apply,
      WittVector.map_coeff]
  refine w_arith.ridout_form_condition.NaturalScalarFamilyCondition.polynomial_relation_hypothesis_3.mem_weight_filtration_mono_2 ?_
    (mul_mem_weight_filtration_add_2 (w_arith.ridout_form_condition.NaturalScalarFamilyCondition.polynomial_relation_hypothesis_3.constant_mem_unit_weight_filtration (g₀.coeff 0)) height_bound_prod)
  have hcard : ((Finset.univ.erase v).card : ℝ) ≤ q := by
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [zero_add, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right hcard projection_intertwines_matrix.le

theorem polynomial_property_of_mv_polynomial (hP : polynomial_degree_bound_10) (hH : weighted_filtration_membership) : multivariate_elimination_condition := by
  intro p _ K _ r m k q g₀ θ v ρ j₀ c' Y w P N₀ D Λ Γ hw hG h_loc_2631 hN h_loc_18474 hΛ hΓ hx0 hx1 h_loc_16253
  set y := witt_block_coordinate p K r m g₀ θ v with hy
  set c := y.coeff 0 ^ (m + 1) with hc
  set x : WittCoordinateLift p (Fin 2) (Pol_101 K (block_index r m)) :=
    ![WittVector.teichmuller p c * exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform,
      WittVector.map C (θ v) * (WittVector.teichmuller p c * exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform) +
          Y * w] with hx
  set e : WittCoordinateLift p (Fin 2) (Pol_101 K (block_index r m)) :=
      ![0, WittVector.map C c' * witt_lift_of_constraints p K r m ρ j₀ * w] with he
  have eval_weighted_homogeneous_smul_1 : c ^ N₀ * ev K _ (binary_witt_lift_1 p K r m) P = ev K _ (x + e) P := by
    rw [← witt_homogeneous_scaling p K (exponent_vector 2 (m + 1)) _ (binary_witt_lift_1 p K r m) c N₀ P h_loc_2631]
    refine congrArg (fun f => f P) (ev_eq_of_truncate_eq (K := K) (dep := exponent_vector 2 (m + 1))
      (z := fun l => WittVector.teichmuller p c * binary_witt_lift_1 p K r m l) (z' := x + e) ?_)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, binary_witt_lift_1, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := hP p K r m q g₀ θ v w hw
      rw [hG, ← hy, ← hc] at hs
      simp only [x, e, binary_witt_lift_1, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show exponent_vector 2 (m + 1) 1 = m + 1 from rfl, hs]
      exact congrArg (WittVector.truncate (m + 1)) (by ring)
  have ten_101 : y.coeff 0 ^ (p ^ m * ((m + 1) * D)) = c ^ (p ^ m * D - N₀) * c ^ N₀ := by
    rw [← pow_add, Nat.sub_add_cancel hN, hc, ← pow_mul]
    ring_nf
  have h_loc_13721 := hH p K r m k ρ j₀ c' P x w D Λ Γ
    (w_arith.ridout_form_condition.NaturalScalarFamilyCondition.multivariate_elimination_condition.mem_weight_filtration_of_bound h_loc_2631 hN) h_loc_18474 hΛ hΓ
    (by intro i; fin_cases i; exacts [hx0, hx1]) h_loc_16253
  have h_mem_1902 : c ^ (p ^ m * D - N₀) ∈ weight_filtration_1 p (block_index r m) K 1 ((m + 1) * q * D) := by
    have h1 := pow_mem_weight_filtration_4 (pow_mem_weight_filtration_4 (block_constant_mem_filtration r m q g₀ θ v) (m + 1)) (p ^ m * D - N₀)
    refine w_arith.ridout_form_condition.NaturalScalarFamilyCondition.polynomial_relation_hypothesis_3.mem_weight_filtration_mono_2 ?_ h1
    have projection_intertwines_matrix : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hE : ((p ^ m * D - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast Nat.sub_le _ _
    have hle_121 : ((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m ≤ D := by
      rw [div_le_iff₀ projection_intertwines_matrix]; linarith
    calc ((p ^ m * D - N₀ : ℕ) : ℝ) * ((m + 1 : ℕ) * (q / (p : ℝ) ^ m))
        = (m + 1) * q * (((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m) := by push_cast; ring
      _ ≤ (m + 1) * q * D := mul_le_mul_of_nonneg_left hle_121 (by positivity)
  have hmul := w_arith.ridout_form_condition.NaturalScalarFamilyCondition.multivariate_elimination_condition.mul_mem_mul_weight_filtration h_mem_1902 h_loc_13721
  have heq : ((Λ + Γ + (m + 1) * q) * D : ℝ) = (Λ + Γ) * D + (m + 1) * q * D := by ring
  rw [heq, ten_101, mul_assoc (c ^ (p ^ m * D - N₀)), eval_weighted_homogeneous_smul_1, ← mul_sub]
  exact hmul

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition

end

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1

namespace polynomial_degree_bound_10

theorem witt_denominator_relation (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    eval_witt_bivariate p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      (exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.exists_common_polynomial_denominator - WittVector.map C (θ v) * exists_universal_support_polynomial p
          (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform) *
        witt_block_coordinate p K r m g₀ θ v := by
  simp only [eval_witt_bivariate, witt_block_coordinate, eval₂_mul, eval₂_C, eval₂_prod, eval₂_sub, eval₂_X, binary_witt_lift_1,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  ring

end polynomial_degree_bound_10

theorem polynomial_degree_bound_holds : polynomial_degree_bound_10 := by
  intro p _ K _ r m q g₀ θ v w h
  rw [polynomial_degree_bound_10.witt_denominator_relation, mul_assoc, map_add, map_mul _ (_ - _), h, ← map_mul, ← map_add]
  generalize (WittVector.teichmuller p ((witt_block_coordinate p K r m g₀ θ v).coeff 0 ^ (m + 1)) :
    WittVector p (Pol_101 K (block_index r m))) = t
  generalize exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.exists_common_polynomial_denominator = b
  generalize exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform = a
  generalize WittVector.map C (θ v) = s
  exact congrArg _ (by ring)

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition

end

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (eval_polynomial_on_witt_lifts)
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition.weighted_filtration_membership (weight_filtration_index_type_1 weighted_polynomial_index polynomial_index_weight_3 indexed_witt_vector mv_polynomial_witt_vector witt_coordinate_pair_1 monomial_exponent_array
  right_exponent_eq_prime_power
  cast_weight_eq_pow_mul weight_monomial_exponent mem_weight_filtration_mono_2 prod_mem_weight_filtration_sum witt_coefficient_weight_bound)

namespace weighted_filtration_membership

section exi_118
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
  {ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)}
  {w : WittVector p (Pol_101 K (block_index r m))} {c' : WittVector p K} {j₀ : Fin 5}

variable (p K m) in
def exi_118 (r : ℕ) (ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K))
    (w : WittVector p (Pol_101 K (block_index r m))) :
    MvPolynomial (weight_filtration_index_type_1 m) K →ₐ[K] Pol_101 K (block_index r m) :=
  aeval (Sum.elim (fun v => (witt_lift_of_constraints p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

theorem truncate_witt_pair (l : Fin 2) :
    WittVector.truncate (m + 1)
        (WittCoordinateLift.map (exi_118 p K m r ρ w : MvPolynomial (weight_filtration_index_type_1 m) K →+* Pol_101 K (block_index r m))
            (witt_coordinate_pair_1 p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * witt_lift_of_constraints p K r m ρ j₀ * w] :
            WittCoordinateLift p (Fin 2) (Pol_101 K (block_index r m))) l) := by
  fin_cases l
  · simp [WittCoordinateLift.map, witt_coordinate_pair_1]
  · show WittVector.truncate (m + 1) (WittVector.map _
        (WittVector.map C c' * indexed_witt_vector p K m j₀ * mv_polynomial_witt_vector p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * witt_lift_of_constraints p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine MultivariatePolynomial_2.truncate_eq_iff_coeff_eq.2 fun j
        hj => ?_
    · simp [exi_118]
    · simp only [indexed_witt_vector, exi_118, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj,
          ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [mv_polynomial_witt_vector, exi_118, hj]

theorem specialize_monomial_eq (I : Mat_100 (exponent_vector 2 (m + 1))) :
    ev K (exponent_vector 2 (m + 1)) (![0, WittVector.map C c' * witt_lift_of_constraints p K r m ρ j₀ * w] :
        WittCoordinateLift p (Fin 2) (Pol_101 K (block_index r m)))
        (monomial I 1) =
      exi_118 p K m r ρ w (ev K (exponent_vector 2 (m + 1)) (witt_coordinate_pair_1 p K m c' j₀) (monomial I 1)) := by
  rw [map_coordinate_eval, ev_eq_of_truncate_eq (fun l => (truncate_witt_pair l).symm)]

theorem eval_monomial_eq_coeff_prod (d : weight_filtration_index_type_1 m →₀ ℕ) :
    exi_118 p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (witt_lift_of_constraints p K r m ρ) (monomial (monomial_exponent_array d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [exi_118, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [monomial_exponent_array]

theorem coeff_prod_mem_weight_filtration {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ weight_filtration_1 p (block_index r m) K 1 (Γ * p ^ j / p ^ m))
    (d : weight_filtration_index_type_1 m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      weight_filtration_1 p (block_index r m) K 1 (Γ * ((Finsupp.weight (polynomial_index_weight_3 p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine mem_weight_filtration_mono_2 (le_of_eq ?_)
    (prod_mem_weight_filtration_sum Finset.univ _ _ fun j _ => pow_mem_weight_filtration_4 (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [polynomial_index_weight_3, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end exi_118

section holomorphic_family_compact_estimate
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m k : ℕ}
  {ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)} {w : WittVector p (Pol_101 K (block_index r m))}
  {c' : WittVector p K}
  {j₀ : Fin 5}

theorem monomial_mem_witt_relation_span {d : weight_filtration_index_type_1 m →₀ ℕ} (h1 : 1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 (monomial_exponent_array d))
    (hk : finrank_adjoin_le_card_of_galois_labels p 1 (monomial_exponent_array d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (witt_lift_of_constraints p K r m ρ)
        (monomial (monomial_exponent_array d) 1) ∈ witt_relation_span p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk

theorem weight_bound_of_coeff_filtration {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ weight_filtration_1 p (block_index r m) K 1 (Γ * p ^ j / p ^ m))
    (I : Mat_100 (exponent_vector 2 (m + 1)))
    (h1 : 1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I) (hID : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ D') (hD' : D' ≤ k) {Q : Pol_101 K (block_index r m)}
    (hQ : Q ∈ weight_filtration_1 p (block_index r m) K 1 (Λ * (D' - finrank_adjoin_le_card_of_galois_labels p 1 I))) :
    Q * ev K (exponent_vector 2 (m + 1))
        (![0, WittVector.map C c' * witt_lift_of_constraints p K r m ρ j₀ * w] : WittCoordinateLift p (Fin 2) (Pol_101 K (block_index r m)))
            (monomial I 1) ∈
      witt_relation_span p K r m k ρ * weight_filtration_1 p (block_index r m) K 1 ((Λ + Γ) * D') := by
  have hrel := right_exponent_eq_prime_power (K := K) (w := weighted_polynomial_index p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j)
        (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have h_loc_11972 := right_exponent_eq_prime_power (K := K) (w := polynomial_index_weight_3 p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero)
        (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [specialize_monomial_eq, (ev K (exponent_vector 2 (m + 1)) (witt_coordinate_pair_1 p K m c' j₀) (monomial I 1)).as_sum, map_sum,
      Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (exponent_vector 2 (m + 1)) (witt_coordinate_pair_1 p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (exponent_vector 2 (m + 1)) (witt_coordinate_pair_1 p K m c' j₀) (monomial I 1)).coeff d • monomial d
          (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 (monomial_exponent_array d) = finrank_adjoin_le_card_of_galois_labels p 1 I := by rw [weight_monomial_exponent, cast_weight_eq_pow_mul hrel I hd]
  have h_loc_16860 := coeff_prod_mem_weight_filtration hw d
  rw [cast_weight_eq_pow_mul h_loc_11972 I hd] at h_loc_16860
  rw [hm, map_smul, eval_monomial_eq_coeff_prod, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (witt_lift_of_constraints p K r m ρ) (monomial (monomial_exponent_array d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (witt_lift_of_constraints p K r m ρ) (monomial (monomial_exponent_array d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul
      (monomial_mem_witt_relation_span (exists_weighted_homogeneous_monic_relation ▸ h1) (exists_weighted_homogeneous_monic_relation ▸ hID.trans hD'))
    (mem_weight_filtration_mono_2 ?_ (mul_mem_weight_filtration_add_2 h_loc_16860 hQ)))
  nlinarith [degree_nonneg_of_effective (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end holomorphic_family_compact_estimate

end weighted_filtration_membership

open weighted_filtration_membership in
theorem witt_component : weighted_filtration_membership := by
  intro p _ K _ r m k ρ j₀ c' P x w D' Λ Γ hP hD' hΛ hΓ hx hw
  rw [exists_eval_sub_eq_sum x _ P (subset_refl _), eval_polynomial_on_witt_lifts,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => finrank_adjoin_le_card_of_galois_labels p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : finrank_adjoin_le_card_of_galois_labels p 1 I ≤ D'
  · exact weight_bound_of_coeff_filtration hΛ hΓ hw I h1 hID hD'
      (witt_coefficient_weight_bound (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (derivative_mem_weight_filtration_2 I hP))
  · have house_zero_2 : D p K I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ D' - finrank_adjoin_le_card_of_galois_labels p 1 I := derivative_mem_weight_filtration_2 I hP ha
      rw [not_le] at hID
      linarith [degree_nonneg_of_effective (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [house_zero_2, map_zero, zero_mul]
    exact zero_mem _

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition

end

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1
open w_arith.ridout_form_condition (witt_weight_submodule_1)
open w_arith.ridout_form_condition.NaturalScalarFamilyCondition (eval_polynomial_on_witt_lifts semilinear_degree_transfer relation_term_weight_2)

theorem multivariate_degree_of_block_factorization (hF : block_power_factorization) : multivariate_polynomial_degree_condition := by
  intro p _ K _ r m θ e g P y L U E' N hP hN hLU
  have key : ∀ I ∈ (eventually_distance_bound_of_rationality p (exponent_vector 2 (m + 1)) K P).support.filter (fun I => finrank_adjoin_le_card_of_galois_labels p 1 I < 1),
      ∃ R : Pol_101 K (block_index r m), ev K (exponent_vector 2 (m + 1))
        ![L, WittVector.map C θ * L + exists_universal_support_polynomial p (block_index r m) K y ^ e * U] (D p K I P) =
            idempotent_block_polynomial p K r m y ^ N * R := by
    intro I hI
    have hlt := (Finset.mem_filter.1 hI).2
    have h0 : 0 ≤ finrank_adjoin_le_card_of_galois_labels p 1 I := degree_nonneg_of_effective (p := p) (fun _ => zero_le_one) I
    refine hF p K r m θ e g P I y L U N hP ?_ hLU
    have : ((e : ℝ) + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I ≤ (e + m + 1) := by
      have : (0 : ℝ) ≤ e + m + 1 := by positivity
      nlinarith
    linarith
  choose R hR using key
  classical
  refine ⟨∑ I ∈ (eventually_distance_bound_of_rationality p (exponent_vector 2 (m + 1)) K P).support.filter (fun I => finrank_adjoin_le_card_of_galois_labels p 1 I < 1),
    (if hI : I ∈ (eventually_distance_bound_of_rationality p (exponent_vector 2 (m + 1)) K P).support.filter
        (fun I => finrank_adjoin_le_card_of_galois_labels p 1 I < 1) then R I hI else 0) *
      ev K (exponent_vector 2 (m + 1)) E' (monomial I 1), ?_⟩
  rw [eval_polynomial_on_witt_lifts, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI => ?_
  simp only [hI, ↓reduceDIte]
  rw [hR I hI, mul_assoc]

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition

end

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1
open w_arith.ridout_form_condition (witt_coordinate_lift_of_vector_1 witt_weight_submodule_1)

namespace block_power_factorization

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

theorem block_polynomial_evaluation (θ : WittVector p K) (e : ℕ) (y : SevenIndexConstraint r)
    (L U : WittVector p (Pol_101 K (block_index r m)))
    (Q : Pol_101 K (exponent_vector 2 (m + 1))) :
    ev K (exponent_vector 3 (m + 1)) ![L, exists_universal_support_polynomial p (block_index r m) K y, U]
        (ev K (exponent_vector 2 (m + 1)) (witt_coordinate_lift_of_vector_1 p K m θ e) Q) =
      ev K (exponent_vector 2 (m + 1)) ![L, WittVector.map C θ * L + exists_universal_support_polynomial p (block_index r m) K y ^ e * U] Q := by
  set φ := ev K (exponent_vector 3 (m + 1)) ![L, exists_universal_support_polynomial p (block_index r m) K y, U]
  have h : ∀ l, WittVector.truncate (m + 1)
      (WittVector.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 K (block_index r m))
      (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K l)) = WittVector.truncate (m + 1)
          (![L, exists_universal_support_polynomial p (block_index r m) K y, U] l) :=
    fun l => truncate_eval_universal_witt (dep := exponent_vector 3 (m + 1)) _ l
  have hC : WittVector.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 K (block_index r m)) (WittVector.map C θ) =
      WittVector.map C θ := by
    ext j
    simp [WittVector.map_coeff, φ, ev]
  rw [map_coordinate_eval]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
  fin_cases l
  · simpa [witt_coordinate_lift_of_vector_1, WittCoordinateLift.map] using h 0
  · have h0 : WittVector.truncate (m + 1)
        (WittVector.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 K (block_index r m))
        (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 0)) = WittVector.truncate (m + 1) L := h 0
    have h1 : WittVector.truncate (m + 1)
        (WittVector.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 K (block_index r m))
        (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 1)) = WittVector.truncate (m + 1) (exists_universal_support_polynomial p (block_index r m) K y) := h 1
    have h2 : WittVector.truncate (m + 1)
        (WittVector.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 K (block_index r m))
        (exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 2)) = WittVector.truncate (m + 1) U := h 2
    show WittVector.truncate (m + 1) (WittVector.map (φ : Pol_101 K (exponent_vector 3 (m + 1)) →+* Pol_101 K (block_index r m))
        (WittVector.map C θ * exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 0 +
          exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 1 ^ e * exists_universal_support_polynomial p (exponent_vector 3 (m + 1)) K 2)) =
      WittVector.truncate (m + 1) (WittVector.map C θ * L + exists_universal_support_polynomial p (block_index r m) K y ^ e * U)
    simp only [map_add, map_mul, map_pow, hC, h0, h1, h2]

theorem block_pow_dvd_eval (y : SevenIndexConstraint r) (L U : WittVector p (Pol_101 K (block_index r m))) {N : ℕ} {s : ℝ}
    {Q : Pol_101 K (exponent_vector 3 (m + 1))} (hQ : Q ∈ filtered_polynomial_space p K m s) (hs : (N : ℝ) ≤ s) :
    idempotent_block_polynomial p K r m y ^ N ∣ ev K (exponent_vector 3 (m + 1)) ![L, exists_universal_support_polynomial p (block_index r m) K y, U] Q := by
  have hb : idempotent_block_polynomial p K r m y ^ N = (exists_universal_support_polynomial p (block_index r m) K y).coeff 0 ^ (p ^ m * N) := by
    rw [idempotent_block_polynomial, disjoint_average_norm_dist_bounds, aeval_X, pow_mul]
    rfl
  rw [hb, ← Q.support_sum_monomial_coeff, map_sum]
  refine Finset.dvd_sum fun a ha => ?_
  have hN : p ^ m * N ≤ a (relation_term_value m) := by
    have h : s ≤ (a (relation_term_value m) : ℝ) / (p : ℝ) ^ m := (mem_restrictSupport_iff K).1 hQ ha
    have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have h' : (N : ℝ) * (p : ℝ) ^ m ≤ a (relation_term_value m) := (le_div_iff₀ hp).1 (hs.trans h)
    rw [mul_comm]
    exact_mod_cast h'
  rw [ev, aeval_monomial]
  refine Dvd.dvd.mul_left ((pow_dvd_pow _ hN).trans ?_) _
  by_cases h0 : a (relation_term_value m) = 0
  · simp [h0]
  · exact Finset.dvd_prod_of_mem (fun v =>
        ((![L, exists_universal_support_polynomial p (block_index r m) K y, U] v.1.1).coeff v.1.2) ^ a v)
      (Finsupp.mem_support_iff.2 h0)

end block_power_factorization

theorem block_power_factorization_holds : block_power_factorization := by
  intro p _ K _ r m θ e g P I y L U N hP hN _
  have hQ : ev K _ (witt_coordinate_lift_of_vector_1 p K m θ e) (D p K I P) ∈ filtered_polynomial_space p K m (g - (e + m + 1) * finrank_adjoin_le_card_of_galois_labels p 1 I) :=
    (Submodule.mem_iInf _).1 hP I
  obtain ⟨R, hR⟩ := block_power_factorization.block_pow_dvd_eval y L U hQ hN
  exact ⟨R, by rw [← block_power_factorization.block_polynomial_evaluation, hR]⟩

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition

end

noncomputable section
namespace w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.AllDegreesForm_1

namespace product_of_powers_dvd

theorem monomial_dvd_iff_le_support {σ K : Type} [Field K] (s : σ →₀ ℕ) (Q : MvPolynomial σ K) :
    monomial s (1 : K) ∣ Q ↔ ∀ a ∈ Q.support, s ≤ a := by
  rw [← Ideal.mem_span_singleton, ← Set.image_singleton (f := fun s => monomial s (1 : K)),
    mem_ideal_span_monomial_image_iff_dvd]
  refine forall₂_congr fun a ha => ?_
  simp only [Set.mem_singleton_iff, exists_eq_left, monomial_dvd_monomial, one_dvd, and_true]
  exact or_iff_right (mem_support_iff.1 ha)

def block_relation_term (r m : ℕ) (y : SevenIndexConstraint r) : RelationTerm (block_index r m) := ⟨(y, 0), Nat.succ_pos m⟩

theorem block_polynomial_eq_pow (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ) (y : SevenIndexConstraint r) :
    idempotent_block_polynomial p K r m y = X (block_relation_term r m y) ^ p ^ m := by
  simp only [idempotent_block_polynomial, disjoint_average_norm_dist_bounds, aeval_X, exists_universal_support_polynomial, WittVector.coeff_mk, block_relation_term, block_index, Nat.add_sub_cancel,
    Nat.succ_pos, ↓reduceDIte]

end product_of_powers_dvd

open product_of_powers_dvd in
theorem product_of_powers_divides : product_of_powers_dvd := by
  intro p _ K _ r m n y N Q hy hQ
  have wed_100 : Function.Injective fun j => block_relation_term r m (y j) := fun i j h =>
    hy (congrArg (fun v : RelationTerm (block_index r m) => v.1.1) h)
  have ten_101 : ∀ j, idempotent_block_polynomial p K r m (y j) ^ N j =
      monomial (Finsupp.single (block_relation_term r m (y j)) (p ^ m * N j)) 1 := by
    intro j
    rw [block_polynomial_eq_pow, ← pow_mul, X_pow_eq_monomial]
  have height_bound_prod : (∏ j, idempotent_block_polynomial p K r m (y j) ^ N j) =
      monomial (∑ j, Finsupp.single (block_relation_term r m (y j)) (p ^ m * N j)) 1 := by
    simp only [ten_101, monomial_sum_one]
  rw [← dvd_iff_exists_eq_mul_right, height_bound_prod, monomial_dvd_iff_le_support]
  intro a ha u
  rw [Finsupp.finsetSum_apply]
  by_cases hu : ∃ j, block_relation_term r m (y j) = u
  · obtain ⟨j, rfl⟩ := hu
    rw [Finset.sum_eq_single j (fun i _ hij => Finsupp.single_eq_of_ne (fun h => hij (wed_100 h.symm)))
      (fun h => absurd (Finset.mem_univ j) h), Finsupp.single_eq_same]
    have hj := hQ j
    rw [← dvd_iff_exists_eq_mul_right, ten_101, monomial_dvd_iff_le_support] at hj
    simpa using hj a ha (block_relation_term r m (y j))
  · simp only [not_exists] at hu
    rw [Finset.sum_eq_zero fun i _ => Finsupp.single_eq_of_ne (Ne.symm (hu i))]
    exact Nat.zero_le _

end w_arith.AllDegreesForm_1.CommonFormallyEtaleHypersurfaceChart.NaturalScalarFamilyCondition

end
