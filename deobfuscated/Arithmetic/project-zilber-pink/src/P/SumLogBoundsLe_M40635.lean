module
public import P.DerivationExpansionComparison_M85044
public import P.HouseZero_M71051
public import P.GeneratedSublatticeOfWeightParity_M92383
public import P.SumLogBoundsLe_M55225
public import P.SublatticeWeightTop_M83406
public import P.BasisCardPos_M08997
public import P.ReprEqTraceMul_M01379
public import P.ExistsFiniteFiberOffExceptionalSet_M49581
public import P.MatrixMulActionEqCompApply_M68111
public import P.ExistsPermIffConstantOnClasses_M66127
public import P.ImageTopEqPower_M50779

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field.AdelicMeasure_6.GaloisMeasure_2.GaloisIntegration
open Ari_102 MetricCone Had_100

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

namespace PlaceIntegration

theorem map_binary_monomial_row_1 {A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : A × A) (e : ℕ) :
    (weighted_atlas_transform.binary_monomial_row x e).map φ = weighted_atlas_transform.binary_monomial_row (φ x.1, φ x.2) e := by
  ext i j
  simp [weighted_atlas_transform.binary_monomial_row, map_mul, map_pow]

theorem rank_map_difference_bound (q : PadicComplexValuation L) {κ κ' : Type} [Fintype κ] [Fintype κ'] (X : h.W.M.Sub κ) (hX : h.W.GeneratedSublattice X)
    (t : Matrix κ' κ (𝓞 L)) :
    Fin_101.eta_100 (X.map (toF t)) - Fin_101.eta_100 (M := (h.A.res q.1.P).M) (((h.res q).red X).map (t.map q.1.ι)) ≤
      ((h.eval_sum_elim_eq_algebra_map_mul q).local_component_lifting t X).toReal := by
  have hle := (h.res q).relation_bound_map_int_matrix t X
  have hc := (h.res q).integral_matrix_action t X
  have hE : h.A.matrix_subspace_measure (derivation_frame_base_change h.ω t) (h.e κ X) ≠ ∞ := DenseRationalPlaceSystem.matrix_index_ne_top _ (h.generated_sublattice_restrict_scalars _ hX)
  have eva_108 : (h.eval_sum_elim_eq_algebra_map_mul q).local_component_lifting t X ≠ ∞ := by
    have h1 := h.lift_eq_sum_outer_products q.1.P {q} (by simp) t X
    rw [Finset.sum_singleton] at h1
    exact ne_top_of_le_ne_top (DenseRationalPlaceSystem.prime_bound_sum_ne_top (ℓ := q.1.P) hE) h1
  rw [← (h.res q).eventually_exists_bounded_ratio_multiplier_1 (X.map (toF t))]
  have heq : Fin_101.eta_100 (M := (h.A.res q.1.P).M) ((h.res q).red (X.map (toF t))) -
      Fin_101.eta_100 (M := (h.A.res q.1.P).M) (((h.res q).red X).map (t.map q.1.ι)) =
      ((h.A.res q.1.P).M.rel ((h.res q).red (X.map (toF t))) (((h.res q).red X).map (t.map q.1.ι))).toReal := by
    rw [Fin_101.rel_to_real_eq_sub, Con_101.rel, inf_eq_right.2 hle, Fin_101.val_eq_ratio_multiplier, Fin_101.val_eq_ratio_multiplier]
  rw [heq]
  exact ENNReal.toReal_mono eva_108 hc

theorem place_weight_le_local_lift {κ κ' : Type} [Fintype κ] [Fintype κ'] (X : h.W.M.Sub κ) (hX : h.W.GeneratedSublattice X)
    (t : Matrix κ' κ (𝓞 L)) (s : Finset (PadicComplexValuation L)) :
    ∑ q ∈ s, ((h.eval_sum_elim_eq_algebra_map_mul q).local_component_lifting t X).toReal * h.log_place_weight q ≤
      h.A.local_component_lifting (derivation_frame_base_change h.ω t) (h.e κ X) / Fintype.card h.D := by
  classical
  have hE : h.A.matrix_subspace_measure (derivation_frame_base_change h.ω t) (h.e κ X) ≠ ∞ := DenseRationalPlaceSystem.matrix_index_ne_top _ (h.generated_sublattice_restrict_scalars _ hX)
  have hlo_133 : ∀ P : Nat.Primes, ∑ q ∈ s.filter (fun q => q.1.P = P), ((h.eval_sum_elim_eq_algebra_map_mul q).local_component_lifting t X).toReal ≤
      h.A.prime_subspace_weight P (derivation_frame_base_change h.ω t) (h.e κ X) := by
    intro P
    have h1 := h.lift_eq_sum_outer_products P (s.filter (fun q => q.1.P = P)) (fun q hq => (Finset.mem_filter.1 hq).2) t X
    have eva_108 : h.A.local_matrix_error P (derivation_frame_base_change h.ω t) (h.e κ X) ≠ ∞ := DenseRationalPlaceSystem.prime_bound_sum_ne_top (ℓ := P) hE
    have hfin : ∀ q ∈ s.filter (fun q => q.1.P = P), (h.eval_sum_elim_eq_algebra_map_mul q).local_component_lifting t X ≠ ∞ := fun q hq =>
      ne_top_of_le_ne_top eva_108 (le_trans (Finset.single_le_sum (f := fun q => (h.eval_sum_elim_eq_algebra_map_mul q).local_component_lifting t X)
        (fun _ _ => bot_le) hq) h1)
    rw [DenseRationalPlaceSystem.matrix_weight_eq_to_real, ← ENNReal.toReal_sum hfin]
    exact ENNReal.toReal_mono eva_108 h1
  have hd : (0 : ℝ) ≤ Fintype.card h.D := Nat.cast_nonneg _
  have h_loc_5629 : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * h.A.prime_subspace_weight ℓ (derivation_frame_base_change h.ω t) (h.e κ X) := fun ℓ =>
    mul_nonneg (Real.log_natCast_nonneg _) (by rw [DenseRationalPlaceSystem.matrix_weight_eq_to_real]; exact ENNReal.toReal_nonneg)
  calc ∑ q ∈ s, ((h.eval_sum_elim_eq_algebra_map_mul q).local_component_lifting t X).toReal * h.log_place_weight q
      = ∑ P ∈ s.image (fun q => q.1.P), ∑ q ∈ s.filter (fun q => q.1.P = P),
          ((h.eval_sum_elim_eq_algebra_map_mul q).local_component_lifting t X).toReal * h.log_place_weight q :=
        (Finset.sum_fiberwise_of_maps_to (fun q hq => Finset.mem_image_of_mem _ hq) _).symm
    _ = ∑ P ∈ s.image (fun q => q.1.P), Real.log ((P : Nat.Primes) : ℕ) *
          (∑ q ∈ s.filter (fun q => q.1.P = P), ((h.eval_sum_elim_eq_algebra_map_mul q).local_component_lifting t X).toReal) / Fintype.card h.D := by
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hP := (Finset.mem_filter.1 hq).2
        simp only [Ext.log_place_weight, hP]
        ring
    _ ≤ ∑ P ∈ s.image (fun q => q.1.P), Real.log ((P : Nat.Primes) : ℕ) * h.A.prime_subspace_weight P (derivation_frame_base_change h.ω t) (h.e κ X) /
          Fintype.card h.D := by
        refine Finset.sum_le_sum fun P _ => ?_
        gcongr
        exact hlo_133 P
    _ = (∑ P ∈ s.image (fun q => q.1.P), Real.log ((P : Nat.Primes) : ℕ) * h.A.prime_subspace_weight P (derivation_frame_base_change h.ω t) (h.e κ X)) /
          Fintype.card h.D := (Finset.sum_div _ _ _).symm
    _ ≤ h.A.local_component_lifting (derivation_frame_base_change h.ω t) (h.e κ X) / Fintype.card h.D := by
        gcongr
        exact (DenseRationalPlaceSystem.summable_log_prime_matrix_measure hE).sum_le_tsum _ (fun ℓ _ => h_loc_5629 ℓ)

theorem log_ratio_bounds {e R H : ℝ} (he : e ≤ 2 * R) (he1 : 1 ≤ e) (hR : 0 ≤ R) (hH : 1 ≤ H) :
    1 ≤ 2 * Real.log (2 * H * (R + 1)) ∧
      (e + 1) * Real.log (2 * (e + 1)) ≤ 2 * (R + 1) * (2 * Real.log (2 * H * (R + 1))) := by
  have c0 : 2 * (R + 1) ≤ 2 * H * (R + 1) := by nlinarith
  have h_le_7047 : Real.log 2 ≤ Real.log (2 * H * (R + 1)) := Real.log_le_log (by norm_num) (by linarith)
  have hℓ : 1 ≤ 2 * Real.log (2 * H * (R + 1)) := by
    have := Real.log_two_gt_d9; linarith
  refine ⟨hℓ, ?_⟩
  have hsq : 2 * (e + 1) ≤ (2 * H * (R + 1)) ^ 2 := by
    have a : 2 * (e + 1) ≤ 4 * (R + 1) := by linarith
    have b : 4 * (R + 1) ≤ 4 * (R + 1) ^ 2 := by nlinarith
    have c : 4 * (R + 1) ^ 2 ≤ (2 * H * (R + 1)) ^ 2 :=
      calc 4 * (R + 1) ^ 2 = (2 * (R + 1)) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) c0 2
    linarith
  have h_le_7863 : 2 * Real.log (2 * H * (R + 1)) = Real.log ((2 * H * (R + 1)) ^ 2) := by
    rw [Real.log_pow]; norm_num
  have exh_100 : Real.log (2 * (e + 1)) ≤ 2 * Real.log (2 * H * (R + 1)) := by
    rw [h_le_7863]; exact Real.log_le_log (by positivity) hsq
  have hle_124 : 0 ≤ Real.log (2 * (e + 1)) := Real.log_nonneg (by linarith)
  exact mul_le_mul (by linarith) exh_100 hle_124 (by positivity)

theorem sum_log_bounds_le {n l s a b x : ℝ} (hn1 : 1 ≤ n) (hl : 1 ≤ 2 * l) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) :
    a + 2 * n * x + 2 * (2 * n * (2 * l)) + 4 * n * b ≤ (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) := by
  have hlo_200 : 0 ≤ l := by linarith
  have hc0 : 0 ≤ 2 * a + 8 * b + 10 := by positivity
  have uniform_point_valuation_bound : 0 ≤ (2 * a + 8 * b + 10) * n := mul_nonneg hc0 (by linarith)
  have hn2 : 1 ≤ n ^ 2 := one_le_pow₀ hn1
  have a1 : 0 ≤ (2 * a + 8 * b + 10) * n * s := mul_nonneg uniform_point_valuation_bound hs
  have a2 : (2 * a + 8 * b + 10) * n * l ≤ (2 * a + 8 * b + 10) * n * (n ^ 2 * l) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hlo_200 hn2) uniform_point_valuation_bound
  have h_le_1828 : 2 ≤ (2 * a + 8 * b + 10) * n := by nlinarith
  have a3 : 2 * (n * x) ≤ (2 * a + 8 * b + 10) * n * (n * x) :=
    mul_le_mul_of_nonneg_right h_le_1828 (mul_nonneg (by linarith) hx)
  have hnl : 1 ≤ 2 * (n * l) := by nlinarith
  have evr_100 : a * 1 ≤ a * (2 * (n * l)) := mul_le_mul_of_nonneg_left hnl ha
  have blm_100 : 4 * n * b * 1 ≤ 4 * n * b * (2 * l) := mul_le_mul_of_nonneg_left hl (by positivity)
  have h_le_8807 : 0 ≤ n * l := mul_nonneg (by linarith) hlo_200
  have e1 : (2 * a + 8 * b + 10) * n * (s + n ^ 2 * l + n * x) = (2 * a + 8 * b + 10) * n * s +
      (2 * a + 8 * b + 10) * n * (n ^ 2 * l) + (2 * a + 8 * b + 10) * n * (n * x) := by ring
  have e2 : (2 * a + 8 * b + 10) * n * l = a * (2 * (n * l)) + 4 * n * b * (2 * l) + 10 * (n * l) := by ring
  rw [e1]
  nlinarith

end PlaceIntegration

namespace PlaceIntegration

theorem model_statistic_le_lift_bound : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralUnimodularLifts k) (Hp : ℕ), 1 ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons → -h.finite_model_statistic (E.map_product_le_add_degree_1 e e) ≤ unimodular_lift_bound_3 h c E Hp := by
  obtain ⟨c1, hc1, h_loc_22746⟩ := exists_unimodular_degree_shift_bound h
  obtain ⟨c2, nor_101, hlo_136⟩ := exists_unimodular_filtration_bound h
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, hc3, length_condition⟩ := neg_model_statistic_le h
  refine ⟨c1 + c2 + 2 * max 1 curve_point_vanishing_of_fiber_hypotheses, by linarith [le_max_left (1 : ℝ) curve_point_vanishing_of_fiber_hypotheses],
    fun {k} E Hp hHp e he1 intertwine_transformed_operator => ?_⟩
  have a1 := h_loc_22746 E e he1 intertwine_transformed_operator
  have a2 := hlo_136 E e he1 intertwine_transformed_operator
  have a3 := length_condition E e he1 intertwine_transformed_operator
  have hR : (0 : ℝ) ≤ 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1 := by positivity
  have le_one_sub_inv_mul : (2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * -h.finite_model_statistic (E.map_111 e) ≤ (2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * unimodular_lift_bound h curve_point_vanishing_of_fiber_hypotheses E :=
    mul_le_mul_of_nonneg_left a3 hR
  have iterate_two_pow_le_ack := log_term_le_lift_bound h (c := curve_point_vanishing_of_fiber_hypotheses) E hHp
  have evr_100 := lift_bound_one_le h hc1 E hHp
  have blm_100 := lift_bound_one_le h nor_101 E hHp
  rw [← unimodular_lift_bound_add, ← unimodular_lift_bound_add]
  linarith

end PlaceIntegration

theorem exists_uniform_valuation_constant : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralUnimodularLifts k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∀ e : ℕ, 1 ≤ e → e ≤ 2 * E.arithmetic_compatibility_of_three_comparisons → ∀ s : Finset (PadicComplexValuation L),
      ∑ q ∈ s, (Fin_101.eta_100 ((E.map_product_le_add_degree_1 e e).map (weighted_atlas_transform.binary_monomial_row ((p.1 : L), (p.2 : L)) e)) -
        Fin_101.eta_100 (M := (h.A.res q.1.P).M)
          (((h.res q).red (E.map_product_le_add_degree_1 e e)).map (weighted_atlas_transform.binary_monomial_row (q.1.ι p.1, q.1.ι p.2) e))) * h.log_place_weight q ≤
        unimodular_lift_bound_3 h c E Hp := by
  obtain ⟨extension_set_of_finset, extension_size_le, hreg⟩ := GaloisArithmetic_1.base_change_coordinate_bound h
  obtain ⟨integer_ring_criterion_of_saturation, hlo_110, hneg⟩ := PlaceIntegration.model_statistic_le_lift_bound h
  have has_matrix_derivative_at_ratio : 0 ≤ Real.log (Fintype.card h.D) := Real.log_natCast_nonneg _
  have h_loc_15926 : 0 ≤ Real.log extension_set_of_finset := Real.log_nonneg extension_size_le
  refine ⟨2 * Real.log extension_set_of_finset + 8 * Real.log (Fintype.card h.D) + 10 + integer_ring_criterion_of_saturation, by linarith,
    fun {k} E p Hp _ hHp h1 h2 e he1 intertwine_transformed_operator s => ?_⟩
  have hw : h.W.GeneratedSublattice (E.map_product_le_add_degree_1 e e) := (E.toData_1.generated_polynomial_filtrations (fun v b => (E.fin v).2 b) e e).1
  let t : Matrix Unit (Fin e) (𝓞 L) := weighted_atlas_transform.binary_monomial_row p e
  have htF : (toF t : Matrix Unit (Fin e) L) = weighted_atlas_transform.binary_monomial_row ((p.1 : L), (p.2 : L)) e := by
    ext u i
    simp [t, toF, weighted_atlas_transform.binary_monomial_row]
  have hcol : ∑ q ∈ s, (Fin_101.eta_100 ((E.map_product_le_add_degree_1 e e).map (weighted_atlas_transform.binary_monomial_row ((p.1 : L), (p.2 : L)) e)) -
        Fin_101.eta_100 (M := (h.A.res q.1.P).M)
          (((h.res q).red (E.map_product_le_add_degree_1 e e)).map (weighted_atlas_transform.binary_monomial_row (q.1.ι p.1, q.1.ι p.2) e))) * h.log_place_weight q ≤
      h.A.local_component_lifting (derivation_frame_base_change h.ω t) (h.e (Fin e) (E.map_product_le_add_degree_1 e e)) / Fintype.card h.D := by
    refine le_trans (Finset.sum_le_sum fun q _ => ?_) (PlaceIntegration.place_weight_le_local_lift h (E.map_product_le_add_degree_1 e e) hw t s)
    have hwt : 0 ≤ h.log_place_weight q := div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)
    have h_le_6539 : t.map q.1.ι = weighted_atlas_transform.binary_monomial_row (q.1.ι p.1, q.1.ι p.2) e := PlaceIntegration.map_binary_monomial_row_1 _ p e
    have hq := PlaceIntegration.rank_map_difference_bound h q (E.map_product_le_add_degree_1 e e) hw t
    rw [htF, h_le_6539] at hq
    exact mul_le_mul_of_nonneg_right hq hwt
  have h_loc_15571 : (1 : ℝ) ≤ Hp := by exact_mod_cast hHp
  have h_loc_2879 : ∀ u i, NumberField.house ((t u i : 𝓞 L) : L) ≤ (Hp : ℝ) ^ (e - 1) := by
    intro u i
    have hi : (i : ℕ) + (e - 1 - i) = e - 1 := by omega
    calc NumberField.house ((t u i : 𝓞 L) : L)
        = NumberField.house ((p.1 : L) ^ (i : ℕ) * (p.2 : L) ^ (e - 1 - i)) := by simp [t, weighted_atlas_transform.binary_monomial_row]
      _ ≤ NumberField.house ((p.1 : L) ^ (i : ℕ)) * NumberField.house ((p.2 : L) ^ (e - 1 - i)) :=
          NumberField.house_mul_le _ _
      _ ≤ (Hp : ℝ) ^ (i : ℕ) * (Hp : ℝ) ^ (e - 1 - i) := by
          rw [NumberField.house_pow, NumberField.house_pow]
          exact mul_le_mul (pow_le_pow_left₀ (NumberField.house_nonneg _) h1 _)
            (pow_le_pow_left₀ (NumberField.house_nonneg _) h2 _)
            (pow_nonneg (NumberField.house_nonneg _) _) (pow_nonneg (by linarith) _)
      _ = (Hp : ℝ) ^ (e - 1) := by rw [← pow_add, hi]
  have h_loc_23042 := hreg t _ h_loc_2879
  have h_le_1119 : 0 < extension_set_of_finset * (Hp : ℝ) ^ (e - 1) := mul_pos (by linarith) (pow_pos (by linarith) _)
  have wed_100 := h.toExt.finite_model_map_estimate (E.map_product_le_add_degree_1 e e) hw t h_le_1119 h_loc_23042
  rw [htF] at wed_100
  have hk : h.W.GeneratedSublattice (E.map_product_le_add_degree_1 e e ⊓ (⊥ : h.W.M.Sub Unit).exi_108 (weighted_atlas_transform.binary_monomial_row ((p.1 : L), (p.2 : L)) e)) :=
    int_102.GeneratedSublattice.inf hw (int_102.GeneratedSublattice.comap _ (int_102.GeneratedSublattice.bot _))
  have hK := h.toExt.sublattice_weight_nonpos _ hk
  have hI := h.toExt.sublattice_weight_nonpos _ (int_102.GeneratedSublattice.map (weighted_atlas_transform.binary_monomial_row ((p.1 : L), (p.2 : L)) e) hw)
  have hlg : Fin_101.eta_100 ((E.map_product_le_add_degree_1 e e).map (weighted_atlas_transform.binary_monomial_row ((p.1 : L), (p.2 : L)) e)) ≤ 1 := by
    calc _ ≤ Fin_101.eta_100 (⊤ : h.W.M.Sub Unit) := Fin_101.subspace_measure_strict_mono.monotone le_top
      _ = 1 := by rw [Fin_101.rank_top_eq_card, h.W.mass]; simp
  have h_le_5243 : Real.log (extension_set_of_finset * (Hp : ℝ) ^ (e - 1)) = Real.log extension_set_of_finset + ((e - 1 : ℕ) : ℝ) * Real.log Hp := by
    rw [Real.log_mul (by linarith) (pow_pos (by linarith) _).ne', Real.log_pow]
  have h_le_2168 : 0 ≤ Real.log (extension_set_of_finset * (Hp : ℝ) ^ (e - 1)) := by
    rw [h_le_5243]; have := Real.log_nonneg h_loc_15571; positivity
  simp only [Fintype.card_fin, Fintype.card_unit] at wed_100
  push_cast at wed_100
  have hlo_118 : (0 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
  have hle_101 : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have torsion_points_modular_matrix_property : (e : ℝ) ≤ 2 * E.arithmetic_compatibility_of_three_comparisons := by exact_mod_cast intertwine_transformed_operator
  have h_loc_2814 : (1 : ℝ) ≤ e := by exact_mod_cast he1
  obtain ⟨hℓ, h_le_406⟩ := PlaceIntegration.log_ratio_bounds torsion_points_modular_matrix_property h_loc_2814 hlo_118 hle_101
  have exists_homogeneous_specialization : scaled_observable_preserves_invariant_tensors (e + 1) ≤ 2 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1))) := by
    unfold scaled_observable_preserves_invariant_tensors; push_cast; exact h_le_406
  have hem : ((e - 1 : ℕ) : ℝ) ≤ 2 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) := by
    have : ((e - 1 : ℕ) : ℝ) ≤ e := by exact_mod_cast Nat.sub_le e 1
    linarith
  have h_le_2831 : 0 ≤ Real.log Hp := Real.log_nonneg h_loc_15571
  have h_loc_21019 : ((e - 1 : ℕ) : ℝ) * Real.log Hp ≤ 2 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * Real.log Hp :=
    mul_le_mul_of_nonneg_right hem h_le_2831
  have h_loc_2676 : Fin_101.eta_100 ((E.map_product_le_add_degree_1 e e).map (weighted_atlas_transform.binary_monomial_row ((p.1 : L), (p.2 : L)) e)) *
      Real.log (extension_set_of_finset * (Hp : ℝ) ^ (e - 1)) ≤ 1 * Real.log (extension_set_of_finset * (Hp : ℝ) ^ (e - 1)) :=
    mul_le_mul_of_nonneg_right hlg h_le_2168
  have hdt : 2 * ((e : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      4 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * Real.log (Fintype.card h.D) :=
    mul_le_mul_of_nonneg_right (by linarith) has_matrix_derivative_at_ratio
  have h_loc_21325 : Real.log extension_set_of_finset + 2 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * Real.log Hp +
      2 * (2 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * (2 * Real.log (2 * E.H * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)))) +
      4 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * Real.log (Fintype.card h.D) ≤
      unimodular_lift_bound_3 h (2 * Real.log extension_set_of_finset + 8 * Real.log (Fintype.card h.D) + 10) E Hp := by
    rw [lift_bound_eq_mul]
    unfold derivation_expansion_comparison
    exact PlaceIntegration.sum_log_bounds_le (by linarith) hℓ (sum_height_nonneg h E) h_loc_15926 has_matrix_derivative_at_ratio h_le_2831
  have hX := hneg E Hp hHp e he1 intertwine_transformed_operator
  rw [← unimodular_lift_bound_add]
  linarith [h_le_5243]

end com_125.Field.AdelicMeasure_6.GaloisMeasure_2.GaloisIntegration
