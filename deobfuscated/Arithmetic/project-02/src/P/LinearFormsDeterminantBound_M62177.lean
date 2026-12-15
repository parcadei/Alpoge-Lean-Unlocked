import P.ContDiffClmApplyOfContDiff_M50410
import P.LocalizedIndicatorWeightSubEq_M02111

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.wit_100

open Module IntermediateFieldIndependence_2 IntermediateField NumberField DynamicalSetting_1 SmoothCurve_1 KaehlerDifferential AlgebraicGeometry IsLocalRing
open Scheme
open scoped Classical TensorProduct

theorem exists_local_chart_coefficients (h_loc_20039 : CenteredValuation) (h_loc_18705 : number_field_extension_condition) : valuation_derivation_criterion_1 fun {F K} _ _ _ _ O d => ∀ [IsDiscreteValuationRing O]
    (n : ℕ) (B : Fin n → _) θ (μ : ℕ) (N : ℕ → ℕ), Isc_100 O d B θ → discrete_valuation_ring_condition O d B θ μ →
    (∀ w ≥ 2, ∃ e : Fin (N w) → K, LinearIndependent F e ∧ ∀ φ, EquivariantDomainMap d w φ ↔ φ ∈ Submodule.span F (.range e)) →
    ∃ (m : Fin (N 32) → ℕ) (G : ∀ w, Fin (N w) → K) (G' : Fin (N 32) → K), μ ≤ ∑ j, m j ∧
      (∀ w ≥ 2, Dua_100 O d B θ w (G w)) ∧ Dua_100 O d B θ 32 G' ∧ ∀ i i' l, ∃ y : Fin (N 32) → O,
        (G 7 i * d (G 7 i') - G 7 i' * d (G 7 i)) * G 17 l = ∑ j, (y j : F) • G' j ∧ ∀ j, y j ∈ maximalIdeal O ^ m j := by
  intro F K _ _ _ _ h_mem_1663 O d hO hd _ n B θ μ N hA ⟨k, _, ν, M, ev, m, ρ, φ, g, h, h1, h2, h3, h4⟩ he
  have exi_122 : ∀ w, ∃ (G : Fin (N w) → K) (g : Fin (N w) → ∀ i, B i), 2 ≤ w →
      Dua_100 O d B θ w G ∧ ∀ k i, (g k i : K) = G k / θ i ^ w := fun w => by
    by_cases hw : 2 ≤ w
    · obtain ⟨e, e1, e2⟩ := he w hw
      obtain ⟨G, hG⟩ := dis_101 h_loc_20039 h_loc_18705 F K h_mem_1663 O d hO hd n B θ hA w _ e e1 e2
      exact ⟨G, fun k i => ⟨_, conjugate_bound_holds.dual_tangent_ratio_mem O d B θ hG k i⟩, fun _ => ⟨hG, fun _ _ => rfl⟩⟩
    · exact ⟨0, 0, fun h => absurd h hw⟩
  choose G f exi_122 using exi_122
  have st : ∀ (w M' : ℕ) (φ' : Fin M' → K) (g' : Fin M' → ∀ i, B i), (∀ j, EquivariantDomainMap d w (φ' j)) →
      (∀ j i, (g' j i : K) = φ' j / θ i ^ w) → (LinearIndependent k fun p j => ev p (g' j)) →
      LinearIndependent k fun p j => ev p (f (w + 2) j) := fun w M' φ' g' r1 r2 add_le_mul_add_div =>
    h.con_101 h3 add_le_mul_add_div fun i l => ((exi_122 _ (by omega)).1.exists_embedding_tensor_retraction (exi_122 _ (by omega)).2 ((h1 i).mul (r1 l)) (by ring) _ fun k => by
      rw [Pi.mul_apply, Subalgebra.coe_mul, h2, r2, div_mul_div_comm, ← pow_add]).imp fun _ h => h.2
  have ind : ∀ e, LinearIndependent k fun p j => ev p (f (2 * e + 2 + 2) j) := fun e => by
    induction e with
    | zero => exact st 2 _ _ _ h1 h2 h3
    | succ e ih => exact st (2 * e + 2 + 2) _ _ _ (exi_122 _ (by omega)).1.derivation_frame_base_change (exi_122 _ (by omega)).2 ih
  obtain ⟨γ, h_mem_1711, h_loc_19751⟩ := h.exists_unimodular_of_eval_independent (g := f 32) (ind 14)
  have hν : ν ≤ N 32 := by simpa using (ind 14).fintype_card_le_finrank
  have c1 := conjugate_bound_holds.dual_tangent_family_change_basis O d B θ (exi_122 32 (by omega)).1 γ h_mem_1711
  refine ⟨fun j => if h : j < ν then m ⟨j, h⟩ else 0, G, _, h4.trans ?_, fun w hw => (exi_122 w hw).1, c1, fun i i' l => ?_⟩
  · refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.map (Fin.castLEEmb hν))))
    simp
  let δ : Fin (N 7) → ∀ i, B i := fun j k => ⟨_, (hA.1 k).der_100 _ (f 7 j k).2⟩
  have hδ : ∀ j, δ j ∈ exists_section_derivative_matrix O d B θ := fun j => (Ideal.mem_pi _ _).2 fun k => Ideal.subset_span ⟨_, (f 7 j k).2, rfl⟩
  obtain ⟨evr_100, blm_100⟩ := exi_122 7 (by omega)
  obtain ⟨def_100, par_102⟩ := exi_122 17 (by omega)
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := c1.exists_embedding_tensor_retraction (fun j => place_val_linear_combination (exi_122 32 (by omega)).2 (γ j))
    (((evr_100.derivation_frame_base_change i).exists_auxiliary_polynomial_degree_bound (evr_100.derivation_frame_base_change i')).mul (def_100.derivation_frame_base_change l)) rfl ((f 7 i * δ i' - f 7 i' * δ i) * f 17 l) fun k => by
      have t0 := (hA.1 k).ne
      have u : ∀ j, G 7 j = f 7 j k * θ k ^ 7 := fun j => by rw [blm_100, div_mul_cancel₀ _ (pow_ne_zero _ t0)]
      simp only [Pi.mul_apply, Pi.sub_apply, Subalgebra.coe_mul, Subalgebra.coe_sub, par_102, u, differential_matrix_relation, δ]
      field_simp
      ring
  refine ⟨y, mixed_anticommutator_eq_scaled_delta, fun j => ?_⟩
  dsimp only
  split_ifs with hj
  · exact h_loc_19751 y j hj (y2 ▸ Ideal.mul_mem_right _ _ (sub_mem (Ideal.mul_mem_left _ _ (hδ _)) (Ideal.mul_mem_left _ _ (hδ _))))
  · simp

section

variable {v : AbsoluteValue base_field ℝ} (wed_100 : IsNonarchimedean v) {ι : Type} [Fintype ι]
include wed_100

theorem abs_cast_sum_mul_le (a : ι → base_field) {t : ℝ} (ht : 0 ≤ t) (h : ∀ i, v (a i) ≤ t) : v (∑ i, a i) ≤ t :=
  Finset.sum_induction a (fun y => v y ≤ t) (fun a b ha hb => (wed_100 a b).trans (max_le ha hb)) (by simpa) fun i _ => h i

theorem linear_forms_determinant_bound [DecidableEq ι] (γ : Matrix ι ι base_field) (c : ι → ℝ) (h : ∀ i j, v (γ i j) ≤ c j) : v γ.det ≤ ∏ j, c j := by
  rw [Matrix.det_apply']
  refine abs_cast_sum_mul_le wed_100 _ (Finset.prod_nonneg fun j _ => (v.nonneg _).trans (h j j)) fun σ => ?_
  rcases Int.units_eq_one_or σ.sign with e | e <;>
    simpa [e, map_prod] using Finset.prod_le_prod₀ (fun j _ => v.nonneg _) fun j _ => h (σ j) j

end

theorem centered_discrete_valuation_estimate (h_loc_20039 : CenteredValuation) (h_loc_18705 : number_field_extension_condition) (h_loc_13832 : number_field_absolute_value_condition_9) (h_ne_zero_275 : number_field_absolute_value_bound_6) :
    derivation_frame_principle fun {F _ K} _ _ _ _ _ _ _ _ X d => ∀ (l : FinitePlace F) (O : ValuationSubring F)
      [IsDiscreteValuationRing O] (n : ℕ) (B : Fin n → _) θ (μ : ℕ) (q : F) (v : AbsoluteValue base_field ℝ), O ≠ ⊤ → d ≠ 0 →
      2 ≤ prime_matrix_condition_of_siegel_geometry base_field K → (∀ a, a ∈ O ↔ l a ≤ 1) → valued_extension_condition.UniformSectionFrameBounds v l → q ≠ 0 → l q < 1 → (∀ a, l a < 1 → l a ≤ l q) →
      Isc_100 O d B θ → discrete_valuation_ring_condition O d B θ μ → height_threshold (prime_matrix_condition_of_siegel_geometry base_field K) v X (-(μ * Real.log (v (up q)))) := by
  intro F K₀ _ _ _ _ h_mem_1663 K _ _ _ _ _ _ _ _ X d hadj hx hD l O _ n B θ μ q v hT hd hg hO wed_100 q0 bracket_quadratic_form_le hq hA hN a U ha
  have hR := h_loc_13832 F K₀ h_mem_1663 K X d hadj hx hD
  obtain ⟨m, G, G', hm, hG, hG', hw⟩ := exists_local_chart_coefficients h_loc_20039 h_loc_18705 F K₀ h_mem_1663 O d hT hd n B θ μ _ hA hN fun w hw => (hR w).2.2 hw hg
  have h_iff_47 : ∀ a : F, v (up a) ≤ 1 ↔ a ∈ O := fun a => (wed_100.finite_place_le_one_of_mem a).trans (hO a).symm
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have p1 : v (up (π : F)) ≤ v (up q) := (wed_100.valuation_le_iff_inv_mul_mem_comap _ _).2 (hq _ (lt_of_not_ge fun h => hπ.not_isUnit
    (IsUnit.of_mul_eq_one (⟨(π : F)⁻¹, (hO _).2 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h)⟩ : O)
      (Subtype.ext (mul_inv_cancel₀ fun e => hπ.ne_zero (Subtype.ext e))))))
  have p2 : ∀ (k : ℕ) (a : O), a ∈ maximalIdeal O ^ k → v (up (a : F)) ≤ v (up q) ^ k := fun k a ha => by
    rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at ha
    obtain ⟨b, rfl⟩ := ha
    push_cast
    rw [map_mul, map_pow]
    exact (mul_le_of_le_one_right (by positivity) ((h_iff_47 b).2 b.2)).trans (pow_le_pow_left₀ (v.nonneg _) p1 k)
  have cont_diff_at_smul_fderiv_apply : ∀ (a : F) (φ : K₀), algebraMap K₀ K (a • φ) = up a • algebraMap K₀ K φ := fun a φ => by
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  have int : ∀ w : ℕ, 2 ≤ w → ∀ φ ∈ X.R w 0,
      (∀ V : ValuationSubring K, compatible_field_maps V v → ∃ c ∈ V, ∃ u ∈ U, φ = c * (X.D u / u) ^ w) →
      ∃ x : Fin _ → base_field, φ = ∑ j, x j • algebraMap K₀ K (G w j) ∧ ∀ j, v (x j) ≤ 1 := fun w hw φ h1 h2 => by
    rcases eq_or_ne φ 0 with rfl | h0
    · exact ⟨0, by simp, by simp⟩
    rw [(hR w).1, show {φ | EquivariantDomainMap d w φ} = (Submodule.span F (Set.range (G w)) : Set K₀) from Set.ext (hG w hw).2.1,
      conjugate_bound_holds.span_scalar_extension] at h1
    obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun base_field).1 h1
    refine ⟨x, rfl, fun j => ?_⟩
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => v (x j)) ⟨j, Finset.mem_univ j⟩
    refine (hi j (Finset.mem_univ j)).trans ?_
    rcases eq_or_ne (x i) 0 with e | e
    · simp [e]
    obtain ⟨V, hV, h3⟩ := h_ne_zero_275 F K₀ h_mem_1663 K X d hadj hx hD O n B θ hT hA.1 w _ _ (hG w hw) v h_iff_47 (fun j => (x i)⁻¹ * x j) U
      (fun j => by rw [map_mul, map_inv₀]; exact inv_mul_le_one_of_le₀ (hi j (Finset.mem_univ j)) (v.nonneg _))
      ⟨i, by rw [inv_mul_cancel₀ e, map_one]⟩
    obtain ⟨c, hc, u, hu, h4⟩ := h2 V hV
    refine (hV _).1 ?_
    convert mul_mem hc (h3 u hu) using 1
    simp only [mul_smul, ← Finset.smul_sum, Function.comp_apply] at h0 h4 ⊢
    rw [← mul_div_assoc, ← h4, Algebra.smul_def, map_inv₀]
    field_simp
  choose y mixed_anticommutator_eq_scaled_delta y2 using hw
  choose x x1 deformed_anticommutator using fun i => int 7 (by omega) _ (ha i).1.1 (ha i).1.2
  choose x' cubic_parameter_bound delta_le_initial_mul_pow_two using fun i => int 7 (by omega) _ (ha i).2.1.1 (ha i).2.1.2
  choose z map_zeta_ratio_inv_action determinant_product_equations_of_fintype using fun i => int 17 (by omega) _ (ha i).2.2.1 (ha i).2.2.2
  refine ⟨fun j => algebraMap K₀ K (G' j), fun i j => ∑ α, ∑ β, ∑ ζ, x i α * x' i β * z i ζ * up (y α β ζ j : F),
    fun j => ⟨?_, fun V hV => ?_⟩, fun i => ?_, ?_⟩
  · exact (hR 32).1.ge (Submodule.subset_span ⟨_, hG'.derivation_frame_base_change j, rfl⟩)
  · obtain ⟨i, hi⟩ := hA.2 (V.comap (algebraMap K₀ K)) fun a => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F base_field K, hV, h_iff_47]
    obtain ⟨c, hc, u, hθ⟩ := (hA.1 i).log _ hi
    refine ⟨_, mul_mem (hi (conjugate_bound_holds.dual_tangent_ratio_mem O d B θ hG' j i)) (pow_mem hc 32), algebraMap K₀ K u, ?_⟩
    simp only [hD, ← map_div₀, ← map_pow, ← map_mul]
    rw [mul_assoc, ← mul_pow, ← hθ, div_mul_cancel₀ _ (pow_ne_zero _ (hA.1 i).ne)]
  · have h_le_4472 := fun α β ζ => congrArg (algebraMap K₀ K) (mixed_anticommutator_eq_scaled_delta α β ζ)
    simp only [map_mul, map_sub, ← hD, map_sum, cont_diff_at_smul_fderiv_apply] at h_le_4472
    simp only [Finset.sum_smul, mul_smul _ (up _)]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin (dim (prime_matrix_condition_of_siegel_geometry base_field K) 32)))), ← Finset.smul_sum, ← h_le_4472]
    rw [exists_auxiliary_polynomial_degree_bound, x1, cubic_parameter_bound, map_zeta_ratio_inv_action, mul_comm (∑ j, x' i j • _)]
    simp only [map_sum, Derivation.map_smul, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
    simp only [Finset.sum_mul]
    simp only [Algebra.smul_def, map_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
      (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  · have definable_formula_exists_arrays : 0 < v (up q) := v.pos ((map_ne_zero _).2 q0)
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log definable_formula_exists_arrays]
    refine inv_mul_le_one_of_le₀ ((linear_forms_determinant_bound wed_100.1 _ (fun j => v (up q) ^ m j) fun i j => ?_).trans ?_) (by positivity)
    · refine abs_cast_sum_mul_le wed_100.1 _ (by positivity) fun α => abs_cast_sum_mul_le wed_100.1 _ (by positivity) fun β =>
        abs_cast_sum_mul_le wed_100.1 _ (by positivity) fun ζ => ?_
      rw [map_mul, map_mul, map_mul]
      exact (mul_le_of_le_one_left (v.nonneg _) (mul_le_one₀ (mul_le_one₀ (deformed_anticommutator i α) (v.nonneg _) (delta_le_initial_mul_pow_two i β)) (v.nonneg _)
        (determinant_product_equations_of_fintype i ζ))).trans (p2 _ _ (y2 α β ζ j))
    · rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_of_le_one definable_formula_exists_arrays.le ((wed_100.valuation_comparison_of_uniformizer q).2 bracket_quadratic_form_le).le hm

end w_arith.ValuedFieldExtensions_5.wit_100
