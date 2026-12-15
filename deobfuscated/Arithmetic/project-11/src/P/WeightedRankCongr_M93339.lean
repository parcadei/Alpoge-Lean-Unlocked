import P.EvalCompRename_M16505
import P.MapAevalInt_M72277
import P.MapAevalInt_M42969
import P.MapPolynomialSubstitution_M06413

section

noncomputable section

namespace ExplicitBounds_1.PolynomialDegree_4

open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial ExplicitBounds_1.PolynomialElimination_2
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)
open Ari_102.Pri_101.PrimeSupport_2 (ex)

private theorem monomial_mem_weight_filtration_1 {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type}
    [Field K] {ω : ι → ℝ} {a : Mat_100 dep} {γ : ℝ} (h : finrank_adjoin_le_card_of_galois_labels p ω a ≤ γ) :
    (monomial a (1 : K) : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω γ :=
  mem_iff_support_weight_le.2 fun b hb => by rwa [Finset.mem_singleton.1 (support_monomial_subset hb)]

private theorem weighted_rank_congr {p : ℕ} {ι : Type} {dep : ι → ℕ} {ω ω' : ι → ℝ} {a : Mat_100 dep}
    (h : ∀ v ∈ a.support, ω v.1.1 = ω' v.1.1) : finrank_adjoin_le_card_of_galois_labels p ω a = finrank_adjoin_le_card_of_galois_labels p ω' a := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply]
  exact Finsupp.sum_congr fun v wed_100 => by rw [h v wed_100]

private def presentation_relation_embedding {r m : ℕ} (w : RelationTerm (presentation_bound r m)) :
    RelationTerm (fun _ : Fin 7 => m + 1) :=
  ⟨(if w.1.1 = w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122 then 1 else 0, w.1.2), w.2⟩

private theorem weight_map_domain_eq (p : ℕ) {r m : ℕ} (A : Mat_100 (presentation_bound r m)) :
    finrank_adjoin_le_card_of_galois_labels p 1 (A.mapDomain presentation_relation_embedding) = finrank_adjoin_le_card_of_galois_labels p 1 A := by
  simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul _ _ _]
  rfl

private def presentation_adjoint_span (p r m : ℕ) : Mat_100 (presentation_bound r m) :=
  ∑ v : Fin 3, ∑ j : Fin (r ^ 2 + 1),
    Finsupp.single (idempotent_relation_term (w_arith.translated_modular_norm.IntegralLieBracketBasis.u v j)) ((ex r j - 1) * p ^ m)

private theorem mapped_weight_monomial (p : ℕ) [Fact p.Prime] (r m : ℕ) :
    disjoint_average_norm_dist_bounds p (presentation_bound r m) (padic_matrix_set_transform p) (map (Int.castRingHom _) (w_arith.translated_modular_norm.local_exponent_sum_sub_correction r)) =
      monomial (presentation_adjoint_span p r m) 1 := by
  simp only [presentation_adjoint_span, monomial_sum_one, ← X_pow_eq_monomial, w_arith.translated_modular_norm.local_exponent_sum_sub_correction, map_prod, map_pow,
      map_X]
  refine Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun j _ => ?_
  simp only [disjoint_average_norm_dist_bounds, aeval_X, exists_universal_support_polynomial, WittVector.coeff_mk, presentation_bound, Nat.add_sub_cancel,
    Nat.zero_lt_succ, ↓reduceDIte]
  rw [← pow_mul, mul_comm]
  rfl

private theorem scaled_presentation_le (p r m G : ℕ) {R : Mat_100 (presentation_bound r m)}
    (hR : ∀ (v : Fin 3) (j : Fin (r ^ 2 + 1)), 2 ≤ ex r j →
      (ex r j - 1) * G * p ^ m ≤ R (idempotent_relation_term (w_arith.translated_modular_norm.IntegralLieBracketBasis.u v j))) :
    G • presentation_adjoint_span p r m ≤ R := by
  intro w
  simp only [Finsupp.smul_apply, smul_eq_mul, presentation_adjoint_span, Finsupp.finsetSum_apply]
  by_cases hw : ∃ v j, idempotent_relation_term (w_arith.translated_modular_norm.IntegralLieBracketBasis.u v j) = w
  · obtain ⟨v, j, rfl⟩ := hw
    have hinj : ∀ v' j', idempotent_relation_term (m := m) (w_arith.translated_modular_norm.IntegralLieBracketBasis.u v' j') = idempotent_relation_term
        (w_arith.translated_modular_norm.IntegralLieBracketBasis.u v j) ↔
        v' = v ∧ j' = j := by
      refine fun v' j' => ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
      simpa [idempotent_relation_term] using congrArg (fun w : RelationTerm (presentation_bound r m) => w.1.1) h
    simp only [Finsupp.single_apply, hinj]
    rw [Fintype.sum_eq_single v fun v' wed_100 => by simp [wed_100],
      Fintype.sum_eq_single j fun j' hj => by simp [hj]]
    simp only [and_self, ↓reduceIte]
    rcases lt_or_ge (ex r j) 2 with he | he
    · simp [show ex r j - 1 = 0 by omega]
    · exact (le_of_eq (by ring)).trans (hR v j he)
  · simp only [not_exists] at hw
    simp [hw]

private theorem presentation_polynomial_identity (p : ℕ) [Fact p.Prime] (r m : ℕ)
    (b : Mat_100 (presentation_bound r m))
    (hb : ∀ w ∈ b.support, w.1.1 ∉ ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122} : Finset
        (w_arith.translated_modular_norm.IntegralLieBracketBasis r))) :
    presentation_hom p (padic_matrix_set_transform p) r m (monomial b 1) = monomial b 1 := by
  rw [aeval_unique (presentation_hom p (padic_matrix_set_transform p) r m), aeval_monomial, monomial_eq, map_one, C_1,
    one_mul, one_mul]
  refine Finsupp.prod_congr fun w hw => ?_
  have hy := hb _ hw
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
  exact congrArg (· ^ b w) (coordinate_map_variable p r m w.1.1 w.1.2 w.2 hy.1 hy.2)

private theorem eval_presentation_polynomial (p : ℕ) [Fact p.Prime] (r m : ℕ)
    (A : Mat_100 (presentation_bound r m))
    (hA : ∀ w ∈ A.support, w.1.1 ∈ ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122} : Finset
        (w_arith.translated_modular_norm.IntegralLieBracketBasis r))) :
    ev (padic_matrix_set_transform p) (fun _ : Fin 7 => m + 1) (triple_witt_coordinates p (padic_matrix_set_transform p) r m)
      (monomial (A.mapDomain presentation_relation_embedding) 1) = presentation_hom p (padic_matrix_set_transform p) r m (monomial A 1) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod_mapDomain_index (fun _ => pow_zero _)
    fun _ _ _ => pow_add _ _ _, aeval_unique (presentation_hom p (padic_matrix_set_transform p) r m), aeval_monomial, map_one,
    one_mul]
  refine Finsupp.prod_congr fun w hw => ?_
  obtain ⟨⟨y, j⟩, hj⟩ := w
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA
  rcases hA _ hw with rfl | rfl
  · exact congrArg (· ^ A _) (coordinate_map_first p r m j hj).symm
  · exact congrArg (· ^ A _) (coordinate_map_second p r m j hj).symm

private theorem auxiliary_degree_estimate (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hk : auxiliary_degree_bound_1 r s l m ≤ k) (a : Mat_100 (presentation_bound r m))
    (h₁ : finrank_adjoin_le_card_of_galois_labels p 1 a ≤ ((r : ℝ) + 1 + 6 * r ^ 4) * ((2 * w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s) : ℕ) : ℝ))
    (h₂ : finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122}) a ≤ ((2 * w_arith.translated_modular_norm.cross_ratios_in_subfield m *
        (l + s) : ℕ) : ℝ))
    (ha : admissible_presentation_index p r s l m a) :
    presentation_hom p (padic_matrix_set_transform p) r m (monomial a 1) ∈
      (Submodule.span (padic_matrix_set_transform p) {idempotent_presentation_polynomial p _ r m w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_degree_map ^ (w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l
          - (2 * s + 1)))} ⊔
        bounded_presentation_submodule p (padic_matrix_set_transform p) r m k) *
          weight_filtration_1 p (presentation_bound r m) _ 1 (auxiliary_degree_bound_1 r s l m) := by
  classical
  set D : ℝ := ((2 * w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l + s) : ℕ) : ℝ) with hD
  set G := w_arith.translated_modular_norm.cross_ratios_in_subfield m * (l - (2 * s + 1))
  set A := a.filter
      fun w => w.1.1 ∈ ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122} : Finset (w_arith.translated_modular_norm.IntegralLieBracketBasis r))
  set R := a.filter
      fun w => w.1.1 ∉ ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122} : Finset (w_arith.translated_modular_norm.IntegralLieBracketBasis r))
  have hAs : ∀ w ∈ A.support, w.1.1 ∈ ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122} : Finset
      (w_arith.translated_modular_norm.IntegralLieBracketBasis r)) := fun w hw =>
    by_contra fun h => Finsupp.mem_support_iff.1 hw (Finsupp.filter_apply_neg _ _ h)
  have hRs : ∀ w ∈ R.support, w.1.1 ∉ ({w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122} : Finset
      (w_arith.translated_modular_norm.IntegralLieBracketBasis r)) := fun w hw h =>
    Finsupp.mem_support_iff.1 hw (Finsupp.filter_apply_neg _ _ (not_not.2 h))
  have h_le_1577 : A + R = a := Finsupp.filter_add_filter_not a _
  have bounded_field_representation_one : ∀ y : w_arith.translated_modular_norm.IntegralLieBracketBasis r, (0 : ℝ) ≤ (1 : w_arith.translated_modular_norm.IntegralLieBracketBasis r → ℝ) y := fun _ => zero_le_one
  have hAa : finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122}) a = finrank_adjoin_le_card_of_galois_labels p 1 A := by
    have hlo_118 : finrank_adjoin_le_card_of_galois_labels p (coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero {w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_polynomial_circuit_coefficients, w_arith.translated_modular_norm.IntegralLieBracketBasis.exi_122}) R = 0 := by
      rw [weighted_rank_congr (ω' := 0) fun w hw => by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, hRs w hw]]
      simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum]
    rw [← h_le_1577, support_partial_degree_add, hlo_118, add_zero, weighted_rank_congr (ω' := 1) fun w hw => by simp [coeff_eq_zero_of_deriv_eq_one_of_sum_eq_zero, hAs w hw]]
  have hAD : finrank_adjoin_le_card_of_galois_labels p 1 A ≤ D := hAa ▸ h₂
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 A + finrank_adjoin_le_card_of_galois_labels p 1 R ≤ ((r : ℝ) + 1 + 6 * r ^ 4) * D := by rwa [← support_partial_degree_add, h_le_1577]
  have h_ne_zero_861 := degree_nonneg_of_effective (p := p) bounded_field_representation_one A
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have h_loc_20398 : (r : ℝ) + 2 ≤ 6 * r ^ 4 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith [pow_le_pow_left₀ zero_le_two this 3]
  have h_ne_93 : (auxiliary_degree_bound_1 r s l m : ℝ) = 18 * r ^ 4 * D := by
    rw [hD, auxiliary_degree_bound_1]; push_cast; ring
  have h_le_515 : 18 * (r : ℝ) ^ 4 * D ≤ k := h_ne_93 ▸ (by exact_mod_cast hk)
  have h_loc_18474 : D ≤ 18 * (r : ℝ) ^ 4 * D := by nlinarith
  have hsplit : presentation_hom p (padic_matrix_set_transform p) r m (monomial a 1) =
      presentation_hom p (padic_matrix_set_transform p) r m (monomial A 1) * monomial R 1 := by
    rw [← h_le_1577, ← presentation_polynomial_identity p r m R hRs, ← map_mul, monomial_mul_monomial,
      one_mul]
  have h_mem_1346 : presentation_hom p (padic_matrix_set_transform p) r m (monomial A 1) ∈
      weight_filtration_1 p (presentation_bound r m) (padic_matrix_set_transform p) 1 (6 * r ^ 4 * finrank_adjoin_le_card_of_galois_labels p 1 A) :=
    operator_mem_weight_filtration p r m hr _ _ (monomial_mem_weight_filtration_1 le_rfl)
  rcases ha with hz | hz
  ·
    have hI : presentation_hom p (padic_matrix_set_transform p) r m (monomial A 1) ∈ bounded_presentation_submodule p (padic_matrix_set_transform p) r m k := by
      rw [← eval_presentation_polynomial p r m A hAs, bounded_presentation_submodule, w_arith.associated_submodule_2]
      refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨mem_filtration_iff_support.2 fun b hb => ?_,
        monomial_mem_weight_filtration_1 ?_⟩)
      · rw [Finset.mem_singleton.1 (support_monomial_subset hb), weight_map_domain_eq,
          ← hAa]
        exact hz
      · rw [weight_map_domain_eq]
        linarith
    rw [hsplit]
    refine Submodule.mul_mem_mul (Submodule.mem_sup_right hI) (monomial_mem_weight_filtration_1 ?_)
    rw [h_ne_93]
    nlinarith [mul_nonneg (sub_nonneg.2 h_loc_20398) hD0]
  ·
    set E := presentation_adjoint_span p r m
    set ψ := idempotent_presentation_polynomial p (padic_matrix_set_transform p) r m w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_degree_map
    have hle : G • E ≤ R := scaled_presentation_le p r m G fun v j he =>
      (hz v j he).trans_eq (Finsupp.filter_apply_pos _ _ (by simp [idempotent_relation_term])).symm
    set R' := R - G • E
    have hR' : G • E + R' = R := add_tsub_cancel_of_le hle
    have h_loc_1940 := degree_nonneg_of_effective (p := p) bounded_field_representation_one E
    have h_loc_12151 : (G : ℝ) * finrank_adjoin_le_card_of_galois_labels p 1 E + finrank_adjoin_le_card_of_galois_labels p 1 R' = finrank_adjoin_le_card_of_galois_labels p 1 R := by
      rw [← hR', support_partial_degree_add]
      simp only [finrank_adjoin_le_card_of_galois_labels, map_nsmul, nsmul_eq_mul]
    have val_151 : 1 ≤ k := by
      refine le_trans (Nat.pos_of_ne_zero ?_) hk
      unfold auxiliary_degree_bound_1 w_arith.translated_modular_norm.cross_ratios_in_subfield
      have : 0 < l + s := by omega
      positivity
    have hrel : ψ - monomial E 1 ∈ bounded_presentation_submodule p (padic_matrix_set_transform p) r m k := by
      have := translated_relation_mem_submodule p r m k 6 val_151
      rw [show w_arith.translated_modular_norm.rel r 6 = X w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_degree_map - w_arith.translated_modular_norm.local_exponent_sum_sub_correction r from rfl, map_sub,
          map_X, map_sub, mapped_weight_monomial] at this
      exact this
    have hψ : ψ ∈ weight_filtration_1 p (presentation_bound r m) (padic_matrix_set_transform p) 1 1 := by
      simpa [ψ, idempotent_presentation_polynomial] using average_mem_weight_filtration (p := p) (dep := presentation_bound r m)
        (fun _ => Nat.le_add_left 1 m) (isHomogeneous_X (padic_matrix_set_transform p) (w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_degree_map : w_arith.translated_modular_norm.IntegralLieBracketBasis r))
    have h_loc_9625 : (monomial R (1 : padic_matrix_set_transform p)) = monomial E 1 ^ G * monomial R' 1 := by
      rw [monomial_pow, one_pow, monomial_mul_monomial, one_mul, hR']
    set S := ∑ i ∈ Finset.range G, ψ ^ i * monomial E 1 ^ (G - 1 - i)
    have h_loc_24468 : S * (ψ - monomial E 1) = ψ ^ G - monomial E 1 ^ G := geom_sum₂_mul _ _ _
    have hS : S ∈ weight_filtration_1 p (presentation_bound r m) (padic_matrix_set_transform p) 1 (G + G * finrank_adjoin_le_card_of_galois_labels p 1 E) := by
      refine Submodule.sum_mem _ fun i hi => mem_binary_padic_weight_filtration_of_le
        (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hψ i) (pow_mem_weight_filtration_4 (monomial_mem_weight_filtration_1 le_rfl) _)) ?_
      have h₁ : (i : ℝ) ≤ G := by exact_mod_cast (Finset.mem_range.1 hi).le
      have h₂ : ((G - 1 - i : ℕ) : ℝ) ≤ G := by exact_mod_cast by omega
      nlinarith
    set c := presentation_hom p (padic_matrix_set_transform p) r m (monomial A 1) * monomial R' 1
    have hc : c ∈ weight_filtration_1 p (presentation_bound r m) (padic_matrix_set_transform p) 1 (6 * r ^ 4 * finrank_adjoin_le_card_of_galois_labels p 1 A + finrank_adjoin_le_card_of_galois_labels p 1 R') :=
      mul_mem_weight_filtration_add_2 h_mem_1346 (monomial_mem_weight_filtration_1 le_rfl)
    have h_loc_9608 : (G : ℝ) ≤ D := by
      rw [hD]
      exact_mod_cast (Nat.mul_le_mul_left (w_arith.translated_modular_norm.cross_ratios_in_subfield m)
          (by omega : l - (2 * s + 1) ≤ 2 * (l + s))).trans
        (by ring_nf; rfl)
    have heq : presentation_hom p (padic_matrix_set_transform p) r m (monomial a 1) =
        ψ ^ G * c - (ψ - monomial E 1) * (S * c) := by
      rw [hsplit, h_loc_9625]
      linear_combination c * h_loc_24468
    rw [heq, h_ne_93]
    have h_le_8763 := mul_nonneg (sub_nonneg.2 hAD) (by linarith : (0 : ℝ) ≤ 6 * r ^ 4 - 1)
    have h_loc_7313 := mul_nonneg (sub_nonneg.2 h_loc_20398) hD0
    have hGE := mul_nonneg (Nat.cast_nonneg G) h_loc_1940
    refine Submodule.sub_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left
      (Submodule.mem_span_singleton_self _)) (mem_binary_padic_weight_filtration_of_le hc ?_))
      (Submodule.mul_mem_mul (Submodule.mem_sup_right hrel) (mem_binary_padic_weight_filtration_of_le (mul_mem_weight_filtration_add_2 hS hc) ?_))
    · nlinarith
    · nlinarith

theorem auxiliary_polynomial_of_degree_bound (p : ℕ) [Fact p.Prime] (r s l m k : ℕ)
    (P : Pol_101 (padic_matrix_set_transform p) (exponent_vector 2 (m + 1))) (WittCoordinateLift : Pol_101 (padic_matrix_set_transform p) (presentation_bound r m)) (hr : 2 ≤ r)
    (hl : 2 * s + 1 ≤ l) (hp : r ^ 2 < p) (hk : auxiliary_degree_bound_1 r s l m ≤ k)
    (hP : P ∈ joint_weight_filtration p (padic_matrix_set_transform p) m (r ^ 2) l ((8 * (m + 1) ^ 2 : ℕ) : ℝ) s)
    (hE : ev (p := p) (padic_matrix_set_transform p) (exponent_vector 2 (m + 1)) (binary_witt_lift_3 p (padic_matrix_set_transform p) r m) P =
      (idempotent_presentation_polynomial p _ r m w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_projective_scaling * idempotent_presentation_polynomial p _ r m w_arith.translated_modular_norm.IntegralLieBracketBasis.loc_100) ^ elimination_degree_bound_by_parameters
          r s l m * WittCoordinateLift) :
    WittCoordinateLift ∈ (Submodule.span (padic_matrix_set_transform p) {idempotent_presentation_polynomial p _ r m w_arith.translated_modular_norm.IntegralLieBracketBasis.exists_bounded_degree_map ^ (w_arith.translated_modular_norm.cross_ratios_in_subfield m *
        (l - (2 * s + 1)))} ⊔
        bounded_presentation_submodule p (padic_matrix_set_transform p) r m k) *
      weight_filtration_1 p (presentation_bound r m) _ 1 (auxiliary_degree_bound_1 r s l m) := by
  obtain ⟨h_arg_9987, hle_121, h₁, h₂, h₃, h₄, h₅⟩ := exists_bounded_witt_lift_1 p r s l m P hr hl hp hP
  obtain rfl := local_statistic_mul_lift_eq p r m _ WittCoordinateLift h_arg_9987 (hE.symm.trans hle_121)
  obtain ⟨hd, h_le_8367⟩ := presentation_circuit_bound p r s l m WittCoordinateLift hr hl h₁ h₂ h₃ h₄ h₅
  obtain ⟨hs, hsab⟩ := integral_presentation_condition_1 p r m hr _ _ WittCoordinateLift (Nat.cast_nonneg _) hd h_le_8367
  have int_109 := joint_weight_filtration_estimate p r s l m P WittCoordinateLift hr hl hp hP hE
  rw [← eval_vector_covector_operator p r m WittCoordinateLift, (vector_covector_operator p (padic_matrix_set_transform p) r m WittCoordinateLift).as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [show ∀ c : padic_matrix_set_transform p, monomial a c = c • monomial a 1 from fun c => by
    rw [smul_monomial, smul_eq_mul, mul_one], map_smul]
  refine Submodule.smul_mem _ _ (auxiliary_degree_estimate p r s l m k hr hl hk a ?_
    (mem_iff_support_weight_le.1 hsab a ha) (int_109 a ha))
  have := mem_iff_support_weight_le.1 hs a ha
  push_cast at this ⊢
  linarith

end ExplicitBounds_1.PolynomialDegree_4
