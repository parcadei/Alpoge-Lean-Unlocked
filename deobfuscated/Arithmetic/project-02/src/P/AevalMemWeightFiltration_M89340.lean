import P.DegreeBudgetBounds_M10239

open scoped BigOperators
noncomputable section
namespace w_arith.Flat.LieFactorIsomorphism.logarithmic_height_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

variable {p : ℕ} [Fact p.Prime] {ι : Type}

theorem aeval_mem_weight_filtration_1 {ω : ι → ℝ} {c : ℝ} {F : MvPolynomial (Fin 2) (padic_matrix_set_transform p)} {δ : ℕ} (hF : F.IsHomogeneous δ)
    {x y : NormalizedMomentBounds p 2 ι} (hx : x ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω c) (hy : y ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω c) :
    aeval ![x, y] F ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω (δ * c) :=
  constant_weight_filtration_bound ω c δ (homogeneous_eval_mem_pow hF hx hy)

theorem aeval_mem_weight_filtration_3 {σ : Type} {ω : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (x : σ → NormalizedMomentBounds p 2 ι)
    (hx : ∀ i, x i ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω c) (F : MvPolynomial σ (padic_matrix_set_transform p)) :
    aeval x F ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω (F.totalDegree * c) := by
  have h1 : (1 : NormalizedMomentBounds p 2 ι) ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω 0 := by
    rw [mem_iff_support_weight_le]; intro a ha
    rw [← C_1, C_apply] at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; simp [finrank_adjoin_le_card_of_galois_labels]
  have height_bound_prod : ∀ (d : σ →₀ ℕ) (s : Finset σ), ∏ i ∈ s, x i ^ d i ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω (∑ i ∈ s, (d i : ℝ) * c) := by
    classical
    intro d s
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert a s is_unit_of_invertible_change ih =>
      rw [Finset.prod_insert is_unit_of_invertible_change, Finset.sum_insert is_unit_of_invertible_change]
      exact mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 (hx a) _) ih
  have hsum : aeval x F = ∑ d ∈ F.support, aeval x (monomial d (F.coeff d)) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_weight_filtration_of_le_6 ?_ (height_bound_prod d d.support))
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ hc
  have := le_totalDegree hd
  exact_mod_cast (show ∑ i ∈ d.support, d i ≤ F.totalDegree from this)

theorem padic_polynomial_mem_weight_filtration (g : MvPolynomial ι ℤ) : padic_polynomial_hom p 2 g ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 g.totalDegree := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := aeval_mem_weight_filtration_3 (p := p) (ω := 1) zero_le_one
    (fun l : ι => (exists_universal_support_polynomial p (fun _ : ι => 2) (padic_matrix_set_transform p) l).coeff 0 ^ p ^ (2 - 1)) (fun l => by
      simp only [exists_universal_support_polynomial, WittVector.coeff_mk, Nat.ofNat_pos, dite_true, Nat.add_one_sub_one, pow_one]
      exact frobenius_pow_mem_weight_filtration _ p (le_of_eq (by simp only [exists_monic_division_degree_bound, Pi.one_apply, one_mul]; field_simp; ring)))
    (map (Int.castRingHom (padic_matrix_set_transform p)) g)
  refine mem_weight_filtration_of_le_6 ?_ h
  rw [mul_one]
  exact_mod_cast Finset.sup_mono (support_map_subset _ _)

variable {r : ℕ} (f : AdmissiblePolynomialFamily r)

def projective_point_field_condition (x : WittVector p (NormalizedMomentBounds p 2 (SevenIndexConstraint r))) : Prop :=
  x.coeff 0 ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (1 / p) ⊓ weight_filtration_1 p _ (padic_matrix_set_transform p) (fun l => (weighted_norm_mul_le r l : ℝ)) (1 / p) ∧
    x.coeff 1 ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 1 ⊓ weight_filtration_1 p _ (padic_matrix_set_transform p) (fun l => (weighted_norm_mul_le r l : ℝ)) 1

theorem projective_condition_variable_1 (l : SevenIndexConstraint r) (hl : weighted_norm_mul_le r l = 1) : projective_point_field_condition (p := p) (symbol p 2 (X l)) := by
  have hX : ∀ {ω : SevenIndexConstraint r → ℝ} {γ : ℝ} (v : RelationTerm fun _ : SevenIndexConstraint r => 2), ω v.1.1 * exists_monic_division_degree_bound p v ≤ γ →
      (X v : NormalizedMomentBounds p 2 (SevenIndexConstraint r)) ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω γ := fun v h => by
    simpa using frobenius_pow_mem_weight_filtration (p := p) v 1 (by simpa using h)
  rw [projective_point_field_condition, symbol_variable_constant_coeff, coeff_one_symbol_variable]
  refine ⟨⟨hX _ ?_, hX _ ?_⟩, ⟨hX _ ?_, hX _ ?_⟩⟩ <;> simp only [hl, Pi.one_apply, Nat.cast_one, one_mul] <;>
    first | exact le_of_eq (relation_weight_eq_inv_prime _ rfl) | exact le_of_eq (relation_degree_eq_one _ rfl)

theorem field_condition_mul (hs : polynomial_relation_condition_84) (hp : p ≠ 2) {x y : WittVector p (NormalizedMomentBounds p 2 (SevenIndexConstraint r))} (hx : projective_point_field_condition x)
    (hy : projective_point_field_condition y) : projective_point_field_condition (x + y) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc : ∀ ω : SevenIndexConstraint r → ℝ, x.coeff 0 ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω (1 / p) → y.coeff 0 ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω (1 / p) →
      aeval ![x.coeff 0, y.coeff 0] (compare_local_sections p) ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) ω 1 := fun ω h₁ h₂ => by
    have := aeval_mem_weight_filtration_1 (hs p hp).1 h₁ h₂
    rwa [mul_one_div_cancel hp0] at this
  refine ⟨?_, ?_⟩
  · rw [WittVector.add_coeff_zero]; exact add_mem hx.1 hy.1
  · rw [witt_constant_coeff_eval hs hp]
    exact add_mem (add_mem hx.2 hy.2) ⟨hc _ hx.1.1 hy.1.1, hc _ hx.1.2 hy.1.2⟩

theorem symbol_projective_point_condition (hs : polynomial_relation_condition_84) (hp : p ≠ 2) (g : MvPolynomial (SevenIndexConstraint r) ℤ)
    (hg : g = f.exists_level_three_translate ∨ g = f.snd) : projective_point_field_condition (symbol p 2 g) := by
  have ha := projective_condition_variable_1 (p := p) (Sum.inl 0 : SevenIndexConstraint r) rfl
  have hb := projective_condition_variable_1 (p := p) (Sum.inl 1 : SevenIndexConstraint r) rfl
  have hab : projective_point_field_condition (p := p) (symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (SevenIndexConstraint r) ℤ)) := by
    rw [show symbol p 2 (X (Sum.inl 0) + X (Sum.inl 1) : MvPolynomial (SevenIndexConstraint r) ℤ) =
      symbol p 2 (X (Sum.inl 0)) + symbol p 2 (X (Sum.inl 1)) from eval₂_add _ _]
    exact field_condition_mul hs hp ha hb
  rcases hg with rfl | rfl
  · simp only [AdmissiblePolynomialFamily.exists_level_three_translate]
    generalize f.valuation_comparison_of_linear_forms = i
    fin_cases i
    · exact ha
    · exact hb
    · exact hab
  · simp only [AdmissiblePolynomialFamily.snd]
    generalize f.valuation_comparison_of_linear_forms = i
    fin_cases i
    · exact hb
    · exact ha
    · exact ha

theorem padic_matrix_transform_property (hs : polynomial_relation_condition_84) (hp : p ≠ 2) {B A : MvPolynomial (Fin 2) (padic_matrix_set_transform p)} (hh : monodromy_valuation_condition_1 B A) :
    hypersurface_of_finite_trdeg B A (symbol p 2 f.exists_level_three_translate) (symbol p 2 f.snd) ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 3 := by
  obtain ⟨δ, hB, hA, -, h2⟩ := hh
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hx := symbol_projective_point_condition f hs hp _ (Or.inl rfl)
  have hy := symbol_projective_point_condition f hs hp _ (Or.inr rfl)
  have hpp : (p : ℝ) * (1 / p) = 1 := by field_simp
  have hδ : (δ : ℝ) * (1 / p) ≤ 1 := by
    rw [mul_one_div, div_le_one hp0]; exact_mod_cast (by omega : δ ≤ p)
  have hW : linear_independence_of_constants_field (symbol p 2 f.exists_level_three_translate) (symbol p 2 f.snd) ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 2 :=
    sub_mem (mem_weight_filtration_of_le_6 (by rw [hpp]; norm_num) (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hx.1.1 p) hy.2.1))
      (mem_weight_filtration_of_le_6 (by rw [hpp]; norm_num) (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hy.1.1 p) hx.2.1))
  rw [hypersurface_of_finite_trdeg]
  refine add_mem (mem_weight_filtration_of_le_6 ?_ (mul_mem_weight_filtration_add_2 (aeval_mem_weight_filtration_1 hB hx.1.1 hy.1.1) hW))
    (mem_weight_filtration_of_le_6 ?_ (mul_mem_weight_filtration_add_2 (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hx.1.1 p) (pow_mem_weight_filtration_4 hy.1.1 p)) (aeval_mem_weight_filtration_1 hA hx.1.1 hy.1.1)))
  · linarith
  · rw [hpp]; linarith

theorem translated_symbol_mem_weight_filtration (hs : polynomial_relation_condition_84) (hp : p ≠ 2) {B A : MvPolynomial (Fin 2) (padic_matrix_set_transform p)} (hh : monodromy_valuation_condition_1 B A) :
    padic_polynomial_hom p 2 f.lead * hypersurface_of_finite_trdeg B A (symbol p 2 f.exists_level_three_translate) (symbol p 2 f.snd) ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (iterated_square_bound r) := by
  have hX : ∀ l : SevenIndexConstraint r, (X l : MvPolynomial (SevenIndexConstraint r) ℤ).totalDegree ≤ 1 := fun l => (totalDegree_X l).le
  have hfst : f.exists_level_three_translate.totalDegree ≤ 1 := by
    simp only [AdmissiblePolynomialFamily.exists_level_three_translate]; generalize f.valuation_comparison_of_linear_forms = i
    fin_cases i
    · exact hX _
    · exact hX _
    · exact (totalDegree_add _ _).trans (max_le (hX _) (hX _))
  have hsnd : f.snd.totalDegree ≤ 1 := by
    simp only [AdmissiblePolynomialFamily.snd]; generalize f.valuation_comparison_of_linear_forms = i
    fin_cases i <;> exact hX _
  have hunit : f.exists_adjoin_coeffs_of_valuation_cover.totalDegree ≤ 1 := by
    simp only [AdmissiblePolynomialFamily.exists_adjoin_coeffs_of_valuation_cover]; split_ifs
    · exact hX _
    · simp
  have htop : f.top.totalDegree ≤ 2 := by
    simp only [AdmissiblePolynomialFamily.top]; split_ifs
    · refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;> refine (totalDegree_mul _ _).trans ?_
      · have := hX (Sum.inr (f, 3)); simp only [AdmissiblePolynomialFamily.thr_101]; omega
      · have := hX (Sum.inr (f, 4)); simp only [AdmissiblePolynomialFamily.thr_101]; omega
    · omega
  have hlead : f.lead.totalDegree ≤ 3 * f.e := by
    have h2 : (f.thr_101 2).totalDegree ≤ 1 := hX _
    refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_pow _ _) (totalDegree_pow _ _)))
      (totalDegree_pow _ _)).trans ?_
    have := Nat.mul_le_mul_left 2 hunit
    have := Nat.mul_le_mul_left f.e h2
    have := Nat.mul_le_mul_left (f.e - 1) htop
    have : 1 ≤ f.e := by rcases f with x | x <;> simp [AdmissiblePolynomialFamily.e]
    zify [this] at *
    nlinarith
  have he : f.e ≤ r ^ 2 + 1 := by
    rcases f with x | x
    · simp only [AdmissiblePolynomialFamily.e, Sum.elim_inl]; have := x.2.2.1.isLt; omega
    · simp [AdmissiblePolynomialFamily.e]
  have exists_square_parameter_configuration : 3 * f.e + 3 ≤ iterated_square_bound r := by
    have h3 : 3 * (r ^ 2 + 1) + 3 ≤ 8 * (r + 1) ^ 3 := by
      ring_nf; nlinarith [Nat.zero_le (r ^ 3), Nat.zero_le r, Nat.zero_le (r ^ 2)]
    simp only [iterated_square_bound]; omega
  refine mem_weight_filtration_of_le_6 ?_ (mul_mem_weight_filtration_add_2 (padic_polynomial_mem_weight_filtration f.lead) (padic_matrix_transform_property f hs hp hh))
  have : (f.lead.totalDegree : ℝ) + 3 ≤ iterated_square_bound r := by exact_mod_cast (by omega : f.lead.totalDegree + 3 ≤ iterated_square_bound r)
  exact this

end w_arith.Flat.LieFactorIsomorphism.logarithmic_height_condition

namespace w_arith.Flat.LieFactorIsomorphism

theorem fixed_degree_log_reduction_1 : fixed_degree_log_reduction := by
  intro hs p _ r f 𝒲 o G B A hp he hh hg
  exact ⟨logarithmic_height_condition.padic_matrix_transform_property f hs hp hh, logarithmic_height_condition.translated_symbol_mem_weight_filtration f hs hp hh,
    MvPolynomialHom.symbol_combination_mem f hs hp he hh hg⟩

end w_arith.Flat.LieFactorIsomorphism
