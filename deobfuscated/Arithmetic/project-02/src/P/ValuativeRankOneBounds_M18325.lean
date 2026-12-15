import P.BoundedPolynomialPresentation_M34677
import P.CoeffOneMul_M73302

noncomputable section
namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)

section Clear
variable {R : Type} [CommRing R]

private def clear (n : ℕ) (d : R) : Polynomial R →ₗ[R] R where
  toFun f := Polynomial.eval d (Polynomial.reflect n f)
  map_add' f g := by rw [Polynomial.reflect_add, Polynomial.eval_add]
  map_smul' a f := by
    rw [Polynomial.smul_eq_C_mul, Polynomial.reflect_C_mul, Polynomial.eval_mul, Polynomial.eval_C]
    rfl

private theorem clear_const_mul (n : ℕ) (d a : R) (f : Polynomial R) :
    clear n d (Polynomial.C a * f) = a * clear n d f := by
  rw [← Polynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

private theorem clear_mul_linear_eq_zero [IsDomain R] {n : ℕ} {d : R} (hd : d ≠ 0) (h : Polynomial R)
    (hn : (h * (Polynomial.X * Polynomial.C d - 1)).natDegree ≤ n) :
    clear n d (h * (Polynomial.X * Polynomial.C d - 1)) = 0 := by
  rcases eq_or_ne h 0 with rfl | h0
  · simp
  have e : (Polynomial.X * Polynomial.C d - 1 : Polynomial R) =
      Polynomial.C d * Polynomial.X ^ 1 + Polynomial.C (-1) * Polynomial.X ^ 0 := by
    simp only [map_neg, map_one]
    ring
  have h1 : (Polynomial.X * Polynomial.C d - 1 : Polynomial R).natDegree = 1 := by
    rw [e, pow_one, pow_zero, mul_one]
    exact Polynomial.natDegree_linear hd
  have eva_108 : (Polynomial.X * Polynomial.C d - 1 : Polynomial R) ≠ 0 := fun h2 => by
    rw [h2, Polynomial.natDegree_zero] at h1
    exact zero_ne_one h1
  rw [Polynomial.natDegree_mul h0 eva_108, h1] at hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  change Polynomial.eval d (Polynomial.reflect (m + 1) _) = 0
  rw [Polynomial.reflect_mul _ _ (by omega : h.natDegree ≤ m) h1.le, Polynomial.eval_mul, e, Polynomial.reflect_add,
    Polynomial.reflect_C_mul_X_pow, Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le le_rfl,
    Polynomial.revAt_le zero_le_one]
  simp

private theorem finite_prefix_permutation_of_conjugate (p : ℕ) [Fact p.Prime] (g a : R) :
    eval₂Hom (Int.castRingHom R) ![g, g * a] (D.bivariate_integer_polynomial p) =
      g ^ p * eval₂Hom (Int.castRingHom R) ![1, a] (D.bivariate_integer_polynomial p) := by
  have key : ∀ u v : MvPolynomial (Fin 2) ℤ,
      (p : MvPolynomial (Fin 2) ℤ) * eval₂Hom (Int.castRingHom _) ![u, v] (D.bivariate_integer_polynomial p) =
        u ^ p + v ^ p - (u + v) ^ p := fun u v => by
    simpa using congrArg (eval₂Hom (Int.castRingHom (MvPolynomial (Fin 2) ℤ)) ![u, v]) (D.frobenius_binomial_difference p)
  have h : eval₂Hom (Int.castRingHom (MvPolynomial (Fin 2) ℤ)) ![X 0, X 0 * X 1] (D.bivariate_integer_polynomial p) =
      X 0 ^ p * eval₂Hom (Int.castRingHom _) ![1, X 1] (D.bivariate_integer_polynomial p) := by
    refine mul_left_cancel₀ (D.prime_cast_polynomial_ne_zero p _) ?_
    rw [key, mul_left_comm, key, ← mul_one_add, mul_pow, mul_pow]
    ring
  have h' := congrArg (eval₂Hom (Int.castRingHom R) ![g, a]) h
  rw [map_mul, D.hom_commutes_with_binary_evaluation, D.hom_commutes_with_binary_evaluation] at h'
  simpa using h'
end Clear

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {α : Type} {dep : α → ℕ} {ω : α → ℝ} {γ γ' : ℝ}

private theorem mem_weight_filtration_of_le_5 (h : γ ≤ γ') : weight_filtration_1 p dep K ω γ ≤ weight_filtration_1 p dep K ω γ' :=
  fun _ hQ => mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 hQ a ha).trans h

private theorem weight_filtration_mul_le_add_index : weight_filtration_1 p dep K ω γ * weight_filtration_1 p dep K ω γ' ≤ weight_filtration_1 p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ h _ h' => mul_mem_weight_filtration_add_2 h h'

private theorem one_mem_weight_filtration_zero_1 : (1 : Pol_101 K dep) ∈ weight_filtration_1 p dep K ω 0 := by
  simpa using pow_mem_weight_filtration_4 (Q := 0) (Submodule.zero_mem (weight_filtration_1 p dep K ω 0)) 0

omit [Fact p.Prime] in
private theorem weight_single_relation (ω : α → ℝ) (v : RelationTerm dep) : finrank_adjoin_le_card_of_galois_labels p ω (Finsupp.single v 1) = ω v.1.1 * exists_monic_division_degree_bound p v := by
  simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single]

private theorem variable_mem_weighted_subspace (v : RelationTerm dep) : (X v : Pol_101 K dep) ∈ weighted_polynomial_subspace p dep K 1 (exists_monic_division_degree_bound p v) :=
  mem_weighted_polynomial_subspace_iff.2 fun a ha => by
    unfold X at ha
    rw [Finset.mem_singleton.1 (support_monomial_subset ha), weight_single_relation, Pi.one_apply, one_mul]
end Degrees

namespace BoundedPolynomialPresentation
variable {ι κ : Type} [Fintype ι] [Fintype κ] {c p : ℕ} [Fact p.Prime] (S : BoundedPolynomialPresentation ι κ c p) (K : Type) [Field K]

private def analytic_coordinate_submodule_2 : Submodule K (AnalyticCoordinateData K 2 ι) :=
  Submodule.span K (Set.range fun i => (aeval_witt_coordinates p K (S.ρ i)).coeff 0)

private def ValuativeRankOneBounds (F : Polynomial (Polynomial (AnalyticCoordinateData K 2 ι))) (m : Mat_100 fun _ : ι ⊕ Option κ => 2) : Prop :=
  F = 0 ∨ ∃ (e i : ℕ) (q : AnalyticCoordinateData K 2 ι) (w : ℝ),
    F = Polynomial.C (Polynomial.C q * Polynomial.X ^ i) * Polynomial.X ^ e ∧
    q ∈ S.analytic_coordinate_submodule_2 K ^ e * weight_filtration_1 p _ K 1 w ∧
    finrank_adjoin_le_card_of_galois_labels p (Sum.elim (1 : ι → ℝ) fun o : Option κ => o.elim 0 fun _ => -(2 * 0 + c * 1)) m = w - c * e / p ∧
    finrank_adjoin_le_card_of_galois_labels p (Sum.elim (0 : ι → ℝ) fun o : Option κ => o.elim 1 fun _ => -(2 * 1 + c * 0)) m = (i - 2 * e) / p

private theorem valuative_rank_one_bounds_one_zero : S.ValuativeRankOneBounds K 1 0 :=
  Or.inr ⟨0, 0, 1, 0, by simp, by rw [pow_zero, one_mul]; exact one_mem_weight_filtration_zero_1, by simp [finrank_adjoin_le_card_of_galois_labels], by simp [finrank_adjoin_le_card_of_galois_labels]⟩

private theorem ValuativeRankOneBounds.mul {F F' m m'} (h : S.ValuativeRankOneBounds K F m) (h' : S.ValuativeRankOneBounds K F' m') : S.ValuativeRankOneBounds K (F * F') (m + m') := by
  rcases h with rfl | ⟨e, i, q, w, rfl, hq, h1, h2⟩
  · exact Or.inl (zero_mul _)
  rcases h' with rfl | ⟨e', i', q', w', rfl, hq', h_loc_21736, h2'⟩
  · exact Or.inl (mul_zero _)
  refine Or.inr ⟨e + e', i + i', q * q', w + w', ?_, ?_, ?_, ?_⟩
  · simp only [pow_add, map_mul]
    ring
  · have := Submodule.mul_mem_mul hq hq'
    rw [mul_mul_mul_comm, ← pow_add] at this
    exact mul_le_mul' le_rfl weight_filtration_mul_le_add_index this
  · rw [support_partial_degree_add, h1, h_loc_21736]
    push_cast
    ring
  · rw [support_partial_degree_add, h2, h2']
    push_cast
    ring

private theorem witt_eval_variable_bound (v : RelationTerm fun _ : ι ⊕ Option κ => 2) :
    S.ValuativeRankOneBounds K (ev K _ (S.iterated_polynomial_witt_lift K) (X v)) (Finsupp.single v 1) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hj : v.1.2 < 2 := v.2
  rw [ev, aeval_X]
  rcases hl : v.1.1 with l | _ | b
  · refine Or.inr ⟨0, 0, X ⟨(l, v.1.2), hj⟩, exists_monic_division_degree_bound p v, ?_, ?_, ?_, ?_⟩
    · simp [iterated_polynomial_witt_lift, exists_universal_support_polynomial, WittVector.map_coeff, Nat.le_of_lt_succ hj]
    · rw [pow_zero, one_mul]
      exact mem_iff_support_weight_le.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 (variable_mem_weighted_subspace (dep := fun _ : ι => 2) ⟨(l, v.1.2), hj⟩) a ha).le
    · simp [weight_single_relation, hl]
    · simp [weight_single_relation, hl]
  · rcases hj' : v.1.2 with _ | _ | j
    · refine Or.inr ⟨0, 1, 1, 0, ?_, by rw [pow_zero, one_mul]; exact one_mem_weight_filtration_zero_1, ?_, ?_⟩
      · simp [iterated_polynomial_witt_lift, WittVector.teichmuller_coeff_zero]
      · simp [weight_single_relation, hl]
      · simp only [weight_single_relation, exists_monic_division_degree_bound, hl, hj']
        field_simp
        simp
    · refine Or.inl ?_
      simp only [iterated_polynomial_witt_lift]
      exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)
    · omega
  · rcases hj' : v.1.2 with _ | _ | j
    · refine Or.inr ⟨1, 0, (aeval_witt_coordinates p K (S.ρ b)).coeff 0, 0, ?_, ?_, ?_, ?_⟩
      · simp only [iterated_polynomial_witt_lift, WittVector.teichmuller_coeff_zero, pow_zero, pow_one, mul_one]
        ring
      · rw [pow_one, ← mul_one ((aeval_witt_coordinates p K (S.ρ b)).coeff 0)]
        exact Submodule.mul_mem_mul (Submodule.subset_span ⟨b, rfl⟩) one_mem_weight_filtration_zero_1
      · simp only [weight_single_relation, exists_monic_division_degree_bound, hl, hj', Sum.elim_inr, Option.elim_some]
        push_cast
        field_simp
        ring
      · simp only [weight_single_relation, exists_monic_division_degree_bound, hl, hj', Sum.elim_inr, Option.elim_some]
        push_cast
        field_simp
        ring
    · refine Or.inl ?_
      simp only [iterated_polynomial_witt_lift]
      exact WittVector.teichmuller_coeff_pos _ _ _ (by omega)
    · omega

private theorem witt_eval_monomial_bound (m : Mat_100 fun _ : ι ⊕ Option κ => 2) :
    S.ValuativeRankOneBounds K (ev K _ (S.iterated_polynomial_witt_lift K) (monomial m 1)) m := by
  induction m using Finsupp.induction_linear with
  | zero => simpa using valuative_rank_one_bounds_one_zero S K
  | add f g hf hg =>
    rw [← mul_one (1 : K), ← monomial_mul_monomial, map_mul]
    exact hf.mul S K hg
  | single v k =>
    rw [← X_pow_eq_monomial, map_pow]
    induction k with
    | zero => simpa using valuative_rank_one_bounds_one_zero S K
    | succ k ih =>
      rw [pow_succ, Finsupp.single_add]
      exact ih.mul S K (witt_eval_variable_bound S K v)

private theorem fourier_coeff_translate [CharP K p] (facts : polynomial_section_condition) (weight : shift_preserves_weight_filtration) {b : ℝ} {A : AnalyticCoordinateData K 2 ι}
    (hA : A ∈ weight_filtration_1 p _ K 1 b) {j : ℕ} (hj : j < p) :
    ((ev K _ (S.iterated_polynomial_witt_lift K) (S.shift K A)).coeff j).natDegree ≤ 2 * p ∧
      clear (2 * p) ((aeval_witt_coordinates p K S.Δ).coeff 0) ((ev K _ (S.iterated_polynomial_witt_lift K) (S.shift K A)).coeff j) ∈
        S.analytic_coordinate_submodule_2 K ^ j * weight_filtration_1 p _ K 1 (b + 3 * c) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hΔ := ((facts p K ι S.Δ).1 c 1 1 S.total_degree_le_2 zero_le_one fun _ => le_rfl).1
  have h₁ := weight ι κ c p S K 1 1 0 b zero_le_one le_rfl (fun _ => ⟨zero_le_one, le_rfl⟩) A hA
  have h₂ := weight ι κ c p S K 0 0 1 0 le_rfl zero_le_one (fun _ => ⟨le_rfl, le_rfl⟩) A
    (mem_iff_support_weight_le.2 fun a _ => by simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply])
  rw [← support_sum_monomial_coeff (S.shift K A), map_sum]
  refine Finset.sum_induction _ (fun F : Polynomial (Polynomial (AnalyticCoordinateData K 2 ι)) => (F.coeff j).natDegree ≤ 2 * p ∧
    clear (2 * p) ((aeval_witt_coordinates p K S.Δ).coeff 0) (F.coeff j) ∈ S.analytic_coordinate_submodule_2 K ^ j * weight_filtration_1 p _ K 1 (b + 3 * c))
    (fun F F' h h' => ?_) (by simp) fun m hm => ?_
  · rw [Polynomial.coeff_add, map_add]
    exact ⟨(Polynomial.natDegree_add_le _ _).trans (max_le h.1 h'.1), add_mem h.2 h'.2⟩
  have hm₁ := mem_iff_support_weight_le.1 h₁ m hm
  have hm₂ := mem_iff_support_weight_le.1 h₂ m hm
  have h_monic_17 : monomial m ((S.shift K A).coeff m) = (S.shift K A).coeff m • monomial m 1 := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [h_monic_17, map_smul, Polynomial.coeff_smul, LinearMap.map_smul_of_tower]
  refine ⟨(Polynomial.natDegree_smul_le _ _).trans ?_, Submodule.smul_mem _ _ ?_⟩ <;>
    rcases witt_eval_monomial_bound S K m with h | ⟨e, i, q, w, h, hq, h1, h2⟩ <;> rw [h]
  · simp
  · rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h_le_7686
    · rw [h2, div_nonpos_iff] at hm₂
      have : (i : ℝ) ≤ 2 * e := by rcases hm₂ with h3 | h3 <;> linarith [h3.1, h3.2]
      have hi : i ≤ 2 * e := by exact_mod_cast this
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · simp
  · simp
  · rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h_le_7686
    · subst h_le_7686
      rw [h2, div_nonpos_iff] at hm₂
      have : (i : ℝ) ≤ 2 * j := by rcases hm₂ with h3 | h3 <;> linarith [h3.1, h3.2]
      have hi : i ≤ 2 * j := by exact_mod_cast this
      change Polynomial.eval _ (Polynomial.reflect _ _) ∈ _
      rw [Polynomial.reflect_C_mul_X_pow, Polynomial.revAt_le (by omega), Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      have h4 := Submodule.mul_mem_mul hq (pow_mem_weight_filtration_4 hΔ (2 * p - i))
      rw [mul_assoc] at h4
      refine mul_le_mul' le_rfl (weight_filtration_mul_le_add_index.trans (mem_weight_filtration_of_le_5 ?_)) h4
      have h5 : ((2 * p - i : ℕ) : ℝ) ≤ 2 * p := by exact_mod_cast Nat.sub_le _ _
      have abv_100 : ((2 * p - i : ℕ) : ℝ) * (c * 1 / p) ≤ 2 * c :=
        calc ((2 * p - i : ℕ) : ℝ) * (c * 1 / p) ≤ 2 * p * (c * 1 / p) := by gcongr
          _ = 2 * c := by field_simp
      have h7 : (c : ℝ) * j / p ≤ c := by
        rw [div_le_iff₀ hp]
        gcongr
      have h_loc_9582 : w - c * j / p ≤ b := h1 ▸ hm₁
      exact (add_le_add (sub_le_iff_le_add.1 h_loc_9582) abv_100).trans (by linarith only [h7])
    · simp

private theorem pow_le_map_weighted_subspace (e : ℕ) : S.analytic_coordinate_submodule_2 K ^ e ≤ (weighted_polynomial_subspace p (fun _ : κ => 2) K 1 (e / p)).map
    (ev K (fun _ : κ => 2) fun i => aeval_witt_coordinates p K (S.ρ i)).toLinearMap := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction e with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    have h1 := pow_mem_weighted_polynomial_subspace (Q := 0) (Submodule.zero_mem (weighted_polynomial_subspace p (fun _ : κ => 2) K 1 (p : ℝ)⁻¹)) 0
    rw [pow_zero, ← div_eq_mul_inv] at h1
    exact ⟨1, h1, map_one (ev K (fun _ : κ => 2) fun i => aeval_witt_coordinates p K (S.ρ i))⟩
  | succ e ih =>
    have h1 : S.analytic_coordinate_submodule_2 K ≤ (weighted_polynomial_subspace p (fun _ : κ => 2) K 1 (1 / p)).map
        (ev K (fun _ : κ => 2) fun i => aeval_witt_coordinates p K (S.ρ i)).toLinearMap := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      have h2 := variable_mem_weighted_subspace (p := p) (K := K) (dep := fun _ : κ => 2) ⟨(i, 0), Nat.two_pos⟩
      have h3 : exists_monic_division_degree_bound (dep := fun _ : κ => 2) p ⟨(i, 0), Nat.two_pos⟩ = 1 / p := by
        change (p : ℝ) ^ 1 / (p : ℝ) ^ 2 = 1 / p
        field_simp
      rw [h3] at h2
      exact ⟨_, h2, aeval_X _ _⟩
    rw [pow_succ]
    refine Submodule.mul_le.2 fun x hx y hy => ?_
    obtain ⟨x', hx', rfl⟩ := ih hx
    obtain ⟨y', hy', rfl⟩ := h1 hy
    have h4 := mul_mem_filtration_add hx' hy'
    rw [← add_div, ← Nat.cast_succ] at h4
    exact ⟨x' * y', h4, map_mul (ev K (fun _ : κ => 2) fun i => aeval_witt_coordinates p K (S.ρ i)) _ _⟩

private theorem witt_lift_rename_inl (f : MvPolynomial ι ℤ) : aeval (S.iterated_polynomial_witt_lift K) (rename Sum.inl f) =
    WittVector.map (Polynomial.C.comp Polynomial.C) (aeval_witt_coordinates p K f) := by
  unfold aeval_witt_coordinates
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f l hf =>
    simp only [map_mul, hf, rename_X, aeval_X]
    rfl

variable [CharP K p] (facts : polynomial_section_condition)
include facts

private theorem eval_witt_lift_variable (i : κ) : ev K _ (S.iterated_polynomial_witt_lift K)
    ((aeval_witt_coordinates (ι := ι ⊕ Option κ) p K (X (.inr (some i)))).coeff 0) =
      Polynomial.X * Polynomial.C (Polynomial.C ((aeval_witt_coordinates p K (S.ρ i)).coeff 0)) := by
  rw [(facts p K _ _).2.2 _ _ 0 Nat.two_pos, aeval_X]
  simp only [iterated_polynomial_witt_lift, WittVector.teichmuller_coeff_zero]

private theorem eval_witt_lift_coeff (f : MvPolynomial ι ℤ) {j : ℕ} (hj : j < 2) : ev K _ (S.iterated_polynomial_witt_lift K)
    ((aeval_witt_coordinates (ι := ι ⊕ Option κ) p K (rename .inl f)).coeff j) =
      Polynomial.C (Polynomial.C ((aeval_witt_coordinates p K f).coeff j)) := by
  rw [(facts p K _ _).2.2 _ _ j hj, witt_lift_rename_inl, WittVector.map_coeff, RingHom.comp_apply]

private theorem exists_eval_ideal_decomposition {H : AnalyticCoordinateData K 2 (ι ⊕ Option κ)} (hH : H ∈ S.analytic_coordinate_ideal K) :
    ∃ a b, ev K _ (S.iterated_polynomial_witt_lift K) H = a * Polynomial.X ^ p +
      b * Polynomial.C (Polynomial.X * Polynomial.C ((aeval_witt_coordinates p K S.Δ).coeff 0) - 1) := by
  have wed_100 : ev K _ (S.iterated_polynomial_witt_lift K)
      ((aeval_witt_coordinates (ι := ι ⊕ Option κ) p K (X (.inr none) * rename .inl S.Δ - 1)).coeff 0) =
        Polynomial.C (Polynomial.X * Polynomial.C ((aeval_witt_coordinates p K S.Δ).coeff 0) - 1) := by
    rw [(facts p K _ _).2.2 _ _ 0 Nat.two_pos, map_sub, map_mul, map_one, aeval_X, witt_lift_rename_inl,
      ← WittVector.constantCoeff_apply, map_sub, map_mul, map_one]
    simp only [iterated_polynomial_witt_lift, WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero, WittVector.map_coeff,
      RingHom.comp_apply, Polynomial.C_sub, Polynomial.C_mul, Polynomial.C_1]
  have hle : Ideal.map (ev K (fun _ : ι ⊕ Option κ => 2) (S.iterated_polynomial_witt_lift K)).toRingHom (S.analytic_coordinate_ideal K) ≤
      Ideal.span {Polynomial.X ^ p} ⊔
        Ideal.span {Polynomial.C (Polynomial.X * Polynomial.C ((aeval_witt_coordinates p K S.Δ).coeff 0) - 1)} := by
    rw [analytic_coordinate_ideal, Ideal.map_sup, Ideal.map_pow, Ideal.map_span, Ideal.map_span, ← Ideal.span_singleton_pow]
    refine sup_le_sup (Ideal.pow_right_mono (Ideal.span_le.2 ?_) p) (Ideal.span_le.2 ?_)
    · rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
      have h1 := Ideal.mul_mem_right (Polynomial.C (Polynomial.C ((aeval_witt_coordinates p K (S.ρ i)).coeff 0))) _
        (Ideal.mem_span_singleton_self Polynomial.X)
      rw [← eval_witt_lift_variable S K facts i] at h1
      exact h1
    · rintro _ ⟨_, rfl, rfl⟩
      exact Ideal.subset_span wed_100
  obtain ⟨u, hu, v, hv', h⟩ := Submodule.mem_sup.1 (hle (Ideal.mem_map_of_mem _ hH))
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hu
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hv'
  exact ⟨a, b, h.symm⟩

private theorem witt_shift_congruence (weight : shift_preserves_weight_filtration) (h₀ : (aeval_witt_coordinates p K S.Δ).coeff 0 ≠ 0) {b b' : ℝ}
    {G B : AnalyticCoordinateData K 2 ι} (hG : G ∈ weight_filtration_1 p _ K 1 b') (hB : B ∈ weight_filtration_1 p _ K 1 b) {g : AnalyticCoordinateData K 2 (ι ⊕ Option κ)}
    (hg : S.shift K G - g ∈ S.analytic_coordinate_ideal K) {γ : Polynomial (AnalyticCoordinateData K 2 ι)}
    (hγ : ev K _ (S.iterated_polynomial_witt_lift K) g = γ.map Polynomial.C) :
    S.exists_uniform_growth_exponent K (G * B) = ∑ j ∈ Finset.range p, clear (2 * p) ((aeval_witt_coordinates p K S.Δ).coeff 0)
      ((γ.map Polynomial.C * ev K _ (S.iterated_polynomial_witt_lift K) (S.shift K B)).coeff j) := by
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  obtain ⟨a, a', h⟩ := exists_eval_ideal_decomposition S K facts (Ideal.mul_mem_right (S.shift K B) _ hg)
  rw [sub_mul, ← map_mul (S.shift K), map_sub, map_mul _ g, hγ] at h
  have hc := congrArg (fun F => Polynomial.coeff F j) h
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_mul_X_pow', if_neg (not_le.2 hj'),
    Polynomial.coeff_mul_C, zero_add] at hc
  have h1 := (fourier_coeff_translate S K facts weight (mul_mem_weight_filtration_add_2 hG hB) hj').1
  have h2 : ((γ.map Polynomial.C * ev K _ (S.iterated_polynomial_witt_lift K) (S.shift K B)).coeff j).natDegree ≤ 2 * p := by
    rw [Polynomial.coeff_mul]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun x hx => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rw [Polynomial.coeff_map]
    exact (Polynomial.natDegree_C_mul_le _ _).trans (fourier_coeff_translate S K facts weight hB (by omega)).1
  have h3 := clear_mul_linear_eq_zero (n := 2 * p) h₀ (a'.coeff j)
    (by rw [← hc]; exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2))
  rw [← hc, map_sub] at h3
  exact sub_eq_zero.1 h3

private theorem pow_le_weight_filtration_2 (j : ℕ) : S.analytic_coordinate_submodule_2 K ^ j ≤ weight_filtration_1 p _ K 1 (j * (c * 1 / p)) := by
  induction j with
  | zero =>
    rw [pow_zero, Submodule.one_le, Nat.cast_zero, zero_mul]
    exact one_mem_weight_filtration_zero_1
  | succ j ih =>
    have h1 : S.analytic_coordinate_submodule_2 K ≤ weight_filtration_1 p _ K 1 (c * 1 / p) := Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      exact ((facts p K ι (S.ρ i)).1 c 1 1 (S.total_degree_le_1 i) zero_le_one fun _ => le_rfl).1)
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact (mul_le_mul' ih h1).trans weight_filtration_mul_le_add_index
end BoundedPolynomialPresentation

private theorem sum_coeff_sub_x_mul {R : Type} [CommRing R] (F : Polynomial R) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (F - Polynomial.X * F).coeff j = F.coeff n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Polynomial.coeff_sub, Polynomial.coeff_X_mul]
    ring

open BoundedPolynomialPresentation in
theorem weighted_polynomial_condition_9 : polynomial_lifting_condition_9 := by
  intro facts weight relations prime_measure_data_1 _ ι κ _ _ c p _ S K _ _ _ h₀ b A hA
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 hp1
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have h_loc_13536 : ∀ {w : ℝ}, w = 1 → (weighted_polynomial_subspace p (fun _ : κ => 2) K 1 w).map
      (ev K (fun _ : κ => 2) fun i => aeval_witt_coordinates p K (S.ρ i)).toLinearMap ≤
        associated_submodule_2 p K 2 (b + (9 * c + 2)) fun i => aeval_witt_coordinates p K (S.ρ i) := by
    rintro _ rfl
    refine Submodule.map_mono fun Q hQ => ⟨mem_filtration_iff_support.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 hQ a ha).ge,
      mem_iff_support_weight_le.2 fun a ha => (mem_weighted_polynomial_subspace_iff.1 hQ a ha).le.trans ?_⟩
    push_cast
    linarith
  have int_109 := (pow_le_map_weighted_subspace S K p).trans (h_loc_13536 (div_self hp.ne'))
  let 𝒯 := (prime_measure_data_1 ι κ c p S K).1.mk' _
  change A ∈ (analytic_coordinate_submodule p K S.ρ (b + (9 * c + 2))).comap 𝒯
  refine (?_ : bounded_coordinate_submodule p K S.ρ b ≤ _) hA
  rw [bounded_coordinate_submodule, ← Submodule.span_eq (weight_filtration_1 p _ K 1 b), Submodule.span_mul_span, Submodule.span_le]
  rintro _ ⟨_, ⟨i, j, hj, rfl⟩, B, hB, rfl⟩
  change S.exists_uniform_growth_exponent K (_ * B) ∈ analytic_coordinate_submodule p K S.ρ (b + (9 * c + 2))
  have hG := (facts p K ι (S.ρ i)).1 c 1 1 (S.total_degree_le_1 i) zero_le_one fun _ => le_rfl
  have h0 : (aeval_witt_coordinates p K (S.ρ i)).coeff 0 ∈ S.analytic_coordinate_submodule_2 K := Submodule.subset_span ⟨i, rfl⟩
  have hrel := relations ι κ c p S K i j hj
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · rw [witt_shift_congruence S K facts weight h₀ hG.1 hB hrel
      (γ := Polynomial.C ((aeval_witt_coordinates p K (S.ρ i)).coeff 0) * (1 - Polynomial.X)) (by
        rw [WittVector.add_coeff_zero, WittVector.teichmuller_coeff_zero, map_add, map_neg, eval_witt_lift_variable S K facts,
          eval_witt_lift_coeff S K facts _ hj]
        simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_one, Polynomial.map_X]
        ring)]
    have valuation_sub_le_of_successive_bounds := sum_coeff_sub_x_mul (ev K _ (S.iterated_polynomial_witt_lift K) (S.shift K B)) (p - 1)
    rw [Nat.sub_add_cancel hp1] at valuation_sub_le_of_successive_bounds
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_C, Polynomial.map_one, Polynomial.map_X,
      mul_assoc, sub_mul, one_mul, Polynomial.coeff_C_mul, clear_const_mul]
    rw [← Finset.mul_sum, ← map_sum (clear _ _), valuation_sub_le_of_successive_bounds]
    have h1 := Submodule.mul_mem_mul h0 (fourier_coeff_translate S K facts weight hB (Nat.sub_lt hp1 one_pos)).2
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp1] at h1
    refine mul_le_mul' int_109 (mem_weight_filtration_of_le_5 ?_) h1
    push_cast
    linarith
  · have h1 : (aeval_witt_coordinates p K (S.ρ i)).coeff 1 ∈
        associated_submodule_2 p K 2 (b + (9 * c + 2)) fun i => aeval_witt_coordinates p K (S.ρ i) :=
      h_loc_13536 (w := exists_monic_division_degree_bound (dep := fun _ : κ => 2) p ⟨(i, 1), hj⟩) (div_self (pow_pos hp 2).ne')
        ⟨X ⟨(i, 1), hj⟩, variable_mem_weighted_subspace _, aeval_X _ _⟩
    rw [witt_shift_congruence S K facts weight h₀ hG.2 hB hrel
      (γ := Polynomial.C ((aeval_witt_coordinates p K (S.ρ i)).coeff 1) + Polynomial.C ((aeval_witt_coordinates p K (S.ρ i)).coeff 0 ^ p) *
        (eval₂Hom (Int.castRingHom (Polynomial ℤ)) ![1, -Polynomial.X] (D.bivariate_integer_polynomial p)).map (Int.castRingHom _)) (by
        rw [D.witt_constant_coeff_eval, WittVector.teichmuller_coeff_zero, WittVector.teichmuller_coeff_pos _ _ _ one_pos,
          add_zero, map_add, eval_witt_lift_coeff S K facts _ hj, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
          Polynomial.map_C, Polynomial.map_map, ← Polynomial.coe_mapRingHom, D.hom_commutes_with_binary_evaluation]
        congr 1
        refine (D.hom_commutes_with_binary_evaluation (ev K (fun _ : ι ⊕ Option κ => 2) (S.iterated_polynomial_witt_lift K)).toRingHom _ _ _).trans ?_
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_neg, map_one, map_pow, Polynomial.coe_mapRingHom,
          Polynomial.map_X, Polynomial.map_neg, Polynomial.map_one]
        rw [eval_witt_lift_variable S K facts, eval_witt_lift_coeff S K facts _ Nat.two_pos, ← finite_prefix_permutation_of_conjugate, mul_neg, mul_comm Polynomial.X])]
    refine Submodule.sum_mem _ fun j hj' => ?_
    rw [Polynomial.coeff_mul, map_sum]
    refine Submodule.sum_mem _ fun x hx => ?_
    have hx' : x.2 < p := by
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      have := Finset.mem_range.1 hj'
      omega
    rw [Polynomial.coeff_map, clear_const_mul]
    refine Submodule.mul_mem_mul ?_ ?_
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map, eq_intCast, mul_comm (_ ^ p),
        ← zsmul_eq_mul,
        Polynomial.coeff_C]
      refine add_mem ?_ (zsmul_mem (int_109 (Submodule.pow_mem_pow _ h0 p)) _)
      split_ifs
      exacts [h1, zero_mem _]
    · refine ((mul_le_mul' (pow_le_weight_filtration_2 S K facts _) le_rfl).trans (weight_filtration_mul_le_add_index.trans (mem_weight_filtration_of_le_5 ?_)))
        (fourier_coeff_translate S K facts weight hB hx').2
      have h5 : (x.2 : ℝ) * (c * 1 / p) ≤ c :=
        calc (x.2 : ℝ) * (c * 1 / p) ≤ p * (c * 1 / p) := by gcongr
          _ = c := by field_simp
      push_cast
      linarith

end w_arith.scalar_extension_condition_1.EffectiveForm_1
