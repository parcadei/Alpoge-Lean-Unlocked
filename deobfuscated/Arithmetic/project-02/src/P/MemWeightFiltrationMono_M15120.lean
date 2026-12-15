import P.BoundedIntegralPolynomialData_M76093
import P.CoeffOneMul_M73302

noncomputable section
namespace w_arith.scalar_extension_condition_1.EffectiveForm_1
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.V.EffectiveForm_1
open w_arith.exists_symplectic_action_with_shift.cartier_image_condition (AnalyticCoordinateData)

section Witt
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]

private theorem eval_witt_polynomial_zero (x : WittVector p R) :
    eval₂Hom (Int.castRingHom R) ![x.coeff 0, 0] (w_arith.D.bivariate_integer_polynomial p) = 0 := by
  have h := w_arith.D.witt_constant_coeff_eval p x 0
  simp only [add_zero, WittVector.zero_coeff] at h
  linear_combination -h

private theorem witt_eval_first_coeff [CharP R p] (P : Polynomial (WittVector p R))
    (θ : WittVector p R) :
    (P.eval θ).coeff 1 = (P.eval (WittVector.teichmuller p (θ.coeff 0))).coeff 1 +
      (P.derivative.eval θ).coeff 0 ^ p * θ.coeff 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨e, he⟩ : ∃ e, e = WittVector.teichmuller p (θ.coeff 0) := ⟨_, rfl⟩
  rw [← he]
  have he0 : e.coeff 0 = θ.coeff 0 := by rw [he, WittVector.teichmuller_coeff_zero]
  have he1 : e.coeff 1 = 0 := by rw [he, WittVector.teichmuller_coeff_pos p _ 1 one_pos]
  have log_height_linear_family : (θ - e).coeff 0 = 0 := by
    simp only [← WittVector.constantCoeff_apply, map_sub]
    simp only [WittVector.constantCoeff_apply, he0, sub_self]
  have h_le_3732 : (θ - e).coeff 1 = θ.coeff 1 := by
    have h := w_arith.D.witt_constant_coeff_eval p e (θ - e)
    rw [add_sub_cancel, log_height_linear_family, eval_witt_polynomial_zero, he1] at h
    linear_combination -h
  have hd : (P.derivative.eval e).coeff 0 = (P.derivative.eval θ).coeff 0 := by
    simp only [← WittVector.constantCoeff_apply, ← Polynomial.eval₂_at_apply]
    simp only [WittVector.constantCoeff_apply, he0]
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion P e (θ - e)
  rw [add_sub_cancel] at hk
  have analytic_polynomial_condition_of_special_linear : (P.derivative.eval e * (θ - e)).coeff 0 = 0 := by
    rw [WittVector.mul_coeff_zero, log_height_linear_family, mul_zero]
  have hb1 : (P.derivative.eval e * (θ - e)).coeff 1 =
      (P.derivative.eval θ).coeff 0 ^ p * θ.coeff 1 := by
    rw [w_arith.D.coeff_one_mul_1, log_height_linear_family, h_le_3732, hd, zero_pow hp0, zero_mul, add_zero]
  have matrix_comparison_of_local_data : (k * (θ - e) ^ 2).coeff 0 = 0 := by
    rw [WittVector.mul_coeff_zero, pow_two, WittVector.mul_coeff_zero, log_height_linear_family, zero_mul, mul_zero]
  have val_151 : (k * (θ - e) ^ 2).coeff 1 = 0 := by
    rw [w_arith.D.coeff_one_mul_1, pow_two, w_arith.D.coeff_one_mul_1, WittVector.mul_coeff_zero, log_height_linear_family]
    simp [hp0]
  rw [hk, w_arith.D.witt_constant_coeff_eval, val_151, matrix_comparison_of_local_data, eval_witt_polynomial_zero, w_arith.D.witt_constant_coeff_eval, analytic_polynomial_condition_of_special_linear,
    eval_witt_polynomial_zero, hb1]
  ring

variable {L : Type} (A : Subring R)

private theorem aeval_int_mem_intermediate_field {x : L → R} (hx : ∀ l, x l ∈ A) (F : MvPolynomial L ℤ) :
    aeval x F ∈ A := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simpa using A.add_mem hf hg
  | mul_X f l hf => simpa using A.mul_mem hf (hx l)

private theorem witt_aeval_coeff_mem {x : L → WittVector p R} (hx : ∀ l j, (x l).coeff j ∈ A)
    (F : MvPolynomial L ℤ) (j : ℕ) : (aeval x F).coeff j ∈ A := by
  let y : L → WittVector p A := fun l ↦ WittVector.mk p fun j ↦ ⟨(x l).coeff j, hx l j⟩
  have hy : x = fun l ↦ WittVector.map A.subtype (y l) := by
    funext l
    ext j
    simp [y, WittVector.map_coeff]
  have h : aeval x F = WittVector.map A.subtype (aeval y F) := by
    rw [hy]
    exact (DFunLike.congr_fun (comp_aeval y (WittVector.map (p := p) A.subtype).toIntAlgHom) F).symm
  rw [h, WittVector.map_coeff]
  exact ((aeval y F).coeff j).2

private theorem teichmuller_coeff_mem_filtration {t : R} (ht : t ∈ A) (j : ℕ) :
    (WittVector.teichmuller p t).coeff j ∈ A := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rwa [WittVector.teichmuller_coeff_zero]
  · rw [WittVector.teichmuller_coeff_pos p t j hj]
    exact A.zero_mem

private theorem coeff_zero_aeval (x : L → WittVector p R) (F : MvPolynomial L ℤ) :
    (aeval x F).coeff 0 = aeval (fun l ↦ (x l).coeff 0) F := by
  rw [← WittVector.constantCoeff_apply]
  exact DFunLike.congr_fun (comp_aeval x (WittVector.constantCoeff (p := p) (R := R)).toIntAlgHom) F

end Witt


section AnalyticLocalSection
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type}

private def binary_relation_terms (T : Finset ι) : Set (RelationTerm fun _ : ι ↦ 2) := {v | v.1.1 ∈ T ∨ v.1.2 = 0}

omit [Fact p.Prime] in
private theorem support_polynomial_top_coeff (l : ι) (j : ℕ) (hj : j < 2) :
    (exists_universal_support_polynomial p (fun _ : ι ↦ 2) K l).coeff j = X ⟨(l, j), hj⟩ := by
  rw [exists_universal_support_polynomial, WittVector.coeff_mk, dite_eq_left_of_eq_true (eq_true hj)]

omit [Fact p.Prime] in
private theorem universal_polynomial_coeff_supported {T : Finset ι} {l : ι} (hl : l ∈ T) (j : ℕ) :
    (exists_universal_support_polynomial p (fun _ : ι ↦ 2) K l).coeff j ∈ supported K (binary_relation_terms T) := by
  rw [exists_universal_support_polynomial, WittVector.coeff_mk]
  split_ifs
  · exact X_mem_supported.2 (Or.inl hl)
  · exact zero_mem _

private theorem eval_adjoined_variable_eq_map_eval {T : Finset ι} {R : Type} [CommRing R] (x : ι → R) (l : ι)
    (q : Polynomial (MvPolynomial T ℤ)) :
    aeval x (eval_nested_polynomial (fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)) (X l) q) =
      (q.map (aeval fun i : T ↦ x i.1).toRingHom).eval (x l) := by
  rw [eval_nested_polynomial, Polynomial.eval_map]
  change (aeval x).toRingHom (q.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext fun F ↦ by
      induction F using MvPolynomial.induction_on <;> simp_all
  · exact aeval_X _ _

private theorem padic_polynomial_mem_supported (T : Finset ι) (f : MvPolynomial ι ℤ) :
    padic_polynomial_hom p K f ∈ supported K (binary_relation_terms T) := by
  rw [padic_polynomial_hom, aeval_witt_coordinates, coeff_zero_aeval]
  refine Subalgebra.pow_mem _ (aeval_int_mem_intermediate_field (supported K _).toSubring (fun l ↦ ?_) f) p
  rw [support_polynomial_top_coeff p K l 0 two_pos]
  exact X_mem_supported.2 (Or.inr rfl)

private theorem padic_map_nested_derivative [CharP K p] (𝒟 : PolynomialEliminationData ι)
    (v : RelationTerm fun _ : ι ↦ 2) (wed_100 : v.1.1 ∉ 𝒟.T) (h1 : v.1.2 = 1) :
    (aeval_witt_coordinates p K (𝒟.rel ⟨v.1.1, wed_100⟩)).coeff 1 - padic_polynomial_hom p K (eval_nested_polynomial
      (fun i : 𝒟.T ↦ X i.1) (X v.1.1) (Polynomial.derivative (𝒟.ν ⟨v.1.1, wed_100⟩))) * X v ∈
      supported K (binary_relation_terms 𝒟.T) := by
  classical
  obtain ⟨⟨l, j⟩, hj⟩ := v
  dsimp only at wed_100 h1 ⊢
  subst h1
  have hrel : aeval_witt_coordinates p K (𝒟.rel ⟨l, wed_100⟩) = ((𝒟.ν ⟨l, wed_100⟩).map
      (aeval fun i : 𝒟.T ↦ exists_universal_support_polynomial p (fun _ : ι ↦ 2) K i.1).toRingHom).eval
        (exists_universal_support_polynomial p (fun _ : ι ↦ 2) K l) := eval_adjoined_variable_eq_map_eval _ _ _
  rw [hrel, padic_polynomial_hom, aeval_witt_coordinates, eval_adjoined_variable_eq_map_eval, ← Polynomial.derivative_map,
    ← support_polynomial_top_coeff p K l 1 one_lt_two, witt_eval_first_coeff, add_sub_cancel_right]
  set t := WittVector.teichmuller p ((exists_universal_support_polynomial p (fun _ : ι ↦ 2) K l).coeff 0)
  let y : ι → WittVector p (AnalyticCoordinateData K 2 ι) := fun i ↦
    if i = l then t else if i ∈ 𝒟.T then exists_universal_support_polynomial p (fun _ : ι ↦ 2) K i else 0
  have hT : (fun i : 𝒟.T ↦ y i.1) = fun i ↦ exists_universal_support_polynomial p (fun _ : ι ↦ 2) K i.1 :=
    funext fun i ↦ by simp [y, ne_of_mem_of_not_mem i.2 wed_100, i.2]
  have hy : ((𝒟.ν ⟨l, wed_100⟩).map (aeval fun i : 𝒟.T ↦ exists_universal_support_polynomial p (fun _ : ι ↦ 2) K i.1).toRingHom).eval t =
      aeval y (𝒟.rel ⟨l, wed_100⟩) := by
    rw [PolynomialEliminationData.rel, eval_adjoined_variable_eq_map_eval, hT]
    simp [y]
  rw [hy]
  refine witt_aeval_coeff_mem (supported K _).toSubring (fun i k ↦ ?_) _ 1
  simp only [y]
  split_ifs with hl hT'
  · refine teichmuller_coeff_mem_filtration _ ?_ k
    rw [support_polynomial_top_coeff p K l 0 two_pos]
    exact X_mem_supported.2 (Or.inr rfl)
  · exact universal_polynomial_coeff_supported p K hT' k
  · simp

end AnalyticLocalSection


section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

private theorem nested_polynomial_total_degree_le {T : Finset ι} (l : ι) {q : Polynomial (MvPolynomial T ℤ)}
    {g : ℕ} (hq : q.natDegree ≤ g) (hc : ∀ k, (q.coeff k).totalDegree ≤ g) :
    (eval_nested_polynomial (fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)) (X l) q).totalDegree ≤ 2 * g := by
  rw [eval_nested_polynomial, Polynomial.eval₂_eq_sum_range]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hk : k ≤ g := by have := Finset.mem_range.1 hk; omega
  have h1 : ((aeval fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)).toRingHom (q.coeff k)).totalDegree ≤
      g := by
    have e (F : MvPolynomial T ℤ) : (aeval fun i : T ↦ (X i.1 : MvPolynomial ι ℤ)).toRingHom F =
        rename Subtype.val F := by
      induction F using MvPolynomial.induction_on <;> simp_all
    rw [e]
    exact (totalDegree_rename_le _ _).trans (hc k)
  have h2 : ((X l : MvPolynomial ι ℤ) ^ k).totalDegree ≤ k :=
    (totalDegree_pow _ _).trans (by simp [totalDegree_X])
  calc _ ≤ _ := totalDegree_mul _ _
    _ ≤ g + k := add_le_add h1 h2
    _ ≤ 2 * g := by omega

private theorem derivative_degree_bounds {T : Type} {q : Polynomial (MvPolynomial T ℤ)} {g : ℕ}
    (hq : q.natDegree ≤ g) (hc : ∀ k, (q.coeff k).totalDegree ≤ g) :
    (Polynomial.derivative q).natDegree ≤ g ∧
      ∀ k, ((Polynomial.derivative q).coeff k).totalDegree ≤ g := by
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by omega), fun k ↦ ?_⟩
  rw [Polynomial.coeff_derivative]
  have h : ((k : MvPolynomial T ℤ) + 1).totalDegree = 0 := by
    rw [show ((k : MvPolynomial T ℤ) + 1) = C ((k : ℤ) + 1) by simp]
    exact totalDegree_C _
  exact (totalDegree_mul _ _).trans (by rw [h, add_zero]; exact hc _)

variable (p K) in
private theorem witt_lift_coeff_one_mem [CharP K p] (hC : polynomial_section_condition) {f : MvPolynomial ι ℤ} {c : ℕ}
    (hf : f.totalDegree ≤ c) :
    padic_polynomial_hom p K f ∈ weight_filtration_1 p (fun _ : ι ↦ 2) K 1 c ∧
      (aeval_witt_coordinates p K f).coeff 1 ∈ weight_filtration_1 p (fun _ : ι ↦ 2) K 1 c := by
  obtain ⟨h0, h1⟩ := (hC p K ι f).1 c 1 1 hf zero_le_one fun _ ↦ le_rfl
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := pow_mem_weight_filtration_4 h0 p
  rw [show (p : ℝ) * (c * 1 / p) = c by field_simp] at h
  exact ⟨h, by simpa using h1⟩

private theorem mem_weight_filtration_mono_2 {Q : AnalyticCoordinateData K 2 ι} {a b : ℝ} (h : Q ∈ weight_filtration_1 p (fun _ : ι ↦ 2) K 1 a)
    (hab : a ≤ b) : Q ∈ weight_filtration_1 p (fun _ : ι ↦ 2) K 1 b :=
  mem_iff_support_weight_le.2 fun m hm ↦ (mem_iff_support_weight_le.1 h m hm).trans hab

private theorem mem_weight_filtration (m : Mat_100 fun _ : ι ↦ 2) :
    (monomial m 1 : AnalyticCoordinateData K 2 ι) ∈ weight_filtration_1 p (fun _ : ι ↦ 2) K 1 (finrank_adjoin_le_card_of_galois_labels p 1 m) :=
  mem_iff_support_weight_le.2 fun a ha ↦ by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]

private theorem fin_prod_mem_weight_filtration_mul {β : Type} (s : Finset β) (f : β → AnalyticCoordinateData K 2 ι) {c : ℝ}
    (h : ∀ b ∈ s, f b ∈ weight_filtration_1 p (fun _ : ι ↦ 2) K 1 c) :
    ∏ b ∈ s, f b ∈ weight_filtration_1 p (fun _ : ι ↦ 2) K 1 (s.card * c) := by
  induction s using Finset.cons_induction with
  | empty => simpa [finrank_adjoin_le_card_of_galois_labels] using mem_weight_filtration (p := p) (K := K) (0 : Mat_100 fun _ : ι ↦ 2)
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.card_cons]
    convert mul_mem_weight_filtration_add_2 (h a (Finset.mem_cons_self a s))
      (ih fun b hb ↦ h b (Finset.mem_cons_of_mem hb)) using 2
    push_cast
    ring

private theorem mul_weight_filtration_mono (H : Submodule K (AnalyticCoordinateData K 2 ι)) {r r' : ℝ} (h : r ≤ r') :
    H * weight_filtration_1 p (fun _ : ι ↦ 2) K 1 r ≤ H * weight_filtration_1 p (fun _ : ι ↦ 2) K 1 r' :=
  mul_le_mul' le_rfl fun _ hx ↦ mem_weight_filtration_mono_2 hx h

private theorem mul_mem_mul_weight_filtration {H : Submodule K (AnalyticCoordinateData K 2 ι)} {x y : AnalyticCoordinateData K 2 ι} {r k : ℝ}
    (hx : x ∈ H * weight_filtration_1 p (fun _ : ι ↦ 2) K 1 r) (hy : y ∈ weight_filtration_1 p (fun _ : ι ↦ 2) K 1 k) :
    x * y ∈ H * weight_filtration_1 p (fun _ : ι ↦ 2) K 1 (r + k) := by
  have h : H * weight_filtration_1 p (fun _ : ι ↦ 2) K 1 r * weight_filtration_1 p (fun _ : ι ↦ 2) K 1 k ≤
      H * weight_filtration_1 p (fun _ : ι ↦ 2) K 1 (r + k) := by
    rw [mul_assoc]
    exact mul_le_mul' le_rfl (Submodule.mul_le.2 fun _ ha _ hb ↦ mul_mem_weight_filtration_add_2 ha hb)
  exact h (Submodule.mul_mem_mul hx hy)

end Degrees


section Substitution
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type}

private def selected_term_count (D : RelationTerm (fun _ : ι ↦ 2) → Prop) [DecidablePred D] (m : Mat_100 fun _ : ι ↦ 2) :
    ℕ :=
  Finsupp.weight (fun v ↦ if D v then 1 else 0) m

variable (p) in
private def adjoint_span_condition (H : Submodule K (AnalyticCoordinateData K 2 ι)) (D : RelationTerm (fun _ : ι ↦ 2) → Prop)
    [DecidablePred D] (b : AnalyticCoordinateData K 2 ι) (s : RelationTerm (fun _ : ι ↦ 2) → AnalyticCoordinateData K 2 ι) (β : ℝ)
    (m : Mat_100 fun _ : ι ↦ 2) : Prop :=
  (selected_term_count D m : ℝ) ≤ finrank_adjoin_le_card_of_galois_labels p 1 m ∧
    aeval (fun v ↦ if D v then b * X v else X v) (monomial m (1 : K)) =
      b ^ selected_term_count D m * monomial m 1 ∧
    aeval (fun v ↦ if D v then s v else X v) (monomial m (1 : K)) ∈
      weight_filtration_1 p (fun _ : ι ↦ 2) K 1 (finrank_adjoin_le_card_of_galois_labels p 1 m + β * selected_term_count D m) ∧
    aeval (fun v ↦ if D v then b * X v else X v) (monomial m (1 : K)) -
        aeval (fun v ↦ if D v then s v else X v) (monomial m (1 : K)) ∈
      H * weight_filtration_1 p (fun _ : ι ↦ 2) K 1 (finrank_adjoin_le_card_of_galois_labels p 1 m + β * selected_term_count D m)

variable {H : Submodule K (AnalyticCoordinateData K 2 ι)} {D : RelationTerm (fun _ : ι ↦ 2) → Prop} [DecidablePred D]
  {b : AnalyticCoordinateData K 2 ι} {s : RelationTerm (fun _ : ι ↦ 2) → AnalyticCoordinateData K 2 ι} {β : ℝ}

private theorem submodule_condition_zero : adjoint_span_condition p H D b s β 0 := by
  refine ⟨by simp [selected_term_count, finrank_adjoin_le_card_of_galois_labels], by simp [selected_term_count], ?_, by simp⟩
  simpa [finrank_adjoin_le_card_of_galois_labels, selected_term_count] using mem_weight_filtration (p := p) (K := K) (0 : Mat_100 fun _ : ι ↦ 2)

private theorem submodule_condition_add (hb : b ∈ weight_filtration_1 p (fun _ : ι ↦ 2) K 1 β)
    {m₁ m₂ : Mat_100 fun _ : ι ↦ 2} (h₁ : adjoint_span_condition p H D b s β m₁)
    (h₂ : adjoint_span_condition p H D b s β m₂) : adjoint_span_condition p H D b s β (m₁ + m₂) := by
  obtain ⟨c₁, e₁, d₁, r₁⟩ := h₁
  obtain ⟨c₂, e₂, d₂, r₂⟩ := h₂
  have hn : selected_term_count D (m₁ + m₂) = selected_term_count D m₁ + selected_term_count D m₂ := map_add _ _ _
  have hg : finrank_adjoin_le_card_of_galois_labels p 1 (m₁ + m₂) = finrank_adjoin_le_card_of_galois_labels p 1 m₁ + finrank_adjoin_le_card_of_galois_labels p 1 m₂ := map_add _ _ _
  have hr : finrank_adjoin_le_card_of_galois_labels p 1 (m₁ + m₂) + β * (selected_term_count D (m₁ + m₂) : ℝ) =
      finrank_adjoin_le_card_of_galois_labels p 1 m₁ + β * selected_term_count D m₁ + (finrank_adjoin_le_card_of_galois_labels p 1 m₂ + β * selected_term_count D m₂) := by
    rw [hg, hn]
    push_cast
    ring
  have hm : (monomial (m₁ + m₂) (1 : K) : AnalyticCoordinateData K 2 ι) = monomial m₁ 1 * monomial m₂ 1 := by
    rw [monomial_mul_monomial, one_mul]
  have hΦ : aeval (fun v ↦ if D v then b * X v else X v) (monomial m₂ (1 : K)) ∈
      weight_filtration_1 p (fun _ : ι ↦ 2) K 1 (finrank_adjoin_le_card_of_galois_labels p 1 m₂ + β * selected_term_count D m₂) := by
    rw [e₂]
    exact mem_weight_filtration_mono_2 (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 hb _) (mem_weight_filtration m₂)) (le_of_eq (by ring))
  refine ⟨by rw [hn, hg]; push_cast; linarith, by rw [hm, map_mul, e₁, e₂, hn]; ring, ?_, ?_⟩
  · rw [hm, map_mul, hr]
    exact mul_mem_weight_filtration_add_2 d₁ d₂
  · rw [hm, map_mul, map_mul, hr]
    have key : ∀ x y z w : AnalyticCoordinateData K 2 ι, x * y - z * w = (x - z) * y + (y - w) * z := fun _ _ _ _ ↦ by
      ring
    rw [key]
    refine add_mem (mul_mem_mul_weight_filtration r₁ hΦ) ?_
    exact mul_weight_filtration_mono H (le_of_eq (by ring)) (mul_mem_mul_weight_filtration r₂ d₁)

private theorem weight_condition_singleton (hD : ∀ v, D v → v.1.2 = 1)
    (hs : ∀ v, D v → s v ∈ weight_filtration_1 p (fun _ : ι ↦ 2) K 1 (1 + β))
    (hd : ∀ v, D v → b * X v - s v ∈ H * weight_filtration_1 p (fun _ : ι ↦ 2) K 1 (1 + β))
    (v : RelationTerm fun _ : ι ↦ 2) : adjoint_span_condition p H D b s β (Finsupp.single v 1) := by
  have hX : (monomial (Finsupp.single v 1) (1 : K) : AnalyticCoordinateData K 2 ι) = X v := rfl
  have exists_weighted_homogeneous_monic_relation : finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single v 1) = exists_monic_division_degree_bound p v := by simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single]
  have hn : selected_term_count D (Finsupp.single v 1) = if D v then 1 else 0 := by
    simp [selected_term_count, Finsupp.weight_single]
  have hX' := mem_weight_filtration (p := p) (K := K) (Finsupp.single v 1)
  rw [hX, exists_weighted_homogeneous_monic_relation] at hX'
  by_cases h : D v
  · have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have h1 : exists_monic_division_degree_bound p v = 1 := by simp [exists_monic_division_degree_bound, hD v h, hp]
    have hr : 1 + β =
        finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single v 1) + β * (selected_term_count D (Finsupp.single v 1) : ℝ) := by
      simp [exists_weighted_homogeneous_monic_relation, hn, h, h1]
    refine ⟨by simp [hn, exists_weighted_homogeneous_monic_relation, h, h1], ?_, ?_, ?_⟩
    · simp only [hX, aeval_X, hn, h, ↓reduceIte, pow_one]
    · simp only [hX, aeval_X, h, ↓reduceIte]
      rw [← hr]
      exact hs v h
    · simp only [hX, aeval_X, h, ↓reduceIte]
      rw [← hr]
      exact hd v h
  · have hr : finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single v 1) =
        finrank_adjoin_le_card_of_galois_labels p 1 (Finsupp.single v 1) + β * (selected_term_count D (Finsupp.single v 1) : ℝ) := by
      simp [hn, h]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [exists_weighted_homogeneous_monic_relation, hn]
      simp only [h, ↓reduceIte, Nat.cast_zero]
      unfold exists_monic_division_degree_bound
      positivity
    · simp only [hX, aeval_X, hn, h, ↓reduceIte, pow_zero, one_mul]
    · simp only [hX, aeval_X, h, ↓reduceIte]
      rw [← hr, exists_weighted_homogeneous_monic_relation]
      exact hX'
    · simp only [hX, aeval_X, h, ↓reduceIte, sub_self]
      exact zero_mem _

private theorem weight_condition_of_generators (hb : b ∈ weight_filtration_1 p (fun _ : ι ↦ 2) K 1 β)
    (hD : ∀ v, D v → v.1.2 = 1) (hs : ∀ v, D v → s v ∈ weight_filtration_1 p (fun _ : ι ↦ 2) K 1 (1 + β))
    (hd : ∀ v, D v → b * X v - s v ∈ H * weight_filtration_1 p (fun _ : ι ↦ 2) K 1 (1 + β))
    (m : Mat_100 fun _ : ι ↦ 2) : adjoint_span_condition p H D b s β m := by
  induction m using Finsupp.induction_linear with
  | zero => exact submodule_condition_zero
  | add m₁ m₂ h₁ h₂ => exact submodule_condition_add hb h₁ h₂
  | single v k =>
    induction k with
    | zero =>
      rw [Finsupp.single_zero]
      exact submodule_condition_zero
    | succ k ih =>
      rw [Finsupp.single_add]
      exact submodule_condition_add hb ih (weight_condition_singleton hD hs hd v)

end Substitution


section Bounds

private theorem cubic_sum_le_self_power (g : ℕ) : g + (2 * g * g + 2 * g) * g ≤ (g + 2) ^ (g + 2) := by
  rcases Nat.lt_or_ge g 2 with hg | hg
  · interval_cases g <;> norm_num
  · calc g + (2 * g * g + 2 * g) * g ≤ (g + 2) ^ 4 := by
          nlinarith [Nat.zero_le (g ^ 4), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 2)]
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem cubic_le_lift_1 {G G' : ℕ → ℕ} (hL : Lift G G') (g : ℕ) :
    g + (2 * g * g + 2 * g) * g ≤ G' g := by
  have hG (b : ℕ) : b ≤ G b :=
    ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (hL.1.2 b)
  have exists_strip_exp_power (n : ℕ) : ∀ b, b ≤ G^[n] b := by
    induction n with
    | zero => exact fun _ ↦ le_rfl
    | succ n ih => exact fun b ↦ (hG b).trans (by rw [Function.iterate_succ_apply]; exact ih _)
  calc _ ≤ (g + 2) ^ (g + 2) := cubic_sum_le_self_power g
    _ ≤ G g := hL.1.2 g
    _ ≤ G^[98] (G g) := exists_strip_exp_power 98 _
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := hL.2 g

private theorem degree_of_eq_zero_of_not_mem_support {σ K : Type} [Field K] {s : Set σ}
    {Q : MvPolynomial σ K} (hQ : Q ∈ supported K s) {v : σ} (wed_100 : v ∉ s) : Q.degreeOf v = 0 := by
  by_contra h
  exact wed_100 (mem_supported.1 hQ (Finset.mem_coe.2 (mem_vars_iff_degreeOf_ne_zero.2 h)))

end Bounds

theorem multivariate_polynomial_condition_8 : polynomial_expansion_property_1 := by
  intro hC G G' hL _ ι _ _ 𝒟 g hs p _ K _ _ A hA
  classical
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let D (l : {l // l ∉ 𝒟.T}) : AnalyticCoordinateData K 2 ι := padic_polynomial_hom p K (eval_nested_polynomial (fun i : 𝒟.T ↦
    (X i.1 : MvPolynomial ι ℤ)) (X l.1) (Polynomial.derivative (𝒟.ν l)))
  let R (l : {l // l ∉ 𝒟.T}) : AnalyticCoordinateData K 2 ι := (aeval_witt_coordinates p K (𝒟.rel l)).coeff 1
  let E (l : {l // l ∉ 𝒟.T}) : AnalyticCoordinateData K 2 ι := ∏ m ∈ Finset.univ.erase l, D m
  have h_loc_2086 : padic_polynomial_hom p K 𝒟.exists_section_derivative_matrix = ∏ l, D l := by
    simp only [D, PolynomialEliminationData.exists_section_derivative_matrix, padic_polynomial_hom, aeval_witt_coordinates, map_prod, ← WittVector.constantCoeff_apply,
      Finset.prod_pow]
  have hDE (l) : padic_polynomial_hom p K 𝒟.exists_section_derivative_matrix = D l * E l := by
    rw [h_loc_2086, Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
  have hcard : Fintype.card {l // l ∉ 𝒟.T} ≤ g :=
    (Fintype.card_subtype_le _).trans hs.card_le
  have hD (l) : D l ∈ weight_filtration_1 p (fun _ : ι ↦ 2) K 1 (2 * g) := by
    obtain ⟨h1, h2⟩ := hs.bounded l
    obtain ⟨h_loc_21736, h2'⟩ := derivative_degree_bounds h1 fun k ↦ (h2 k).1
    exact_mod_cast (witt_lift_coeff_one_mem p K hC (nested_polynomial_total_degree_le l.1 h_loc_21736 h2')).1
  have hR (l) : R l ∈ weight_filtration_1 p (fun _ : ι ↦ 2) K 1 (2 * g) := by
    obtain ⟨h1, h2⟩ := hs.bounded l
    exact_mod_cast (witt_lift_coeff_one_mem p K hC (nested_polynomial_total_degree_le l.1 h1 fun k ↦ (h2 k).1)).2
  have height_bound_prod (s : Finset {l // l ∉ 𝒟.T}) :
      ∏ l ∈ s, D l ∈ weight_filtration_1 p (fun _ : ι ↦ 2) K 1 (2 * g * g) := by
    refine mem_weight_filtration_mono_2 (fin_prod_mem_weight_filtration_mul s D fun l _ ↦ hD l) ?_
    have : (s.card : ℝ) ≤ g := by exact_mod_cast (Finset.card_le_univ s).trans hcard
    nlinarith
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 2 * g * g + 2 * g := ⟨_, rfl⟩
  have h_loc_16857 : padic_polynomial_hom p K 𝒟.exists_section_derivative_matrix ∈ weight_filtration_1 p (fun _ : ι ↦ 2) K 1 β :=
    mem_weight_filtration_mono_2 (h_loc_2086 ▸ height_bound_prod Finset.univ) (by linarith)
  have hX (v : RelationTerm fun _ : ι ↦ 2) (h : v.1.2 = 1) : X v ∈ weight_filtration_1 p (fun _ : ι ↦ 2) K 1 1 := by
    refine mem_iff_support_weight_le.2 fun a ha ↦ ?_
    rw [support_X, Finset.mem_singleton] at ha
    subst ha
    simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, exists_monic_division_degree_bound, h, hp]
  let Isr_100 (v : RelationTerm fun _ : ι ↦ 2) : Prop := v.1.1 ∉ 𝒟.T ∧ v.1.2 = 1
  let s (v : RelationTerm fun _ : ι ↦ 2) : AnalyticCoordinateData K 2 ι := if h : v.1.1 ∈ 𝒟.T then 0 else
    padic_polynomial_hom p K 𝒟.exists_section_derivative_matrix * X v - E ⟨v.1.1, h⟩ * R ⟨v.1.1, h⟩
  let H : Submodule K (AnalyticCoordinateData K 2 ι) :=
    Submodule.span K {a | ∃ i, ∃ j < 2, a = (aeval_witt_coordinates p K (𝒟.rel i)).coeff j}
  have hs' (v) (h : Isr_100 v) : s v ∈ weight_filtration_1 p (fun _ : ι ↦ 2) K 1 (1 + β) := by
    simp only [s, h.1, ↓reduceDIte]
    refine sub_mem (mem_weight_filtration_mono_2 (mul_mem_weight_filtration_add_2 h_loc_16857 (hX v h.2)) (by linarith)) ?_
    exact mem_weight_filtration_mono_2 (mul_mem_weight_filtration_add_2 (height_bound_prod _) (hR _)) (by linarith)
  have hd (v) (h : Isr_100 v) :
      padic_polynomial_hom p K 𝒟.exists_section_derivative_matrix * X v - s v ∈ H * weight_filtration_1 p (fun _ : ι ↦ 2) K 1 (1 + β) := by
    have hmem : R ⟨v.1.1, h.1⟩ ∈ H := Submodule.subset_span (R := K)
      (s := {a | ∃ i, ∃ j < 2, a = (aeval_witt_coordinates p K (𝒟.rel i)).coeff j})
      ⟨⟨v.1.1, h.1⟩, 1, one_lt_two, rfl⟩
    have hE : E ⟨v.1.1, h.1⟩ ∈ weight_filtration_1 p (fun _ : ι ↦ 2) K 1 (1 + β) :=
      mem_weight_filtration_mono_2 (height_bound_prod _) (by linarith)
    simp only [s, h.1, ↓reduceDIte, sub_sub_cancel]
    rw [show E ⟨v.1.1, h.1⟩ * R ⟨v.1.1, h.1⟩ = R ⟨v.1.1, h.1⟩ * E ⟨v.1.1, h.1⟩ from mul_comm _ _]
    exact Submodule.mul_mem_mul hmem hE
  have key := weight_condition_of_generators h_loc_16857 (fun v h ↦ h.2) hs' hd
  let ψ : AnalyticCoordinateData K 2 ι →ₐ[K] AnalyticCoordinateData K 2 ι := aeval (fun v ↦ if Isr_100 v then s v else X v)
  have hψ (Q : AnalyticCoordinateData K 2 ι) : ψ Q ∈ supported K (binary_relation_terms 𝒟.T) := by
    induction Q using MvPolynomial.induction_on with
    | C a => simpa [ψ] using Subalgebra.algebraMap_mem (supported K _) a
    | add f₁ f₂ hf₁ hf₂ => simpa [ψ] using add_mem hf₁ hf₂
    | mul_X f v hf =>
      rw [map_mul]
      refine mul_mem hf ?_
      by_cases h : Isr_100 v
      · have wed_100 := padic_map_nested_derivative p K 𝒟 v h.1 h.2
        have hE : E ⟨v.1.1, h.1⟩ ∈ supported K (binary_relation_terms 𝒟.T) :=
          Subalgebra.prod_mem _ fun l _ ↦ padic_polynomial_mem_supported p K _ _
        have he : s v = -(E ⟨v.1.1, h.1⟩ * (R ⟨v.1.1, h.1⟩ - D ⟨v.1.1, h.1⟩ * X v)) := by
          simp only [s, h.1, ↓reduceDIte, hDE ⟨v.1.1, h.1⟩]
          ring
        simp only [ψ, aeval_X, h, ↓reduceIte, he]
        exact neg_mem (mul_mem hE wed_100)
      · simp only [ψ, aeval_X, h, ↓reduceIte]
        refine X_mem_supported.2 ?_
        have polynomial_span_condition_holds : v.1.2 < 2 := v.2
        simp only [Isr_100, not_and] at h
        by_cases hT : v.1.1 ∈ 𝒟.T
        · exact Or.inl hT
        · exact Or.inr (by have := h hT; omega)
  have hG : (g : ℝ) + β * g ≤ G' g := by
    have := cubic_le_lift_1 hL g
    rw [hβ]
    exact_mod_cast this
  have h_ne_zero_1056 : 0 ≤ β := by rw [hβ]; positivity
  have h_monic_17 (m) (hm : m ∈ A.support) :
      finrank_adjoin_le_card_of_galois_labels p 1 m ≤ g ∧ selected_term_count Isr_100 m ≤ g := by
    have h := mem_iff_support_weight_le.1 hA m hm
    exact ⟨h, by exact_mod_cast (key m).1.trans h⟩
  refine ⟨∑ m ∈ A.support, A.coeff m •
    (padic_polynomial_hom p K 𝒟.exists_section_derivative_matrix ^ (g - selected_term_count Isr_100 m) * ψ (monomial m 1)), ?_, fun l hl ↦ ?_, ?_⟩
  · refine Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ ?_
    obtain ⟨hm1, par_101⟩ := h_monic_17 m hm
    refine mem_weight_filtration_mono_2 (mul_mem_weight_filtration_add_2 (pow_mem_weight_filtration_4 h_loc_16857 _) (key m).2.2.1) ?_
    rw [Nat.cast_sub par_101]
    nlinarith
  · refine degree_of_eq_zero_of_not_mem_support (Subalgebra.sum_mem _ fun m _ ↦
      Subalgebra.smul_mem _ (mul_mem (pow_mem (padic_polynomial_mem_supported p K _ _) _) (hψ _)) _) ?_
    rintro (h | h)
    · exact hl h
    · exact one_ne_zero h
  · change _ ∈ H * weight_filtration_1 p (fun _ : ι ↦ 2) K 1 (G' g)
    nth_rw 1 [A.as_sum]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    obtain ⟨hm1, par_101⟩ := h_monic_17 m hm
    obtain ⟨-, he, -, hr⟩ := key m
    have hsplit : padic_polynomial_hom p K 𝒟.exists_section_derivative_matrix ^ g * monomial m (A.coeff m) -
        A.coeff m • (padic_polynomial_hom p K 𝒟.exists_section_derivative_matrix ^ (g - selected_term_count Isr_100 m) * ψ (monomial m 1)) =
        A.coeff m • ((aeval fun v ↦ if Isr_100 v then padic_polynomial_hom p K 𝒟.exists_section_derivative_matrix * X v else X v)
          (monomial m (1 : K)) - ψ (monomial m 1)) * padic_polynomial_hom p K 𝒟.exists_section_derivative_matrix ^ (g - selected_term_count Isr_100 m) := by
      have parabolic_automorphism_and_mul_inv : (monomial m (A.coeff m) : AnalyticCoordinateData K 2 ι) = A.coeff m • monomial m (1 : K) := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [parabolic_automorphism_and_mul_inv, he, ← pow_sub_mul_pow _ par_101]
      simp only [smul_eq_C_mul]
      ring
    rw [hsplit, Algebra.smul_mul_assoc]
    refine Submodule.smul_mem _ _ (mul_weight_filtration_mono H ?_ (mul_mem_mul_weight_filtration hr (pow_mem_weight_filtration_4 h_loc_16857 _)))
    rw [Nat.cast_sub par_101]
    nlinarith

end w_arith.scalar_extension_condition_1.EffectiveForm_1
