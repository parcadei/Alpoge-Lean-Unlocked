module
public import P.ProjectiveImageCriterion_M11438

@[expose] public section

noncomputable section
namespace w_arith.V.ValuationIntegralityCriterion

open NumberFieldPolynomials_2 NumberField Height MvPolynomial Module

namespace NumberFieldHypersurfaces

variable {ι B F : Type} [Fintype B] [Field F]

def monomial_value (c : B → F) (k : B → ℕ) : F := ∏ b, c b ^ k b

theorem monomial_value_add (c : B → F) (k m : B → ℕ) : monomial_value c (k + m) = monomial_value c k * monomial_value c m := by
  simp [monomial_value, pow_add, Finset.prod_mul_distrib]

theorem monomial_value_zero (c : B → F) : monomial_value c 0 = 1 := by
  simp [monomial_value]

theorem monomial_value_nsmul (c : B → F) (n : ℕ) (k : B → ℕ) : monomial_value c (n • k) = monomial_value c k ^ n := by
  simp only [monomial_value, Pi.smul_apply, smul_eq_mul, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun b _ => ?_
  rw [mul_comm, pow_mul]

theorem monomial_value_sum {α : Type} (c : B → F) (s : Finset α) (f : α → B → ℕ) :
    monomial_value c (∑ i ∈ s, f i) = ∏ i ∈ s, monomial_value c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [monomial_value_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, monomial_value_add, ih]

theorem monomial_value_single [DecidableEq B] (c : B → F) (b : B) : monomial_value c (Pi.single b 1) = c b := by
  rw [monomial_value, Fintype.prod_eq_single b (fun b' hb' => by simp [hb'])]
  simp

theorem monomial_value_weight_single [DecidableEq B] (c : B → F) (β : ι → B) (d : ι →₀ ℕ) :
    monomial_value c (Finsupp.weight (fun l => (Pi.single (β l) 1 : B → ℕ)) d) = ∏ i ∈ d.support, c (β i) ^ d i := by
  rw [Finsupp.weight_apply, Finsupp.sum, monomial_value_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [monomial_value_nsmul, monomial_value_single]

theorem eval_weighted_homogeneous_smul [DecidableEq B] {β : ι → B} {p : MvPolynomial ι ℤ} {k : B → ℕ}
    (hp : p.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) (c : B → F) (x : ι → F) :
    aeval (fun l => c (β l) * x l) p = monomial_value c k * aeval x p := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [← hp (mem_support_iff.mp hd), monomial_value_weight_single]
  simp only [mul_pow, Finset.prod_mul_distrib]
  ring

omit [Fintype B] in
theorem is_weighted_homogeneous_pderiv [DecidableEq B] [DecidableEq ι] {β : ι → B} {p : MvPolynomial ι ℤ} {k : B → ℕ}
    (hp : p.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) (l : ι) :
    (pderiv l p).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) (k - Pi.single (β l) 1) := by
  intro d hd
  rw [coeff_pderiv] at hd
  have h := hp (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single] at h
  simp only [one_smul] at h
  rw [← h, add_tsub_cancel_right]

omit [Fintype B] in
theorem weight_le_degree_of_pderiv_ne_zero [DecidableEq B] [DecidableEq ι] {β : ι → B} {p : MvPolynomial ι ℤ} {k : B → ℕ}
    (hp : p.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) {l : ι} (h0 : pderiv l p ≠ 0) :
    (Pi.single (β l) 1 : B → ℕ) ≤ k := by
  obtain ⟨d, hd⟩ := ne_zero_iff.mp h0
  rw [coeff_pderiv] at hd
  have h := hp (left_ne_zero_of_mul hd)
  rw [map_add, Finsupp.weight_single] at h
  simp only [one_smul] at h
  rw [← h]
  exact le_add_self

theorem weighted_derivative_scaling [DecidableEq B] [DecidableEq ι] {β : ι → B} {p : MvPolynomial ι ℤ} {k : B → ℕ}
    (hp : p.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) (c : B → F) (x : ι → F) (l : ι) :
    c (β l) * aeval (fun l => c (β l) * x l) (pderiv l p) = monomial_value c k * aeval x (pderiv l p) := by
  by_cases h0 : pderiv l p = 0
  · simp [h0]
  rw [eval_weighted_homogeneous_smul (is_weighted_homogeneous_pderiv hp l), ← mul_assoc, ← monomial_value_single c (β l), ← monomial_value_add,
    add_tsub_cancel_of_le (weight_le_degree_of_pderiv_ne_zero hp h0)]

theorem monomial_value_ne_zero {c : B → F} (hc : ∀ b, c b ≠ 0) (k : B → ℕ) : monomial_value c k ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun b _ => pow_ne_zero _ (hc b)

end NumberFieldHypersurfaces

open NumberFieldHypersurfaces

theorem projective_point_condition_mono_1 {ι B : Type} [DecidableEq B] {β : ι → B} {e e' : ℕ} (h : e ≤ e') {H : MvPolynomial ι ℤ}
    (hH : projective_point_field_condition β e H) : projective_point_field_condition β e' H :=
  ⟨hH.1, hH.2.1.trans h, fun α => (hH.2.2 α).trans h⟩

theorem projective_condition_variable_1 {ι B : Type} [DecidableEq B] (β : ι → B) {e : ℕ} (he : 1 ≤ e) (s : ι) : projective_point_field_condition β e (X s) := by
  refine ⟨⟨_, isWeightedHomogeneous_X ℤ _ s⟩, (totalDegree_X s).trans_le he, fun α => ?_⟩
  classical
  rw [coeff_X]
  split_ifs <;> simp [he]

theorem arithmetic_elimination_holds : arithmetic_elimination_condition_1 := by
  intro S ε hε hN
  by_cases hσ : IsEmpty S.σ
  ·
    refine ⟨0, fun _ => 0, fun F _ _ x v _ => Or.inr ?_⟩
    have : Subsingleton {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} :=
      ⟨fun a b => Subtype.ext (funext fun s => (hσ.false s).elim)⟩
    rw [logHeight_eq_zero_of_subsingleton]
    simp only [System.rhs, Finset.univ_eq_empty, Finset.sum_empty, zero_add, zero_mul, add_zero]
    exact mul_nonneg hε.le (Finset.sum_nonneg fun b _ => logHeight_nonneg _)
  obtain ⟨s₀⟩ := not_isEmpty_iff.mp hσ
  have key : ∀ b, ∃ s, (∃ t, S.β (.inl t) = b) → S.β (.inl s) = b := fun b => by
    by_cases h : ∃ t, S.β (.inl t) = b
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨s₀, fun h' => absurd h' h⟩
  choose lead hlead using key
  have hL : S.valid_leading_assignment lead := fun s => hlead _ ⟨s, rfl⟩
  obtain ⟨e, C, hB⟩ := hN lead hL
  refine ⟨max e 1, C, fun F _ _ x v hx => ?_⟩
  by_cases hz : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨X s, X_ne_zero s, projective_condition_variable_1 _ (le_max_right e 1) s, by simp [hs]⟩
  push Not at hz
  set c : S.B → F := fun b => (x (.inl (lead b)))⁻¹ with h_arg_3144
  have hc : ∀ b, c b ≠ 0 := fun b => inv_ne_zero (hz _)
  choose k hk using S.homogeneous
  have has_deriv_at_radial_eval : ∀ i l, aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
      (c (S.β l))⁻¹ * (monomial_value c (k i) * aeval x (pderiv l (S.ρ i))) := fun i l =>
    (eq_inv_mul_iff_mul_eq₀ (hc _)).mpr (weighted_derivative_scaling (hk i) c x l)
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have h_loc_1195 : S.CubicSplittingHeightData (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) := by
    refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
    · rw [eval_weighted_homogeneous_smul (hk i), h1, mul_zero]
    · have hM : (Matrix.of fun i j => aeval (fun l => c (S.β l) * x l) (pderiv (.inr j) (S.ρ i))) =
          Matrix.diagonal (fun i => monomial_value c (k i)) * (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))) *
            Matrix.diagonal (fun j => (c (S.β (.inr j)))⁻¹) := by
        ext i j
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, has_deriv_at_radial_eval]
        ring
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => monomial_value_ne_zero hc _) h2)
        (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hc _))
    · beta_reduce
      rw [h3]
      split_ifs with h
      · subst h
        simp [hc]
      · simp
    · beta_reduce
      have h_loc_5629 : ∀ l, c (S.β l) / c (S.β (.inl s)) * v s l * aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
          ((c (S.β (.inl s)))⁻¹ * monomial_value c (k i)) * (v s l * aeval x (pderiv l (S.ρ i))) := fun l => by
        rw [has_deriv_at_radial_eval]
        have := hc (S.β l)
        field_simp
      rw [Finset.sum_congr rfl fun l _ => h_loc_5629 l, ← Finset.mul_sum, h4, mul_zero]
  have h_loc_23042 : S.leading_coordinate_condition_1 lead (fun l => c (S.β l) * x l) := by
    refine ⟨fun s => mul_ne_zero (hc _) (hz s), fun s => ?_⟩
    simp only [hL s, h_arg_3144]
    exact inv_mul_cancel₀ (hz _)
  rcases hB F _ _ h_loc_1195 h_loc_23042 with hE | hle
  ·
    obtain ⟨H, h_ne_zero_173, hHs, h_loc_9833⟩ := hE
    refine Or.inl ⟨H, h_ne_zero_173, projective_point_condition_mono_1 (le_max_left e 1) hHs, ?_⟩
    obtain ⟨trace_projected_ad_mul_ad, h_loc_3057⟩ := hHs.1
    have hs := eval_weighted_homogeneous_smul (β := S.β ∘ Sum.inl) h_loc_3057 c (x ∘ Sum.inl)
    have hs' : aeval ((fun l => c (S.β l) * x l) ∘ Sum.inl) H = monomial_value c trace_projected_ad_mul_ad * aeval (x ∘ Sum.inl) H := hs
    rw [h_loc_9833] at hs'
    exact (mul_eq_zero.mp hs'.symm).resolve_left (monomial_value_ne_zero hc _)
  · right
    have hP : S.min_115 (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) = S.min_115 v := by
      funext I
      have hM : (Matrix.of fun s t => c (S.β (I.1 t)) / c (S.β (.inl s)) * v s (I.1 t)) =
          Matrix.diagonal (fun s => (c (S.β (.inl s)))⁻¹) * (Matrix.of fun s t => v s (I.1 t)) *
            Matrix.diagonal (fun t => c (S.β (.inl t))) := by
        ext s t
        have hI : S.β (I.1 t) = S.β (.inl t) := congrFun I.2 t
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hI]
        ring
      simp only [System.min_115]
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_comm,
        ← mul_assoc, ← Finset.prod_mul_distrib]
      simp [hc]
    have hH : ∀ b, fib_104 S.β (fun l => c (S.β l) * x l) b = fib_104 S.β x b := fun b => by
      simp only [fib_104]
      rw [show (fun l : {l // S.β l = b} => c (S.β l.1) * x l.1) = c b • fun l : {l // S.β l = b} => x l.1 from
        funext fun l => by simp [l.2]]
      exact logHeight_smul_eq_logHeight _ (hc b)
    have hR : S.rhs ε C (fun l => c (S.β l) * x l) = S.rhs ε C x := by
      simp only [System.rhs, hH]
    rw [← hP, ← hR]
    exact hle

end w_arith.V.ValuationIntegralityCriterion
