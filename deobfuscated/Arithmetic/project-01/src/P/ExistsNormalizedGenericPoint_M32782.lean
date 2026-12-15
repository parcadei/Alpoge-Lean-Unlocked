module
public import P.NonzeroCoeffVanishingCriterion_M13269

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open MvPolynomial Matrix Height
open w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1 (projective_point_field_condition coefficient_height)
open Fintype (card)

namespace coefficient_bound_7

lemma mul_108 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {X b : ℕ}
    {p : MvPolynomial σ ℤ} (h : projective_point_field_condition X b p) : projective_point_field_condition X b (rename f p) := by
  classical
  refine ⟨(totalDegree_rename_le f p).trans h.1, le_of_eq_of_le ?_ h.2⟩
  unfold coefficient_height
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simp [coeff_rename_mapDomain f hf]

lemma projective_condition_variable_sub_one {τ : Type} (k : τ) {X b : ℕ} (hX : 2 ≤ X) (hb : 1 ≤ b) :
    projective_point_field_condition X b (MvPolynomial.X k - 1 : MvPolynomial τ ℤ) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans ?_, ?_⟩
  · simp [totalDegree_X, hb]
  · have hsub : (MvPolynomial.X k - 1 : MvPolynomial τ ℤ).support ⊆ {Finsupp.single k 1, 0} := by
      intro e he
      rw [mem_support_iff] at he
      by_contra eva_108
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at eva_108
      simp [coeff_X, coeff_one, Ne.symm eva_108.1, Ne.symm eva_108.2] at he
    have hcoeff : ∀ e, ((MvPolynomial.X k - 1 : MvPolynomial τ ℤ).coeff e).natAbs ≤ 1 := by
      intro e
      simp only [coeff_sub, coeff_X, coeff_one]
      split_ifs <;> simp_all
    calc coefficient_height (MvPolynomial.X k - 1 : MvPolynomial τ ℤ)
        ≤ ∑ e ∈ ({Finsupp.single k 1, 0} : Finset (τ →₀ ℕ)),
            ((MvPolynomial.X k - 1 : MvPolynomial τ ℤ).coeff e).natAbs :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ _e ∈ ({Finsupp.single k 1, 0} : Finset (τ →₀ ℕ)), 1 := Finset.sum_le_sum fun e _ => hcoeff e
      _ ≤ 2 := by simp
      _ ≤ X := hX
      _ ≤ X ^ b := Nat.le_self_pow (by omega) X

lemma pderiv_rename_eq_zero_1 {σ τ : Type} {f : σ → τ} {t : τ} (h : ∀ s, f s ≠ t)
    (p : MvPolynomial σ ℤ) : pderiv t (rename f p) = 0 :=
  pderiv_eq_zero_of_notMem_vars fun ht => by
    obtain ⟨s, -, hs⟩ := mem_vars_rename f p ht
    exact h s hs

lemma sum_mul_pderiv_rename {σ τ : Type} [Fintype σ] [Fintype τ] {f : σ → τ}
    (hf : Function.Injective f) (x v : τ → ℚ) (p : MvPolynomial σ ℤ) :
    ∑ t, aeval x (pderiv t (rename f p)) * v t = ∑ s, aeval (x ∘ f) (pderiv s p) * v (f s) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun t ht => ?_) fun s => ?_).symm
  · rw [pderiv_rename_eq_zero_1 (fun s hs => ht ⟨s, hs⟩), map_zero, zero_mul]
  · rw [pderiv_rename hf, aeval_rename]


section System
variable {ι β : Type}

def exi_109 (x : ι → ℚ) (I : β → ι) : β ⊕ (ι ⊕ Unit) → ℚ :=
  Sum.elim (x ∘ I) (Sum.elim x fun _ => 1)

def exists_realization_with_prescribed_basis (l : ι) : Option β → β ⊕ (ι ⊕ Unit) := fun o => o.elim (.inr (.inl l)) .inl

def presentation_relation (P : ι → MvPolynomial (Option β) ℤ) : ι ⊕ Unit → MvPolynomial (β ⊕ (ι ⊕ Unit)) ℤ :=
  Sum.elim (fun l => rename (exists_realization_with_prescribed_basis l) (P l)) fun _ => MvPolynomial.X (.inr (.inr ())) - 1

def tangent_1 [DecidableEq β] (N : Matrix β ι ℚ) : Matrix β (β ⊕ (ι ⊕ Unit)) ℚ :=
  of fun b => Sum.elim (fun c => if b = c then 1 else 0) (Sum.elim (N b) fun _ => 0)

lemma injective_coordinate_index (l : ι) : Function.Injective (exists_realization_with_prescribed_basis (β := β) l) := by
  rintro (_ | c) (_ | c') h <;> simp_all [exists_realization_with_prescribed_basis]

lemma generic_point_comp_option (x : ι → ℚ) (I : β → ι) (l : ι) :
    exi_109 x I ∘ exists_realization_with_prescribed_basis l = fun o : Option β => o.elim (x l) (x ∘ I) := by
  funext o
  cases o <;> rfl

lemma generic_point_complement_jacobian [Fintype ι] [DecidableEq ι] (x : ι → ℚ) (I : β → ι)
    (P : ι → MvPolynomial (Option β) ℤ)
    (h : ∀ l, aeval (fun o : Option β => o.elim (x l) (x ∘ I)) (pderiv none (P l)) ≠ 0) :
    aeval (exi_109 x I) (w_arith.V.CoprimeSumHypotheses.complement_jacobian (presentation_relation P)) ≠ 0 := by
  have hdiag : (aeval (exi_109 x I)).mapMatrix (of fun i j => pderiv (.inr j) (presentation_relation P i)) =
      diagonal (Sum.elim (fun l => aeval (fun o : Option β => o.elim (x l) (x ∘ I))
        (pderiv none (P l))) fun _ => 1) := by
    ext i j
    rcases i with l | ⟨⟩ <;> rcases j with l' | ⟨⟩
    · by_cases hl : l = l'
      · subst hl
        simp only [AlgHom.mapMatrix_apply, map_apply, of_apply, presentation_relation, Sum.elim_inl,
          diagonal_apply_eq]
        rw [show (Sum.inr (Sum.inl l) : β ⊕ (ι ⊕ Unit)) = exists_realization_with_prescribed_basis l none from rfl,
          pderiv_rename (injective_coordinate_index l), aeval_rename, generic_point_comp_option]
      · have eva_108 : ∀ o, exists_realization_with_prescribed_basis (β := β) l o ≠ .inr (.inl l') := by
          rintro (_ | c) ho <;> simp_all [exists_realization_with_prescribed_basis]
        simp [presentation_relation, pderiv_rename_eq_zero_1 eva_108, hl]
    · have eva_108 : ∀ o, exists_realization_with_prescribed_basis (β := β) l o ≠ .inr (.inr ()) := by
        rintro (_ | c) ho <;> simp [exists_realization_with_prescribed_basis] at ho
      simp [presentation_relation, pderiv_rename_eq_zero_1 eva_108]
    · simp [presentation_relation]
    · simp [presentation_relation]
  rw [w_arith.V.CoprimeSumHypotheses.complement_jacobian, AlgHom.map_det, hdiag, det_diagonal, Fintype.prod_sum_type]
  simpa using Finset.prod_ne_zero_iff.mpr fun l _ => h l

lemma padic_derivation_matrix_identity [Fintype β] [DecidableEq β] (U : Matrix β ι ℚ) (I : β → ι)
    (dif_105 : (of fun b c => U b (I c)).det ≠ 0) (l : ι) (padic_field_derivation : ℚ) (D : β → ℚ)
    (h : ∀ b, padic_field_derivation * U b l + ∑ c, D c * U b (I c) = 0) (a : β) :
    padic_field_derivation * ((of fun b c => U b (I c))⁻¹ * U) a l + D a = 0 := by
  set M := (of fun b c => U b (I c))⁻¹
  have h_mem_252 : M * of (fun b c => U b (I c)) = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr dif_105)
  have key : ∀ c, ∑ b, M a b * U b (I c) = if a = c then 1 else 0 := fun c => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h_mem_252 a) c
  have e2 : ∑ b, ∑ c, M a b * (D c * U b (I c)) = D a := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ b c, M a b * (D c * U b (I c)) = D c * (M a b * U b (I c)) from
      fun _ _ => by ring, ← Finset.mul_sum, key]
    simp
  calc padic_field_derivation * (M * U) a l + D a = ∑ b, M a b * (padic_field_derivation * U b l + ∑ c, D c * U b (I c)) := by
        rw [Matrix.mul_apply, Finset.mul_sum, ← e2]
        simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_congr rfl fun _ _ => by ring
    _ = 0 := by simp [h]

end System

end coefficient_bound_7

open coefficient_bound_7 in
theorem coefficient_bound_2 : coefficient_bound_7 := by
  classical
  intro h_arg_185 h_loc_24042 hTypes a X L m J ι β _ _ _ x U I P ha h_ne_zero_72 hι hX blo_104 hx hhx hI dif_105 hP hT hG
  obtain ⟨continuous_matrix_eq, differential_eq⟩ := h_loc_24042
  have exh_100 : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have h_loc_7132 : 0 < J := lt_of_lt_of_le (mul_pos (by positivity) exh_100) hT
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exfalso
    have h0 : rational_matrix_bound_3 x (empty_row_matrix ι) (empty_row_matrix ι) (J / a) :=
      continuous_matrix_eq ι ι Empty Empty β Empty x id (empty_row_matrix ι) U (empty_row_matrix ι) (empty_row_matrix ι) 0 0 1
        (Equiv.equivOfIsEmpty Empty β) (J / a) (J / a) le_rfl (by ext i; exact i.elim)
        (by ext i; exact i.elim) (by simp) hG
    have h1 := (differential_eq ι Empty x (empty_row_matrix ι) (J / a)).1.1 h0
    have h2 : 0 < J / a := div_pos h_loc_7132 (by exact_mod_cast ha)
    linarith
  set M := (of fun b c => U b (I c))⁻¹ with h_arg_5284
  have hM : M.det ≠ 0 := by
    rw [h_arg_5284, det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero dif_105
  have h_loc_12504 : One.matrix_coordinate_bound (exi_109 x I) (tangent_1 (M * U)) (J / a) := by
    refine (differential_eq (β ⊕ (ι ⊕ Unit)) β (exi_109 x I) (tangent_1 (M * U)) (J / a)).2 ?_
    exact continuous_matrix_eq ι (β ⊕ (ι ⊕ Unit)) Empty Empty β β (exi_109 x I) (Sum.inr ∘ Sum.inl) (empty_row_matrix ι) U
      (empty_row_matrix _) (tangent_1 (M * U)) 0 0 M (Equiv.refl β) _ _ le_rfl (by ext i; exact i.elim)
      (by ext b l; simp [tangent_1]) hM hG
  have hcard : card β + card (ι ⊕ Unit) ≤ 2 * a + 1 := by
    have := Fintype.card_le_of_injective I hI
    simp only [Fintype.card_sum, Fintype.card_unit]
    omega
  refine hTypes (2 * a + 1) a (2 ^ 2 ^ L) (2 ^ 2 ^ One.polynomial_degree_bound_3 (2 * a + 1) a L) m _
    (h_arg_185 (2 * a + 1) a L m ha h_ne_zero_72) β (ι ⊕ Unit) X (presentation_relation P) (exi_109 x I) (tangent_1 (M * U)) J
    Fintype.card_pos (by simp) hcard hX ?_ (generic_point_complement_jacobian x I P fun l => (hP l).2.2.1) ?_
    (fun b c => by simp [tangent_1]) ?_ hT ?_ h_loc_12504
  · rintro (l | ⟨⟩)
    · refine ⟨mul_108 (injective_coordinate_index l) (hP l).1, ?_⟩
      simp only [presentation_relation, Sum.elim_inl]
      rw [aeval_rename, generic_point_comp_option]
      exact (hP l).2.1
    · exact ⟨projective_condition_variable_sub_one _ hX Nat.one_le_two_pow, by simp [presentation_relation, exi_109]⟩
  · rintro (b | l | ⟨⟩) <;> simp [exi_109, hx]
  · rintro b (l | ⟨⟩)
    · simp only [presentation_relation, Sum.elim_inl]
      rw [sum_mul_pderiv_rename (injective_coordinate_index l), generic_point_comp_option, Fintype.sum_option]
      simp only [exists_realization_with_prescribed_basis, Option.elim_none, Option.elim_some, tangent_1, of_apply, Sum.elim_inr,
        Sum.elim_inl, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      exact padic_derivation_matrix_identity U I dif_105 l _ _ (hP l).2.2.2 b
    · simp [presentation_relation, pderiv_X, tangent_1, Pi.single_apply]
  · have hsub : ∑ b, logHeight₁ (x (I b)) ≤ ∑ l, logHeight₁ (x l) := by
      rw [← Finset.sum_image (f := fun l => logHeight₁ (x l)) fun b _ c _ h => hI h]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun l _ _ => zero_le_logHeight₁ _
    simp only [Fintype.sum_sum_type, exi_109, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
      logHeight₁_one, Finset.sum_const_zero, add_zero]
    push_cast
    nlinarith

end w_arith.V.number_field_polynomial_2
