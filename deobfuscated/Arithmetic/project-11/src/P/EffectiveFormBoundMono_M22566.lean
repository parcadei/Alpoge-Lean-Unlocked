import P.PresentationMatrixData_M52375

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
open w_arith MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 NumberFieldPolynomials_7.FiltrationBreakpoints NumberFieldPolynomials_7.dedekind_domain_field_condition_2
open Fintype (card)

namespace polynomial_coefficient_condition_13

theorem effective_form_bound_mono (hB : bombieri_lang_height_conjecture_1) {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : g ≤ g')
    (hP : Bounded_1 g P) : Bounded_1 g' P := (hB ι ι g g' P P).1 h hP

theorem degree_coeff_bound_variable (hB : bombieri_lang_height_conjecture_1) {ι : Type} (i : ι) : Bounded_1 1 (X i : MvPolynomial ι ℤ) :=
  (hB ι ι 0 0 0 0).2.2.1 i

theorem bounded_zero_1 (hB : bombieri_lang_height_conjecture_1) {ι : Type} (g : ℕ) : Bounded_1 g (0 : MvPolynomial ι ℤ) :=
  (hB ι ι g g 0 0).2.1

theorem bounded_of_variable_or_constant (hB : bombieri_lang_height_conjecture_1) {ι : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial ι ℤ) := by
  simpa using (hB ι ι g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem bounded_neg (hB : bombieri_lang_height_conjecture_1) {ι : Type} {g : ℕ} {P : MvPolynomial ι ℤ}
    (hP : Bounded_1 g P) :
    Bounded_1 g (-P) := (hB ι ι g g P P).2.2.2.2.1 hP

theorem bounded_add_2 (hB : bombieri_lang_height_conjecture_1) {ι : Type} {g : ℕ} {P Q : MvPolynomial ι ℤ}
    (hP : Bounded_1 g P)
    (hQ : Bounded_1 g Q) : Bounded_1 (g + 1) (P + Q) := (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ

theorem bounded_pderiv_3 (hB : bombieri_lang_height_conjecture_1) {ι : Type} [DecidableEq ι] {g : ℕ} {P : MvPolynomial ι ℤ}
    (hP : Bounded_1 g P) (i : ι) : Bounded_1 (2 * g) (pderiv i P) := by
  convert (hB ι ι g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem bounded_rename_of_le (hB : bombieri_lang_height_conjecture_1) {ι τ : Type} {g : ℕ} {P : MvPolynomial ι ℤ} (f : ι → τ)
    (hP : Bounded_1 g P) : Bounded_1 g (rename f P) := (hB ι τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem bounded_det_2 (hB : bombieri_lang_height_conjecture_1) {ι τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial ι ℤ)) (h : ∀ i j, Bounded_1 g (M i j)) :
    Bounded_1 (card τ * (g + card τ)) M.det := (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem bounded_coeff_sum_equiv_1 (hB : bombieri_lang_height_conjecture_1) {ι τ : Type} {g : ℕ} (R : MvPolynomial (ι ⊕ τ) ℤ)
    (hR : Bounded_1 g R)
    (a : ι →₀ ℕ) : Bounded_1 g ((sumAlgEquiv ℤ ι τ R).coeff a) :=
        (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR a

theorem auxiliary_degree_bounds {N g W D l' : ℕ} : g ≤ reconstruction_degree_sum_bound N g W D l' := by
  unfold reconstruction_degree_sum_bound polynomial_degree_bound
  have : g ≤ (N + 1) * (2 * g + N + 2) := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  omega

theorem quadratic_le_auxiliary_degree {N g W D l' a : ℕ} (ha : a ≤ N) : a * (2 * g + a) + 2 ≤
    reconstruction_degree_sum_bound N g W D l' := by
  unfold reconstruction_degree_sum_bound polynomial_degree_bound
  have : a * (2 * g + a) ≤ (N + 1) * (2 * g + N + 2) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem eval_nested_clear_denominators {γ ι S : Type} [CommRing S] (c : γ → S) (y : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_sum_vars c y P = aeval (Sum.elim c y) P := by
  simp [eval_sum_vars, aeval_def, algebraMap_int_eq]

theorem aeval_rename_sum {γ ι Ξ S : Type} [CommRing S] (pt : ι → Ξ) (a : γ → S) (b : Ξ → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval (Sum.elim a b) (rename (Sum.map id pt) P) =
        eval_sum_vars a (b ∘ pt) P := by
  have h : Sum.elim a b ∘ Sum.map id pt = Sum.elim a (b ∘ pt) := by
    funext k
    cases k <;> rfl
  rw [aeval_rename, eval_nested_clear_denominators, h]

theorem transfer {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : bombieri_lang_height_conjecture_1) {G : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S}
    (hI : bounded_relation_transfer G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : Bounded_1 G P) (h0 : eval_sum_vars c₀ (q ∘ pt) P
        = 0) :
    eval_sum_vars c (v ∘ pt) P = 0 := by
  rw [← aeval_rename_sum]
  exact hI _ (bounded_rename_of_le hB _ hP) (by rw [aeval_rename_sum]; exact h0)

theorem evaluation_transfer_bound {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : bombieri_lang_height_conjecture_1) {G B : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S}
    (hI : bounded_relation_transfer G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : Bounded_1 B P) (h_lt_646 : B + 2 ≤ G) (p : Ξ)
    (hp : q p = eval_sum_vars c₀ (q ∘ pt) P) : eval_sum_vars c (v ∘ pt) P = v p := by
  have hb : Bounded_1 (B + 1) (rename (Sum.map id pt) P) :=
    bounded_rename_of_le hB _ (effective_form_bound_mono hB (by omega) hP)
  have hX : Bounded_1 (B + 1) (-X (Sum.inr p) : MvPolynomial (γ ⊕ Ξ) ℤ) :=
    bounded_neg hB (effective_form_bound_mono hB (by omega) (degree_coeff_bound_variable hB _))
  have h := hI _ (effective_form_bound_mono hB h_lt_646 (bounded_add_2 hB hb hX)) (by
    rw [map_add, map_neg, aeval_rename_sum, aeval_X, Sum.elim_inr, ← hp, add_neg_cancel])
  rw [map_add, map_neg, aeval_rename_sum, aeval_X, Sum.elim_inr, add_neg_eq_zero] at h
  exact h

theorem subst_eq_map_sum_equiv {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ) :
    MultivariateArithmetic.exponential_integrability_inequality.subst c P = map (aeval c).toRingHom (sumAlgEquiv ℤ τ γ (rename Sum.swap
        P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MultivariateArithmetic.exponential_integrability_inequality.subst]
  | add p q hp hq => simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

theorem coeff_subst_eq_aeval {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ)
    (m : τ →₀ ℕ) :
    (MultivariateArithmetic.exponential_integrability_inequality.subst c P).coeff m = aeval c ((sumAlgEquiv ℤ τ γ (rename Sum.swap
        P)).coeff m) := by
  rw [subst_eq_map_sum_equiv, coeff_map]
  rfl

theorem eval_subst_eq_nested_eval {γ τ S : Type} [CommRing S] (c : γ → S) (y : τ → S)
    (P : MvPolynomial (γ ⊕ τ) ℤ) :
    eval y (MultivariateArithmetic.exponential_integrability_inequality.subst c P) = eval_sum_vars c y P := by
  rw [eval_nested_clear_denominators]
  induction P using MvPolynomial.induction_on with
  | C a => simp [MultivariateArithmetic.exponential_integrability_inequality.subst]
  | add p q hp hq => simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp

theorem pderiv_aeval_sum_inr {γ τ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq τ] (c : γ → S) (j : τ)
    (P : MvPolynomial (γ ⊕ τ) ℤ) : pderiv j (MultivariateArithmetic.exponential_integrability_inequality.subst c P) =
        MultivariateArithmetic.exponential_integrability_inequality.subst c (pderiv (Sum.inr j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [MultivariateArithmetic.exponential_integrability_inequality.subst]
  | add p q hp hq => simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [MultivariateArithmetic.exponential_integrability_inequality.subst, map_mul, pderiv_mul, map_add] at *
    rw [hp]
    rcases k with a | b
    · simp [pderiv_X]
    · by_cases hb : b = j
      · subst hb; simp [pderiv_X]
      · simp [pderiv_X, hb]

theorem eval_complement_jacobian_subst {γ σ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq σ] {r : ℕ}
    (c : γ → S)
    (ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ) (y : σ ⊕ Fin r → S) :
    eval y (complement_jacobian fun i => MultivariateArithmetic.exponential_integrability_inequality.subst c (ρ i)) =
      eval_sum_vars c y (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
  have h : (complement_jacobian fun i => MultivariateArithmetic.exponential_integrability_inequality.subst c (ρ i)) =
      MultivariateArithmetic.exponential_integrability_inequality.subst c (Matrix.of
          fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
    rw [complement_jacobian, show MultivariateArithmetic.exponential_integrability_inequality.subst c (Matrix.of
        fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det =
      (aeval (Sum.elim (fun k => C (c k)) X) :
        MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ →ₐ[ℤ] MvPolynomial (σ ⊕ Fin r) S).toRingHom
        (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det from rfl, RingHom.map_det]
    congr 1
    funext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact pderiv_aeval_sum_inr c (Sum.inr j) (ρ i)
  rw [h, eval_subst_eq_nested_eval]

theorem eval_nested_identity_rows {γ σ S : Type} [CommRing S] [Fintype σ] [DecidableEq σ] [DecidableEq γ]
    (E : Finset σ)
    (R : σ → MvPolynomial (γ ⊕ σ) ℤ) (c : γ → S) (y : σ → S) :
    eval_sum_vars c y (Matrix.of
        fun i j => if i ∈ E then (if i = j then 1 else 0) else pderiv (Sum.inr j)
      (R i)).det = (Matrix.of
          fun i j => if i ∈ E then (if i = j then 1 else 0) else eval_sum_vars c y
          (pderiv (Sum.inr j) (R i))).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem pointed_field_matrix_relation {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' δ g W D l' : ℕ}
    {𝓛 : PointedFieldExtension σ r}
    {𝒩 : IndexedClassPresentation σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ} {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ} {q : Φ → ℚ}
    {nm : Ξ → Φ}
    (h : PresentationMatrixData 𝓛 𝒩 δ g W D l' x V A ν q nm) (l : σ ⊕ Fin r) : ∃ p, 𝒩.name.x l =
        some (nm p) := by
  have hl : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg IndexedCoordinateData.x h.names) l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hl
    exact absurd hl.symm (h.point.ne_zero l)
  | some φ =>
    obtain ⟨p, rfl⟩ := h.named (.inl l) φ hn
    exact ⟨p, rfl⟩

end polynomial_coefficient_condition_13

open polynomial_coefficient_condition_13 in
theorem polynomial_coefficient_condition_holds_2 : polynomial_coefficient_condition_13 := by
  intro hB σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 𝒩 x V A ν q nm c T v h hI wed_100 hT z
  classical
  choose pt exists_ad_nilpotent_eigenvector_of_row_pairings using pointed_field_matrix_relation h
  have hx : x = (q ∘ nm) ∘ pt := funext fun l => by
    have hl : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg IndexedCoordinateData.x h.names) l
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings l] at hl
    exact hl.symm
  have hz : z.x = (v ∘ nm) ∘ pt := funext fun l => by
    show (𝒩.name.x l).elim 0 v = _
    rw [exists_ad_nilpotent_eigenvector_of_row_pairings l]
    rfl
  have hG : g ≤ reconstruction_degree_sum_bound (card σ + r) g W D l' := auxiliary_degree_bounds
  refine ⟨fun l => ?_, hT, fun i => ⟨?_, ?_⟩, ?_, fun i hi => ?_, ?_⟩
  · rw [hz]
    exact wed_100 _
  · rw [hz]
    exact transfer hB hI pt _ (effective_form_bound_mono hB hG (h.size.2.2 i))
        (by rw [← hx]; exact h.point.zero i)
  · apply Finset.sup_le
    intro m hm
    by_contra hlt
    have e₀ := coeff_subst_eq_aeval 𝓛.c (𝓛.ρ i) m
    have e₁ := coeff_subst_eq_aeval c (𝓛.ρ i) m
    have h0 : aeval 𝓛.c ((sumAlgEquiv ℤ (σ ⊕ Fin r) 𝓛.γ (rename Sum.swap (𝓛.ρ i))).coeff
        m) = 0 := by
      rw [← e₀]
      by_contra eva_108
      exact hlt (le_trans (le_totalDegree (mem_support_iff.2 eva_108)) (h.degree i))
    have hQ := bounded_coeff_sum_equiv_1 hB _ (bounded_rename_of_le hB Sum.swap (h.size.2.2 i)) m
    have h1 := hI (rename Sum.inl _) (effective_form_bound_mono hB hG (bounded_rename_of_le hB Sum.inl hQ))
      (by rw [aeval_rename, Sum.elim_comp_inl]; exact h0)
    rw [aeval_rename, Sum.elim_comp_inl, ← e₁] at h1
    exact mem_support_iff.1 hm h1
  · obtain ⟨p, hp⟩ := h.jacobian
    have blo_104 := bounded_det_2 hB (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (𝓛.ρ i))
      (fun i _ => bounded_pderiv_3 hB (h.size.2.2 i) _)
    rw [Fintype.card_fin] at blo_104
    rw [eval_complement_jacobian_subst, hz, evaluation_transfer_bound hB hI pt _ blo_104 (quadratic_le_auxiliary_degree (by omega)) p
      (by rw [← hx, ← eval_complement_jacobian_subst, ← coe_aeval_eq_eval]; exact hp)]
    exact wed_100 _
  · have h0 : eval (x ∘ Sum.inl) (MultivariateArithmetic.exponential_integrability_inequality.subst 𝓛.c (𝓛.R i)) = 0 := by
      have h0 := h.point.etale.1 i hi
      rw [aeval_def, Subsingleton.elim (algebraMap ℚ ℚ) (RingHom.id ℚ)] at h0
      exact h0
    rw [eval_subst_eq_nested_eval, hx] at h0
    rw [hz]
    exact transfer hB hI (pt ∘ Sum.inl) _ (effective_form_bound_mono hB hG (h.size.2.1 i)) h0
  · obtain ⟨p, hp⟩ := h.etale
    have hE := bounded_det_2 hB (g := 2 * g) (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then
        (if i = j then (1 : MvPolynomial (𝓛.γ ⊕ σ) ℤ) else 0) else pderiv (Sum.inr j) (𝓛.R i))
      (fun i j => by
        simp only [Matrix.of_apply]
        split_ifs
        · exact bounded_of_variable_or_constant hB _
        · exact bounded_zero_1 hB _
        · exact bounded_pderiv_3 hB (h.size.2.1 i) _)
    rw [hx] at hp
    have e := evaluation_transfer_bound hB hI (pt ∘ Sum.inl) _ hE (quadratic_le_auxiliary_degree (by omega)) p
      (by rw [eval_nested_identity_rows]; exact hp)
    rw [hz, ← eval_nested_identity_rows]
    exact (congrArg IsUnit e).mpr (wed_100 (nm p))

end ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
