import P.PresentationMatrixData_M49779

noncomputable section
namespace w_arith.RelativeForm_1.ProjectiveImageCriterion
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.CoprimeSumHypotheses w_arith.One
open Fintype (card)
open w_arith.Variants_1.PrimeFamilyCompatibility.FiniteIndexData
variable {F : Type} [Field F]

namespace height_reduction_of_bombieri_lang

private theorem eval_nested_clear_denominators {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : eval_nested_mv_polynomial c x P = aeval (Sum.elim c x) P := by
  rw [aeval_def]
  rfl

private def filtration_estimate_of_indep {κ γ' ι Ψ : Type} : κ ⊕ (ι ⊕ Ψ) → ((κ ⊕ γ') ⊕ ι) ⊕ Ψ :=
  Sum.elim (fun k => .inl (.inl (.inl k))) (Sum.elim (fun l => .inl (.inr l)) .inr)

private theorem rational_height_bound_of_bombieri_lang (hB : bombieri_lang_height_conjecture_1) (hIQ : polynomial_atlas_condition_6) {κ γ' ι Ψ Φ S : Type} [Fintype Ψ]
    [CommRing S] (m e : ℕ) (extension_set_of_finset : κ → F) (c' : γ' → F) (x : ι → F) (cS : κ ⊕ γ' → S) (q : Φ → F) (v : Φ → S)
    (co : ι → Φ) (sym : Ψ → Φ) (num den : Ψ → MvPolynomial ((κ ⊕ γ') ⊕ ι) ℤ) (h_arg_3123 : q ∘ co = x)
    (hsym : ∀ f, Bounded_1 e (num f) ∧ Bounded_1 e (den f) ∧ eval_nested_mv_polynomial (Sum.elim extension_set_of_finset c') x (den f) ≠ 0 ∧
      eval_nested_mv_polynomial (Sum.elim extension_set_of_finset c') x (den f) * q (sym f) = eval_nested_mv_polynomial (Sum.elim extension_set_of_finset c') x (num f))
    (hunit : ∀ f, IsUnit (eval_nested_mv_polynomial cS (v ∘ co) (den f)) ∧
      v (sym f) * eval_nested_mv_polynomial cS (v ∘ co) (den f) = eval_nested_mv_polynomial cS (v ∘ co) (num f))
    (h_arg_8866 : ∀ h, Bounded_1 (2 * (m + 1) * (card Ψ * e + 1)) h → eval_nested_mv_polynomial (Sum.elim extension_set_of_finset c') x h = 0 →
      eval_nested_mv_polynomial cS (v ∘ co) h = 0) :
    bounded_relation_transfer m (Sum.elim extension_set_of_finset (q ∘ Sum.elim co sym)) (Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym)) := by
  have key := hIQ hB m e ((κ ⊕ γ') ⊕ ι) Ψ F S (Sum.elim (Sum.elim extension_set_of_finset c') x) (Sum.elim cS (v ∘ co)) num den
    (q ∘ sym) (v ∘ sym) (fun f => ⟨(hsym f).1, (hsym f).2.1⟩)
    (fun f => by
      rw [← eval_nested_clear_denominators, ← eval_nested_clear_denominators]
      exact ⟨(hsym f).2.2.1, (hsym f).2.2.2⟩)
    (fun f => by
      rw [← eval_nested_clear_denominators, ← eval_nested_clear_denominators, mul_comm]
      exact hunit f)
    (fun h hb h0 => by
      rw [← eval_nested_clear_denominators] at h0 ⊢
      exact h_arg_8866 h hb h0)
  have hy : Sum.elim (Sum.elim (Sum.elim extension_set_of_finset c') x) (q ∘ sym) ∘ filtration_estimate_of_indep = Sum.elim extension_set_of_finset (q ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f
    · rfl
    · exact (congrFun h_arg_3123 l).symm
    · rfl
  have hw : Sum.elim (Sum.elim cS (v ∘ co)) (v ∘ sym) ∘ filtration_estimate_of_indep =
      Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f <;> rfl
  intro h hb h0
  have hb' : Bounded_1 m (rename (filtration_estimate_of_indep (γ' := γ')) h) :=
    (hB (κ ⊕ (ι ⊕ Ψ)) (((κ ⊕ γ') ⊕ ι) ⊕ Ψ) m m h 0).2.2.2.2.2.2.2.2.2.1 hb _
  have := key _ hb' (by rw [aeval_rename, hy]; exact h0)
  rwa [aeval_rename, hw] at this

private theorem matrix_height_bound_of_bombieri_lang (hB : bombieri_lang_height_conjecture_1) {σ Φ ψ Ψ S : Type} [Fintype σ] [DecidableEq σ] [CommRing S]
    {s r r' δ g W D l' : ℕ} {𝓛 : PointedFieldExtension σ r} {c₀ : 𝓛.γ → F} {𝒩 : IndexedClassPresentation σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → F}
    {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F} {ν : Matrix (Fin r') (σ ⊕ Fin r) F}
    {q : Φ → F} {co : σ ⊕ Fin r → Φ} {sym : Ψ → Φ} {c : 𝓛.γ → S} {v : Φ → S}
    (h_loc_15316 : PresentationMatrixData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym)) (h_arg_3123 : q ∘ co = x)
    (h_arg_8866 : bounded_relation_transfer (reconstruction_degree_sum_bound (card σ + r) g W D l') (Sum.elim c₀ (q ∘ Sum.elim co sym))
      (Sum.elim c (v ∘ Sum.elim co sym))) (l : σ ⊕ Fin r) : (𝒩.name.x l).elim 0 v = v (co l) := by
  let m := reconstruction_degree_sum_bound (card σ + r) g W D l'
  have hF : 2 ≤ m := by simp only [m, reconstruction_degree_sum_bound]; omega
  have mono : ∀ (P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ) (a b : ℕ), a ≤ b → Bounded_1 a P → Bounded_1 b P :=
    fun P a b => (hB _ Empty a b P 0).1
  have hX : ∀ i : 𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ), Bounded_1 1 (X i : MvPolynomial _ ℤ) := (hB _ Empty 0 0 0 0).2.2.1
  have hx : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg IndexedCoordinateData.x h_loc_15316.names) l
  have h_loc_8304 : q (co l) = x l := congrFun h_arg_3123 l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hx
    have h0 : aeval (Sum.elim c₀ (q ∘ Sum.elim co sym)) (X (.inr (.inl l)) : MvPolynomial (𝓛.γ ⊕ _) ℤ) = 0 := by
      rw [aeval_X]
      exact h_loc_8304.trans hx.symm
    have := h_arg_8866 _ (mono _ 1 m (by omega) (hX _)) h0
    rw [aeval_X] at this
    exact this.symm
  | some φ =>
    rw [hn] at hx
    obtain ⟨p, hp⟩ := h_loc_15316.named (.inl l) φ hn
    subst hp
    let P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p) - X (.inr (.inl l))
    have hb : Bounded_1 m P := by
      let Y : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr (.inl l))
      let Z : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p)
      have hneg : Bounded_1 1 (-Y) := (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Y 0).2.2.2.2.1 (hX _)
      have log_height_add_le_of_finrank_le : Bounded_1 2 (Z + -Y) :=
        (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Z (-Y)).2.2.2.2.2.1 (hX _) hneg
      have hP : P = Z + -Y := sub_eq_add_neg _ _
      rw [hP]
      exact mono _ 2 m hF log_height_add_le_of_finrank_le
    have h0 : aeval (Sum.elim c₀ (q ∘ Sum.elim co sym)) P = 0 := by
      simp only [P, map_sub, aeval_X]
      exact sub_eq_zero.mpr (hx.trans h_loc_8304.symm)
    have := h_arg_8866 P hb h0
    simp only [P, map_sub, aeval_X] at this
    exact sub_eq_zero.mp this

end height_reduction_of_bombieri_lang

open height_reduction_of_bombieri_lang in
theorem bombieri_lang_height_reduction : height_reduction_of_bombieri_lang := by
  intro hB hIQ hE hC h_le_3895 hN σ γ' γ Φ ψ Ψ _ _ _ s r r' δ g e W D l' 𝓛 F _ c₀
    𝒩 𝓜 I c' wei_130 x V A ν q num den co sym hM
    h_arg_3123 h_loc_15316 hsym S _ c T Θ v hI hP hT hunit h_arg_8866
  have h_loc_4227 := rational_height_bound_of_bombieri_lang hB hIQ (reconstruction_degree_sum_bound (card σ + r) g W D l') e c₀ c' x (c ∘ wei_130) q v co sym num den
    h_arg_3123 hsym hunit h_arg_8866
  have hu : ∀ φ, IsUnit (v φ) := fun φ =>
    IsUnit.of_mul_eq_one _ ((hM S c T Θ v hI hP.1 hP.2.1 hP.2.2).2.1 φ)
  have hT' : ∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i := fun i =>
    (matrix_height_bound_of_bombieri_lang hB h_loc_15316 h_arg_3123 h_loc_4227 (.inl (𝓛.e i))).trans (hT i)
  exact ⟨hE hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ wei_130 ∘ Sum.inl) T v h_loc_15316 h_loc_4227 hu hT',
    hC hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ wei_130 ∘ Sum.inl) v h_loc_15316 h_loc_4227 hu,
    h_le_3895 hB hN σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ wei_130 ∘ Sum.inl) v h_loc_15316 h_loc_4227 hu⟩

end w_arith.RelativeForm_1.ProjectiveImageCriterion
