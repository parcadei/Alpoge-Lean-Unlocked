module
public import P.RationalEvalOfProjectiveValuation_M45519
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.polynomial_bound_of_field_lift
open MvPolynomial w_arith.V.EffectiveForm_1

variable (S : SmoothHomogeneousPresentation)

private theorem degree_height_aeval_le {σ τ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 a P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, Bounded_1 b (f i)) : Bounded_1 (a + a * b) (aeval f P) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ a b P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem effective_form_bound_mono {σ : Type} {a b : ℕ} {P : MvPolynomial σ ℤ} (hab : a ≤ b) (hP : Bounded_1 a P) :
    Bounded_1 b P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ a b P P).1 hab hP

private theorem degree_coeff_bound_variable {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : Bounded_1 b (X i : MvPolynomial σ ℤ) :=
  effective_form_bound_mono hb ((bombieri_lang_height_conjecture_holds_1 σ σ b b (X i) (X i)).2.2.1 i)

private theorem aeval_aeval {σ τ B : Type} [CommRing B] (F : σ → MvPolynomial τ ℤ) (y : τ → B)
    (P : MvPolynomial σ ℤ) : aeval y (aeval F P) = aeval (fun i => aeval y (F i)) P := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem specialize_option_relation {R : Type} [CommRing R] [Algebra S.k R] {θ : S.k} {j : Fin S.G.n} {l : Fin (S.r + 1)}
    {q : MvPolynomial (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) ℤ}
    (hq : aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q = S.G.law j l)
    (u v : Fin (S.r + 1) → R) :
    aeval (Sum.elim u v) (S.G.law j l) = aeval (fun o => Option.elim o (algebraMap S.k R θ) (Sum.elim u v)) q := by
  rw [← hq]
  have h := congrArg (fun φ : MvPolynomial (Option (Fin (S.r + 1) ⊕ Fin (S.r + 1))) ℤ →ₐ[ℤ] R => φ q)
    (MvPolynomial.comp_aeval (R := ℤ) (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X)
      ((aeval (Sum.elim u v) : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k →ₐ[S.k] R).restrictScalars ℤ))
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h
  rw [h]
  refine congrArg (fun f => aeval f q) (funext fun o => ?_)
  rcases o with _ | o <;> simp

theorem frame_bound_of_trdeg {g M : ℕ} {θ : S.k} (hS : S.homogeneous_chart_data g θ) (h_le_8841 : g ≤ M) (hM : 1 ≤ M) {κ : Type}
    (c : κ → S.E) (A : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ κ) ℤ) (hA : ∀ l, Bounded_1 M (A l))
    (j₀ j₁ j₂ : Fin S.G.n) (definable_of_reindexed_polynomials e cartier_operator_of_perfect_field v : Fin (S.r + 1) → S.E)
    (h_loc_4405 : ∀ i, cartier_operator_of_perfect_field i = aeval (Sum.elim e definable_of_reindexed_polynomials) (S.G.law j₀ i))
    (wed_100 : ∀ m, v m = aeval (Sum.elim (fun l' => aeval (Sum.elim e cartier_operator_of_perfect_field) (S.G.law j₁ l')) c) (A m))
    (W : Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1))) → S.E)
    (hW : ∀ p, W p = Option.elim p (algebraMap S.k S.E θ) (Sum.elim c (Sum.elim definable_of_reindexed_polynomials e))) :
    ∃ U : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ,
      (∀ l, Bounded_1 (5 * M ^ 4) (U l)) ∧
      (∀ l, ∃ filtered_power_submodule : MvPolynomial (Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ, Bounded_1 (5 * M ^ 4) filtered_power_submodule ∧
        aeval W filtered_power_submodule = aeval (Sum.elim e W) (U l)) ∧
      ∀ (R : Type) [CommRing R] [Algebra S.k R] [Algebra S.E R] [IsScalarTower S.k S.E R]
        (x : Fin (S.r + 1) → R) l,
        aeval (Sum.elim x fun p => algebraMap S.E R (W p)) (U l) =
          aeval (Sum.elim (fun m => aeval (Sum.elim (fun l' =>
            aeval (Sum.elim x fun i => algebraMap S.E R (cartier_operator_of_perfect_field i)) (S.G.law j₁ l')) fun i => algebraMap S.E R (c i))
              (A m)) fun m => algebraMap S.E R (v m)) (S.G.law j₂ l) := by
  classical
  obtain ⟨_, -, hL⟩ := hS
  choose q hq h_loc_5649 using hL
  let analytic_ideal_condition_1 : Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1))) →
      MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ := fun p => X (Sum.inr p)
  let h_loc_18 : Fin S.G.n → Fin (S.r + 1) →
      (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ) →
      (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ) →
      MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun j l u w => aeval (fun o => Option.elim o (analytic_ideal_condition_1 none) (Sum.elim u w)) (q j l)
  let log_104 : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => analytic_ideal_condition_1 (some (Sum.inr (Sum.inr l)))
  let xU : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => analytic_ideal_condition_1 (some (Sum.inr (Sum.inl l)))
  let h_loc_6786 : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => h_loc_18 j₀ l log_104 xU
  let generator_u_ne_zero : (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ) →
      Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun u m => aeval (Sum.elim u fun i => analytic_ideal_condition_1 (some (Sum.inl i))) (A m)
  let successor_relation_term := generator_u_ne_zero fun l => h_loc_18 j₁ l log_104 h_loc_6786
  let U : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ :=
    fun l => h_loc_18 j₂ l (generator_u_ne_zero fun l' => h_loc_18 j₁ l' (fun i => X (Sum.inl i)) h_loc_6786) successor_relation_term
  have hq' : ∀ j l, Bounded_1 M (q j l) := fun j l => effective_form_bound_mono h_le_8841 (hq j l)
  have h_loc_11455 : ∀ {b : ℕ}, 1 ≤ b → ∀ j l u w, (∀ i, Bounded_1 b (u i)) → (∀ i, Bounded_1 b (w i)) →
      Bounded_1 (M + M * b) (h_loc_18 j l u w) := by
    intro b hb j l u w hu hw
    refine degree_height_aeval_le (hq' j l) _ fun o => ?_
    rcases o with _ | (i | i)
    · exact degree_coeff_bound_variable hb _
    · exact hu i
    · exact hw i
  have haU : ∀ {b : ℕ}, 1 ≤ b → ∀ u, (∀ i, Bounded_1 b (u i)) → ∀ m, Bounded_1 (M + M * b) (generator_u_ne_zero u m) := by
    intro b hb u hu m
    refine degree_height_aeval_le (hA m) _ fun o => ?_
    rcases o with i | i
    · exact hu i
    · exact degree_coeff_bound_variable hb _
  have h_loc_12912 : ∀ i, Bounded_1 (M + M * 1) (h_loc_6786 i) := fun i =>
    h_loc_11455 le_rfl j₀ i log_104 xU (fun _ => degree_coeff_bound_variable le_rfl _) fun _ => degree_coeff_bound_variable le_rfl _
  have hb1 : 1 ≤ M + M * 1 := by omega
  have h1 : ∀ i, Bounded_1 (M + M * (M + M * 1)) (h_loc_18 j₁ i log_104 h_loc_6786) := fun i =>
    h_loc_11455 hb1 j₁ i log_104 h_loc_6786 (fun _ => degree_coeff_bound_variable hb1 _) h_loc_12912
  have h_loc_21736 : ∀ i, Bounded_1 (M + M * (M + M * 1)) (h_loc_18 j₁ i (fun i => X (Sum.inl i)) h_loc_6786) := fun i =>
    h_loc_11455 hb1 j₁ i _ h_loc_6786 (fun _ => degree_coeff_bound_variable hb1 _) h_loc_12912
  have hb2 : 1 ≤ M + M * (M + M * 1) := by omega
  have h2 : ∀ m, Bounded_1 (M + M * (M + M * (M + M * 1))) (successor_relation_term m) := haU hb2 _ h1
  have h2' : ∀ m, Bounded_1 (M + M * (M + M * (M + M * 1))) (generator_u_ne_zero (fun l' => h_loc_18 j₁ l' (fun i => X (Sum.inl i)) h_loc_6786) m) :=
    haU hb2 _ h_loc_21736
  have h_mem_2364 : 1 ≤ M + M * (M + M * (M + M * 1)) := by omega
  have h3 : ∀ l, Bounded_1 (M + M * (M + M * (M + M * (M + M * 1)))) (U l) := fun l => h_loc_11455 h_mem_2364 j₂ l _ _ h2' h2
  have hle : M + M * (M + M * (M + M * (M + M * 1))) ≤ 5 * M ^ 4 := by
    have h2 : M ≤ M ^ 2 := by nlinarith
    have h3 : M ^ 2 ≤ M ^ 3 := by nlinarith
    have h4 : M ^ 3 ≤ M ^ 4 := by nlinarith
    nlinarith
  refine ⟨U, fun l => effective_form_bound_mono hle (h3 l), fun l => ?_, fun R _ _ _ _ x l => ?_⟩
  · refine ⟨rename (Sum.elim (fun i => some (Sum.inr (Sum.inr i))) id) (U l),
      (bombieri_lang_height_conjecture_holds_1 _ _ _ 0 (U l) (U l)).2.2.2.2.2.2.2.2.2.1 (effective_form_bound_mono hle (h3 l)) _, ?_⟩
    rw [aeval_rename]
    refine congrArg (fun f => aeval f (U l)) (funext fun s => ?_)
    rcases s with i | p
    · simp [hW]
    · rfl
  · set h_loc_20627 := (aeval (Sum.elim x fun p => algebraMap S.E R (W p)) :
      MvPolynomial (Fin (S.r + 1) ⊕ Option (κ ⊕ (Fin (S.r + 1) ⊕ Fin (S.r + 1)))) ℤ →ₐ[ℤ] R)
    have hθ : h_loc_20627 (analytic_ideal_condition_1 none) = algebraMap S.k R θ := by
      simp [h_loc_20627, analytic_ideal_condition_1, hW, IsScalarTower.algebraMap_apply S.k S.E R]
    have hF : ∀ j l u w,
        h_loc_20627 (h_loc_18 j l u w) = aeval (Sum.elim (fun i => h_loc_20627 (u i)) fun i => h_loc_20627 (w i)) (S.G.law j l) := by
      intro j l u w
      rw [specialize_option_relation S (h_loc_5649 j l)]
      change h_loc_20627 (aeval _ (q j l)) = _
      rw [aeval_aeval]
      refine congrArg (fun f => aeval f (q j l)) (funext fun o => ?_)
      rcases o with _ | (i | i)
      · exact hθ
      · rfl
      · rfl
    have haF : ∀ u m, h_loc_20627 (generator_u_ne_zero u m) = aeval (Sum.elim (fun i => h_loc_20627 (u i)) fun i => algebraMap S.E R (c i)) (A m) := by
      intro u m
      change h_loc_20627 (aeval _ (A m)) = _
      rw [aeval_aeval]
      refine congrArg (fun f => aeval f (A m)) (funext fun o => ?_)
      rcases o with i | i
      · rfl
      · simp [h_loc_20627, analytic_ideal_condition_1, hW]
    have hE : ∀ j l (u w : Fin (S.r + 1) → S.E), aeval (Sum.elim (fun i => algebraMap S.E R (u i))
        fun i => algebraMap S.E R (w i)) (S.G.law j l) = algebraMap S.E R (aeval (Sum.elim u w) (S.G.law j l)) := by
      intro j l u w
      rw [← aeval_algebraMap_apply]
      refine congrArg (fun f => aeval f (S.G.law j l)) (funext fun s => ?_)
      rcases s with i | i <;> rfl
    have h_loc_7448 : ∀ i, h_loc_20627 (h_loc_6786 i) = algebraMap S.E R (cartier_operator_of_perfect_field i) := by
      intro i
      rw [hF, h_loc_4405 i, ← hE]
      refine congrArg (fun f => aeval f (S.G.law j₀ i)) (funext fun s => ?_)
      rcases s with i | i <;> simp [h_loc_20627, log_104, xU, analytic_ideal_condition_1, hW]
    have hv' : ∀ m, h_loc_20627 (successor_relation_term m) = algebraMap S.E R (v m) := by
      intro m
      rw [haF, wed_100 m, ← aeval_algebraMap_apply]
      refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
      rcases s with i | i
      · simp only [Sum.elim_inl, Function.comp_apply]
        rw [hF, ← hE]
        refine congrArg (fun f => aeval f (S.G.law j₁ i)) (funext fun s => ?_)
        rcases s with i | i
        · simp [h_loc_20627, log_104, analytic_ideal_condition_1, hW]
        · exact h_loc_7448 i
      · rfl
    change h_loc_20627 (h_loc_18 j₂ l _ successor_relation_term) = _
    rw [hF]
    refine congrArg (fun f => aeval f (S.G.law j₂ l)) (funext fun s => ?_)
    rcases s with m | m
    · simp only [Sum.elim_inl]
      rw [haF]
      refine congrArg (fun f => aeval f (A m)) (funext fun s => ?_)
      rcases s with i | i
      · simp only [Sum.elim_inl]
        rw [hF]
        refine congrArg (fun f => aeval f (S.G.law j₁ i)) (funext fun s => ?_)
        rcases s with i | i
        · simp [h_loc_20627]
        · exact h_loc_7448 i
      · rfl
    · exact hv' m

end Corollaries_1.LogCotangent_1.polynomial_bound_of_field_lift
