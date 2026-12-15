module
public import P.Value_M53349
public import P.AevalSpecializedLaw_M04989
public import P.SupAevalLeGrowthBound_M40460
public import P.AbsIntCastLe_M93038
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.compatibility_condition_2
open NumberField Height Module MvPolynomial

private theorem total_degree_aeval_le {R S σ τ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    {D : ℕ} (f : σ → MvPolynomial τ S) (hf : ∀ i, (f i).totalDegree ≤ D) (p : MvPolynomial σ R) :
    (aeval f p).totalDegree ≤ p.totalDegree * D := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  have height_bound_prod : (d.prod fun i k => f i ^ k).totalDegree ≤ (∑ i ∈ d.support, d i) * D :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left (d i) (hf i))).trans (Finset.sum_mul _ _ _).symm.le)
  have := le_totalDegree hd
  simp only [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  exact height_bound_prod.trans (Nat.mul_le_mul_right D this)

private def option_sum_reindex_2 {r : ℕ} : Option (Fin (r + 1) ⊕ Fin (r + 1)) → Fin (r + 1) ⊕ Option (Fin (r + 1))
  | none => Sum.inr none
  | some (Sum.inl i) => Sum.inl i
  | some (Sum.inr j) => Sum.inr (some j)

private def homogenize_second_block {r : ℕ} (q : MvPolynomial (Option (Fin (r + 1))) ℤ)
    (ql : Fin (r + 1) → MvPolynomial (Option (Fin (r + 1) ⊕ Fin (r + 1))) ℤ) :
    MvPolynomial (Fin (r + 1) ⊕ Option (Fin (r + 1))) ℤ :=
  aeval (fun o : Option (Fin (r + 1)) => o.elim (X (Sum.inr none)) fun l => rename option_sum_reindex_2 (ql l)) q

private theorem aeval_sum_eq_map_sum_alg_equiv {σ τ L : Type} [CommRing L] (b : τ → L) (P : MvPolynomial (σ ⊕ τ) ℤ) :
    aeval (Sum.elim X fun o => C (b o)) P =
      map (aeval b : MvPolynomial τ ℤ →ₐ[ℤ] L).toRingHom (sumAlgEquiv ℤ σ τ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [sumAlgEquiv_C_inl, MvPolynomial.algebraMap_apply]
  | add p p' hp hp' => simp only [map_add, hp, hp']
  | mul_X p o hp => rcases o with i | j <;> simp [hp, sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

private theorem polynomial_coordinate_substitution_1 {k L : Type} [Field k] [CommRing L] [Algebra k L] {θ : k} {r : ℕ}
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ)
    (ql : Fin (r + 1) → MvPolynomial (Option (Fin (r + 1) ⊕ Fin (r + 1))) ℤ) (y : Fin (r + 1) → L) :
    specialize_second_block (GeneratedCotangent_1.specialise_1 θ q)
        (fun l => aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) (ql l)) y =
      aeval (Sum.elim X fun o : Option (Fin (r + 1)) => C (o.elim (algebraMap k L θ) y)) (homogenize_second_block q ql) := by
  set H : Fin (r + 1) ⊕ Option (Fin (r + 1)) → MvPolynomial (Fin (r + 1)) L :=
    Sum.elim X fun o => C (o.elim (algebraMap k L θ) y)
  have h1 : ∀ p : MvPolynomial (Option (Fin (r + 1) ⊕ Fin (r + 1))) ℤ,
      aeval (Sum.elim X fun l' => C (y l'))
          (aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) p :
            MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) = aeval (H ∘ option_sum_reindex_2) p := by
    intro p
    have := congrArg (fun φ => φ p) (MvPolynomial.comp_aeval (R := ℤ)
      (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) =>
        (o.elim (C θ) X : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k))
      ((aeval (Sum.elim X fun l' => C (y l')) :
        MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k →ₐ[k] MvPolynomial (Fin (r + 1)) L).restrictScalars ℤ))
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at this
    rw [this]
    refine congrArg (fun f => (aeval f : MvPolynomial _ ℤ →ₐ[ℤ] MvPolynomial (Fin (r + 1)) L) p) (funext fun o => ?_)
    rcases o with _ | i | j <;> simp [H, option_sum_reindex_2, MvPolynomial.algebraMap_apply]
  have h2 := congrArg (fun φ => φ q) (MvPolynomial.comp_aeval (R := ℤ)
    (fun o : Option (Fin (r + 1)) => (o.elim (C θ) X : MvPolynomial (Fin (r + 1)) k))
    ((aeval fun l => aeval (Sum.elim X fun l' => C (y l'))
      (aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) (ql l) :
        MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
      MvPolynomial (Fin (r + 1)) k →ₐ[k] MvPolynomial (Fin (r + 1)) L).restrictScalars ℤ))
  have h3 := congrArg (fun φ => φ q) (MvPolynomial.comp_aeval (R := ℤ)
    (fun o : Option (Fin (r + 1)) => o.elim (X (Sum.inr none)) fun l => rename option_sum_reindex_2 (ql l))
    (aeval H : MvPolynomial (Fin (r + 1) ⊕ Option (Fin (r + 1))) ℤ →ₐ[ℤ] MvPolynomial (Fin (r + 1)) L))
  simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h2 h3
  simp only [specialize_second_block, GeneratedCotangent_1.specialise_1, homogenize_second_block]
  rw [h2, h3]
  refine congrArg (fun f => (aeval f : MvPolynomial _ ℤ →ₐ[ℤ] MvPolynomial (Fin (r + 1)) L) q) (funext fun o => ?_)
  rcases o with _ | l
  · simp [H, MvPolynomial.algebraMap_apply]
  · simp only [Option.elim_some, aeval_X, aeval_rename]
    exact h1 (ql l)

private theorem bounded_of_lift {τ : Type} {a b : ℕ} {p : MvPolynomial τ ℤ} (h : a ≤ b)
    (hp : w_arith.V.EffectiveForm_1.Bounded_1 a p) : w_arith.V.EffectiveForm_1.Bounded_1 b p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem mul_max_one_eq_sq (g : ℕ) : g * max g 1 = g ^ 2 := by
  rcases Nat.eq_zero_or_pos g with rfl | h
  · simp
  · rw [max_eq_left h, sq]

private theorem bounded_rational_family {g r : ℕ} {q : MvPolynomial (Option (Fin (r + 1))) ℤ}
    {ql : Fin (r + 1) → MvPolynomial (Option (Fin (r + 1) ⊕ Fin (r + 1))) ℤ} (hq : w_arith.V.EffectiveForm_1.Bounded_1 g q)
    (h_loc_8304 : ∀ l, w_arith.V.EffectiveForm_1.Bounded_1 g (ql l)) : w_arith.V.EffectiveForm_1.Bounded_1 (g ^ 2 + g) (homogenize_second_block q ql) := by
  have hf : ∀ o : Option (Fin (r + 1)), w_arith.V.EffectiveForm_1.Bounded_1 (max g 1)
      (o.elim (X (Sum.inr none)) fun l => rename option_sum_reindex_2 (ql l)) := by
    rintro (_ | l)
    · exact bounded_of_lift (le_max_right g 1) ((w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 (Fin (r + 1) ⊕ Option (Fin (r + 1)))
        (Fin (r + 1) ⊕ Option (Fin (r + 1))) 0 0 0 0).2.2.1 _)
    · obtain ⟨-, -, -, -, -, -, -, -, -, h_loc_25116, -⟩ := w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 _
        (Fin (r + 1) ⊕ Option (Fin (r + 1))) g g (ql l) (ql l)
      exact bounded_of_lift (le_max_left g 1) (h_loc_25116 (h_loc_8304 l) option_sum_reindex_2)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h_loc_9456, -⟩ := w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 _ _ g (max g 1) q q
  have := h_loc_9456 hq _ hf
  rwa [mul_max_one_eq_sq, add_comm] at this

theorem bounded_algebraic_family {g : ℕ} {k : Type} [Field k] {θ : k} {r : ℕ} {σ : MvPolynomial (Fin (r + 1)) k}
    {law : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k} (hσ : Sized_1 g θ σ)
    (h_loc_11455 : ∀ l, ∃ q, w_arith.V.EffectiveForm_1.Bounded_1 g q ∧
      aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = law l)
    {L : Type} [Field L] [Algebra k L] (y : Fin (r + 1) → L) : (specialize_second_block σ law y).totalDegree ≤ g ^ 2 := by
  obtain ⟨q, hq, rfl⟩ := hσ
  choose ql h_arg_677 h_loc_8304 using h_loc_11455
  obtain rfl : law = fun l => aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) (ql l) :=
    funext fun l => (h_loc_8304 l).symm
  rw [polynomial_coordinate_substitution_1]
  refine (total_degree_aeval_le (D := 1) _ (fun o => ?_) _).trans ?_
  · rcases o with i | o <;> simp [totalDegree_X]
  · rw [mul_one, homogenize_second_block]
    refine (total_degree_aeval_le (D := max g 1) _ (fun o => ?_) _).trans ?_
    · rcases o with _ | l
      · simp [totalDegree_X]
      · exact (totalDegree_rename_le _ _).trans ((h_arg_677 l).1.trans (le_max_left _ _))
    · rw [← mul_max_one_eq_sq]
      exact Nat.mul_le_mul_right _ hq.1

theorem bounded_polynomial_relation_1 {g : ℕ} {k : Type} [Field k] {θ : k} {r : ℕ}
    {σ : MvPolynomial (Fin (r + 1)) k} {law : Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k}
    {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) (h_loc_15469 : w_arith.V.EffectiveForm_1.Bounded_1 g μ)
    (hθ : aeval (fun _ => θ) μ = 0) (hσ : Sized_1 g θ σ)
    (h_loc_11455 : ∀ l, ∃ q, w_arith.V.EffectiveForm_1.Bounded_1 g q ∧
      aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = law l)
    {L : Type} [Field L] [NumberField L] [Algebra k L] (y : Fin (r + 1) → L) (b : Fin (r + 1)) (hb : y b = 1)
    {β : Type} [Finite β] (m : β → Fin (r + 1) →₀ ℕ) :
    logHeight (fun e => (specialize_second_block σ law y).coeff (m e)) ≤
      (g ^ 2 + g) * logHeight y + (g ^ 2 + g) * (g + 1) * finrank ℚ L := by
  have := Fintype.ofFinite β
  obtain ⟨q, hq, rfl⟩ := hσ
  choose ql h_arg_677 h_loc_8304 using h_loc_11455
  obtain rfl : law = fun l => aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) (ql l) :=
    funext fun l => (h_loc_8304 l).symm
  set t := algebraMap k L θ
  set w : Option (Fin (r + 1)) → L := fun o => o.elim t y
  set Q : (Fin (r + 1) →₀ ℕ) → MvPolynomial (Option (Fin (r + 1))) ℤ :=
    fun a => (sumAlgEquiv ℤ (Fin (r + 1)) (Option (Fin (r + 1))) (homogenize_second_block q ql)).coeff a
  obtain ⟨-, house_zero_2, -, -, -, -, -, -, -, -, -, -, -, -, hsplit, -⟩ := w_arith.V.EffectiveForm_1.bombieri_lang_height_conjecture_holds_1 (Fin (r + 1))
    (Option (Fin (r + 1))) (g ^ 2 + g) 0 0 0
  set E := (Fintype.equivFinOfCardEq (Fintype.card_option (α := β))).symm
  have hQb : ∀ j, w_arith.V.EffectiveForm_1.Bounded_1 (g ^ 2 + g) ((E j).elim 0 fun e => Q (m e)) := by
    intro j
    rcases E j with _ | e
    · exact house_zero_2
    · exact hsplit _ (bounded_rational_family hq h_arg_677) _
  have hy0 : y ≠ 0 := fun h => by simp [h] at hb
  have hmul : logHeight (fun o : Option (Option (Fin (r + 1))) => o.elim 1 w) ≤ logHeight₁ t + logHeight y := by
    rw [logHeight₁_eq_logHeight, ← logHeight_fun_mul_eq (by simp) hy0]
    have : (fun o : Option (Option (Fin (r + 1))) => o.elim 1 w) =
        (fun a : Fin 2 × Fin (r + 1) => ![t, 1] a.1 * y a.2) ∘
          fun o => o.elim ((1 : Fin 2), b) fun o' => o'.elim ((0 : Fin 2), b) fun j => ((1 : Fin 2), j) := by
      funext o
      rcases o with _ | _ | j <;> simp [w, hb]
    rw [this]
    exact logHeight_comp_le _ _
  have mem_base_of_mem_dvr_localizations : logHeight₁ t ≤ finrank ℚ L * g :=
    GeneratedCotangent_1.EffectiveForm_1.log_height_algebra_map_le hμ h_loc_15469 hθ L
  have com_102 := GeneratedCotangent_1.ArithmeticExtensions_2.log_height_aeval_le_of_bounded (S := g ^ 2 + g)
    (fun j => (E j).elim 0 fun e => Q (m e)) hQb w
  calc logHeight (fun e => (specialize_second_block (GeneratedCotangent_1.specialise_1 θ q)
        (fun l => aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) (ql l)) y).coeff (m e))
      = logHeight (fun e => aeval w (Q (m e))) := by
        congr 1
        funext e
        rw [polynomial_coordinate_substitution_1, aeval_sum_eq_map_sum_alg_equiv, coeff_map]
        rfl
    _ ≤ logHeight (fun o : Option β => aeval w (o.elim 0 fun e => Q (m e))) :=
        logHeight_comp_le (some : β → Option β) (fun o : Option β => aeval w (o.elim 0 fun e => Q (m e)))
    _ = logHeight (fun j => aeval w ((E j).elim 0 fun e => Q (m e))) :=
        (logHeight_comp_equiv E (fun o : Option β => aeval w (o.elim 0 fun e => Q (m e)))).symm
    _ ≤ _ := com_102
    _ ≤ (g ^ 2 + g) * logHeight y + (g ^ 2 + g) * (g + 1) * finrank ℚ L := by
        have hS : (0 : ℝ) ≤ (g : ℝ) ^ 2 + g := by positivity
        have hd : (0 : ℝ) ≤ finrank ℚ L := by positivity
        have exh_100 : Real.log 2 ≤ 1 := by
          have := Real.log_two_lt_d9
          linarith
        have e1 := mul_le_mul_of_nonneg_left (hmul.trans (add_le_add mem_base_of_mem_dvr_localizations (le_refl (logHeight y)))) hS
        have e2 := mul_le_mul_of_nonneg_left exh_100 (mul_nonneg hS hd)
        push_cast
        nlinarith [e1, e2]

end Corollaries_1.LogCotangent_1.compatibility_condition_2
