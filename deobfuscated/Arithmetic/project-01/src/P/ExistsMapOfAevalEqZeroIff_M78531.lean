import P.ContDiffAtComplexLinearApply_M59240

namespace ind_102.ComputablePrimePolynomials

open val_166

theorem eval_congr_of_eq_on_vars {Ω : Type} [Field Ω] {v w : ℕ → Ω} (t : RingExpr) :
    (∀ i ≤ t.exists_bounded_projection_code, v i = w i) → t.eval v = t.eval w := by
  have l := Nat.left_le_pair
  have r := Nat.right_le_pair
  induction t with
  | var i => exact fun h => h i (r _ _)
  | nat n => exact fun _ => rfl
  | add a b ha hb =>
    intro h
    rw [RingExpr.eval, RingExpr.eval, ha fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      hb fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | mul a b ha hb =>
    intro h
    rw [RingExpr.eval, RingExpr.eval, ha fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      hb fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | neg a ha =>
    intro h
    rw [RingExpr.eval, RingExpr.eval, ha fun i hi => h i (hi.trans (r _ _))]
  | inv a ha =>
    intro h
    rw [RingExpr.eval, RingExpr.eval, ha fun i hi => h i (hi.trans (r _ _))]

theorem get_d_le_encode (l : List ℕ) : ∀ i, l.getD i 0 ≤ Encodable.encode l := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro i
    rw [Encodable.encode_list_cons]
    cases i with
    | zero => exact (Nat.left_le_pair _ _).trans (Nat.le_succ _)
    | succ i => exact (ih i).trans ((Nat.right_le_pair _ _).trans (Nat.le_succ _))

theorem saturated_congr {p : ℕ} [Fact p.Prime] (φ : FormalPointLift) : ∀ {v w : ℕ → PadicAlgCl p},
    (∀ i ≤ φ.exists_bounded_projection_code, v i = w i) → (φ.IsSaturated_1 p v ↔ φ.IsSaturated_1 p w) := by
  have l := Nat.left_le_pair
  have r := Nat.right_le_pair
  induction φ with
  | eq a b =>
    intro v w h
    rw [FormalPointLift.IsSaturated_1, FormalPointLift.IsSaturated_1, eval_congr_of_eq_on_vars a fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      eval_congr_of_eq_on_vars b fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | base a =>
    intro v w h
    rw [FormalPointLift.IsSaturated_1, FormalPointLift.IsSaturated_1, eval_congr_of_eq_on_vars a fun i hi => h i (hi.trans (r _ _))]
  | int a =>
    intro v w h
    rw [FormalPointLift.IsSaturated_1, FormalPointLift.IsSaturated_1, eval_congr_of_eq_on_vars a fun i hi => h i (hi.trans (r _ _))]
  | not a ha => exact fun h => not_congr (ha fun i hi => h i (hi.trans (r _ _)))
  | and a b ha hb =>
    exact fun h => and_congr (ha fun i hi => h i (hi.trans ((l _ _).trans (r _ _))))
      (hb fun i hi => h i (hi.trans ((r _ _).trans (r _ _))))
  | ex a ha =>
    intro v w h
    refine exists_congr fun x => ha fun i hi => ?_
    cases i with
    | zero => rfl
    | succ i => exact h i ((Nat.le_succ i).trans (hi.trans (r _ _)))
  | exists_polynomial_lift_with_support k a ha =>
    exact fun h => ha fun i _ => h _ ((get_d_le_encode k i).trans ((l _ _).trans (r _ _)))

variable {A : Type} [Primcodable A] {P : prime_indexed_family A}

theorem computable_prime_zero_test (h : computable_saturated_formal_point_codes) (hP : uniform_padic_predicate P) :
    ComputablePred fun x : ℕ × A => ∃ _ : Fact x.1.Prime, P x.2 x.1 fun _ => 0 := by
  obtain ⟨φ, hφ, h'⟩ := hP
  refine (comp_pow_eq_pow_comp h (g := fun x : ℕ × A => (x.1, (φ x.2).exists_bounded_projection_code))
    (Computable.fst.pair (hφ.comp Computable.snd))).of_eq fun x => ⟨?_, ?_⟩
  · rintro ⟨hp, ψ, e, hs⟩
    exact ⟨hp, (h' _ _ _).2 (FormalPointLift.binary_encoding_inj_on e ▸ hs)⟩
  · rintro ⟨hp, hs⟩
    exact ⟨hp, _, rfl, (h' _ _ _).1 hs⟩

theorem exists_bounded_preimage_mod_kernel (h : computable_saturated_formal_point_codes) (hP : uniform_padic_predicate P) :
    ComputablePred fun x : ℕ × A => ∃ _ : Fact x.1.Prime, ∃ v, P x.2 x.1 v := by
  obtain ⟨φ, hφ, h'⟩ := id hP
  refine (computable_prime_zero_test h (hP.exists_padic_list_of_length (resolution_step_of_smooth hφ))).of_eq fun x => exists_congr fun hp =>
    ⟨fun ⟨_, _, h1⟩ => ⟨_, h1⟩, fun ⟨v, wed_100⟩ => ⟨(List.range (φ x.2).exists_bounded_projection_code.succ).map v, by simp, ?_⟩⟩
  rw [h'] at wed_100 ⊢
  refine (saturated_congr _ fun i hi => ?_).2 wed_100
  rw [list_coordinate_eq_get _ (by simpa using Nat.lt_succ_of_le hi)]
  simp

theorem exists_universal_chart_overlap (h : computable_saturated_formal_point_codes) :
    uniform_padic_predicate fun (c : ℕ) p _ v => ∃ φ : FormalPointLift, φ.exists_bounded_projection_code = c ∧ φ.IsSaturated_1 p v := by
  classical
  have wed_100 : ComputablePred fun c : ℕ => ∃ φ : FormalPointLift, φ.exists_bounded_projection_code = c := by
    refine (computable_pred_or (comp_pow_eq_pow_comp h (g := fun c : ℕ => (2, c)) (by fun_prop))
      (comp_pow_eq_pow_comp h (g := fun c : ℕ => (2, Nat.pair 3 c)) (by fun_prop))).of_eq fun c => ⟨?_, ?_⟩
    · rintro (⟨_, φ, h1, -⟩ | ⟨_, φ, h1, -⟩)
      · exact ⟨φ, h1⟩
      · cases φ <;> simp [FormalPointLift.exists_bounded_projection_code] at h1
        exact ⟨_, h1⟩
    · rintro ⟨φ, rfl⟩
      by_cases h1 : φ.IsSaturated_1 2 fun _ => 0
      · exact Or.inl ⟨inferInstance, φ, rfl, h1⟩
      · exact Or.inr ⟨inferInstance, .not φ, rfl, h1⟩
  refine ⟨fun c => if h : ∃ φ : FormalPointLift, φ.exists_bounded_projection_code = c then h.choose else .eq (.nat 0) (.nat 1),
    (computable_ite wed_100 id' (const (FormalPointLift.eq (.nat 0) (.nat 1)).exists_bounded_projection_code)).of_eq fun c => ?_, fun c p _ v => ?_⟩
  · beta_reduce
    split_ifs with h1
    · exact h1.choose_spec.symm
    · rfl
  · beta_reduce
    split_ifs with h1
    · exact ⟨fun ⟨φ, h2, h3⟩ => FormalPointLift.binary_encoding_inj_on (h2.trans h1.choose_spec.symm) ▸ h3,
        fun h2 => ⟨_, h1.choose_spec, h2⟩⟩
    · exact iff_of_false (fun ⟨φ, h2, _⟩ => h1 ⟨φ, h2⟩) (by simp [FormalPointLift.IsSaturated_1, RingExpr.eval])

noncomputable def exists_map_of_aeval_eq_zero_iff (p : ℕ) [Fact p.Prime] : Alg_100 →+* PadicAlgCl p :=
  haveI : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
  (IsAlgClosed.lift : Alg_100 →ₐ[ℚ] PadicAlgCl p)

end ind_102.ComputablePrimePolynomials
