import P.DifferentialGeneratingSystem_M67081

namespace ind_102

open ind_102.K MvPolynomial

theorem ring_expr_graph_closure {ι : Type} {f g : RingExpr}
    (hf : matrix_abs_value (fun _ _ _ x => x none = f.eval fun i => x (some i) : ind_102.K.Bou_100 ℤ (Option ℕ)))
    (hg : matrix_abs_value (fun _ _ _ x => x none = g.eval fun i => x (some i) : ind_102.K.Bou_100 ℤ (Option ℕ))) (s : ℕ → ι)
    {Q : ∀ (Ω : Type) [Field Ω], (ι → Ω) → Ω → Ω → Prop}
    (hQ : matrix_abs_value (fun Ω _ _ x => Q Ω (fun i => x (.inl i)) (x (.inr true)) (x (.inr false)) :
      ind_102.K.Bou_100 ℤ (ι ⊕ Bool))) :
    matrix_abs_value (fun Ω _ _ x => Q Ω x (f.eval fun i => x (s i)) (g.eval fun i => x (s i)) : ind_102.K.Bou_100 ℤ ι) :=
  (matrix_abs_value.ex (P := fun Ω _ _ x (y : Bool → Ω) => (y true = f.eval fun i => x (s i)) ∧
      (y false = g.eval fun i => x (s i)) ∧ Q Ω x (y true) (y false))
    ((hf.exists_integral_reindexing fun o => o.elim (.inr true) fun i => .inl (s i)).eve_100
      ((hg.exists_integral_reindexing fun o => o.elim (.inr false) fun i => .inl (s i)).eve_100 hQ))).congr
    fun _ _ _ _ _ => ⟨fun ⟨_, a, b, c⟩ => a ▸ b ▸ c, fun c => ⟨fun t => cond t _ _, rfl, rfl, c⟩⟩

theorem trace_realization_shift (t : RingExpr) :
    matrix_abs_value (fun _ _ _ x => x none = t.eval fun i => x (some i) : ind_102.K.Bou_100 ℤ (Option ℕ)) := by
  induction t with
  | var i => exact (matrix_abs_value.eq (X none) (X (some i))).congr fun _ _ _ _ _ => by simp [RingExpr.eval]
  | nat n => exact (matrix_abs_value.eq (X none) n).congr fun _ _ _ _ _ => by simp [RingExpr.eval]
  | add a b ha hb =>
    exact ring_expr_graph_closure ha hb some (Q := fun _ _ x y z => x none = y + z)
      ((matrix_abs_value.eq (X (.inl none)) (X (.inr true) + X (.inr false))).congr fun _ _ _ _ _ => by simp)
  | mul a b ha hb =>
    exact ring_expr_graph_closure ha hb some (Q := fun _ _ x y z => x none = y * z)
      ((matrix_abs_value.eq (X (.inl none)) (X (.inr true) * X (.inr false))).congr fun _ _ _ _ _ => by simp)
  | neg a ha =>
    exact ring_expr_graph_closure ha ha some (Q := fun _ _ x y _ => x none = -y)
      ((matrix_abs_value.eq (X (.inl none)) (-X (.inr true))).congr fun _ _ _ _ _ => by simp)
  | inv a ha =>
    refine ring_expr_graph_closure ha ha some (Q := fun _ _ x y _ => x none = y⁻¹)
      (((matrix_abs_value.eq (X (.inl none) * X (.inr true)) 1).lattice_spanning_witness_of_partition ((matrix_abs_value.eq (X (.inl none)) 0).eve_100
        (matrix_abs_value.eq (X (.inr true)) 0))).congr fun _ _ _ _ x => ?_)
    simp only [eval₂_mul, eval₂_X, eval₂_one, eval₂_zero]
    refine ⟨?_, fun h => ?_⟩
    · rintro (h | ⟨h, k⟩)
      · exact eq_inv_of_mul_eq_one_left h
      · rw [h, k, inv_zero]
    · by_cases k : x (.inr true) = 0 <;> simp [h, k]

theorem empty_trace_realization (φ : FormalPointLift) : matrix_abs_value (fun _ _ _ x => φ.PolynomialTraceRealization ∅ ∅ x : ind_102.K.Bou_100 ℤ ℕ) := by
  induction φ with
  | eq a b =>
    exact ring_expr_graph_closure (trace_realization_shift a) (trace_realization_shift b) id (Q := fun _ _ _ y z => y = z)
      ((matrix_abs_value.eq (X (.inr true)) (X (.inr false))).congr fun _ _ _ _ _ => by simp)
  | base a => exact matrix_abs_value.const False
  | int a => exact matrix_abs_value.const False
  | not a ha => exact ha.prime_power_window_not
  | and a b ha hb => exact ha.eve_100 hb
  | ex a ha =>
    refine matrix_abs_value.matrix_abs_value_exists_1 (P := fun Ω _ _ x y => a.PolynomialTraceRealization ∅ ∅ fun i => Nat.casesOn (motive := fun _ => Ω) i y x)
      ((ha.exists_integral_reindexing fun i => Nat.casesOn (motive := fun _ => Option ℕ) i none some).congr fun _ _ _ _ x => iff_of_eq ?_)
    congr 1
    funext i
    cases i <;> rfl
  | exists_polynomial_lift_with_support l a ha => exact ha.exists_integral_reindexing fun i => l.getD i 0

section
variable {Ω : Type} [Field Ω] {P O : Set Ω}

theorem exists_list_polynomial_trace (n : ℕ) (φ : FormalPointLift) (v : ℕ → Ω) :
    (FormalPointLift.ex^[n] φ).PolynomialTraceRealization P O v ↔ ∃ w : List Ω, w.length = n ∧ φ.PolynomialTraceRealization P O (cont_diff_at_complex_linear_apply w v) := by
  induction n generalizing φ with
  | zero => simp [empty_list_action]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    constructor
    · rintro ⟨w, hw, x, hx⟩
      exact ⟨x :: w, by simp [hw], by rwa [complex_linear_differential]⟩
    · rintro ⟨_ | ⟨x, w⟩, hw, hx⟩
      · simp at hw
      · exact ⟨w, by simpa using hw, x, by rwa [complex_linear_differential] at hx⟩

def formal_point_step (φ : FormalPointLift) : FormalPointLift := .not (FormalPointLift.ex^[φ.exists_bounded_projection_code + 1] φ.not)

theorem trace_realization_forall (φ : FormalPointLift) (v : ℕ → Ω) : (formal_point_step φ).PolynomialTraceRealization P O v ↔ ∀ w, φ.PolynomialTraceRealization P O w := by
  rw [formal_point_step, FormalPointLift.PolynomialTraceRealization, exists_list_polynomial_trace]
  refine ⟨fun h w => by_contra fun k => h ⟨(List.range (φ.exists_bounded_projection_code + 1)).map w, by simp, fun c => k ?_⟩,
    fun h ⟨_, _, k⟩ => k (h _)⟩
  refine (ListEncoding.trace_realization_congr φ fun i hi => ?_).1 c
  simp [cont_diff_at_complex_linear_apply, Nat.lt_succ_of_le hi]

def ring_expr_of_list (l : List ℕ) : RingExpr :=
  l.foldr (fun i s => .add (.mul s (.var 0)) (.var (i + 1))) (.nat 1)

theorem eval_generic_monic (n : ℕ) (x : Ω) (v : ℕ → Ω) : (ring_expr_of_list (List.range n)).eval (fun i => Nat.casesOn i x v) =
    x ^ n + ∑ i ∈ Finset.range n, v i * x ^ i := by
  suffices ∀ s : RingExpr, ((List.range n).foldr (fun i s => RingExpr.add (.mul s (.var 0)) (.var (i + 1))) s).eval
      (fun i => Nat.casesOn i x v) = s.eval (fun i => Nat.casesOn i x v) * x ^ n +
        ∑ i ∈ Finset.range n, v i * x ^ i by simpa [RingExpr.eval, ring_expr_of_list] using this (.nat 1)
  induction n with
  | zero => simp
  | succ n ih =>
    intro s
    rw [List.range_succ, List.foldr_append, ih, Finset.sum_range_succ]
    simp only [List.foldr, RingExpr.eval, Nat.rec_zero]
    ring

def iterated_formal_point (n : ℕ) : FormalPointLift := .and (.and (.not (.base (.var 0))) (.not (.int (.var 0))))
  (.ex (.eq (ring_expr_of_list (List.range (n + 1))) (.nat 0)))

open Polynomial in
theorem trace_realization_iff_alg_closed : (∀ n v, (iterated_formal_point n).PolynomialTraceRealization P O v) ↔ P = ∅ ∧ O = ∅ ∧ IsAlgClosed Ω := by
  have e (n) (v : ℕ → Ω) : (iterated_formal_point n).PolynomialTraceRealization P O v ↔ (v 0 ∉ P ∧ v 0 ∉ O) ∧
      ∃ x, x ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), v i * x ^ i = 0 :=
    and_congr_right' (exists_congr fun x => by rw [← eval_generic_monic, ← Nat.cast_zero (R := Ω)]; rfl)
  simp only [e]
  refine ⟨fun h => ⟨Set.eq_empty_of_forall_notMem fun x => (h 0 fun _ => x).1.1,
    Set.eq_empty_of_forall_notMem fun x => (h 0 fun _ => x).1.2,
    .of_exists_root _ fun p m i => ?_⟩, ?_⟩
  · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero i.natDegree_pos.ne'
    obtain ⟨x, hx⟩ := (h n p.coeff).2
    refine ⟨x, ?_⟩
    rw [m.as_sum, hn]
    simpa [Polynomial.eval_finsetSum] using hx
  · rintro ⟨rfl, rfl, _⟩ n v
    refine ⟨⟨id, id⟩, ?_⟩
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root
      (Polynomial.X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), Polynomial.C (v i) * Polynomial.X ^ i) (by
        rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
        · exact_mod_cast n.succ_ne_zero
        · rw [degree_X_pow]
          refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun i hi =>
            (degree_C_mul_X_pow_le _ _).trans_lt ?_)
          exact_mod_cast Finset.mem_range.1 hi)
    exact ⟨x, by simpa [Polynomial.eval_finsetSum] using hx⟩

end

variable {A : Type} [Primcodable A]

theorem exists_polynomial_trace_realization {φ : A → FormalPointLift} (h : Computable fun a => (φ a).exists_bounded_projection_code) :
    REPred fun a => ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (v : ℕ → Ω), (φ a).PolynomialTraceRealization ∅ ∅ v := by
  have h1 : Computable fun x : ℕ × ℕ => (ring_expr_of_list (List.range (x.2 + 1))).exists_bounded_projection_code :=
    (val_166.foldr (f := fun x : ℕ × ℕ => List.range (x.2 + 1)) (by fun_prop)
      (h := fun _ i s => Nat.pair 2 (Nat.pair (Nat.pair 3 (Nat.pair s (Nat.pair 0 0)))
        (Nat.pair 0 (i + 1)))) (s := fun _ => Nat.pair 1 1) (by fun_prop) (by fun_prop)).of_eq
      fun x => by
        rw [ring_expr_of_list]
        induction List.range (x.2 + 1) with
        | nil => rfl
        | cons b l ih => rw [List.foldr_cons, ih]; rfl
  have h2 : Computable fun x : ℕ × ℕ => (iterated_formal_point x.2).exists_bounded_projection_code :=
    val_166.computable_nat_pair (.const 4) (val_166.computable_nat_pair (.const _) (val_166.computable_nat_pair (.const 5)
      (val_166.computable_nat_pair (.const 0) (val_166.computable_nat_pair h1 (.const _)))))
  have h3 : Computable fun a => (formal_point_step (φ a)).exists_bounded_projection_code :=
    val_166.computable_nat_pair (.const 3) ((val_166.iterate (h := fun _ c => Nat.pair 5 c)
      (val_166.computable_nat_pair (.const 5) Computable.snd) (val_166.add h (.const 1)) (val_166.computable_nat_pair (.const 3) h)).of_eq
        fun a => by
          induction (φ a).exists_bounded_projection_code + 1 with
          | zero => rfl
          | succ n ih => simp only [Function.iterate_succ_apply', ih, FormalPointLift.exists_bounded_projection_code])
  refine (FieldCoordinates.re_pred_comp_computable (re_polynomial_trace_realization h2) ((Computable.const 0).pair h3)).of_eq fun a =>
    ⟨?_, fun k => ⟨_, rfl, fun Ω _ P O m => ?_⟩⟩
  · rintro ⟨ψ, e, k⟩ Ω _ _
    rw [projection_code_injective e] at k
    exact (trace_realization_forall _ _).1 (k Ω ∅ ∅ (trace_realization_iff_alg_closed.2 ⟨rfl, rfl, ‹_›⟩))
  · obtain ⟨rfl, rfl, _⟩ := trace_realization_iff_alg_closed.1 m
    exact (trace_realization_forall _ _).2 (k Ω)

theorem prime_eq_kernel_of_closed_field_evaluation (q : PrimeSpectrum (MvPolynomial ℕ ℤ)) : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω)
    (x : ℕ → Ω), RingHom.ker (eval₂Hom (Int.castRingHom Ω) x) = q.asIdeal := by
  let L := AlgebraicClosure (FractionRing (MvPolynomial ℕ ℤ ⧸ q.asIdeal))
  let l : MvPolynomial ℕ ℤ →+* L := ((algebraMap _ L).comp
    (algebraMap _ (FractionRing (MvPolynomial ℕ ℤ ⧸ q.asIdeal)))).comp (Ideal.Quotient.mk q.asIdeal)
  refine ⟨L, _, inferInstance, fun i => l (X i), ?_⟩
  rw [show eval₂Hom (Int.castRingHom L) (fun i => l (X i)) = l from
    ringHom_ext (fun a => by simp) fun i => by simp,
    RingHom.ker_comp_of_injective _ (f := (algebraMap _ L).comp _)
      ((algebraMap (FractionRing (MvPolynomial ℕ ℤ ⧸ q.asIdeal)) L).injective.comp (IsFractionRing.injective _ _)),
    Ideal.mk_ker]

end ind_102
