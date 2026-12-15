import P.ExistsFractionOfAdjoinEq_M61258
import P.RingExprGraphClosure_M67374

set_option linter.unusedSectionVars false

namespace ind_102

open ind_102.K MvPolynomial

variable [Primcodable Alg_100] [val_166.ComputableAlgebraicArithmetic] {R : Type} [CommRing R] [Algebra R Alg_100] [ComputableRingEnumeration R]
  {I : Type 1} {Ω : I → Type} [∀ i, Field (Ω i)] {e : ∀ i, R →+* Ω i} {A B ι κ : Type}
  [Primcodable A] [Primcodable B]

theorem bounded_correspondence_of_remainder_bounds (φ : FormalPointLift) : matrix_abs_value (fun _ _ e v => φ.PolynomialTraceRealization ∅ ∅ (quadratic_growth_remainder_bounds e v) : ind_102.K.Bou_100 R ℕ) :=
  ((empty_trace_realization φ).subst (Int.castRingHom R)
    fun i => if i % 2 = 0 then X (i / 2) else C (bounded_polynomial_projection (i / 2))).congr fun _ _ _ e x => iff_of_eq (by
      congr 1
      funext i
      rw [quadratic_growth_remainder_bounds]
      split_ifs <;> simp)

abbrev integral_polynomial_space : Type := ℕ × ℕ × ℕ × ℕ × ℕ

def integral_polynomial_sequence_relation {S : Type} [CommRing S] (t : integral_polynomial_space) (w : ℕ → S) : Prop :=
  w t.1 * w t.2.1 + w t.2.2.1 = w t.2.2.2.1 + t.2.2.2.2

def formal_point_lift (t : integral_polynomial_space) : FormalPointLift := .eq (.add (.mul (.var (2 * t.1 + 1)) (.var (2 * t.2.1 + 1)))
  (.var (2 * t.2.2.1 + 1))) (.add (.var (2 * t.2.2.2.1 + 1)) (.nat t.2.2.2.2))

def lift_formal_point_list (L : List integral_polynomial_space) (φ : FormalPointLift) : FormalPointLift := L.foldr (fun t s => .not (.and (formal_point_lift t) s.not)) φ

theorem trace_realization_of_odd_relations {K : Type} [Field K] (L : List integral_polynomial_space) (φ : FormalPointLift) (v : ℕ → K) : (lift_formal_point_list L φ).PolynomialTraceRealization ∅ ∅ v ↔
    ((∀ t ∈ L, integral_polynomial_sequence_relation t fun i => v (2 * i + 1)) → φ.PolynomialTraceRealization ∅ ∅ v) := by
  induction L with
  | nil => simp [lift_formal_point_list]
  | cons t L ih =>
    rw [List.forall_mem_cons, and_imp, ← ih]
    exact not_and_not_right

theorem integral_projection_relation {K : Type} [Field K] {w : ℕ → K} (h : ∀ t, integral_polynomial_sequence_relation t (bounded_polynomial_projection (R := R)) → integral_polynomial_sequence_relation t w) :
    ∃ e : R →+* K, ∀ i, e (bounded_polynomial_projection i) = w i := by
  choose g hg using ComputableRingEnumeration.surj (R := R)
  have z : w (g 0) = 0 := by simpa [integral_polynomial_sequence_relation] using h (g 0, g 0, g 0, g 0, 0) (by simp [integral_polynomial_sequence_relation, hg])
  have o : w (g 1) = 1 := by simpa [integral_polynomial_sequence_relation, z] using h (g 0, g 0, g 1, g 0, 1) (by simp [integral_polynomial_sequence_relation, hg])
  exact ⟨{ toFun a := w (g a)
           map_one' := o
           map_zero' := z
           map_mul' a b := by
             simpa [integral_polynomial_sequence_relation, z, eq_comm] using h (g a, g b, g 0, g (a * b), 0) (by simp [integral_polynomial_sequence_relation, hg])
           map_add' a b := by
             simpa [integral_polynomial_sequence_relation, o, eq_comm] using h (g 1, g a, g b, g (a + b), 0) (by simp [integral_polynomial_sequence_relation, hg]) },
    fun i => by simpa [integral_polynomial_sequence_relation, z] using h (g 0, g 0, g (bounded_polynomial_projection i), i, 0) (by simp [integral_polynomial_sequence_relation, hg])⟩

theorem finite_integral_projection_test {φ : FormalPointLift} (h : ∀ (c : ChainMatrixConditions R) v, φ.PolynomialTraceRealization ∅ ∅ (quadratic_growth_remainder_bounds c.e v)) : ∃ L : List integral_polynomial_space,
    (∀ t ∈ L, integral_polynomial_sequence_relation t (bounded_polynomial_projection (R := R))) ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (v : ℕ → K),
      (lift_formal_point_list L φ).PolynomialTraceRealization ∅ ∅ v := by
  obtain ⟨C, h1, h2⟩ := (empty_trace_realization φ).prime_power_window_not
  let p (t : integral_polynomial_space) : MvPolynomial ℕ ℤ := X (2 * t.1 + 1) * X (2 * t.2.1 + 1) + X (2 * t.2.2.1 + 1) -
    (X (2 * t.2.2.2.1 + 1) + (t.2.2.2.2 : MvPolynomial ℕ ℤ))
  have hp {K : Type} [Field K] (v : ℕ → K) (t) : p t ∈ RingHom.ker (eval₂Hom (Int.castRingHom K) v) ↔
      integral_polynomial_sequence_relation t fun i => v (2 * i + 1) := by simp [p, integral_polynomial_sequence_relation, sub_eq_zero]
  obtain ⟨S, hS⟩ := exists_finite_constructible_subcover h1 (α := {t // integral_polynomial_sequence_relation t (bounded_polynomial_projection (R := R))})
    (U := fun t => PrimeSpectrum.basicOpen (p t.1))
    (fun _ => PrimeSpectrum.isConstructible_basicOpen) fun q hq => by
      obtain ⟨K, _, _, x, e⟩ := prime_eq_kernel_of_closed_field_evaluation q
      by_contra n
      obtain ⟨f, hf⟩ := integral_projection_relation (R := R) (w := fun i => x (2 * i + 1)) fun t ht =>
        (hp x t).1 (by_contra fun m => n (Set.mem_iUnion.2 ⟨⟨t, ht⟩, fun u => m (e.ge u)⟩))
      refine (h2 K (Int.castRingHom K) x).2 (by rwa [show q = ⟨_, _⟩ from PrimeSpectrum.ext e.symm] at hq) ?_
      convert h ⟨K, f⟩ fun i => x (2 * i) using 1
      funext i
      rw [quadratic_growth_remainder_bounds, hf]
      split_ifs <;> congr 1 <;> omega
  refine ⟨S.toList.map Subtype.val, fun t ht => ?_, fun K _ _ v => (trace_realization_of_odd_relations _ _ _).2 fun k =>
    by_contra fun n => ?_⟩
  · obtain ⟨s, -, rfl⟩ := List.mem_map.1 ht
    exact s.2
  · obtain ⟨t, m, u⟩ := Set.mem_iUnion₂.1 (hS ((h2 K (Int.castRingHom K) v).1 n))
    exact u ((hp v _).2 (k _ (List.mem_map_of_mem (Finset.mem_toList.2 m))))

theorem DifferentialGeneratingSystem.valid {P : A → ∀ c : ChainMatrixConditions R, (ℕ → c.Ω) → Prop} (h : DifferentialGeneratingSystem ChainMatrixConditions.e P) :
    REPred fun a => ∀ c v, P a c v := by
  obtain ⟨φ, hφ, h⟩ := h
  have d := ComputableRingEnumeration.comp (R := R)
  have h1 : ComputablePred fun t : integral_polynomial_space => integral_polynomial_sequence_relation t fun i => algebraMap R Alg_100 (bounded_polynomial_projection i) :=
    val_166.computable_pred_eq (val_166.computable_pointwise_add_3 (val_166.normalized_inverse_mul (d.comp (by fun_prop)) (d.comp (by fun_prop))) (d.comp (by fun_prop)))
      (val_166.computable_pointwise_add_3 (d.comp (by fun_prop)) (val_166.computable_algebraic_nat_cast (by fun_prop)))
  have v {g : integral_polynomial_space → ℕ} (hg : Computable g) : Computable fun t => (RingExpr.var (2 * g t + 1)).exists_bounded_projection_code :=
    val_166.computable_nat_pair (.const 0) (val_166.add (val_166.mul (.const 2) hg) (.const 1))
  have h2 : Computable fun t : integral_polynomial_space => (formal_point_lift t).exists_bounded_projection_code :=
    val_166.computable_nat_pair (.const 0) (val_166.computable_nat_pair (val_166.computable_nat_pair (.const 2) (val_166.computable_nat_pair (val_166.computable_nat_pair (.const 3)
      (val_166.computable_nat_pair (v .fst) (v (val_166.exists_level_three_translate .snd)))) (v (val_166.exists_level_three_translate (val_166.snd .snd)))))
      (val_166.computable_nat_pair (.const 2) (val_166.computable_nat_pair (v (val_166.exists_level_three_translate (val_166.snd (val_166.snd .snd))))
        (val_166.computable_nat_pair (.const 1) (val_166.snd (val_166.snd (val_166.snd .snd)))))))
  have h3 : Computable fun x : A × List integral_polynomial_space => (lift_formal_point_list x.2 (φ x.1)).exists_bounded_projection_code :=
    (val_166.foldr Computable.snd (h := fun _ t s => Nat.pair 3 (Nat.pair 4
      (Nat.pair (formal_point_lift t).exists_bounded_projection_code (Nat.pair 3 s)))) (s := fun x => (φ x.1).exists_bounded_projection_code)
      (val_166.computable_nat_pair (.const 3) (val_166.computable_nat_pair (.const 4) (val_166.computable_nat_pair (h2.comp (val_166.exists_level_three_translate Computable.snd))
        (val_166.computable_nat_pair (.const 3) (val_166.snd Computable.snd))))) (hφ.comp Computable.fst)).of_eq fun x => by
      rw [lift_formal_point_list]
      induction x.2 with
      | nil => rfl
      | cons b l ih => rw [List.foldr_cons, ih]; rfl
  have e (t : integral_polynomial_space) : (integral_polynomial_sequence_relation t fun i => algebraMap R Alg_100 (bounded_polynomial_projection i)) ↔ integral_polynomial_sequence_relation t (bounded_polynomial_projection (R := R)) := by
    rw [integral_polynomial_sequence_relation, integral_polynomial_sequence_relation, ← (ComputableRingEnumeration.inj (R := R)).eq_iff]
    simp
  refine (FieldCoordinates.re_pred_exists (FieldCoordinates.re_pred_and (val_166.computable_pred_forall_mem_list (r := fun _ t => integral_polynomial_sequence_relation t fun i => algebraMap R Alg_100 (bounded_polynomial_projection i))
    (val_166.comp_pow_eq_pow_comp h1 Computable.snd) Computable.snd).to_re
    (exists_polynomial_trace_realization h3))).of_eq fun a => ⟨?_, fun k => ?_⟩
  · rintro ⟨L, shifted_commutator_sandwich_eq_zero, mul_106⟩ c v
    refine (h a c v).2 ((trace_realization_of_odd_relations _ _ _).1 (mul_106 c.Ω _) fun t ht => ?_)
    have o (i : ℕ) : quadratic_growth_remainder_bounds c.e v (2 * i + 1) = c.e (bounded_polynomial_projection i) := by
      rw [quadratic_growth_remainder_bounds, if_neg (by omega), show (2 * i + 1) / 2 = i by omega]
    simpa [integral_polynomial_sequence_relation, o] using congrArg c.e ((e t).1 (shifted_commutator_sandwich_eq_zero t ht))
  · obtain ⟨L, shifted_commutator_sandwich_eq_zero, mul_106⟩ := finite_integral_projection_test fun c v => (h a c v).1 (k c v)
    exact ⟨L, fun t ht => (e t).2 (shifted_commutator_sandwich_eq_zero t ht), mul_106⟩

omit [Primcodable Alg_100] [val_166.ComputableAlgebraicArithmetic] in
theorem exists_list_indexing_finite_type (ι : Type) [Finite ι] : ∃ (n : ι → ℕ) (l : List (Option ι)),
    ∀ k, l.getD (n k) none = some k := by
  obtain ⟨r, ⟨σ⟩⟩ := Finite.exists_equiv_fin ι
  exact ⟨fun k => σ k, List.ofFn fun j => some (σ.symm j), fun k => by simp⟩

theorem DerivationPlaceConditions.valid [Finite ι] {P : A → ∀ c : ChainMatrixConditions R, (ι → c.Ω) → Prop} (h : DerivationPlaceConditions ChainMatrixConditions.e P) :
    REPred fun a => ∀ c x, P a c x := by
  obtain ⟨n, l, hn⟩ := exists_list_indexing_finite_type ι
  refine (h n).valid.of_eq fun a => ⟨fun k c x => ?_, fun k c v => k c _⟩
  simpa only [hn, Option.elim] using k c fun i => (l.getD i none).elim 0 x

theorem DerivationPlaceConditions.lift [Finite ι] [∀ i, IsAlgClosed (Ω i)] {P : A → ∀ i, (ι → Ω i) → Prop} (h : DerivationPlaceConditions e P) :
    ∃ Q : A → ind_102.K.Bou_100 R ι, DerivationPlaceConditions ChainMatrixConditions.e (fun a c x => Q a c.Ω c.e x) ∧ (∀ a, matrix_abs_value (Q a)) ∧
      ∀ a i x, P a i x ↔ Q a (Ω i) (e i) x := by
  obtain ⟨n, l, hn⟩ := exists_list_indexing_finite_type ι
  obtain ⟨φ, hφ, h⟩ := h n
  refine ⟨fun a _ _ e x => (φ a).PolynomialTraceRealization ∅ ∅ (quadratic_growth_remainder_bounds e fun i => (l.getD i none).elim 0 x), ?_,
    fun a => ?_, fun a i x => ?_⟩
  · have b : DifferentialGeneratingSystem ChainMatrixConditions.e fun a (c : ChainMatrixConditions R) v => (φ a).PolynomialTraceRealization ∅ ∅ (quadratic_growth_remainder_bounds c.e v) := ⟨φ, hφ, fun _ _ _ => .rfl⟩
    have k : DerivationPlaceConditions ChainMatrixConditions.e fun a (c : ChainMatrixConditions R) (x : Option ι → c.Ω) =>
        (φ a).PolynomialTraceRealization ∅ ∅ (quadratic_growth_remainder_bounds c.e fun i => x (l.getD i none)) := fun m =>
      (b.exists_polynomial_lift_with_support (g := fun y => (l.map m).getD y.2 (m none))
        (val_166.computable_list_get_default (.const _) Computable.snd (.const _))).congr fun _ _ _ => by
          simp only [List.getD_map]
    exact k.subst (t := fun o _ _ x => o.elim 0 x) fun o => by
      cases o
      exacts [IsTerm.exists_bounded_local_ideal_expansion, IsTerm.exists_complex_lattice_realization _]
  · refine ((bounded_correspondence_of_remainder_bounds (φ a)).subst (RingHom.id R) fun i => (l.getD i none).elim 0 X).congr
      fun _ _ _ e x => iff_of_eq ?_
    congr 2
    funext i
    cases l.getD i none <;> simp
  · simpa only [hn, Option.elim] using h a i fun i => (l.getD i none).elim 0 x

theorem DerivationPlaceConditions.def [Finite ι] {P : A → ind_102.K.Bou_100 R ι} (h : DerivationPlaceConditions ChainMatrixConditions.e fun a c x => P a c.Ω c.e x) (a : A) :
    matrix_abs_value (P a) := by
  obtain ⟨Q, -, h2, h3⟩ := h.lift
  exact (h2 a).congr fun K _ _ e x => (h3 a ⟨K, e⟩ x).symm

variable {K K' : Type} [Field K] [IsAlgClosed K] [Field K'] [IsAlgClosed K'] {ε : Alg_100 →+* K}

theorem DerivationPlaceConditions.decide [Finite ι] {P : A → (ι → K) → Prop}
    (h : DerivationPlaceConditions (Ω := fun _ => K) (EtaleSolution ε) fun a _ x => P a x) : ComputablePred fun a => ∀ x, P a x := by
  obtain ⟨Q, h1, h2, h3⟩ := h.lift
  have t (a) (c : ChainMatrixConditions Alg_100) : (∀ x, P a x) ↔ ∀ x, Q a c.Ω c.e x :=
    (forall_congr' (h3 a ⟨⟩)).trans (matrix_abs_value.transfer (P := fun Ω _ e => ∀ x, Q a Ω e x)
      (matrix_abs_value.all (P := fun Ω _ e _ x => Q a Ω e x) ((h2 a).exists_integral_reindexing Sum.inr)) fun _ => by simp)
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨h1.valid.of_eq fun a =>
    ⟨fun k => (t a ⟨K, ε⟩).2 (k _), fun k c => (t a c).1 k⟩,
    (DerivationPlaceConditions.all (ι := Empty) (P := fun a c _ x => Q a c.Ω c.e x)
      (h1.exists_integral_reindexing Sum.inr)).prime_power_window_not.valid.of_eq fun a =>
    ⟨fun k m => k ⟨K, ε⟩ Empty.elim ((t a _).1 m), fun k c _ m => k ((t a c).2 m)⟩⟩

theorem DerivationPlaceConditions.derivation_place_predicate {P : A → Prop}
    (h : DerivationPlaceConditions (Ω := fun _ => K) (EtaleSolution ε) fun a _ (_ : Empty → K) => P a) : ComputablePred P :=
  (DerivationPlaceConditions.decide (P := fun a _ => P a) h).of_eq fun _ => ⟨fun k => k Empty.elim, fun k _ => k⟩

theorem DerivationPlaceConditions.exists_prime_le_of_derivative_det_not_mem [Finite ι] (f : K →+* K') {P : A → (ι → K') → Prop}
    (h : DerivationPlaceConditions (Ω := fun _ => K') (EtaleSolution (f.comp ε)) fun a _ x => P a x) :
    DerivationPlaceConditions (Ω := fun _ => K) (EtaleSolution ε) fun a _ x => P a fun k => f (x k) := by
  obtain ⟨Q, h1, h2, h3⟩ := h.lift
  exact (h1.pull fun _ : PUnit.{2} => ⟨K, ε⟩).congr fun a i x =>
    ((h2 a).map f ε x).symm.trans (h3 a i _).symm

theorem DerivationPlaceConditions.eventually_transfer_to_alg_closed_fields {P : ∀ (L : Type) [Field L], (AnalyticActionHypotheses →+* L) → Prop}
    (h : DerivationPlaceConditions ChainMatrixConditions.e fun (_ : Unit) c (_ : Empty → c.Ω) => P c.Ω c.e)
    (k : P K (ε.comp (algebraMap AnalyticActionHypotheses Alg_100))) : has_primitive_code id fun M : ℕ => M ≠ 0 ∧
      ∀ (L : Type) [Field L] [IsAlgClosed L] (e : AnalyticActionHypotheses →+* L), (M : L) ≠ 0 → P L e := by
  have : CharZero K := charZero_of_injective_ringHom ε.injective
  refine has_primitive_code.chain_of_injective_reindexing ((FieldCoordinates.re_pred_and (val_166.computable_pred_eq Computable.id (.const 0)).not.to_re
    (((IsTerm.linear_differential_operator_identity Computable.id).eq IsTerm.exists_bounded_local_ideal_expansion).prime_power_window_not.projective_point_condition_mono (h.comp (.const ()))).valid).of_eq fun M =>
      and_congr_right' ⟨fun m L _ _ e => m ⟨L, e⟩ Empty.elim, fun m c _ => m c.Ω c.e⟩) ?_
  have : @Algebra.IsAlgebraic ℤ AnalyticActionHypotheses _ _ (Ring.toIntAlgebra _) :=
    ⟨fun x => (integralClosure.isIntegral x).isAlgebraic⟩
  exact matrix_abs_value.eventually_transfer_to_alg_closed_fields (DerivationPlaceConditions.def (P := fun _ L _ e _ => P L e) h ())
    (ε.injective.comp Subtype.val_injective) k

theorem DirectSumDecomposition.exists_base_coordinates_of_galois_stable_line [Finite ι] {Z : (ι → K) → Prop} (h : DirectSumDecomposition ε Z) : has_primitive_code id fun X : List Alg_100 =>
    ∀ σ : RingAut K, (∀ x ∈ X, σ (ε x) = ε x) → ∀ y, Z y → Z fun k => σ (y k) := by
  obtain ⟨n, l, hn⟩ := exists_list_indexing_finite_type ι
  obtain ⟨φ, -, h⟩ := h n
  refine has_primitive_code.val ((List.range ((φ ()).exists_bounded_projection_code + 1)).map bounded_polynomial_projection) fun σ k y m => ?_
  have a := h () ⟨⟩ fun i => (l.getD i none).elim 0 y
  have b := h () ⟨⟩ fun i => σ ((l.getD i none).elim 0 y)
  simp only [hn, Option.elim_some] at a b
  refine b.2 ((ListEncoding.trace_realization_congr _ fun i hi => ?_).1
    (((empty_trace_realization (φ ())).map (σ : K →+* K) (Int.castRingHom K) _).2 (a.1 m)))
  simp only [quadratic_growth_remainder_bounds]
  split_ifs
  · rfl
  · exact k _ (List.mem_map_of_mem (List.mem_range.2 (by omega)))

end ind_102
