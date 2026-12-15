import P.Core_M98206
import P.CoefficientDegreeCondition_M05632
import P.SumPullbackEqOfBilinearFormEq_M58490
import P.DerivationResidueSet_M93614
import P.PrimeFieldElementCondition_M46760
import P.AbsNormSpanNatCast_M27523
import P.MemRangeOfFiniteAutomorphismOrbit_M11823
import P.ExistsAlgClosedValuationExtension_M76893
import P.SubstitutionAdditionLaw_M29070
import P.ExistsBoundedReductionOfLocalBounds_M65448
import P.NsmulMemAdjointRepresentation_M72952
import P.ContDiffAtComplexLinearApply_M47118
import P.WittCoordinateLift_M82723

namespace ComplexArithmetic.CompatibleRealComplexCoordinates

open int_106

theorem eval_congr_of_eq_on_vars {Ω : Type} [Field Ω] {v v' : ℕ → Ω} (t : RingExpr)
    (h : ∀ i ≤ t.exists_bounded_projection_code, v i = v' i) : t.eval v = t.eval v' := by
  induction t with
  | var i => exact h i (Nat.right_le_pair _ _)
  | nat n => rfl
  | add a b ia ib =>
    simp only [RingExpr.eval]
    rw [ia fun i hi => h i (hi.trans ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _))),
      ib fun i hi => h i (hi.trans ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)))]
  | mul a b ia ib =>
    simp only [RingExpr.eval]
    rw [ia fun i hi => h i (hi.trans ((Nat.left_le_pair _ _).trans (Nat.right_le_pair _ _))),
      ib fun i hi => h i (hi.trans ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _)))]
  | neg a ia =>
    simp only [RingExpr.eval]
    rw [ia fun i hi => h i (hi.trans (Nat.right_le_pair _ _))]
  | inv a ia =>
    simp only [RingExpr.eval]
    rw [ia fun i hi => h i (hi.trans (Nat.right_le_pair _ _))]

theorem get_d_le_encode (L : List ℕ) (i : ℕ) : L.getD i 0 ≤ Encodable.encode L := by
  induction L generalizing i with
  | nil => simp
  | cons a L ih =>
    rw [Encodable.encode_list_cons]
    cases i with
    | zero => exact (Nat.left_le_pair _ _).trans (Nat.le_succ _)
    | succ i => exact ((ih i).trans (Nat.right_le_pair _ _)).trans (Nat.le_succ _)

theorem saturated_congr {p : ℕ} [Fact p.Prime] (φ : FormalPointLift) {v v' : ℕ → PadicAlgCl p}
    (h : ∀ i ≤ φ.exists_bounded_projection_code, v i = v' i) : φ.IsSaturated_1 p v ↔ φ.IsSaturated_1 p v' := by
  have l := @Nat.left_le_pair
  have r := @Nat.right_le_pair
  induction φ generalizing v v' with
  | eq a b =>
    simp only [FormalPointLift.IsSaturated_1]
    rw [eval_congr_of_eq_on_vars a fun i hi => h i (hi.trans ((l _ _).trans (r _ _))),
      eval_congr_of_eq_on_vars b fun i hi => h i (hi.trans ((r _ _).trans (r _ _)))]
  | base a => simp only [FormalPointLift.IsSaturated_1]; rw [eval_congr_of_eq_on_vars a fun i hi => h i (hi.trans (r _ _))]
  | int a => simp only [FormalPointLift.IsSaturated_1]; rw [eval_congr_of_eq_on_vars a fun i hi => h i (hi.trans (r _ _))]
  | not φ ih => exact not_congr (ih fun i hi => h i (hi.trans (r _ _)))
  | and φ ψ ist_101 ite_101 =>
    exact and_congr (ist_101 fun i hi => h i (hi.trans ((l _ _).trans (r _ _))))
      (ite_101 fun i hi => h i (hi.trans ((r _ _).trans (r _ _))))
  | ex φ ih =>
    refine exists_congr fun x => ih fun i hi => ?_
    cases i with
    | zero => rfl
    | succ i => exact h i ((Nat.le_succ i).trans (hi.trans (r _ _)))
  | exists_polynomial_lift_with_support L φ _ =>
    simp only [FormalPointLift.IsSaturated_1]
    rw [show (fun i => v (L.getD i 0)) = fun i => v' (L.getD i 0) from
      funext fun i => h _ ((get_d_le_encode L i).trans ((l _ _).trans (r _ _)))]

variable {A B : Type} [Primcodable A] [Primcodable B]

theorem uniform_padic_predicate_reindex {Q : prime_indexed_family A} (h : uniform_padic_predicate Q) {r : A → ℕ → ℕ}
    (hr : Computable fun x : A × ℕ => r x.1 x.2) :
    uniform_padic_predicate fun a p _ v => Q a p fun i => v (r a i) := by
  obtain ⟨φ, hφ, h⟩ := h
  have h0 : uniform_padic_predicate fun a p _ v => (φ a).IsSaturated_1 p v := ⟨φ, hφ, fun _ _ _ _ => Iff.rfl⟩
  refine (h0.comp Computable.id (l := fun a => (List.range ((φ a).exists_bounded_projection_code + 1)).map (r a))
    (val_166.map (val_166.exists_preimage_of_polynomial_relation (val_166.resolution_step_of_smooth hφ)) hr)).finite_condition_congr fun a p _ v => ?_
  rw [h]
  refine saturated_congr _ fun i hi => ?_
  rw [List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
  simp

def decode_or_default (B : Type) [Primcodable B] [Inhabited B] (n : ℕ) : B :=
  (Encodable.decode n : Option B).getD default

theorem decode_encode_1 [Inhabited B] (b : B) : decode_or_default B (Encodable.encode b) = b := by simp [decode_or_default]

@[fun_prop] theorem computable_prime_index [Inhabited B] {f : A → ℕ} (hf : Computable f) :
    Computable fun a => decode_or_default B (f a) :=
  Computable.option_getD (Computable.decode.comp hf) (Computable.const _)

variable {l : ℕ} [Fact l.Prime] [Primcodable Alg_100] (e : Alg_100 →+* PadicAlgCl l)

abbrev RationalMatrixAlgebraConditions (l : ℕ) [Fact l.Prime] := ℕ → ℕ → PadicAlgCl l

noncomputable def exists_iterate_close_to_constant (V : RationalMatrixAlgebraConditions l) (n : ℕ) : PadicAlgCl l :=
  Nat.casesOn n.unpair.1 (e (decode_or_default Alg_100 n.unpair.2)) fun s => V s n.unpair.2

variable {e} {P Q : A → RationalMatrixAlgebraConditions l → Prop} {F G : A → RationalMatrixAlgebraConditions l → PadicAlgCl l}
  {Z Z' : A → RationalMatrixAlgebraConditions l → List (PadicAlgCl l)}
end ComplexArithmetic.CompatibleRealComplexCoordinates
