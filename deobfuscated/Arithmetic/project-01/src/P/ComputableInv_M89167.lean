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
import P.EffectiveForm_M59202
import P.ExistsUniformTraceBound_M06476

namespace int_106.val_166

variable {α β : Type} [Primcodable α] [Primcodable β]

theorem matrix_span_of_local_relations {r : α → β → Prop} (hr : ComputablePred fun x : α × β => r x.1 x.2)
    (h : ∀ a, ∃ b, r a b) : ∃ f : α → β, Computable f ∧ ∀ a, r a (f a) := by
  classical
  let P : α → ℕ → Prop := fun a n => ∃ b ∈ (Encodable.decode n : Option β).toList, r a b
  have hP : ComputablePred fun x : α × ℕ => P x.1 x.2 :=
    computable_pred_exists_mem_list (r := fun (x : α × ℕ) b => r x.1 b) (comp_pow_eq_pow_comp hr (g := fun y : (α × ℕ) × β => (y.1.1, y.2))
      (by fun_prop))
      (Primrec.optionToList.to_comp.comp (Computable.decode.comp Computable.snd))
  have ex : ∀ a, ∃ n, P a n := fun a => by
    obtain ⟨b, hb⟩ := h a
    exact ⟨Encodable.encode b, b, by simp, hb⟩
  choose f h1 h2 using fun a => Nat.find_spec (ex a)
  refine ⟨f, Computable.option_some_iff.1
    ((Computable.decode.comp (Computable.find hP ex)).of_eq fun a => ?_), h2⟩
  simpa using h1 a

class ComputableAlgebraicArithmetic [Primcodable Alg_100] : Prop where
  add : Computable₂ fun a b : Alg_100 => a + b
  mul : Computable₂ fun a b : Alg_100 => a * b

variable [Primcodable Alg_100]

structure _root_.int_106.ComputableAlgebraicPresentation (e : MarkedSubalgebraFamily) : Prop where
  add : Computable₂ fun a b : Alg_100 => a + b
  mul : Computable₂ fun a b : Alg_100 => a * b
  sat : ComputablePred fun x : (ℕ × ℕ) × List Alg_100 => ∃ (_ : Fact x.1.1.Prime) (φ : FormalPointLift),
    φ.exists_bounded_projection_code = x.1.2 ∧ φ.IsSaturated_1 x.1.1 fun i => e x.1.1 (x.2.getD i 0)

theorem _root_.int_106.ComputableAlgebraicPresentation.computable_arithmetic_of_effective {e : MarkedSubalgebraFamily} (he : ComputableAlgebraicPresentation e) : ComputableAlgebraicArithmetic := ⟨he.add, he.mul⟩

variable [ComputableAlgebraicArithmetic] {f g : α → Alg_100}

@[fun_prop] theorem computable_pointwise_add_3 (hf : Computable f) (hg : Computable g) : Computable fun a => f a + g a :=
  ComputableAlgebraicArithmetic.add.comp hf hg

@[fun_prop] theorem normalized_inverse_mul (hf : Computable f) (hg : Computable g) : Computable fun a => f a * g a :=
  ComputableAlgebraicArithmetic.mul.comp hf hg

@[fun_prop] theorem computable_inv (hf : Computable f) : Computable fun a => (f a)⁻¹ := by
  obtain ⟨i, h1, h2⟩ := matrix_span_of_local_relations (r := fun a b : Alg_100 => a * b = 1 ∨ a = 0 ∧ b = 0)
    (computable_pred_or (computable_pred_eq (by fun_prop) (by fun_prop))
      (eventually_mono (computable_pred_eq (by fun_prop) (by fun_prop)) (computable_pred_eq (by fun_prop) (by fun_prop))))
    fun a => ⟨a⁻¹, by by_cases h : a = 0 <;> simp [h]⟩
  refine (h1.comp hf).of_eq fun a => ?_
  rcases h2 (f a) with h | h
  · exact eq_inv_of_mul_eq_one_right h
  · rw [h.2, h.1, inv_zero]

@[fun_prop] theorem computable_pow_of_computable_exponent (hf : Computable f) {n : α → ℕ} (hn : Computable n) :
    Computable fun a => f a ^ n a :=
  (iterate (h := fun a x => f a * x) (by fun_prop) hn (const 1)).of_eq fun a => by simp

@[fun_prop] theorem quot_of_size_sum {l : α → List Alg_100} (hl : Computable l) : Computable fun a => (l a).sum :=
  (foldr hl (h := fun _ b s => b + s) (s := fun _ => 0) (by fun_prop) (by fun_prop)).of_eq
    fun a => by induction l a <;> simp [*]

end int_106.val_166
