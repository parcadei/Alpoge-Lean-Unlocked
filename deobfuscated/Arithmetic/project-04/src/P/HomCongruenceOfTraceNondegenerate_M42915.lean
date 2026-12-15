module
public import P.ExistsSectionDerivativeMatrix_M69096

public section

noncomputable section

namespace w_arith.MonotoneChainCompleteness

namespace adic_derivation_extension

variable {R : Type} [CommRing R] (I : Ideal R) (d : Derivation ℤ R R)

theorem mem_ideal_pow_smul_top_iff (n : ℕ) (a : R) :
    a ∈ (I ^ n • ⊤ : Submodule R R) ↔ a ∈ I ^ n := by
  rw [smul_eq_mul, Ideal.mul_top]

theorem derivation_mem_pow_of_mem_succ (n : ℕ) : ∀ a ∈ I ^ (n + 1), d a ∈ I ^ n := by
  induction n with
  | zero => intro a _; simp
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine add_mem (Ideal.mul_mem_right _ _ hx) ?_
      rw [pow_succ, mul_comm y]
      exact Ideal.mul_mem_mul (ih x hx) hy
    · intro x y hx hy
      rw [map_add]
      exact add_mem hx hy

theorem derivation_congr_mod_pow {n : ℕ} {a b : R}
    (h : (Submodule.Quotient.mk a : R ⧸ (I ^ (n + 1) • ⊤ : Submodule R R)) = Submodule.Quotient.mk b) :
    (Submodule.Quotient.mk (d a) : R ⧸ (I ^ n • ⊤ : Submodule R R)) = Submodule.Quotient.mk (d b) := by
  rw [Submodule.Quotient.eq, mem_ideal_pow_smul_top_iff] at h ⊢
  rw [← map_sub]
  exact derivation_mem_pow_of_mem_succ I d n _ h

def ideal_power_representative {n : ℕ} (q : R ⧸ (I ^ n • ⊤ : Submodule R R)) : R :=
  (Submodule.Quotient.mk_surjective _ q).choose

theorem mk_ideal_power_representative {n : ℕ} (q : R ⧸ (I ^ n • ⊤ : Submodule R R)) :
    Submodule.Quotient.mk (ideal_power_representative I q) = q :=
  (Submodule.Quotient.mk_surjective _ q).choose_spec

def hom_congruence_of_trace_nondegenerate (x : AdicCompletion I R) (n : ℕ) : R ⧸ (I ^ n • ⊤ : Submodule R R) :=
  Submodule.Quotient.mk (d (ideal_power_representative I (x.val (n + 1))))

theorem rounded_index_bound_of_not_mem (x : AdicCompletion I R) (n : ℕ) (a : R) (ha : Submodule.Quotient.mk a = x.val (n + 1)) :
    hom_congruence_of_trace_nondegenerate I d x n = Submodule.Quotient.mk (d a) :=
  derivation_congr_mod_pow I d ((mk_ideal_power_representative I _).trans ha.symm)

theorem transition_map_derivation_congruence (x : AdicCompletion I R) {m n : ℕ} (hmn : m ≤ n) :
    AdicCompletion.transitionMap I R hmn (hom_congruence_of_trace_nondegenerate I d x n) = hom_congruence_of_trace_nondegenerate I d x m := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  rw [rounded_index_bound_of_not_mem I d x n a ha, rounded_index_bound_of_not_mem I d x m a ?_]
  · rfl
  · rw [← x.2 (Nat.succ_le_succ hmn), ← ha]
    rfl

def exists_countable_compatible_extension (x : AdicCompletion I R) : AdicCompletion I R :=
  ⟨hom_congruence_of_trace_nondegenerate I d x, fun hmn => transition_map_derivation_congruence I d x hmn⟩

theorem adic_component_eq_of_succ (x : AdicCompletion I R) (n : ℕ) (a : R)
    (ha : Submodule.Quotient.mk a = x.val (n + 1)) : x.val n = Submodule.Quotient.mk a := by
  rw [← x.2 (Nat.le_succ n), ← ha]
  rfl

theorem compatible_extension_add (x y : AdicCompletion I R) : exists_countable_compatible_extension I d (x + y) = exists_countable_compatible_extension I d x + exists_countable_compatible_extension I d y := by
  refine AdicCompletion.ext fun n => ?_
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.val (n + 1))
  show hom_congruence_of_trace_nondegenerate I d (x + y) n = hom_congruence_of_trace_nondegenerate I d x n + hom_congruence_of_trace_nondegenerate I d y n
  rw [rounded_index_bound_of_not_mem I d (x + y) n (a + b) ?_, rounded_index_bound_of_not_mem I d x n a ha, rounded_index_bound_of_not_mem I d y n b hb, map_add,
    Submodule.Quotient.mk_add]
  rw [Submodule.Quotient.mk_add, ha, hb]
  rfl

theorem extended_derivation_product_rule (x y : AdicCompletion I R) :
    exists_countable_compatible_extension I d (x * y) = x • exists_countable_compatible_extension I d y + y • exists_countable_compatible_extension I d x := by
  refine AdicCompletion.ext fun n => ?_
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (n + 1))
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.val (n + 1))
  show hom_congruence_of_trace_nondegenerate I d (x * y) n = x.val n * hom_congruence_of_trace_nondegenerate I d y n + y.val n * hom_congruence_of_trace_nondegenerate I d x n
  rw [rounded_index_bound_of_not_mem I d (x * y) n (a * b) ?_, rounded_index_bound_of_not_mem I d x n a ha, rounded_index_bound_of_not_mem I d y n b hb,
    adic_component_eq_of_succ I x n a ha, adic_component_eq_of_succ I y n b hb, Derivation.leibniz]
  · rfl
  · rw [AdicCompletion.val_mul, ← ha, ← hb]
    rfl

def period_derivation : Derivation ℤ (AdicCompletion I R) (AdicCompletion I R) :=
  Derivation.mk' (AddMonoidHom.mk' (exists_countable_compatible_extension I d) (compatible_extension_add I d)).toIntLinearMap (extended_derivation_product_rule I d)

theorem period_derivation_algebra_map_2 (a : R) :
    period_derivation I d (algebraMap R _ a) = algebraMap R _ (d a) := by
  refine AdicCompletion.ext fun n => ?_
  show hom_congruence_of_trace_nondegenerate I d (algebraMap R _ a) n = _
  rw [rounded_index_bound_of_not_mem I d _ n a rfl]
  rfl

end adic_derivation_extension

theorem adic_derivation_extends : adic_derivation_extension := by
  intro R _ I d
  exact ⟨adic_derivation_extension.period_derivation I d, adic_derivation_extension.period_derivation_algebra_map_2 I d⟩

end w_arith.MonotoneChainCompleteness
