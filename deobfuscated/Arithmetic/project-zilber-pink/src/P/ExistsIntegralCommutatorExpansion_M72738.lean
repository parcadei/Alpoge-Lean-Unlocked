module

public import Mathlib

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101
variable {A : Type} [CommRing A]

abbrev ideal_measure_space (A : Type) [CommRing A] := MonoidAlgebra ℤ A
def exists_integral_commutator_expansion (t : A) : ideal_measure_space A := MonoidAlgebra.single t 1
def mul_vec_mem_ideal (s t : A) : ideal_measure_space A := exists_integral_commutator_expansion s + exists_integral_commutator_expansion t - exists_integral_commutator_expansion (s + t)
def eval_eq_zero_of_mapped_theta_vanishing (A : Type) [CommRing A] : Ideal (ideal_measure_space A) := Ideal.span {x | ∃ s t, x = mul_vec_mem_ideal s t}
def exists_aeval_compatible_specialization (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] : ideal_measure_space A →ₐ[ℤ] WittVector p A :=
  MonoidAlgebra.lift ℤ (WittVector p A) A (WittVector.teichmuller p)

theorem monodromy_comparison_identity : exists_integral_commutator_expansion (1 : A) = 1 := rfl

theorem action_mul_apply_of_mem_weight_submonoid (s t : A) : exists_integral_commutator_expansion (s * t) = exists_integral_commutator_expansion s * exists_integral_commutator_expansion t := by
  simp [exists_integral_commutator_expansion, MonoidAlgebra.single_mul_single]

theorem integral_expansion_pow (t : A) (k : ℕ) : exists_integral_commutator_expansion (t ^ k) = exists_integral_commutator_expansion t ^ k := by
  simp [exists_integral_commutator_expansion, MonoidAlgebra.single_pow]

theorem mul_ideal_generator (r s t : A) : exists_integral_commutator_expansion r * mul_vec_mem_ideal s t = mul_vec_mem_ideal (r * s) (r * t) := by
  simp only [mul_vec_mem_ideal, mul_sub, mul_add, ← action_mul_apply_of_mem_weight_submonoid]

theorem mul_vec_mem_residue (s t : A) : mul_vec_mem_ideal s t ∈ eval_eq_zero_of_mapped_theta_vanishing A :=
  Ideal.subset_span ⟨s, t, rfl⟩

theorem commutator_expansion_eq_teichmuller (p : ℕ) [Fact p.Prime] (t : A) :
    exists_aeval_compatible_specialization p A (exists_integral_commutator_expansion t) = WittVector.teichmuller p t := by
  simp [exists_aeval_compatible_specialization, exists_integral_commutator_expansion, MonoidAlgebra.lift_single]

private theorem mem_of_contains_commutators (H : AddSubgroup (ideal_measure_space A)) (h : ∀ t, exists_integral_commutator_expansion t ∈ H) (χ : ideal_measure_space A) : χ ∈ H :=
  MonoidAlgebra.induction_on χ h (fun _ _ => H.add_mem) fun r _ hf => H.zsmul_mem hf r

private theorem mem_closure_ideal_generators {χ : ideal_measure_space A} (h : χ ∈ eval_eq_zero_of_mapped_theta_vanishing A) :
    χ ∈ AddSubgroup.closure {x : ideal_measure_space A | ∃ s t, x = mul_vec_mem_ideal s t} := by
  have hb : ∀ x ∈ AddSubgroup.closure {x : ideal_measure_space A | ∃ s t, x = mul_vec_mem_ideal s t}, ∀ r,
      exists_integral_commutator_expansion r * x ∈ AddSubgroup.closure {x : ideal_measure_space A | ∃ s t, x = mul_vec_mem_ideal s t} := fun x hx r => by
    induction hx using AddSubgroup.closure_induction with
    | mem _ h => obtain ⟨s, t, rfl⟩ := h; exact AddSubgroup.subset_closure ⟨_, _, mul_ideal_generator r s t⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add _ _ _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | neg _ _ h1 => rw [mul_neg]; exact neg_mem h1
  induction h using Submodule.span_induction with
  | mem x h => exact AddSubgroup.subset_closure h
  | zero => exact zero_mem _
  | add _ _ _ _ h1 h2 => exact add_mem h1 h2
  | smul a x _ hx =>
    exact mem_of_contains_commutators (.comap (AddMonoidHom.mulRight x) (.closure {x | ∃ s t, x = mul_vec_mem_ideal s t}))
      (hb x hx) a

private def ev (A : Type) [CommRing A] : ideal_measure_space A →ₐ[ℤ] A := MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem adjoint_action_preserves_integral_constraints (t : A) : ev A (exists_integral_commutator_expansion t) = t := by
  simp [ev, exists_integral_commutator_expansion, MonoidAlgebra.lift_single]

private def additive_quotient_map_1 (A : Type) [CommRing A] : A →+ ideal_measure_space A ⧸ eval_eq_zero_of_mapped_theta_vanishing A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (exists_integral_commutator_expansion t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact mul_vec_mem_residue s t

private theorem mem_annihilator_of_eval_eq_zero {χ : ideal_measure_space A} (h : ev A χ = 0) : χ ∈ eval_eq_zero_of_mapped_theta_vanishing A := by
  have e : Ideal.Quotient.mk (eval_eq_zero_of_mapped_theta_vanishing A) χ = additive_quotient_map_1 A (ev A χ) :=
    mem_of_contains_commutators (AddMonoidHom.eqLocus (Ideal.Quotient.mk (eval_eq_zero_of_mapped_theta_vanishing A)).toAddMonoidHom
      ((additive_quotient_map_1 A).comp (ev A).toAddMonoidHom)) (fun t => congrArg (additive_quotient_map_1 A) (adjoint_action_preserves_integral_constraints t).symm) χ
  rwa [h, map_zero, Ideal.Quotient.eq_zero_iff_mem] at e

private theorem translation_cocycle_identity (s t b : A) : mul_vec_mem_ideal s t = mul_vec_mem_ideal s b + mul_vec_mem_ideal (s + b) t - mul_vec_mem_ideal (s + t) b := by
  simp only [mul_vec_mem_ideal, add_right_comm s b t]; abel

private theorem closure_of_vector_generators {ι K : Type} [Field K] [Infinite K] {χ : ideal_measure_space (ι → K)}
    (h : χ ∈ eval_eq_zero_of_mapped_theta_vanishing (ι → K)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = mul_vec_mem_ideal s t} := by
  classical
  refine (AddSubgroup.closure_le _).2 ?_ (mem_closure_ideal_generators h)
  rintro _ ⟨s, t, rfl⟩
  choose b hb using fun i => Infinite.exists_notMem_finset ({-s i, -(s i + t i)} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb
  have g (u v : ι → K) (huv : ∀ i, u i + v i ≠ 0) :
      mul_vec_mem_ideal u v ∈ AddSubgroup.closure {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = mul_vec_mem_ideal s t} :=
    AddSubgroup.subset_closure ⟨u, v, huv, rfl⟩
  rw [translation_cocycle_identity s t b]
  refine sub_mem (add_mem (g _ _ fun i e => (hb i).1 ?_) (g _ _ fun i e => (hb i).2 ?_))
    (g _ _ fun i e => (hb i).2 ?_) <;>
    (try simp only [Pi.add_apply] at e) <;> linear_combination e

theorem mem_products_of_admissible_pairs {ι K : Type} [Field K] [Infinite K] (n : ℕ) {χ : ideal_measure_space (ι → K)}
    (h : χ ∈ eval_eq_zero_of_mapped_theta_vanishing (ι → K) ^ (n + 1)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : Fin (n + 1) → ι → K, (∀ j i, s j i + t j i ≠ 0) ∧
      x = ∏ j, mul_vec_mem_ideal (s j) (t j)} := by
  have h1 : (eval_eq_zero_of_mapped_theta_vanishing (ι → K)).restrictScalars ℤ ≤
      Submodule.span ℤ {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = mul_vec_mem_ideal s t} :=
    fun x hx => (Submodule.span_int_eq_addSubgroupClosure _).ge (closure_of_vector_generators hx)
  have h2 : χ ∈ Submodule.span ℤ _ ^ (n + 1) := pow_le_pow_left' h1 (n + 1)
    (by rw [← Submodule.restrictScalars_pow n.succ_ne_zero]; exact h)
  rw [Submodule.span_pow] at h2
  refine AddSubgroup.closure_mono ?_ ((Submodule.span_int_eq_addSubgroupClosure _).le h2)
  intro x hx
  obtain ⟨f, hf, rfl⟩ := Set.mem_pow_iff_prod.1 hx
  simp only [Set.mem_ofPred_eq] at hf
  choose s t hst hf using hf
  exact ⟨s, t, hst, Finset.prod_congr rfl fun i _ => hf i⟩

variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]

private theorem ideal_le_square_sup_span : eval_eq_zero_of_mapped_theta_vanishing A ≤ eval_eq_zero_of_mapped_theta_vanishing A * eval_eq_zero_of_mapped_theta_vanishing A ⊔ Ideal.span {(p : ideal_measure_space A)} := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  have hp := (Fact.out : p.Prime)
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp (exists_integral_commutator_expansion a) (exists_integral_commutator_expansion b)
  obtain ⟨r', hr'⟩ := exists_add_pow_prime_eq hp (mul_vec_mem_ideal a b) (exists_integral_commutator_expansion (a + b))
  rw [show mul_vec_mem_ideal a b + exists_integral_commutator_expansion (a + b) = exists_integral_commutator_expansion a + exists_integral_commutator_expansion b from sub_add_cancel _ _] at hr'
  have e : mul_vec_mem_ideal (frobenius A p a) (frobenius A p b) = mul_vec_mem_ideal a b * mul_vec_mem_ideal a b * mul_vec_mem_ideal a b ^ (p - 2) +
      p * (mul_vec_mem_ideal a b * exists_integral_commutator_expansion (a + b) * r' - exists_integral_commutator_expansion a * exists_integral_commutator_expansion b * r) := by
    rw [← sq, ← pow_add, Nat.add_sub_cancel' hp.two_le]
    show exists_integral_commutator_expansion _ + exists_integral_commutator_expansion _ - exists_integral_commutator_expansion _ = _
    rw [frobenius_def, frobenius_def, ← add_pow_char, integral_expansion_pow, integral_expansion_pow, integral_expansion_pow]
    linear_combination hr' - hr
  rw [e]
  exact add_mem (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul (mul_vec_mem_residue a b)
    (mul_vec_mem_residue a b)))) (Ideal.mem_sup_right (Ideal.mem_span_singleton.2 (dvd_mul_right _ _)))

private theorem ideal_le_pow_sup_span (n : ℕ) : eval_eq_zero_of_mapped_theta_vanishing A ≤ eval_eq_zero_of_mapped_theta_vanishing A ^ n ⊔ Ideal.span {(p : ideal_measure_space A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (ideal_le_square_sup_span p).trans (sup_le ((Ideal.mul_mono_right ih).trans ?_) le_sup_right)
    rw [Ideal.mul_sup, pow_succ']
    exact sup_le_sup_left (Ideal.mul_le_inf.trans inf_le_right) _

omit [CharP A p] [PerfectRing A p] in
private theorem specialization_coeff_zero (χ : ideal_measure_space A) : (exists_aeval_compatible_specialization p A χ).coeff 0 = ev A χ := by
  have : WittVector.constantCoeff.toIntAlgHom.comp (exists_aeval_compatible_specialization p A) = ev A :=
    MonoidAlgebra.algHom_ext (fun t => by
      simp [exists_aeval_compatible_specialization, ev, MonoidAlgebra.lift_single, WittVector.teichmuller_coeff_zero])
      (Subsingleton.elim _ _)
  exact AlgHom.congr_fun this χ

private theorem prime_pow_dvd_witt_specialization {n : ℕ} {χ : ideal_measure_space A} (h : χ ∈ eval_eq_zero_of_mapped_theta_vanishing A ^ n) :
    (p : WittVector p A) ^ n ∣ exists_aeval_compatible_specialization p A χ := by
  have hle : (eval_eq_zero_of_mapped_theta_vanishing A).map (exists_aeval_compatible_specialization p A) ≤ Ideal.span {(p : WittVector p A)} :=
    Ideal.map_le_of_le_comap <| Ideal.span_le.2 fun _ ⟨s, t, e⟩ => by
      rw [e, SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero,
        specialization_coeff_zero]
      simp [mul_vec_mem_ideal, adjoint_action_preserves_integral_constraints]
  have := Ideal.pow_right_mono hle n (by rw [← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ h :
    exists_aeval_compatible_specialization p A χ ∈ (eval_eq_zero_of_mapped_theta_vanishing A).map (exists_aeval_compatible_specialization p A) ^ n)
  rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this

private theorem mem_ideal_pow_of_dvd {n : ℕ} {χ : ideal_measure_space A} (h : (p : WittVector p A) ^ n ∣ exists_aeval_compatible_specialization p A χ) :
    χ ∈ eval_eq_zero_of_mapped_theta_vanishing A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hP : (p : ideal_measure_space A) ∈ eval_eq_zero_of_mapped_theta_vanishing A := mem_annihilator_of_eval_eq_zero (by simp)
    have h1 : χ ∈ eval_eq_zero_of_mapped_theta_vanishing A := mem_annihilator_of_eval_eq_zero <| by
      rw [← specialization_coeff_zero p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero,
        Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, _, hb, rfl⟩ := Submodule.mem_sup.1 (ideal_le_pow_sup_span p (n + 1) h1)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    refine add_mem ha ?_
    rw [pow_succ]
    refine Ideal.mul_mem_mul (ih ?_) hP
    rw [map_add] at h
    obtain ⟨c, hc⟩ := (dvd_add_right (prime_pow_dvd_witt_specialization p ha)).1 h
    rw [map_mul, map_natCast, pow_succ] at hc
    exact ⟨c, sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ (by linear_combination hc))⟩

variable {p}

private theorem teichmuller_neg_one (hp : p ≠ 2) : WittVector.teichmuller p (-1 : A) = -1 := by
  have hodd := (Fact.out : p.Prime).odd_of_ne_two hp
  have h1 : (p : WittVector p A) ∣ WittVector.teichmuller p (-1 : A) - -1 := by
    rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub,
      map_neg WittVector.constantCoeff, map_one, WittVector.constantCoeff_apply,
      WittVector.teichmuller_coeff_zero, sub_self]
  ext k
  have h2 := dvd_sub_pow_of_dvd_sub h1 k
  rw [← map_pow, hodd.pow.neg_one_pow, hodd.pow.neg_one_pow, ← Ideal.mem_span_singleton,
    WittVector.mem_span_p_pow_iff_le_coeff_eq_zero,
    ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at h2
  exact h2 k k.lt_succ_self

def witt_level_element (n : ℕ) (h : ℤ) (ξ : WittVector p A) : ideal_measure_space A :=
  ∑ j : Fin n, ((p : ℤ) ^ (j : ℕ) * h) •
    (exists_integral_commutator_expansion (ξ.coeff j ^ p ^ (n - 1 - j)) - exists_integral_commutator_expansion (-ξ.coeff j ^ p ^ (n - 1 - j)))
variable {n : ℕ} {h : ℤ} (hp : p ≠ 2) (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n])
include hp hh

private theorem witt_level_frobenius_difference (ξ : WittVector p A) : (p : WittVector p A) ^ n ∣
    exists_aeval_compatible_specialization p A (witt_level_element n h ξ) -
      (WittVector.frobenius ^ (n - 1) : WittVector p A →+* WittVector p A) ξ := by
  have h3 : (p : WittVector p A) ^ n ∣ ∑ j : Fin n, WittVector.teichmuller p
      (ξ.coeff j ^ p ^ (n - 1 - j)) * (p : WittVector p A) ^ (j : ℕ) -
      (WittVector.frobenius ^ (n - 1) : WittVector p A →+* WittVector p A) ξ := by
    rcases n with _ | m
    · simp
    rw [← dvd_neg, neg_sub, Nat.add_sub_cancel]
    convert WittVector.dvd_sub_sum_teichmuller_iterateFrobeniusEquiv_coeff (p := p) (R := A)
      ((WittVector.frobenius ^ m : WittVector p A →+* WittVector p A) ξ) m using 2
    rw [← Nat.range_succ_eq_Iic, Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 2
    rw [RingHom.coe_pow, WittVector.iterate_frobenius_coeff, ← iterateFrobeniusEquiv_symm,
      RingEquiv.eq_symm_apply, iterateFrobeniusEquiv_def, ← pow_mul, ← pow_add,
      Nat.sub_add_cancel (Nat.lt_succ_iff.1 i.2)]
  have hneg (x : A) : WittVector.teichmuller p (-x) = -WittVector.teichmuller p x := by
    rw [neg_eq_neg_one_mul, map_mul, teichmuller_neg_one hp, neg_one_mul]
  have h2 : (p : WittVector p A) ^ n ∣ 2 * h - 1 := by
    simpa using map_dvd (Int.castRingHom (WittVector p A)) hh.symm.dvd
  have h1 : exists_aeval_compatible_specialization p A (witt_level_element n h ξ) = 2 * h * ∑ j : Fin n, WittVector.teichmuller p
      (ξ.coeff j ^ p ^ (n - 1 - j)) * (p : WittVector p A) ^ (j : ℕ) := by
    simp only [witt_level_element, map_sum, zsmul_eq_mul, map_sub, map_mul, map_intCast, commutator_expansion_eq_teichmuller, hneg,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [h1, show ∀ S x : WittVector p A, 2 * (h : WittVector p A) * S - x = (2 * h - 1) * S + (S - x)
    from fun _ _ => by ring]
  exact (h2.mul_right _).add h3

theorem witt_level_add_mod_pow (ξ ε : WittVector p A) :
    witt_level_element n h (ξ + ε) - (witt_level_element n h ξ + witt_level_element n h ε) ∈ eval_eq_zero_of_mapped_theta_vanishing A ^ n := by
  refine mem_ideal_pow_of_dvd p ?_
  have := (witt_level_frobenius_difference hp hh (ξ + ε)).sub
    ((witt_level_frobenius_difference hp hh ξ).add (witt_level_frobenius_difference hp hh ε))
  rw [map_add] at this
  convert this using 1
  simp only [map_sub, map_add]
  ring

theorem witt_level_int_mod_pow (z : ℤ) : witt_level_element n h (z : WittVector p A) - z • exists_integral_commutator_expansion 1 ∈ eval_eq_zero_of_mapped_theta_vanishing A ^ n := by
  refine mem_ideal_pow_of_dvd p ?_
  rw [map_sub, map_zsmul, commutator_expansion_eq_teichmuller, map_one, zsmul_one]
  simpa using witt_level_frobenius_difference hp hh (z : WittVector p A)

end Ari_102.Pri_101
