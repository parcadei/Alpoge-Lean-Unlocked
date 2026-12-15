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

theorem action_mul_apply_of_mem_weight_submonoid (s t : A) : exists_integral_commutator_expansion (s * t) = exists_integral_commutator_expansion s * exists_integral_commutator_expansion t := by
  simp [exists_integral_commutator_expansion, MonoidAlgebra.single_mul_single]

theorem monodromy_comparison_identity : exists_integral_commutator_expansion (1 : A) = 1 := rfl

theorem integral_expansion_pow (t : A) (k : ℕ) : exists_integral_commutator_expansion (t ^ k) = exists_integral_commutator_expansion t ^ k := by
  simp [exists_integral_commutator_expansion, MonoidAlgebra.single_pow]

theorem mul_ideal_generator (r s t : A) : exists_integral_commutator_expansion r * mul_vec_mem_ideal s t = mul_vec_mem_ideal (r * s) (r * t) := by
  simp only [mul_vec_mem_ideal, ← mul_add, action_mul_apply_of_mem_weight_submonoid, mul_sub]

theorem mul_vec_mem_residue (s t : A) : mul_vec_mem_ideal s t ∈ eval_eq_zero_of_mapped_theta_vanishing A := Ideal.subset_span ⟨s, t, rfl⟩

theorem commutator_expansion_eq_teichmuller (p : ℕ) [Fact p.Prime] (t : A) : exists_aeval_compatible_specialization p A (exists_integral_commutator_expansion t) = WittVector.teichmuller p t := by
  simp [exists_aeval_compatible_specialization, exists_integral_commutator_expansion]

private theorem mem_of_contains_commutators (H : AddSubgroup (ideal_measure_space A)) (h : ∀ t, exists_integral_commutator_expansion t ∈ H) (χ : ideal_measure_space A) : χ ∈ H := by
  induction χ using MonoidAlgebra.induction_on with
  | of t => exact h t
  | add _ _ hx hy => exact H.add_mem hx hy
  | smul z _ hx => exact H.zsmul_mem hx z

private theorem mem_closure_ideal_generators {χ : ideal_measure_space A} (h : χ ∈ eval_eq_zero_of_mapped_theta_vanishing A) :
    χ ∈ AddSubgroup.closure {x : ideal_measure_space A | ∃ s t, x = mul_vec_mem_ideal s t} := by
  set H := AddSubgroup.closure {x : ideal_measure_space A | ∃ s t, x = mul_vec_mem_ideal s t}
  have h_loc_19016 (r : A) : H ≤ H.comap (AddMonoidHom.mulLeft (exists_integral_commutator_expansion r)) := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨s, t, rfl⟩
    exact AddSubgroup.subset_closure ⟨r * s, r * t, mul_ideal_generator r s t⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact AddSubgroup.subset_closure hx
  | zero => exact H.zero_mem
  | add _ _ _ _ hx hy => exact H.add_mem hx hy
  | smul a x _ hx => exact mem_of_contains_commutators (H.comap (AddMonoidHom.mulRight x)) (fun r => h_loc_19016 r hx) a

private def ev (A : Type) [CommRing A] : ideal_measure_space A →ₐ[ℤ] A := MonoidAlgebra.lift ℤ A A (MonoidHom.id A)

private theorem adjoint_action_preserves_integral_constraints (t : A) : ev A (exists_integral_commutator_expansion t) = t := by simp [ev, exists_integral_commutator_expansion]

private def additive_quotient_map_1 (A : Type) [CommRing A] : A →+ ideal_measure_space A ⧸ eval_eq_zero_of_mapped_theta_vanishing A :=
  AddMonoidHom.mk' (fun t => Ideal.Quotient.mk _ (exists_integral_commutator_expansion t)) fun s t => by
    rw [← map_add, eq_comm, Ideal.Quotient.eq]
    exact mul_vec_mem_residue s t

private theorem mem_annihilator_of_eval_eq_zero {χ : ideal_measure_space A} (h : ev A χ = 0) : χ ∈ eval_eq_zero_of_mapped_theta_vanishing A := by
  have key : Ideal.Quotient.mk (eval_eq_zero_of_mapped_theta_vanishing A) χ = additive_quotient_map_1 A (ev A χ) := by
    refine mem_of_contains_commutators (AddMonoidHom.eqLocus (Ideal.Quotient.mk (eval_eq_zero_of_mapped_theta_vanishing A) : ideal_measure_space A →+ ideal_measure_space A ⧸ eval_eq_zero_of_mapped_theta_vanishing A)
      ((additive_quotient_map_1 A).comp (ev A : ideal_measure_space A →+ A))) (fun t => ?_) χ
    change Ideal.Quotient.mk (eval_eq_zero_of_mapped_theta_vanishing A) (exists_integral_commutator_expansion t) = additive_quotient_map_1 A (ev A (exists_integral_commutator_expansion t))
    rw [adjoint_action_preserves_integral_constraints]
    rfl
  rw [← Ideal.Quotient.eq_zero_iff_mem, key, h, map_zero]

private theorem translation_cocycle_identity (s t b : A) : mul_vec_mem_ideal s t = mul_vec_mem_ideal s b + mul_vec_mem_ideal (s + b) t - mul_vec_mem_ideal (s + t) b := by
  simp only [mul_vec_mem_ideal, add_right_comm s b t]
  abel

private theorem closure_of_vector_generators {ι K : Type} [Field K] [Infinite K] {χ : ideal_measure_space (ι → K)} (h : χ ∈ eval_eq_zero_of_mapped_theta_vanishing (ι → K)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : ι → K, (∀ i, s i + t i ≠ 0) ∧ x = mul_vec_mem_ideal s t} := by
  classical
  refine (AddSubgroup.closure_le _).2 ?_ (mem_closure_ideal_generators h)
  rintro _ ⟨s, t, rfl⟩
  choose b hb using fun i => Infinite.exists_notMem_finset ({-s i, -(s i + t i)} : Finset K)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← add_eq_zero_iff_eq_neg'] at hb
  rw [translation_cocycle_identity s t b]
  refine sub_mem (add_mem ?_ ?_) ?_
  · exact AddSubgroup.subset_closure ⟨s, b, fun i => (hb i).1, rfl⟩
  · refine AddSubgroup.subset_closure ⟨s + b, t, fun i => ?_, rfl⟩
    rw [Pi.add_apply, add_right_comm]
    exact (hb i).2
  · exact AddSubgroup.subset_closure ⟨s + t, b, fun i => (hb i).2, rfl⟩

theorem mem_products_of_admissible_pairs {ι K : Type} [Field K] [Infinite K] (n : ℕ) {χ : ideal_measure_space (ι → K)} (h : χ ∈ eval_eq_zero_of_mapped_theta_vanishing (ι → K) ^ (n + 1)) :
    χ ∈ AddSubgroup.closure {x | ∃ s t : Fin (n + 1) → ι → K, (∀ j i, s j i + t j i ≠ 0) ∧
      x = ∏ j, mul_vec_mem_ideal (s j) (t j)} := by
  induction n generalizing χ with
  | zero =>
    refine AddSubgroup.closure_mono ?_ (closure_of_vector_generators (by simpa using h))
    rintro _ ⟨s, t, hst, rfl⟩
    exact ⟨fun _ => s, fun _ => t, fun _ => hst, by simp⟩
  | succ n ih =>
    set H := AddSubgroup.closure {x | ∃ s t : Fin (n + 1 + 1) → ι → K, (∀ j i, s j i + t j i ≠ 0) ∧
      x = ∏ j, mul_vec_mem_ideal (s j) (t j)}
    rw [pow_succ'] at h
    refine Submodule.mul_induction_on h (fun x hx y hy => ?_) fun _ _ => add_mem
    refine (AddSubgroup.closure_le (H.comap (AddMonoidHom.mulRight y))).2 ?_ (closure_of_vector_generators hx)
    rintro _ ⟨s₀, t₀, h₀, rfl⟩
    refine (AddSubgroup.closure_le (H.comap (AddMonoidHom.mulLeft (mul_vec_mem_ideal s₀ t₀)))).2 ?_ (ih hy)
    rintro _ ⟨s, t, hst, rfl⟩
    refine AddSubgroup.subset_closure ⟨Fin.cons s₀ s, Fin.cons t₀ t, fun j => ?_, ?_⟩
    · exact Fin.cases h₀ hst j
    · rw [Fin.prod_univ_succ (n := n + 1)]
      rfl

variable (p : ℕ) [Fact p.Prime] [CharP A p] [PerfectRing A p]

omit [Fact p.Prime] [PerfectRing A p] in
private theorem prime_mem_annihilator_locus : (p : ideal_measure_space A) ∈ eval_eq_zero_of_mapped_theta_vanishing A :=
  mem_annihilator_of_eval_eq_zero (by rw [map_natCast, CharP.cast_eq_zero])

private theorem ideal_le_square_sup_span : eval_eq_zero_of_mapped_theta_vanishing A ≤ eval_eq_zero_of_mapped_theta_vanishing A * eval_eq_zero_of_mapped_theta_vanishing A ⊔ Ideal.span {(p : ideal_measure_space A)} := by
  have hp : p.Prime := Fact.out
  refine Ideal.span_le.2 ?_
  rintro _ ⟨s, t, rfl⟩
  obtain ⟨a, rfl⟩ := surjective_frobenius A p s
  obtain ⟨b, rfl⟩ := surjective_frobenius A p t
  obtain ⟨u, hu⟩ := exists_add_pow_prime_eq hp (exists_integral_commutator_expansion a) (exists_integral_commutator_expansion b)
  obtain ⟨v, wed_100⟩ := exists_add_pow_prime_eq hp (mul_vec_mem_ideal a b) (exists_integral_commutator_expansion (a + b))
  have hsum : mul_vec_mem_ideal a b + exists_integral_commutator_expansion (a + b) = exists_integral_commutator_expansion a + exists_integral_commutator_expansion b := by rw [mul_vec_mem_ideal, sub_add_cancel]
  have key : mul_vec_mem_ideal (frobenius A p a) (frobenius A p b) =
      mul_vec_mem_ideal a b ^ p + p * (mul_vec_mem_ideal a b * exists_integral_commutator_expansion (a + b) * v - exists_integral_commutator_expansion a * exists_integral_commutator_expansion b * u) := by
    rw [mul_vec_mem_ideal, ← map_add]
    simp only [frobenius_def, integral_expansion_pow]
    rw [hsum] at wed_100
    linear_combination wed_100 - hu
  rw [key]
  refine Submodule.add_mem_sup ?_ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  rw [← sq]
  exact Ideal.pow_le_pow_right hp.two_le (Ideal.pow_mem_pow (mul_vec_mem_residue a b) p)

private theorem ideal_le_pow_sup_span (n : ℕ) : eval_eq_zero_of_mapped_theta_vanishing A ≤ eval_eq_zero_of_mapped_theta_vanishing A ^ n ⊔ Ideal.span {(p : ideal_measure_space A)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine (ideal_le_square_sup_span p).trans (sup_le ((Ideal.mul_mono_left ih).trans ?_) le_sup_right)
    rw [Ideal.sup_mul, pow_succ]
    exact sup_le_sup_left Ideal.mul_le_left _

omit [CharP A p] [PerfectRing A p] in
private theorem specialization_coeff_zero (χ : ideal_measure_space A) : (exists_aeval_compatible_specialization p A χ).coeff 0 = ev A χ := by
  refine mem_of_contains_commutators (AddMonoidHom.eqLocus
    ((WittVector.constantCoeff : WittVector p A →+* A).toAddMonoidHom.comp (exists_aeval_compatible_specialization p A : ideal_measure_space A →+ WittVector p A))
    (ev A : ideal_measure_space A →+ A)) (fun t => ?_) χ
  change (exists_aeval_compatible_specialization p A (exists_integral_commutator_expansion t)).coeff 0 = ev A (exists_integral_commutator_expansion t)
  rw [commutator_expansion_eq_teichmuller, adjoint_action_preserves_integral_constraints, WittVector.teichmuller_coeff_zero]

private theorem prime_pow_dvd_witt_specialization {n : ℕ} {χ : ideal_measure_space A} (h : χ ∈ eval_eq_zero_of_mapped_theta_vanishing A ^ n) :
    (p : WittVector p A) ^ n ∣ exists_aeval_compatible_specialization p A χ := by
  have h₁ : (eval_eq_zero_of_mapped_theta_vanishing A).map (exists_aeval_compatible_specialization p A) ≤ Ideal.span {(p : WittVector p A)} := by
    rw [Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨s, t, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, WittVector.mem_span_p_iff_coeff_zero_eq_zero, specialization_coeff_zero]
    simp [mul_vec_mem_ideal, adjoint_action_preserves_integral_constraints]
  rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
  refine Ideal.pow_right_mono h₁ n ?_
  rw [← Ideal.map_pow]
  exact Ideal.mem_map_of_mem _ h

private theorem mem_ideal_pow_of_dvd {n : ℕ} {χ : ideal_measure_space A} (h : (p : WittVector p A) ^ n ∣ exists_aeval_compatible_specialization p A χ) :
    χ ∈ eval_eq_zero_of_mapped_theta_vanishing A ^ n := by
  induction n generalizing χ with
  | zero => simp
  | succ n ih =>
    have hχ : χ ∈ eval_eq_zero_of_mapped_theta_vanishing A := by
      refine mem_annihilator_of_eval_eq_zero ?_
      rw [← specialization_coeff_zero p, ← WittVector.mem_span_p_iff_coeff_zero_eq_zero, Ideal.mem_span_singleton]
      exact (dvd_pow_self _ n.succ_ne_zero).trans h
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (ideal_le_pow_sup_span p (n + 1) hχ)
    obtain ⟨ψ, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_add, dvd_add_right (prime_pow_dvd_witt_specialization p ha), map_mul, map_natCast] at h
    obtain ⟨w, hw⟩ := h
    have hψ : exists_aeval_compatible_specialization p A ψ = (p : WittVector p A) ^ n * w := by
      refine sub_eq_zero.1 (WittVector.eq_zero_of_p_mul_eq_zero _ ?_)
      linear_combination hw
    refine add_mem ha ?_
    rw [pow_succ]
    exact Ideal.mul_mem_mul (ih ⟨w, hψ⟩) (prime_mem_annihilator_locus p)

private theorem witt_pow_dvd_iff_coeff_eq_zero (n : ℕ) (x : WittVector p A) :
    (p : WittVector p A) ^ n ∣ x ↔ ∀ j < n, x.coeff j = 0 := by
  rw [← Ideal.mem_span_singleton, WittVector.mem_span_p_pow_iff_le_coeff_eq_zero]

variable {p}

private theorem teichmuller_neg_one (hp : p ≠ 2) : WittVector.teichmuller p (-1 : A) = -1 := by
  have hodd (k : ℕ) : Odd (p ^ k) := ((Fact.out : p.Prime).odd_of_ne_two hp).pow
  have h₁ : (p : WittVector p A) ∣ WittVector.teichmuller p (-1 : A) - -1 := by
    rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker, map_sub, sub_eq_zero,
      map_neg WittVector.constantCoeff, map_one]
    rfl
  ext k
  have h₂ := dvd_sub_pow_of_dvd_sub h₁ k
  rw [← map_pow, (hodd k).neg_one_pow, (hodd k).neg_one_pow, witt_pow_dvd_iff_coeff_eq_zero,
    ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at h₂
  exact h₂ k k.lt_succ_self

omit [PerfectRing A p] in
private theorem coeff_sum_teichmuller_mul_pow {n : ℕ} (t : Fin n → A) (j : Fin n) :
    (∑ i, WittVector.teichmuller p (t i) * (p : WittVector p A) ^ (i : ℕ)).coeff j = t j ^ p ^ (j : ℕ) := by
  rw [WittVector.sum_coeff_eq_coeff_sum, Finset.sum_eq_single j, WittVector.teichmuller_mul_pow_coeff]
  · exact fun i _ hi => WittVector.teichmuller_mul_pow_coeff_of_ne _ (Fin.val_ne_of_ne hi.symm)
  · simp
  · refine fun m => ⟨fun ⟨a, _, ha⟩ ⟨b, _, hb⟩ => Subtype.ext (Fin.ext ?_)⟩
    have ha' := Not.imp_symm (WittVector.teichmuller_mul_pow_coeff_of_ne _) ha
    have hb' := Not.imp_symm (WittVector.teichmuller_mul_pow_coeff_of_ne _) hb
    exact ha'.symm.trans hb'

def witt_level_element (n : ℕ) (h : ℤ) (ξ : WittVector p A) : ideal_measure_space A :=
  ∑ j : Fin n, ((p : ℤ) ^ (j : ℕ) * h) • (exists_integral_commutator_expansion (ξ.coeff j ^ p ^ (n - 1 - j)) - exists_integral_commutator_expansion (-ξ.coeff j ^ p ^ (n - 1 - j)))
variable {n : ℕ} {h : ℤ} (hp : p ≠ 2) (hh : 2 * h ≡ 1 [ZMOD (p : ℤ) ^ n])
include hp hh
theorem coeff_witt_level_specialization (ξ : WittVector p A) {j : ℕ} (hj : j < n) :
    (exists_aeval_compatible_specialization p A (witt_level_element n h ξ)).coeff j = ξ.coeff j ^ p ^ (n - 1) := by
  set τ : Fin n → A := fun i => ξ.coeff i ^ p ^ (n - 1 - i) with hτ
  set S := ∑ i, WittVector.teichmuller p (τ i) * (p : WittVector p A) ^ (i : ℕ) with hS
  have com_102 : exists_aeval_compatible_specialization p A (witt_level_element n h ξ) = ((2 * h : ℤ) : WittVector p A) * S := by
    rw [witt_level_element, map_sum, hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_sub, commutator_expansion_eq_teichmuller, commutator_expansion_eq_teichmuller, ← neg_one_mul, map_mul, teichmuller_neg_one hp, zsmul_eq_mul]
    push_cast
    ring
  have hdvd : (p : WittVector p A) ^ n ∣ exists_aeval_compatible_specialization p A (witt_level_element n h ξ) - S := by
    obtain ⟨c, hc⟩ := hh.symm.dvd
    refine ⟨c * S, ?_⟩
    rw [com_102, eq_add_of_sub_eq hc]
    push_cast
    ring
  rw [witt_pow_dvd_iff_coeff_eq_zero, ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero] at hdvd
  rw [hdvd j hj, coeff_sum_teichmuller_mul_pow τ ⟨j, hj⟩, hτ]
  simp only
  rw [← pow_mul, ← pow_add, Nat.sub_add_cancel (Nat.le_sub_one_of_lt hj)]

private theorem witt_level_frobenius_difference (ξ : WittVector p A) : (p : WittVector p A) ^ n ∣
    exists_aeval_compatible_specialization p A (witt_level_element n h ξ) - (WittVector.frobenius ^ (n - 1) : WittVector p A →+* WittVector p A) ξ := by
  rw [witt_pow_dvd_iff_coeff_eq_zero, ← WittVector.le_coeff_eq_iff_le_sub_coeff_eq_zero]
  intro j hj
  rw [coeff_witt_level_specialization hp hh ξ hj, RingHom.coe_pow, WittVector.iterate_frobenius_coeff]

theorem witt_level_add_mod_pow (ξ ε : WittVector p A) : witt_level_element n h (ξ + ε) - (witt_level_element n h ξ + witt_level_element n h ε) ∈ eval_eq_zero_of_mapped_theta_vanishing A ^ n := by
  refine mem_ideal_pow_of_dvd p ?_
  have hsum := (witt_level_frobenius_difference hp hh (ξ + ε)).sub
    ((witt_level_frobenius_difference hp hh ξ).add (witt_level_frobenius_difference hp hh ε))
  convert hsum using 1
  simp only [map_sub, map_add]
  ring

theorem witt_level_int_mod_pow (z : ℤ) : witt_level_element n h (z : WittVector p A) - z • exists_integral_commutator_expansion 1 ∈ eval_eq_zero_of_mapped_theta_vanishing A ^ n := by
  refine mem_ideal_pow_of_dvd p ?_
  have hz := witt_level_frobenius_difference hp hh (z : WittVector p A)
  rw [map_intCast] at hz
  rwa [map_sub, map_zsmul, monodromy_comparison_identity, map_one, zsmul_one]

end Ari_102.Pri_101
