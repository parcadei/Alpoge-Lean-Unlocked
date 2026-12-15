module
public import P.WeightedNormMulLe_M44174
public import Q.ArithmeticAction_M31110

@[expose] public section

noncomputable section
namespace w_arith.V.SeparatingFormFamily
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

section exists_bihomogeneous_coordinates
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {η S : Type} [CommRing S] [Algebra K S]
  (x : η → WittVector p S)

theorem witt_evaluation_submodule_mono : Monotone (witt_evaluation_submodule p K n x) := fun _ _ hab =>
  Submodule.map_mono fun _ hQ => mem_iff_support_weight_le.2 fun d hd => (mem_iff_support_weight_le.1 hQ d hd).trans hab

theorem algebra_map_mem_witt_evaluation (c : K) : algebraMap K S c ∈ witt_evaluation_submodule p K n x 0 := by
  classical
  refine ⟨C c, mem_iff_support_weight_le.2 fun d hd => ?_, ?_⟩
  · rw [mem_support_iff, coeff_C] at hd
    split_ifs at hd with h
    · subst h
      simp [finrank_adjoin_le_card_of_galois_labels]
    · exact absurd rfl hd
  · simp

theorem one_mem_witt_evaluation_zero : (1 : S) ∈ witt_evaluation_submodule p K n x 0 := by
  simpa using algebra_map_mem_witt_evaluation p K n x 1

theorem mul_mem_witt_evaluation_submodule {a b : ℝ} {y z : S} (hy : y ∈ witt_evaluation_submodule p K n x a) (hz : z ∈ witt_evaluation_submodule p K n x b) :
    y * z ∈ witt_evaluation_submodule p K n x (a + b) := by
  obtain ⟨Q, hQ, rfl⟩ := hy
  obtain ⟨R, hR, rfl⟩ := hz
  exact ⟨Q * R, mul_mem_weight_filtration_add_2 hQ hR, by simp⟩

theorem pow_mem_witt_evaluation_submodule_1 {a : ℝ} {y : S} (hy : y ∈ witt_evaluation_submodule p K n x a) (e : ℕ) :
    y ^ e ∈ witt_evaluation_submodule p K n x (e * a) := by
  induction e with
  | zero => simpa using one_mem_witt_evaluation_zero p K n x
  | succ e ih =>
    have h := mul_mem_witt_evaluation_submodule p K n x ih hy
    rw [pow_succ]
    convert h using 2
    push_cast
    ring

theorem aeval_mem_witt_submodule {σ : Type} (g : σ → S) (u : σ → ℝ) (hg : ∀ v, g v ∈ witt_evaluation_submodule p K n x (u v))
    (P : MvPolynomial σ K) {k : ℝ} (hP : ∀ d ∈ P.support, Finsupp.weight u d ≤ k) :
    aeval g P ∈ witt_evaluation_submodule p K n x k := by
  classical
  rw [aeval_def, eval₂_eq]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (witt_evaluation_submodule_mono p K n x (hP d hd) ?_)
  have ht : ∀ t : Finset σ, ∏ i ∈ t, g i ^ d i ∈ witt_evaluation_submodule p K n x (∑ i ∈ t, (d i : ℝ) * u i) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using one_mem_witt_evaluation_zero p K n x
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi]
      exact mul_mem_witt_evaluation_submodule p K n x (pow_mem_witt_evaluation_submodule_1 p K n x (hg i) _) ih
  simpa [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] using ht d.support

omit [Algebra K S] in
theorem variable_mem_weight_filtration_const_two (v : RelationTerm fun _ : η => n) : (X v : Pol_101 K fun _ : η => n) ∈ weight_filtration_1 p (fun _ : η => n) K 1 (exists_monic_division_degree_bound p v) :=
  mem_iff_support_weight_le.2 fun d hd => by
    rw [support_X, Finset.mem_singleton] at hd
    subst hd
    simp [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single]

theorem bounded_adjoin_generator_2 (l : η) : bounded_adjoin_representation p K n x 1 (x l) := fun j hj => by
  rw [one_mul]
  exact ⟨X ⟨(l, j), hj⟩, variable_mem_weight_filtration_const_two p K n ⟨(l, j), hj⟩, aeval_X _ _⟩

theorem bounded_adjoin_int_cast (m : ℤ) : bounded_adjoin_representation p K n x 0 (m : WittVector p S) := fun j _ => by
  rw [← map_intCast (WittVector.map (p := p) (algebraMap K S)) m, WittVector.map_coeff, zero_mul, zero_div]
  exact algebra_map_mem_witt_evaluation p K n x _

def witt_weight_filtration : MultivariatePolynomial_2.Mri_100 S where
  F z := (witt_evaluation_submodule p K n x ((z : ℝ) / (p : ℝ) ^ (n - 1))).toAddSubgroup
  one := by simpa using one_mem_witt_evaluation_zero p K n x
  mul := fun ha hb => by
    have h := mul_mem_witt_evaluation_submodule p K n x ha hb
    rwa [← add_div, ← Int.cast_add] at h

theorem witt_weight_coefficient_condition {c : ℕ} {a : WittVector p S} (hn : 0 < n) :
    bounded_adjoin_representation p K n x c a ↔ MultivariatePolynomial_2.witt_coefficient_condition (witt_weight_filtration p K n x) (c : ℤ) (n - 1) a := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have key : ∀ j : ℕ, (c : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n =
      (((c : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) / (p : ℝ) ^ (n - 1) := by
    intro j
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    rw [div_eq_div_iff (pow_ne_zero _ hp) (pow_ne_zero _ hp)]
    ring
  constructor
  · intro h j hj
    have h' := h j (by omega)
    rw [key] at h'
    exact h'
  · intro h j hj
    rw [key]
    exact h j (by omega)

end exists_bihomogeneous_coordinates

theorem witt_evaluation_submodule_laws : polynomial_elimination_condition_70 := by
  intro p _ K _ _ n η S _ _ x
  refine ⟨witt_evaluation_submodule_mono p K n x, one_mem_witt_evaluation_zero p K n x, fun a b y z => mul_mem_witt_evaluation_submodule p K n x,
    bounded_adjoin_generator_2 p K n x, bounded_adjoin_int_cast p K n x, fun c a b ha hb => ?_, fun c c' a b ha hb => ?_,
    fun η' y c k hy => ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    · have ha' := (witt_weight_coefficient_condition p K n x hn).1 ha
      have hb' := (witt_weight_coefficient_condition p K n x hn).1 hb
      exact ⟨(witt_weight_coefficient_condition p K n x hn).2 (ha'.add hb'), (witt_weight_coefficient_condition p K n x hn).2 ha'.exi_106⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact fun j hj => absurd hj (Nat.not_lt_zero _)
    · have ha' := (witt_weight_coefficient_condition p K n x hn).1 ha
      have hb' := (witt_weight_coefficient_condition p K n x hn).1 hb
      exact (witt_weight_coefficient_condition p K n x hn).2 ((ha'.mul hb').ideal_morphism_transport (Nat.cast_add c c').symm)
  · rintro _ ⟨Q, hQ, rfl⟩
    rw [AlgHom.toLinearMap_apply]
    refine aeval_mem_witt_submodule p K n x (fun v : RelationTerm fun _ : η' => n => (y v.1.1).coeff v.1.2)
      (fun v => c * exists_monic_division_degree_bound p v) (fun v => ?_) Q fun d hd => ?_
    · have h := hy v.1.1 v.1.2 v.2
      rw [mul_div_assoc] at h
      exact h
    · have hw : Finsupp.weight (fun v : RelationTerm fun _ : η' => n => (c : ℝ) * exists_monic_division_degree_bound p v) d = c * finrank_adjoin_le_card_of_galois_labels p 1 d := by
        rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        simp only [nsmul_eq_mul, Pi.one_apply, one_mul]
        ring
      rw [hw]
      exact mul_le_mul_of_nonneg_left (mem_iff_support_weight_le.1 hQ d hd) (Nat.cast_nonneg c)

end w_arith.V.SeparatingFormFamily
