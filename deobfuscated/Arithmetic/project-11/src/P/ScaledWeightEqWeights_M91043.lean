import P.ExistsUniformTraceBound_M44118
import P.MemIffSupportWeightLe_M28137
import P.TruncateEqIffCoeffEq_M14500
import Q.ArithmeticAction_M31110
import Q.ExistsBoundedCounterexampleCondition_M18194

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.local_taylor_congruence
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace PolynomialCoordinates

section Weight
variable (p : ℕ)

def relation_term_weight_2 {ι : Type} {dep : ι → ℕ} (a : Mat_100 dep) : ℤ :=
  Finsupp.weight (fun v : RelationTerm dep => (p : ℤ) ^ v.1.2) a

theorem multi_index_weight_add {ι : Type} {dep : ι → ℕ} (a b : Mat_100 dep) :
    relation_term_weight_2 p (a + b) = relation_term_weight_2 p a + relation_term_weight_2 p b := map_add _ _ _

theorem multi_index_weight_zero {ι : Type} {dep : ι → ℕ} : relation_term_weight_2 p (0 : Mat_100 dep) = 0 := map_zero _

variable [Fact p.Prime]

theorem scaled_weight_eq_weights {ι : Type} (n : ℕ) (a : Mat_100 fun _ : ι => n) :
    finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ n = p * (relation_term_weight_2 p a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [finrank_adjoin_le_card_of_galois_labels, relation_term_weight_2, Finsupp.weight_apply, Finsupp.sum, Int.cast_sum, Finset.sum_mul,
    Finset.mul_sum, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Pi.one_apply,
    one_mul, exists_monic_division_degree_bound]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem normalized_weight_le_iff {ι : Type} {n : ℕ} (hn : 0 < n) (a : Mat_100 fun _ : ι => n) (k : ℝ) :
    finrank_adjoin_le_card_of_galois_labels p 1 a ≤ k ↔ (relation_term_weight_2 p a : ℝ) ≤ k * (p : ℝ) ^ (n - 1) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have e := scaled_weight_eq_weights p n a
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ'] at e
  have e' : (relation_term_weight_2 p a : ℝ) = finrank_adjoin_le_card_of_galois_labels p 1 a * (p : ℝ) ^ m :=
    mul_left_cancel₀ hp.ne' (by rw [← e]; ring)
  rw [Nat.add_sub_cancel, e']
  exact ⟨fun h => mul_le_mul_of_nonneg_right h (pow_pos hp m).le, fun h =>
      le_of_mul_le_mul_right h (pow_pos hp m)⟩

theorem constant_mem_weight_filtration {K ι : Type} [CommRing K] {dep : ι → ℕ} (c : K) :
    (C c : Pol_101 K dep) ∈ weight_filtration_1 p dep K 1 0 := by
  classical
  rw [mem_iff_support_weight_le]
  intro a ha
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]; exact (map_zero _).le
  · exact absurd rfl ha
end Weight

section Filtration
variable (p : ℕ) [Fact p.Prime] {K : Type} [CommRing K] {Φ ι κ : Type} (n : ℕ) (N : ℝ)

def iterated_coordinate_submodule (x : ℤ) : AddSubgroup (Pol_101 (Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  carrier := {G | ∀ J a, (G.coeff J).coeff a ∈ weight_filtration_1 p _ K 1 (N * finrank_adjoin_le_card_of_galois_labels p 1 J) ∧
    (x < relation_term_weight_2 p a → (G.coeff J).coeff a = 0)}
  zero_mem' := fun J a => ⟨by simp, fun _ => by simp⟩
  add_mem' := fun {G H} hG hH J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add]; exact add_mem (hG J a).1 (hH J a).1
    · rw [MvPolynomial.coeff_add, MvPolynomial.coeff_add, (hG J a).2 h, (hH J a).2 h, add_zero]
  neg_mem' := fun {G} hG J a => by
    refine ⟨?_, fun h => ?_⟩
    · rw [coeff_neg, coeff_neg]; exact neg_mem (hG J a).1
    · rw [coeff_neg, coeff_neg, (hG J a).2 h, neg_zero]

variable {p n N}

theorem constant_depth_mem_polynomial_space {h : Pol_101 K fun _ : Φ => n} (hh : h ∈ weight_filtration_1 p _ K 1 0) {x : ℤ} (hx : 0 ≤ x) :
    (C (C h) : Pol_101 (Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ iterated_coordinate_submodule p n N x := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with blo_104
  · rw [coeff_C]
    split_ifs with ha
    · subst blo_104 ha
      refine ⟨by simpa [finrank_adjoin_le_card_of_galois_labels] using hh, fun h => ?_⟩
      rw [multi_index_weight_zero] at h
      exact absurd hx (not_le.2 h)
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

theorem nested_variable_mem_filtration {P : Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : κ => n}
    (hP : ∀ J, P.coeff J ∈ weight_filtration_1 p _ K 1 (N * finrank_adjoin_le_card_of_galois_labels p 1 J)) :
    (MvPolynomial.map C P : Pol_101 (Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ iterated_coordinate_submodule p
        n N 0 := by
  classical
  intro J a
  rw [coeff_map, coeff_C]
  split_ifs with ha
  · subst ha
    exact ⟨hP J, fun h => absurd h (by rw [multi_index_weight_zero]; exact lt_irrefl 0)⟩
  · exact ⟨zero_mem _, fun _ => rfl⟩

theorem nested_variable_mem_weight_piece (v : RelationTerm fun _ : ι => n) :
    (C (X v) : Pol_101 (Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) ∈ iterated_coordinate_submodule p n N
        ((p : ℤ) ^ v.1.2) := by
  classical
  intro J a
  rw [coeff_C]
  split_ifs with blo_104
  · subst blo_104
    rw [coeff_X]
    split_ifs with ha
    · exact ⟨by simpa [finrank_adjoin_le_card_of_galois_labels] using constant_mem_weight_filtration p (1 : K),
        fun h => absurd h (by subst ha; simp [relation_term_weight_2, Finsupp.weight_single])⟩
    · exact ⟨zero_mem _, fun _ => rfl⟩
  · exact ⟨by simp, fun _ => by simp⟩

variable (p n N) in
def iterated_polynomial_filtration : MultivariatePolynomial_2.Mri_100 (Pol_101 (Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) where
  F := iterated_coordinate_submodule p n N
  one := by simpa using constant_depth_mem_polynomial_space (ι := ι) (κ := κ) (N := N) (constant_mem_weight_filtration p (1 : K)) le_rfl
  mul := by
    classical
    intro x y G H hG hH J a
    rw [coeff_mul, coeff_sum]
    refine ⟨sum_mem fun q hq => ?_, fun h => Finset.sum_eq_zero fun q hq => ?_⟩
    · rw [coeff_mul]
      refine sum_mem fun r _ => ?_
      have blo_104 := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have := mul_mem_weight_filtration_add_2 (hG q.1 r.1).1 (hH q.2 r.2).1
      rwa [← mul_add, ← support_partial_degree_add, blo_104] at this
    · rw [coeff_mul]
      refine Finset.sum_eq_zero fun r hr => ?_
      rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hr, multi_index_weight_add] at h
      rcases lt_or_ge x (relation_term_weight_2 p r.1) with h1 | h1
      · rw [(hG q.1 r.1).2 h1, zero_mul]
      · rw [(hH q.2 r.2).2 (by linarith), mul_zero]

theorem iterated_filtration_monotone : Monotone (iterated_polynomial_filtration (K := K) (Φ := Φ) (ι := ι) (κ := κ) p n N).F :=
  fun _ _ hxy _ hG J a => ⟨(hG J a).1, fun h => (hG J a).2 (lt_of_le_of_lt hxy h)⟩

theorem constant_mem_filtration_zero (c : K) :
    algebraMap K (Pol_101 (Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c ∈
        (iterated_polynomial_filtration p n N).F 0 := by
  have : algebraMap K (Pol_101 (Pol_101 (Pol_101 K fun _ : Φ => n) fun _ : ι => n) fun _ : κ => n) c =
      C (C (C c)) := rfl
  rw [this]
  exact constant_depth_mem_polynomial_space (constant_mem_weight_filtration p c) le_rfl

theorem pow_mem_filtration_zero {S : Type} [CommRing S] (Ψ : MultivariatePolynomial_2.Mri_100 S) {a : S} (ha : a ∈ Ψ.F 0) (r : ℕ) :
    a ^ r ∈ Ψ.F 0 := by
  induction r with
  | zero => simpa using Ψ.one
  | succ r ih => simpa [pow_succ] using Ψ.mul ih ha
end Filtration

end PolynomialCoordinates
end ExplicitBounds_1.NumberFieldPolynomials_7.local_taylor_congruence
