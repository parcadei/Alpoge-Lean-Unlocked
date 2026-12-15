module
public import P.PolynomialConditionOfPrimeLift_M81872
public import P.DivisionInPolynomialBifiltration_M47797

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1
open Polynomial prime_poly_ring
open scoped Polynomial.Bivariate
namespace RingBifiltration
variable {T : Type} [CommRing T] (Φ : RingBifiltration T)

private theorem compare_sections_of_orbit_bounds {p : ℕ} {a : ℤ} {s t : T} (hs : s ∈ Φ.F a 0) (ht : t ∈ Φ.F a 0) :
    compare_local_sections p s t ∈ Φ.F (p * a) 0 := by
  refine neg_mem (AddSubgroup.sum_mem _ fun i hi => ?_)
  rw [Finset.mem_Ioo] at hi
  have h := Φ.mul_mem (Φ.mul_mem (Φ.pow_mem_witt_evaluation_submodule hs i) (Φ.pow_mem_witt_evaluation_submodule ht (p - i))) (Φ.nat_cast_mem_of_log_bound (p.choose i / p))
  convert h using 2
  rw [Nat.cast_sub hi.2.le]; ring

def exists_surjective_witt_lift (p : ℕ) [Fact p.Prime] [CharP T p] : RingBifiltration (prime_poly_ring p T) where
  F a _ :=
    { carrier := {u | prime_polynomial_eval u ∈ Φ.F a 0 ∧ residue_polynomial_value u ∈ Φ.F (p * a) 1}
      add_mem' := fun {u v} hu wed_100 => by
        refine ⟨by simpa using add_mem hu.1 wed_100.1, ?_⟩
        rw [residue_value_add_correction]
        exact add_mem (add_mem hu.2 wed_100.2) (Φ.mono le_rfl zero_le_one (Φ.compare_sections_of_orbit_bounds hu.1 wed_100.1))
      zero_mem' := ⟨by simp, by simp⟩
      neg_mem' := fun {u} hu => by
        refine ⟨by simpa using neg_mem hu.1, ?_⟩
        rw [residue_polynomial_value_neg]
        exact sub_mem (neg_mem hu.2) (Φ.mono le_rfl zero_le_one (Φ.compare_sections_of_orbit_bounds hu.1 (neg_mem hu.1))) }
  mono := fun {a a' b b'} ha _ u hu =>
    ⟨Φ.mono ha le_rfl hu.1, Φ.mono (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg p)) le_rfl hu.2⟩
  eq_zero_of_neg := fun {a b u} ha hu => by
    have hp : (0 : ℤ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    refine prime_residue_joint_injective ?_ ?_
    · simpa using Φ.eq_zero_of_neg ha hu.1
    · simpa using Φ.eq_zero_of_neg (mul_neg_of_pos_of_neg hp ha) hu.2
  one_mem := ⟨by simpa using Φ.one_mem, by simp⟩
  mul_mem := fun {a a' b b' u v} hu wed_100 => by
    refine ⟨by simpa using Φ.mul_mem hu.1 wed_100.1, ?_⟩
    rw [residue_value_mul_1]
    have h1 := Φ.mul_mem (Φ.pow_mem_witt_evaluation_submodule hu.1 p) wed_100.2
    have h2 := Φ.mul_mem (Φ.pow_mem_witt_evaluation_submodule wed_100.1 p) hu.2
    refine add_mem ?_ ?_
    · convert h1 using 2; ring
    · convert h2 using 2; ring

private theorem eval_mem_of_sup_inf_closed {w : ℕ} {a : ℤ} {b : ℕ} {f : T[X]} (hf : f ∈ (Φ.polynomial_bifiltration w).F a b) {x : T}
    (hx : x ∈ Φ.F w 0) :
    f.eval x ∈ Φ.F a b := by
  rw [eval_eq_sum_range]
  refine AddSubgroup.sum_mem _ fun i _ => ?_
  have h1 := Φ.mul_mem (hf i) (Φ.pow_mem_witt_evaluation_submodule hx i)
  convert h1 using 2
  ring

def energy_gap_le_perturbed_norm_sq (d : ℕ) : RingBifiltration T[X][Y] := (Φ.polynomial_bifiltration d).polynomial_bifiltration (d * (d + 1))

def BifilteredPolynomialBounds (d : ℕ) (Q : T[X][Y]) : Prop :=
  Q.natDegree ≤ d ∧ ∀ j, (Q.coeff j).natDegree ≤ d ∧ ∀ i, (Q.coeff j).coeff i ∈ Φ.F d 0

variable {Φ} {d : ℕ}

theorem BifilteredPolynomialBounds.mono {d' : ℕ} {Q : T[X][Y]} (h : Φ.BifilteredPolynomialBounds d Q) (hd : d ≤ d') : Φ.BifilteredPolynomialBounds d' Q :=
  ⟨h.1.trans hd, fun j => ⟨(h.2 j).1.trans hd, fun i => Φ.mono (by exact_mod_cast hd) le_rfl ((h.2 j).2 i)⟩⟩

theorem bifiltered_bounds_constant {q : T[X]} (hq : q.natDegree ≤ d) (h : ∀ i, q.coeff i ∈ Φ.F d 0) : Φ.BifilteredPolynomialBounds d (C q) := by
  refine ⟨by simp, fun j => ?_⟩
  rcases eq_or_ne j 0 with rfl | hj
  · simpa using ⟨hq, h⟩
  · simp [coeff_C, hj]

private theorem BifilteredPolynomialBounds.etale_eval_mem_minimal_prime {Q : T[X][Y]} (h : Φ.BifilteredPolynomialBounds d Q) (j : ℕ) :
    Q.coeff j ∈ (Φ.polynomial_bifiltration d).F (d * (d + 1)) 0 := by
  have h1 := Φ.mem_polynomial_bifiltration_of_coeff d (h.2 j).1 (h.2 j).2
  convert h1 using 2
  ring

theorem BifilteredPolynomialBounds.mem_filtration_of_bifiltered_bounds {Q : T[X][Y]} (h : Φ.BifilteredPolynomialBounds d Q) : Q ∈ (Φ.energy_gap_le_perturbed_norm_sq d).F (d * (d + 1) ^ 2) 0 := by
  have h1 := (Φ.polynomial_bifiltration d).mem_polynomial_bifiltration_of_coeff (d * (d + 1)) h.1 h.etale_eval_mem_minimal_prime
  refine (Φ.energy_gap_le_perturbed_norm_sq d).mem_filtration_of_le h1 (le_of_eq ?_) le_rfl
  push_cast
  ring

theorem derivative_mem_bifiltration {a : ℤ} {b : ℕ} {Q : T[X][Y]} (h : Q ∈ (Φ.energy_gap_le_perturbed_norm_sq d).F a b) :
    derivative Q ∈ (Φ.energy_gap_le_perturbed_norm_sq d).F a b := by
  have h1 := (Φ.polynomial_bifiltration d).derivative_mem_polynomial_filtration h
  have h0 : (0 : ℤ) ≤ ((d * (d + 1) : ℕ) : ℤ) := by positivity
  exact (Φ.energy_gap_le_perturbed_norm_sq d).mem_filtration_of_le h1 (by omega) le_rfl

theorem BifilteredPolynomialBounds.mod_monic_mem_filtration {G : T[X][Y]} (hG : Φ.BifilteredPolynomialBounds d G) (hm : G.Monic) {a : ℤ} {b : ℕ}
    {Q : T[X][Y]} (h : Q ∈ (Φ.energy_gap_le_perturbed_norm_sq d).F a b) : Q %ₘ G ∈ (Φ.energy_gap_le_perturbed_norm_sq d).F a b :=
  (Φ.polynomial_bifiltration d).mod_by_monic_mem_bifiltration hm
    ((Φ.polynomial_bifiltration d).monic_mem_bifiltration_of_coeff (d * (d + 1)) hm fun i _ => hG.etale_eval_mem_minimal_prime i) h

variable {p : ℕ} [Fact p.Prime] [CharP T p]

theorem mem_witt_filtration_iff_1 {a : ℤ} {b : ℕ} {u : prime_poly_ring p T} :
    u ∈ (Φ.exists_surjective_witt_lift p).F a b ↔ prime_polynomial_eval u ∈ Φ.F a 0 ∧ residue_polynomial_value u ∈ Φ.F (p * a) 1 := Iff.rfl

theorem teichmuller_mem_witt_filtration {a : ℤ} {b : ℕ} {c : T} (hc : c ∈ Φ.F a 0) : witt_weight_bound_teichmuller c ∈ (Φ.exists_surjective_witt_lift p).F a b :=
  ⟨by simpa using hc, by simp⟩

theorem BifilteredPolynomialBounds.polynomial_condition_of_prime_lift {Q : (prime_poly_ring p T)[X][Y]} (h : (Φ.exists_surjective_witt_lift p).BifilteredPolynomialBounds d Q) : Φ.BifilteredPolynomialBounds d (polynomial_condition_of_prime_lift Q) := by
  refine ⟨(natDegree_map_le).trans h.1, fun j => ?_⟩
  rw [w_arith.scalar_extension_condition_1.polynomial_condition_of_prime_lift, coeff_map, coe_mapRingHom]
  exact ⟨(natDegree_map_le).trans (h.2 j).1, fun i => by rw [coeff_map]; exact ((h.2 j).2 i).1⟩

theorem witt_residue_mem_bifiltration {a : ℤ} {Q : (prime_poly_ring p T)[X][Y]} (h : Q ∈ ((Φ.exists_surjective_witt_lift p).energy_gap_le_perturbed_norm_sq d).F a 0) :
    reduce_bivariate Q ∈ (Φ.energy_gap_le_perturbed_norm_sq d).F (p * a) 1 := by
  set Ψ := (Φ.energy_gap_le_perturbed_norm_sq d).exists_surjective_witt_lift p
  have is_unit_of_matrix_base_change : ∀ {a' : ℤ} {u : prime_poly_ring p T}, u ∈ (Φ.exists_surjective_witt_lift p).F a' 0 →
      map_cell_measure ((C : T[X] →+* T[X][Y]).comp C) u ∈ Ψ.F a' 0 := fun hu =>
    ⟨by rw [prime_polynomial_eval_map]; exact (Φ.polynomial_bifiltration d).constant_mem_polynomial_bifiltration _ (Φ.constant_mem_polynomial_bifiltration d hu.1),
      by rw [residue_value_map]; exact (Φ.polynomial_bifiltration d).constant_mem_polynomial_bifiltration _ (Φ.constant_mem_polynomial_bifiltration d hu.2)⟩
  have hQ : map_bivariate_prime_poly ((C : T[X] →+* T[X][Y]).comp C) Q ∈ ((Ψ.polynomial_bifiltration d).polynomial_bifiltration (d * (d + 1))).F a 0 := by
    intro j i
    rw [map_bivariate_prime_poly, coeff_map, coe_mapRingHom, coeff_map]
    exact is_unit_of_matrix_base_change (h j i)
  have hx : (witt_weight_bound_teichmuller (C X) : prime_poly_ring p T[X][Y]) ∈ Ψ.F d 0 :=
    (Φ.energy_gap_le_perturbed_norm_sq d).teichmuller_mem_witt_filtration ((Φ.polynomial_bifiltration d).constant_mem_polynomial_bifiltration _ (Φ.variable_mem_polynomial_bifiltration d))
  have hy : (witt_weight_bound_teichmuller Y : prime_poly_ring p T[X][Y]) ∈ Ψ.F (d * (d + 1) : ℕ) 0 :=
    (Φ.energy_gap_le_perturbed_norm_sq d).teichmuller_mem_witt_filtration ((Φ.polynomial_bifiltration d).variable_mem_polynomial_bifiltration _)
  exact (Ψ.eval_mem_of_sup_inf_closed ((Ψ.polynomial_bifiltration d).eval_mem_of_sup_inf_closed hQ (Ψ.constant_mem_polynomial_bifiltration d hy)) hx).2

end RingBifiltration
end w_arith.scalar_extension_condition_1
