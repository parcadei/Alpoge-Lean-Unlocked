import P.WeightedNormMulLe_M60893

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

abbrev wit_100 (g : ℕ) (G : Finset ℕ) : Type := {j : Fin (2 * g) // j.1 ∉ G}

variable {R : Type} [CommRing R] {g k : ℕ} {C : FixedPairDecomposition R g} {φ : R⸨X⸩}

theorem card_residue_class_lt_multiple (hC : C.theta_value_entry_nonvanishing) : Fintype.card (wit_100 g C.card_mul_error_le) = g := by
  have : (Finset.univ.filter fun j : Fin (2 * g) => j.1 ∈ C.card_mul_error_le).card = C.card_mul_error_le.card :=
    Finset.card_bij (fun j _ => j.1) (fun _ hj => (Finset.mem_filter.1 hj).2) (fun _ _ _ _ => Fin.ext)
      fun i hi => ⟨⟨i, (hC.range i hi).2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩, rfl⟩
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype, this, hC.card]
  omega

theorem family_mem_ring (C : FixedPairDecomposition R g) (j : ℕ) : C.f j ∈ C.ring := by
  exact Algebra.subset_adjoin ⟨j, rfl⟩

theorem laurent_condition_of_not_mem (hL : Bou_101) (hC : C.theta_value_entry_nonvanishing) {j : ℕ} (hj : 2 * g ≤ j) : laurent_series_condition j (C.f j) := by
  have hj' : j ∉ C.card_mul_error_le := fun h => by have := (hC.range j h).2; omega
  refine ⟨(hC.exists_optimal_coeff_minor j hj' j hj').trans (ite_eq_left rfl), fun n hn => (hL g R C hC).2.2.1 j n hn (by omega)⟩

theorem exists_polynomial_linear_expansion (hL : Bou_101) (hC : C.theta_value_entry_nonvanishing) (hk : 0 < k) (hφ : φ ∈ C.ring) (hm : laurent_series_condition k φ)
    {y : R⸨X⸩} (hy : y ∈ C.ring) : ∃ (r : wit_100 g C.card_mul_error_le → R) (q : Fin k → R[X]),
      y = ∑ j, r j • C.f j.1 + ∑ a, aeval φ (q a) * C.f (2 * g + a) := by
  obtain ⟨m, hm'⟩ : ∃ m : ℕ, laurent_order_condition_2 ((2 * g + m : ℕ) - 1) y :=
    let ⟨m, h⟩ := exists_laurent_order_bound y
    ⟨m + 1, h.mono (by omega)⟩
  induction m generalizing y with
  | zero =>
    refine ⟨fun j => y.coeff (-(j.1 : ℤ)), 0, ?_⟩
    have h := (hL g R C hC).2.1 y hy (2 * g) (hm'.mono (by omega))
    rw [Finset.sum_range_succ, hm' _ (by omega), zero_smul, add_zero, Finset.sum_range,
      ← Fintype.sum_subtype_add_sum_subtype (fun j : Fin (2 * g) => j.1 ∈ C.card_mul_error_le),
      Finset.sum_eq_zero (fun j _ => by rw [hC.zero _ j.2, smul_zero]), zero_add] at h
    simpa using h
  | succ m ih =>
    let a₀ : Fin k := ⟨m % k, Nat.mod_lt m hk⟩
    have hz : laurent_series_condition (2 * g + m) (φ ^ (m / k) * C.f (2 * g + a₀)) := by
      have := (hm.pow (m / k)).mul (laurent_condition_of_not_mem hL hC (Nat.le_add_right (2 * g) a₀))
      rwa [add_left_comm, Nat.div_add_mod'] at this
    have hz' : φ ^ (m / k) * C.f (2 * g + a₀) ∈ C.ring := mul_mem (pow_mem hφ _) (family_mem_ring C _)
    obtain ⟨r, q, h⟩ := ih (sub_mem hy (smul_mem_of_projector_data _ hz')) (hz.laurent_order_pred_of_cancel (hm'.mono (by omega)))
    refine ⟨r, q + Pi.single a₀ (monomial (m / k) (y.coeff (-(2 * g + m : ℕ)))), ?_⟩
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
    rw [← add_assoc, ← h, Fintype.sum_eq_single a₀ fun a ha => by rw [Pi.single_eq_of_ne ha, map_zero, zero_mul],
      Pi.single_eq_same, aeval_monomial, mul_assoc, algebra_map_mul_eq_smul, sub_add_cancel]

theorem frame_relation_coefficients_zero (hL : Bou_101) (hC : C.theta_value_entry_nonvanishing) (hm : laurent_series_condition k φ) {r : wit_100 g C.card_mul_error_le → R}
    {q : Fin k → R[X]} (h : ∑ j, r j • C.f j.1 + ∑ a, aeval φ (q a) * C.f (2 * g + a) = 0) : r = 0 ∧ q = 0 := by
  have hei_109 : laurent_order_condition_2 ((2 * g : ℕ) - 1) (∑ j, r j • C.f j.1) := laurent_order_condition_2.pol_100 fun j _ => laurent_order_condition_2.smul _ fun n hn =>
    (hL g R C hC).2.2.1 _ n (by have := j.1.2; omega) (by omega)
  have hq : q = 0 := by
    ext a e
    refine (laurent_residue_basis_of_orders fun a => laurent_condition_of_not_mem hL hC (Nat.le_add_right _ _)).local_approximation_of_place_bounds
      (m := (2 * g : ℕ) - 1) hm ?_ (by omega)
    rw [eq_neg_of_add_eq_zero_right h, ← zero_sub]
    exact laurent_order_condition_2.exists_bounded_local_ideal_expansion.fg_adjoin_and_is_transcendence_basis hei_109
  refine ⟨funext fun i => ?_, hq⟩
  have := congrArg (·.coeff (-(i.1 : ℤ))) h
  simp only [hq, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero, HahnSeries.coeff_sum,
    HahnSeries.coeff_smul, HahnSeries.coeff_zero] at this
  rwa [Fintype.sum_eq_single i fun j hj => ?_, hC.exists_optimal_coeff_minor _ i.2 _ i.2, ite_eq_left rfl, smul_eq_mul, mul_one] at this
  rw [hC.exists_optimal_coeff_minor _ j.2 _ i.2, ite_eq_right fun e => hj (Subtype.ext (Fin.ext e)).symm, smul_zero]

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
