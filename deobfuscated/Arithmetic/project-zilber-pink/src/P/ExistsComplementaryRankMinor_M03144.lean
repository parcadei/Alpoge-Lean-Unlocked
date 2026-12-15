import P.PolynomialFiltrationCondition_M73633
import P.MemIffAdVanishes_M03049

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor.ProjectivePolynomial
open Matrix finite_scale_index.L PolynomialMethods.K
open finite_scale_index.fib_100.bounded_integral_flat_relation hiding CutOutInWeight_1

theorem exists_complementary_rank_minor {n : ℕ} (T : Set (complex_coordinate_condition n ℤ)) (h : ∀ b : complex_coordinate_condition n ℚ, (∀ t ∈ T, b ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t = 0) → b = 0) : ∃ A : transform_compatible n ℤ, (∀ i, A i ∈ T) ∧ A.det ≠ 0 := by
  obtain ⟨s, a, e, i⟩ := exists_linearIndependent ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero '' T)
  have t : ⊤ ≤ Submodule.span ℚ (Set.range (Subtype.val : s → _)) := top_le_iff.2 (by_contra fun n => by
    obtain ⟨f, pair_eq_code_of_equality, l⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    rw [Subtype.range_val, e] at l
    refine pair_eq_code_of_equality ((Pi.basisFun ℚ _).ext (congrFun (h _ fun t m => Eq.trans ?_ (l (Submodule.subset_span ⟨t, m, rfl⟩)))))
    rw [← congrArg f ((Pi.basisFun ℚ _).sum_repr (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, mul_comm]; rfl)
  let ε := (Pi.basisFun ℚ (Fin n)).indexEquiv (Module.Basis.mk i t)
  choose A m k using fun j => a (ε j).2
  have u : IsUnit ((Int.castRingHom ℚ).mapMatrix (of A)) := linearIndependent_rows_iff_isUnit.1
    ((funext k : (fun j => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A j)) = _) ▸ i.comp ε ε.injective : LinearIndependent ℚ fun j => prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A j))
  exact ⟨of A, m, fun z => ((isUnit_iff_isUnit_det _).1 u).ne_zero (by rw [← RingHom.map_det, z, map_zero])⟩
theorem exists_pullback_graph_subgroup : PolynomialMethods.G.graded_vanishing_filtration_bound_1 := fun D D' E e _ R definable_vector_combination l G x s n => by
  obtain ⟨a, la, ha⟩ := exists_bounded_admissible_vector definable_vector_combination l
  obtain ⟨S, s1, s2⟩ := ha.mat_100 G x s
  have dt : ∀ u v t, fib_100.thi_100 e u v ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t = u ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (t ∘ e ∘ .inl) + v ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (t ∘ e ∘ .inr) := fun u v t =>
    (comp_equiv_symm_dotProduct ..).trans (Fintype.sum_sum_type _)
  obtain ⟨A, a1, a2⟩ := exists_complementary_rank_minor ((· ∘ e ∘ .inr) '' S) fun v h => n v ((s2 _).2 fun t m => by
    rw [dt, zero_dotProduct, zero_add]; exact h _ ⟨t, m, rfl⟩)
  refine ⟨A.det.natAbs, Int.natAbs_pos.2 a2, ?_, fun u v m => ?_⟩
  · have d := det_le (A := A) (abv := AbsoluteValue.abs) (x := (((x + 2) ^ a : ℕ) : ℤ)) fun i j => by
      obtain ⟨t, m, r⟩ := a1 i
      rw [← r]
      exact s1 t m _
    rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul, ← Int.natCast_natAbs] at d
    have c := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at c
    have : ScaleDominates (is_term_fintype_sum 0 (mem_iff_ad_vanishes definable_vector_combination)) D'.n 0 := ⟨le_trans (by omega) (lt_ack_right 6 R).le⟩
    have : ScaleDominates (is_term_fintype_sum 0 (mem_iff_ad_vanishes definable_vector_combination)) a 0 := ⟨la⟩
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) ((o097893 _ (D'.n.factorial + a * D'.n) 99).trans (intertwining_complexity_le definable_vector_combination)))
    rw [pow_add, pow_mul]
    exact le_trans (by exact_mod_cast d) (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le)
  choose r hr using fun i => show ∃ r : ℤ, v ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A i) = r by
    obtain ⟨t, p, r⟩ := a1 i
    rw [← r]
    exact ⟨-(u ⬝ᵥ t ∘ e ∘ .inl), (eq_neg_of_add_eq_zero_right ((dt ..).symm.trans ((s2 _).1 m t p))).trans (by simp [dotProduct, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero])⟩
  have q := congrArg (fun B => (Int.castRingHom ℚ).mapMatrix B *ᵥ v) (adjugate_mul A)
  simp only [map_mul, map_zsmul, map_one, ← mulVec_mulVec, smul_mulVec, one_mulVec] at q
  rw [show (Int.castRingHom ℚ).mapMatrix A *ᵥ v = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero r from funext fun i => (dotProduct_comm ..).trans (hr i)] at q
  refine ⟨A.det.sign • A.adjugate *ᵥ r, ?_⟩
  rw [← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, Int.cast_smul_eq_zsmul, mul_smul, ← q]
  exact funext fun i => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mulVec, dotProduct]

end finite_scale_index.WeightedAutomorphyFactor.ProjectivePolynomial
