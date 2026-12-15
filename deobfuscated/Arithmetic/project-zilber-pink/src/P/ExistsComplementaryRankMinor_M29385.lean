import P.CutOutInWeight_M59887
import P.AlgebraicIndependentOfAdjoinEqTop_M79938

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor.PolynomialElimination_1
open Matrix finite_scale_index.L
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
open Polynomial in
theorem exists_pullback_graph_subgroup : graded_vanishing_filtration_bound_1 := fun D D' E e _ => by
  obtain ⟨a, ha⟩ := mat_100 E.n
  obtain ⟨b, hb⟩ := local_bound_matrix_image D'.n
  obtain ⟨κ, hk⟩ := Finite.exists_le fun p : _ × _ => (scaled_mul_mem_filtration D'.L ℤ p.1 p.2).natAbs
  obtain ⟨c, hc⟩ := exists_simple_lie_algebra_realization (C D'.n.factorial * ((X + C 2) ^ a + C D'.n * (C κ * ((X + C 2) ^ a + C 2) ^ b)) ^ D'.n)
  refine ⟨c, fun G x s n => ?_⟩
  obtain ⟨S, s1, s2⟩ := ha G x s
  have dt : ∀ u v t, fib_100.thi_100 e u v ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t = u ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (t ∘ e ∘ .inl) + v ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (t ∘ e ∘ .inr) := fun u v t =>
    (comp_equiv_symm_dotProduct ..).trans (Fintype.sum_sum_type _)
  let K : RootCorootAxioms D'.n := ⨅ t ∈ S, LinearMap.ker ((dotProductBilin ℚ ℚ).flip (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (t ∘ e ∘ .inr)))
  have com_109 : ∀ z, z ∈ K ↔ ∀ t ∈ S, z ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (t ∘ e ∘ .inr) = 0 := fun z => by simp only [K, Submodule.mem_iInf]; rfl
  have shifted_commutator_sandwich_eq_zero : ∀ z, fib_100.thi_100 e 0 z ∈ G ↔ z ∈ K := fun z => by simp only [s2, com_109, dt, zero_dotProduct, zero_add]
  have mul_106 := hb K _ ⟨(· ∘ e ∘ .inr) '' S, Set.forall_mem_image.2 fun t m i => s1 t m _, fun z => (com_109 z).trans
    ⟨fun h => Set.forall_mem_image.2 h, fun h t m => h _ ⟨t, m, rfl⟩⟩⟩
  have exists_unimodular_congr_lower_bound_of_diag : ∀ v z, v ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (scaled_mul_mem_filtration D'.L ℤ *ᵥ z) = fib_100.killing_pairing_ne_zero D' v (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z) := fun v z =>
    congrArg _ (funext fun i => (Int.castRingHom ℚ).map_mulVec _ z i)
  obtain ⟨A, a1, a2⟩ := exists_complementary_rank_minor ((· ∘ e ∘ .inr) '' S ∪ (scaled_mul_mem_filtration D'.L ℤ *ᵥ ·) '' {z | prime_dvd_of_deriv_eq_zero_of_residue_eq_zero z ∈ K ∧ ∀ i, |z i| ≤ (((x + 2) ^ a + 2) ^ b : ℕ)}) fun v h =>
    have m := (com_109 v).2 fun t m => h _ (.inl ⟨t, m, rfl⟩)
    n v ((shifted_commutator_sandwich_eq_zero v).2 m) (algebraic_independent_of_adjoin_eq_top (W := (dot_singleton_coordinate v).comap (scaled_mul_mem_filtration D'.L ℚ).mulVecLin) mul_106 (fun z p q => (exists_unimodular_congr_lower_bound_of_diag v z).symm.trans (h _ (.inr ⟨z, ⟨p, q⟩, rfl⟩))) m)
  refine ⟨A.det.natAbs, Int.natAbs_pos.2 a2, le_trans ?_ (hc x), fun u v m o => ?_⟩
  · have := det_le (A := A) (abv := AbsoluteValue.abs) (x := (((x + 2) ^ a + D'.n * (κ * ((x + 2) ^ a + 2) ^ b) : ℕ) : ℤ)) fun i j => by
      obtain ⟨t, m, r⟩ | ⟨z, m, r⟩ := a1 i <;> rw [← r]
      · exact (s1 t m _).trans (Int.ofNat_le.2 (Nat.le_add_right ..))
      · exact (norm_sq_mul_pow_le_sum_of_squares (fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (hk (j, l)))) m.2).trans (Int.ofNat_le.2 (Nat.le_add_left ..))
    simp only [eval_mul, eval_add, eval_pow, eval_C, eval_X]
    rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul, ← Int.natCast_natAbs] at this
    exact_mod_cast this
  choose r hr using fun i => show ∃ r : ℤ, v ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A i) = r by
    obtain ⟨t, p, r⟩ | ⟨z, p, r⟩ := a1 i <;> rw [← r]
    · exact ⟨-(u ⬝ᵥ t ∘ e ∘ .inl), (eq_neg_of_add_eq_zero_right ((dt ..).symm.trans ((s2 _).1 m t p))).trans (by simp [dotProduct, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero])⟩
    · exact ⟨0, (exists_unimodular_congr_lower_bound_of_diag v z).trans (o _ ((shifted_commutator_sandwich_eq_zero _).2 p.1))⟩
  have q := congrArg (fun B => (Int.castRingHom ℚ).mapMatrix B *ᵥ v) (adjugate_mul A)
  simp only [map_mul, map_zsmul, map_one, ← mulVec_mulVec, smul_mulVec, one_mulVec] at q
  rw [show (Int.castRingHom ℚ).mapMatrix A *ᵥ v = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero r from funext fun i => (dotProduct_comm ..).trans (hr i)] at q
  refine ⟨A.det.sign • A.adjugate *ᵥ r, ?_⟩
  rw [← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, Int.cast_smul_eq_zsmul, mul_smul, ← q]
  exact funext fun i => by simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mulVec, dotProduct]

end finite_scale_index.WeightedAutomorphyFactor.PolynomialElimination_1
