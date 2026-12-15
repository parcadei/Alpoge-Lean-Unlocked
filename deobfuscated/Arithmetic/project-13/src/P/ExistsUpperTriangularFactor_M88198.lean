import P.SharpPairingEstimates_M18619
import P.LocalImageBot_M72714
import P.CastIntMatrixMul_M33068
import P.ImageTopEqPower_M80518
import P.HasSumLogPrimeMulValuation_M39212

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

namespace prime_log_bound_of_matrix_bound
open int_102 int_102.Sub w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1

variable (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem prime_operator_mono (t : Matrix κ ι A.Pol_101) {X Y : (A.exi_101 ℓ).T.toint_102.Sub ι} (h : X ≤ Y) :
    A.B.op ℓ t X ≤ A.B.op ℓ t Y := by
  have e := A.B.op_sup ℓ t X Y
  rw [sup_eq_right.2 h] at e
  rw [e]
  exact le_sup_left

omit [Fintype ι] [Fintype μ] in
theorem integer_matrix_to_field_mul (s : Matrix μ κ A.Pol_101) (t : Matrix κ ι A.Pol_101) : integer_matrix_to_field (s * t) =
    integer_matrix_to_field s * integer_matrix_to_field t :=
  Matrix.map_mul (f := algebraMap A.Pol_101 A.F)

omit [Fintype ι] in
theorem integer_matrix_to_field_one [DecidableEq ι] : integer_matrix_to_field (1 : Matrix ι ι A.Pol_101) = 1 := by
  ext i j
  simp only [integer_matrix_to_field, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp

omit [Fintype ι] in
theorem integer_matrix_smul_one [DecidableEq ι] (c : A.Pol_101) :
    integer_matrix_to_field (c • (1 : Matrix ι ι A.Pol_101)) = (c : A.F) • (1 : Matrix ι ι A.F) := by
  ext i j
  simp only [integer_matrix_to_field, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

omit [Fintype ι] [Fintype κ] in
theorem integer_matrix_to_field_cast_int_matrix (t : Matrix κ ι ℤ) : integer_matrix_to_field (cast_int_matrix (𝓞 A.F) t) = cast_int_matrix A.F t := by
  ext i j
  simp [integer_matrix_to_field, cast_int_matrix]

theorem matrix_op_one [DecidableEq ι] (X : (A.exi_101 ℓ).T.toint_102.Sub ι) :
    A.B.op ℓ (1 : Matrix ι ι A.Pol_101) X = X := by
  have e := A.B.matrix_identity_at_prime ℓ (1 : Matrix ι ι ℤ) X
  rwa [show cast_int_matrix (𝓞 A.F) (1 : Matrix ι ι ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one,
    int_102.Sub.map_one_1] at e

theorem lattice_bound_map_of_left_inverse [DecidableEq ι] {t t' : Matrix ι ι A.Pol_101} (h : t' * t = 1) (S : A.M.Sub ι) :
    A.B.disjoint_average_norm_dist_bounds ℓ (S.map (integer_matrix_to_field t)) = A.B.op ℓ t (A.B.disjoint_average_norm_dist_bounds ℓ S) := by
  refine le_antisymm ?_ (A.B.matrix_bound ℓ t S)
  have h' : t * t' = 1 := mul_eq_one_comm.1 h
  calc A.B.disjoint_average_norm_dist_bounds ℓ (S.map (integer_matrix_to_field t)) = A.B.op ℓ t
        (A.B.op ℓ t' (A.B.disjoint_average_norm_dist_bounds ℓ (S.map (integer_matrix_to_field t)))) := by
        rw [← A.B.op_mul, h', matrix_op_one]
    _ ≤ A.B.op ℓ t (A.B.disjoint_average_norm_dist_bounds ℓ ((S.map (integer_matrix_to_field t)).map (integer_matrix_to_field t'))) :=
        prime_operator_mono A ℓ t (A.B.matrix_bound ℓ t' _)
    _ = A.B.op ℓ t (A.B.disjoint_average_norm_dist_bounds ℓ S) := by
        rw [int_102.Sub.ring_map_comp_compatible, ← integer_matrix_to_field_mul, h, integer_matrix_to_field_one, int_102.Sub.map_one_1]

theorem linear_form_mul_matrix_eq_cast (e : ℕ) : weighted_atlas_transform.linear_form_mul_matrix (1 : A.Pol_101) 0 e =
    cast_int_matrix (𝓞 A.F) (weighted_atlas_transform.linear_form_mul_matrix (1 : ℤ) 0 e) := by
  ext i j
  simp only [weighted_atlas_transform.linear_form_mul_matrix, cast_int_matrix, Matrix.map_apply]
  split_ifs <;> simp

theorem exists_left_inverse_linear_form_mul_matrix (e : ℕ) : ∃ r : Matrix (Fin e) (Fin (e + 1)) ℤ,
    r * weighted_atlas_transform.linear_form_mul_matrix (1 : ℤ) 0 e = 1 :=
  weighted_atlas_transform.exists_left_inverse_linear_form_mul isCoprime_one_left e

theorem lattice_bound_map_linear_form (e : ℕ) (Y : A.M.Sub (Fin e)) :
    A.B.disjoint_average_norm_dist_bounds ℓ (Y.map (integer_matrix_to_field (weighted_atlas_transform.linear_form_mul_matrix (1 : A.Pol_101) 0 e))) =
        (A.B.disjoint_average_norm_dist_bounds ℓ Y).map (weighted_atlas_transform.linear_form_mul_matrix (1 : ℤ) 0 e) := by
  obtain ⟨r, hr⟩ := exists_left_inverse_linear_form_mul_matrix e
  rw [linear_form_mul_matrix_eq_cast, integer_matrix_to_field_cast_int_matrix]
  exact w_arith.AllDegreesForm_1.EquivariantRadialContraction.PrimeDistributions.padic_weighted_pairing_bound.local_bounds_map A ℓ hr Y

theorem exists_upper_triangular_factor (hM : coprime_linear_form_matrix_transform) {s Q : A.Pol_101} (hc : IsCoprime s Q) (e : ℕ) :
    ∃ (u u' : Matrix (Fin (e + 1)) (Fin (e + 1)) A.Pol_101) (w w' : Matrix (Fin e) (Fin e) A.Pol_101),
      u' * u = 1 ∧ w' * w = 1 ∧ weighted_atlas_transform.linear_form_mul_matrix Q (-s) e = u' * (weighted_atlas_transform.linear_form_mul_matrix (1 : A.Pol_101) 0 e * w) := by
  obtain ⟨t, t', h⟩ := hM A.Pol_101 s Q hc
  refine ⟨t (e + 1), t' (e + 1), t e, t' e, (h (e + 1)).1, (h e).1, ?_⟩
  rw [← (h e).2.2, ← Matrix.mul_assoc, (h (e + 1)).1, Matrix.one_mul]

theorem linear_form_matrix_weight_bound (hM : coprime_linear_form_matrix_transform) {s Q : A.Pol_101} (hc : IsCoprime s Q) (e : ℕ)
    (S : A.M.Sub (Fin e)) :
    A.B.disjoint_average_norm_dist_bounds ℓ (S.map (integer_matrix_to_field (weighted_atlas_transform.linear_form_mul_matrix Q (-s) e))) =
        A.B.op ℓ (weighted_atlas_transform.linear_form_mul_matrix Q (-s) e) (A.B.disjoint_average_norm_dist_bounds ℓ S) := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := exists_upper_triangular_factor A hM hc e
  rw [hl, integer_matrix_to_field_mul, integer_matrix_to_field_mul, ← int_102.Sub.ring_map_comp_compatible, ← int_102.Sub.ring_map_comp_compatible,
    lattice_bound_map_of_left_inverse A ℓ (mul_eq_one_comm.1 hu), lattice_bound_map_linear_form, lattice_bound_map_of_left_inverse A ℓ hw,
    ← A.B.matrix_identity_at_prime, ← linear_form_mul_matrix_eq_cast, ← A.B.op_mul, ← A.B.op_mul, Matrix.mul_assoc]

theorem linear_form_matrix_action_apply (hM : coprime_linear_form_matrix_transform) (hL : LocalMatrixContraction A.B) {q : Nat.Primes} {n : A.X q}
    (hn : A.B.ValuationPatchCover q n) {s Q : A.Pol_101} (hc : IsCoprime s Q) (e : ℕ) (S : A.M.Sub (Fin e)) :
    A.B.local_subspace_mass q (S.map (integer_matrix_to_field (weighted_atlas_transform.linear_form_mul_matrix Q (-s) e))) n = A.B.local_subspace_mass q S n := by
  obtain ⟨u, u', w, w', hu, hw, hl⟩ := exists_upper_triangular_factor A hM hc e
  obtain ⟨r, hr⟩ := exists_left_inverse_linear_form_mul_matrix e
  rw [hl, integer_matrix_to_field_mul, integer_matrix_to_field_mul, ← int_102.Sub.ring_map_comp_compatible, ← int_102.Sub.ring_map_comp_compatible,
    hL.matrix_sum_identity q u' u _ n (mul_eq_one_comm.1 hu) hn, PrimeLocalModels.local_subspace_mass, lattice_bound_map_linear_form,
    Closed_1.relative_weight_map hr (A.B.prime_congruence_1 q _).1 n.pt.2, ← PrimeLocalModels.local_subspace_mass,
        hL.matrix_sum_identity q w w' S n hw hn]

omit [Fintype ι] in
theorem cast_smul_one_matrix [DecidableEq ι] (c : ℤ) :
    cast_int_matrix (𝓞 A.F) (c • (1 : Matrix ι ι ℤ)) = (c : A.Pol_101) • (1 : Matrix ι ι A.Pol_101) := by
  ext i j
  simp only [cast_int_matrix, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> simp

theorem map_integer_matrix_comp {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.Pol_101}
    {r : Matrix (Fin e) (Fin (e + 1)) A.Pol_101} {Q : ℕ}
    (hQ : 0 < Q) (hr : r * l = (Q : A.Pol_101) ^ e • 1) (S : A.M.Sub (Fin e)) :
    (S.map (integer_matrix_to_field l)).map (integer_matrix_to_field r) = S := by
  have hu : IsUnit ((((Q : A.Pol_101) ^ e : A.Pol_101) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [int_102.Sub.ring_map_comp_compatible, ← integer_matrix_to_field_mul, hr, integer_matrix_smul_one, int_102.Sub.map_unit_smul hu,
      int_102.Sub.map_one_1]

theorem map_matrix_inf {e : ℕ} {l : Matrix (Fin (e + 1)) (Fin e) A.Pol_101}
    {r : Matrix (Fin e) (Fin (e + 1)) A.Pol_101}
    {Q : ℕ} (hQ : 0 < Q) (hr : r * l = (Q : A.Pol_101) ^ e • 1) (S : A.M.Sub (Fin e)) :
    S.map (integer_matrix_to_field l) ⊓ int_102.Sub.exi_108 (integer_matrix_to_field r) (⊥ : A.M.Sub (Fin e)) = ⊥ := by
  have hu : IsUnit ((((Q : A.Pol_101) ^ e : A.Pol_101) : A.F)) := by
    refine Ne.isUnit ?_
    push_cast
    exact pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  rw [← int_102.Sub.map_inf_comap, int_102.Sub.matrix_pullback_comp, ← integer_matrix_to_field_mul, hr, integer_matrix_smul_one,
    int_102.Sub.matrix_map_unit_smul hu, int_102.Sub.comap_valuation_eq_one_iff_3, inf_bot_eq, int_102.Sub.map_bot_1]

theorem scalar_matrix_transform_bound (hM : coprime_linear_form_matrix_transform) {s : A.Pol_101} {Q : ℕ} (hQ : 0 < Q)
    (hc : IsCoprime s (Q : A.Pol_101)) {e : ℕ}
    {r : Matrix (Fin e) (Fin (e + 1)) A.Pol_101} (hr : r * weighted_atlas_transform.linear_form_mul_matrix (Q : A.Pol_101) (-s) e = (Q : A.Pol_101) ^ e • 1)
    (S : A.M.Sub (Fin e)) :
    A.B.local_matrix_mass ℓ r (S.map (integer_matrix_to_field (weighted_atlas_transform.linear_form_mul_matrix (Q : A.Pol_101) (-s) e))) =
      ENNReal.ofReal (padicValInt ℓ ((Q : ℤ) ^ e) * Fin_101.eta_100 S) := by
  have hq : ((Q : ℤ) ^ e) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hQ.ne')
  have hk := local_pairing_int_smul.relative_value_map_bound A ℓ (1 : Matrix (Fin e) (Fin e) ℤ) S (arithmetic_prime_property A ℓ 1 S).2.2.1
    (Nat.cast_nonneg (padicValInt ℓ ((Q : ℤ) ^ e)))
  rw [int_102.Sub.map_one_1, show cast_int_matrix A.F (1 : Matrix (Fin e) (Fin e) ℤ) = 1 from
    Matrix.map_one _ Int.cast_zero Int.cast_one, int_102.Sub.map_one_1] at hk
  rw [PrimeLocalModels.local_matrix_mass, map_integer_matrix_comp A hQ hr, linear_form_matrix_weight_bound A ℓ hM hc, ← A.B.op_mul, hr,
    show ((Q : A.Pol_101) ^ e) = (((Q : ℤ) ^ e : ℤ) : A.Pol_101) by
      push_cast; rfl, ← cast_smul_one_matrix, A.B.matrix_identity_at_prime,
    A.B.exists_monic_annihilator_of_commute ℓ _ (A.B.prime_congruence_1 ℓ S).1.1 _ hq]
  exact hk

def primes_up_to (Q : ℕ) : Finset Nat.Primes := (Finset.range (Q + 1)).subtype Nat.Prime

theorem sum_log_prime_mul_valuation_pow {Q : ℕ} (hQ : 0 < Q) (e : ℕ) :
    ∑ ℓ ∈ primes_up_to Q, Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) = e * Real.log Q := by
  rw [← (has_sum_log_prime_mul_valuation ((Q : ℤ) ^ e)).unique (hasSum_sum_of_ne_finset_zero ?_)]
  · push_cast
    rw [abs_of_nonneg (by positivity), Real.log_pow]
  · intro ℓ hℓ
    have hlt : Q < (ℓ : ℕ) := by
      have h : ¬ (ℓ : ℕ) < Q + 1 := fun h => hℓ (Finset.mem_subtype.2 (Finset.mem_range.2 h))
      omega
    have hnd : ¬ ((ℓ : ℕ) : ℤ) ∣ (Q : ℤ) ^ e := by
      intro hd
      rw [← Nat.cast_pow, Int.natCast_dvd_natCast] at hd
      exact absurd (Nat.le_of_dvd hQ (ℓ.2.dvd_of_dvd_pow hd)) (by omega)
    rw [padicValInt.eq_zero_of_not_dvd hnd]
    simp

theorem log_bound_of_power_estimate {s : A.Pol_101} {Q : ℕ} (hQ : 0 < Q) (hs : house (s : A.F) ≤ Q) {e : ℕ} {x : A.Pol_101}
    (hx : x = 0 ∨ ∃ a < e, x = s ^ a * (Q : A.Pol_101) ^ (e - 1 - a)) : lie_hom_of_commutator x ≤
        ((e - 1 : ℕ) : ℝ) * Real.log Q := by
  have h_loc_3705 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have key : max 1 (house (x : A.F)) ≤ (Q : ℝ) ^ (e - 1) := by
    refine max_le (one_le_pow₀ h_loc_3705) ?_
    rcases hx with rfl | ⟨a, ha, rfl⟩
    · simp [NumberField.house]
    · have e' : ((s ^ a * (Q : A.Pol_101) ^ (e - 1 - a) : A.Pol_101) : A.F) =
          ((Q ^ (e - 1 - a) : ℕ) : A.F) * (s : A.F) ^ a := by
        push_cast
        ring
      rw [e', house_nat_mul]
      calc ((Q ^ (e - 1 - a) : ℕ) : ℝ) * house ((s : A.F) ^ a) ≤
            (Q : ℝ) ^ (e - 1 - a) * (Q : ℝ) ^ a := by
            push_cast
            exact mul_le_mul_of_nonneg_left ((house_pow _ a).le.trans
              (pow_le_pow_left₀ (house_nonneg _) hs a)) (by positivity)
        _ = (Q : ℝ) ^ (e - 1) := by rw [← pow_add]; congr 1; omega
  calc lie_hom_of_commutator x = Real.log (max 1 (house (x : A.F))) := rfl
    _ ≤ Real.log ((Q : ℝ) ^ (e - 1)) := Real.log_le_log (by positivity) key
    _ = ((e - 1 : ℕ) : ℝ) * Real.log Q := Real.log_pow _ _

theorem rank_bound_le_card (S : A.M.Sub ι) : Fin_101.eta_100 S ≤ Fintype.card ι := by
  have h := Fin_101.subspace_measure_strict_mono.monotone (le_top : S ≤ ⊤)
  rwa [Fin_101.rank_top_eq_card, A.paired_integrals_eq_diagonal, mul_one] at h

end prime_log_bound_of_matrix_bound

open prime_log_bound_of_matrix_bound in
theorem prime_log_of_matrix_bound : prime_log_bound_of_matrix_bound := by
  intro hM hD A q n s Q e S h_loc_19495 hn hQ hc hs hS
  obtain ⟨r, hr, h_loc_576⟩ := hD A.Pol_101 s (Q : A.Pol_101) e
  have h_loc_3705 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hc0 : (0 : ℝ) ≤ ((e - 1 : ℕ) : ℝ) * Real.log Q :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h_loc_3705)
  obtain ⟨-, K⟩ := h_loc_19495.2 r (S.map (integer_matrix_to_field (weighted_atlas_transform.linear_form_mul_matrix (Q : A.Pol_101) (-s) e))) _ (primes_up_to Q)
    (int_102.GeneratedSublattice.map _ hS) hc0 fun k i => log_bound_of_power_estimate A hQ hs (h_loc_576 k i)
  have hsum : ∑ ℓ ∈ primes_up_to Q, Real.log ℓ *
      (A.B.local_matrix_mass ℓ r (S.map (integer_matrix_to_field (weighted_atlas_transform.linear_form_mul_matrix (Q : A.Pol_101) (-s) e)))).toReal =
          e * Real.log Q * Fin_101.eta_100 S := by
    have ht : ∀ ℓ : Nat.Primes, Real.log ℓ *
        (A.B.local_matrix_mass ℓ r (S.map (integer_matrix_to_field (weighted_atlas_transform.linear_form_mul_matrix (Q : A.Pol_101) (-s) e)))).toReal =
          Real.log ℓ * (padicValInt ℓ ((Q : ℤ) ^ e) : ℝ) * Fin_101.eta_100 S := fun ℓ => by
      rw [scalar_matrix_transform_bound A ℓ hM hQ hc hr, ENNReal.toReal_ofReal
          (mul_nonneg (Nat.cast_nonneg _) (Fin_101.subspace_measure_nonneg_1 _)),
        mul_assoc]
    rw [Finset.sum_congr rfl fun ℓ _ => ht ℓ, ← Finset.sum_mul, sum_log_prime_mul_valuation_pow hQ]
  rw [map_matrix_inf A hQ hr, map_integer_matrix_comp A hQ hr,
      (w_arith.AllDegreesForm_1.EquivariantRadialContraction.NumberFieldPrimeMeasures.valued_extension_condition_1.prime_splitting_condition_holds A).1, Fintype.card_fin, Fintype.card_fin, hsum,
    show e + 1 + e = 2 * e + 1 by omega] at K
  unfold masked_submodule_weight indexed_number_field_real_constant
  rw [linear_form_matrix_action_apply A hM h_loc_19495.1 hn hc]
  have hlg := rank_bound_le_card A S
  rw [Fintype.card_fin] at hlg
  have h_loc_8549 := Fin_101.subspace_measure_nonneg_1 S
  have hσ : 0 ≤ number_field_height_constant A.F := by unfold number_field_height_constant; positivity
  have exh_100 := Real.log_nonneg h_loc_3705
  have hmid : Fin_101.eta_100 S * Real.log Q ≤ e * Real.log Q * Fin_101.eta_100 S - Fin_101.eta_100 S *
      (((e - 1 : ℕ) : ℝ) * Real.log Q) := by
    rcases e with _ | e
    · have : Fin_101.eta_100 S = 0 := le_antisymm (by simpa using hlg) h_loc_8549
      simp [this]
    · rw [Nat.add_sub_cancel]
      push_cast
      linarith
  have hσ' : Fin_101.eta_100 S * number_field_height_constant A.F ≤ e * number_field_height_constant A.F := mul_le_mul_of_nonneg_right hlg hσ
  push_cast at K ⊢
  nlinarith
end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone NumberField translated_modular_norm w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.NumberFieldPrimeSets

private theorem singleton_matrix_mul {R : Type} [CommRing R] {ι : Type} [Fintype ι] (c : R)
    (t : Matrix Unit ι R) :
    (Matrix.of fun _ _ : Unit => c) * t = c • t := by
  ext x i
  simp [Matrix.mul_apply]

private theorem singleton_matrix_mul_1 {R : Type} [CommRing R] (c d : R) :
    (Matrix.of fun _ _ : Unit => c * d) = (Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ :
        Unit => d := by
  ext x y
  simp [Matrix.mul_apply]

private theorem initial_term_expansion {R : Type} [CommRing R] (u w : R) (e : ℕ) :
    weighted_atlas_transform.binary_monomial_row (u, w) e = ∑ i : Fin e, (u ^ (i : ℕ) * w ^ (e - 1 - i)) • weighted_atlas_transform.exists_geometric_bound_of_generators R e i := by
  ext x c
  simp [weighted_atlas_transform.binary_monomial_row, weighted_atlas_transform.exists_geometric_bound_of_generators, Matrix.sum_apply, Fin.val_inj]

private theorem map_weighted_sum_le {K : Type} [Field K] {M : Fin_101.{0} K} {e : ℕ}
    (V : Fin e → M.Sub Unit) (i : Fin e) :
    (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum V).map (weighted_atlas_transform.exists_geometric_bound_of_generators K e i) ≤ V i := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' := (weighted_atlas_transform.mem_coordinate_product_iff V x).1 hx i
  convert hx' using 1
  funext k
  simp [binary_map_apply_eq_sum, weighted_atlas_transform.exists_geometric_bound_of_generators, Fin.val_inj]

variable (A : MaskedCoefficientBounds) (ℓ : Nat.Primes)

private theorem prime_operator_mono {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι A.Pol_101)
    {S S' : (A.exi_101 ℓ).T.Sub ι}
    (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem average_operator_le {ι : Type} [Fintype ι] (t : Matrix Unit ι A.Pol_101) (S : A.M.Sub ι) :
    A.B.op ℓ t (A.B.disjoint_average_norm_dist_bounds ℓ S) ≤ (A.exi_101 ℓ).T.o := by
  refine (A.B.matrix_bound ℓ t S).trans ?_
  rw [← (A.exi_101 ℓ).image_top_eq_power, ← A.B.pointwise_eq]
  exact (A.B.disjoint_average_norm_dist_bounds ℓ).mono le_top

private theorem map_scalar_matrix_le_1 (c : A.Pol_101) (V : A.M.Sub Unit) :
    V.map (integer_matrix_to_field (Matrix.of fun _ _ : Unit => c)) ≤ V := by
  rintro _ ⟨x, hx, rfl⟩
  have e : arithmeticAction_1 A.M.W (integer_matrix_to_field (Matrix.of fun _ _ : Unit => c)) x = (c : A.F) • x := by
    funext k
    simp [binary_map_apply_eq_sum]
  rw [e]
  exact V.1.smul_mem _ hx

private theorem scalar_op_le (c : A.Pol_101) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.disjoint_average_norm_dist_bounds ℓ V) ≤ A.B.disjoint_average_norm_dist_bounds ℓ V :=
  (A.B.matrix_bound ℓ _ _).trans ((A.B.disjoint_average_norm_dist_bounds ℓ).mono (map_scalar_matrix_le_1 A _ _))

private theorem nat_scalar_op_eq {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m) (V : A.M.Sub Unit) :
    A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.Pol_101)) (A.B.disjoint_average_norm_dist_bounds ℓ V) = A.B.disjoint_average_norm_dist_bounds ℓ V := by
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by simp [Int.natCast_eq_zero.1 h])
  have hc : (Matrix.of fun _ _ : Unit => (m : A.Pol_101)) =
      cast_int_matrix A.Pol_101 ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext x y
    simp only [cast_int_matrix, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, Matrix.of_apply]
    push_cast
    rfl
  have wed_100 : padicValInt ℓ (m : ℤ) = 0 := by
    rw [padicValInt.of_nat]
    exact padicValNat.eq_zero_of_not_dvd hm
  rw [hc, A.B.matrix_identity_at_prime, A.B.exists_monic_annihilator_of_commute ℓ _ (A.B.prime_congruence_1 ℓ V).1.1 _ hm0, wed_100, Nat.cast_zero,
    Closed_1.zero_stage_eq_self (A.B.prime_congruence_1 ℓ V).1.1]

private theorem scalar_op_congr (c d : A.Pol_101) {m : ℕ} (hm : ¬ (ℓ : ℕ) ∣ m)
    (h : (m : A.Pol_101) * c = d)
    (V : A.M.Sub Unit) : A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.disjoint_average_norm_dist_bounds ℓ V) =
      A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.disjoint_average_norm_dist_bounds ℓ V) :=
  calc A.B.op ℓ (Matrix.of fun _ _ : Unit => c) (A.B.disjoint_average_norm_dist_bounds ℓ V)
      = A.B.op ℓ (Matrix.of fun _ _ : Unit => c)
          (A.B.op ℓ (Matrix.of fun _ _ : Unit => (m : A.Pol_101)) (A.B.disjoint_average_norm_dist_bounds ℓ V)) := by
            rw [nat_scalar_op_eq A ℓ hm V]
    _ = A.B.op ℓ ((Matrix.of fun _ _ : Unit => c) * Matrix.of fun _ _ : Unit => (m : A.Pol_101))
        (A.B.disjoint_average_norm_dist_bounds ℓ V) :=
        (A.B.op_mul ℓ _ _ _).symm
    _ = A.B.op ℓ (Matrix.of fun _ _ : Unit => d) (A.B.disjoint_average_norm_dist_bounds ℓ V) := by
      rw [← singleton_matrix_mul_1, mul_comm, h]

theorem prime_nat_estimate_1 : ideal_residue_condition := by
  intro A k R H N z C ℓ s a Q e v hdvd
  obtain ⟨m, hm, b, hb⟩ := hdvd
  set u : A.Pol_101 := s - N v * Q with hu
  set Z : ℕ → A.M.Sub Unit := fun i => (z v).step ((R : ℝ) - i) with int_109
  set g : Matrix (Fin 2) (Fin 2) A.Pol_101 := !![1, (N v : A.Pol_101); 0, 1] with hg
  set ChainMatrixConditions : Fin e → Matrix Unit (Fin e) A.Pol_101 := fun i => weighted_atlas_transform.exists_geometric_bound_of_generators A.Pol_101 e i * weighted_atlas_transform.symmetric_power_matrix g e with hCf
  have hG : C.E.map_111 e ≤ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun j : Fin e => Z j).map
      (weighted_atlas_transform.symmetric_power_matrix (cast_int_matrix A.F (PrimeResidues_4.prime_ideal_extension_step (N v))) e) := by
    have h0 : C.E.map_111 e ≤ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun j : Fin e => (C.E.z v).step (C.E.R v - j)).map
        (weighted_atlas_transform.symmetric_power_matrix (C.E.g v) e) :=
      iInf_le (fun w => (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun j : Fin e => (C.E.z w).step (C.E.R w - j)).map
          (weighted_atlas_transform.symmetric_power_matrix (C.E.g w) e)) v
    rwa [C.E.cast v, C.exists_factorial_unit_threshold_of_std v, C.scaled_pair_sum v, C.range v] at h0
  have coef : ∀ i, A.B.op ℓ (ChainMatrixConditions i) (A.B.disjoint_average_norm_dist_bounds ℓ (C.E.map_111 e)) ≤ A.B.disjoint_average_norm_dist_bounds ℓ (Z i) := by
    intro i
    refine (A.B.matrix_bound ℓ _ _).trans ((A.B.disjoint_average_norm_dist_bounds ℓ).mono ((int_102.Sub.map_monomial_1 _ hG).trans ?_))
    have hgn : cast_int_matrix A.F (PrimeResidues_4.prime_ideal_extension_step (N v)) * g.map (algebraMap A.Pol_101 A.F) = 1 := by
      ext x y
      fin_cases x <;> fin_cases y <;> simp [g, cast_int_matrix, PrimeResidues_4.prime_ideal_extension_step, Matrix.mul_apply,
          Fin.sum_univ_two]
    have hc : (weighted_atlas_transform.exists_geometric_bound_of_generators A.Pol_101 e i).map (algebraMap A.Pol_101 A.F) = weighted_atlas_transform.exists_geometric_bound_of_generators A.F e i := by
      ext x c
      simp [weighted_atlas_transform.exists_geometric_bound_of_generators, apply_ite (algebraMap A.Pol_101 A.F)]
    have ht : integer_matrix_to_field (ChainMatrixConditions i) * weighted_atlas_transform.symmetric_power_matrix (cast_int_matrix A.F (PrimeResidues_4.prime_ideal_extension_step (N v))) e =
        weighted_atlas_transform.exists_geometric_bound_of_generators A.F e i := by
      rw [integer_matrix_to_field, Matrix.map_mul, hc, weighted_atlas_transform.map_symmetric_power_matrix, Matrix.mul_assoc, ← weighted_atlas_transform.symmetric_power_matrix_mul, hgn,
          weighted_atlas_transform.symmetric_power_matrix_one,
        Matrix.mul_one]
    rw [int_102.Sub.ring_map_comp_compatible, ht]
    exact map_weighted_sum_le _ i
  have exi_115 : weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) e =
      ∑ i : Fin e, (Matrix.of fun _ _ : Unit => u ^ (i : ℕ) * (Q : A.Pol_101) ^ (e - 1 - i)) * ChainMatrixConditions i := by
    have h1 : weighted_atlas_transform.symmetric_power_matrix !![1, -(N v : A.Pol_101); 0, 1] e * weighted_atlas_transform.symmetric_power_matrix g e = 1 := by
      rw [← weighted_atlas_transform.symmetric_power_matrix_mul]
      have : g * !![1, -(N v : A.Pol_101); 0, 1] = 1 := by
        ext x y
        fin_cases x <;> fin_cases y <;> simp [g, Matrix.mul_apply, Fin.sum_univ_two]
      rw [this, weighted_atlas_transform.symmetric_power_matrix_one]
    calc weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) e
        = weighted_atlas_transform.binary_monomial_row (s, (Q : A.Pol_101)) e * weighted_atlas_transform.symmetric_power_matrix !![1, -(N v : A.Pol_101); 0, 1] e * weighted_atlas_transform.symmetric_power_matrix g e := by
          rw [Matrix.mul_assoc, h1, Matrix.mul_one]
      _ = weighted_atlas_transform.binary_monomial_row (u, (Q : A.Pol_101)) e * weighted_atlas_transform.symmetric_power_matrix g e := by
          rw [weighted_atlas_transform.binary_monomial_row_mul_symmetric_power]
          congr 3 <;> simp [hu, sub_eq_add_neg]
      _ = _ := by
          rw [initial_term_expansion, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.smul_mul, singleton_matrix_mul]
  have hm' : ∀ i : ℕ, ¬ (ℓ : ℕ) ∣ m ^ i := fun i h => hm (ℓ.2.dvd_of_dvd_pow h)
  have commute_adjoin_of_commute_pow : ∀ i : ℕ, ((m ^ i : ℕ) : A.Pol_101) * (u ^ i * (Q : A.Pol_101) ^ (e - 1 - i)) =
      a ^ i * (b ^ i * (Q : A.Pol_101) ^ (e - 1 - i)) := by
    intro i
    rw [Nat.cast_pow, ← mul_assoc, ← mul_pow, hb, mul_pow, mul_assoc]
  rw [exi_115]
  refine Finset.sum_induction _ (fun t => A.B.op ℓ t (A.B.disjoint_average_norm_dist_bounds ℓ (C.E.map_111 e)) ≤ _)
    (fun t t' ht ht' => (A.B.op_add ℓ t t' _).trans (sup_le ht ht')) ?_ fun i _ => ?_
  · rw [← Matrix.mul_zero (M := (Matrix.of fun _ _ : Unit => a ^ (2 * R) : Matrix Unit Unit A.Pol_101))
        (o := Fin e),
      A.B.op_mul]
    exact le_sup_of_le_right (prime_operator_mono A ℓ _ (average_operator_le A ℓ _ _))
  rw [A.B.op_mul]
  refine (prime_operator_mono A ℓ _ (coef i)).trans ?_
  rw [scalar_op_congr A ℓ _ _ (hm' i) (commute_adjoin_of_commute_pow i)]
  rcases lt_or_ge (i : ℕ) (2 * R) with hi | hi
  · rw [singleton_matrix_mul_1, A.B.op_mul]
    refine le_sup_of_le_left ((prime_operator_mono A ℓ _ (scalar_op_le A ℓ _ _)).trans ?_)
    exact Finset.le_sup (f := fun j => A.B.op ℓ (Matrix.of fun _ _ : Unit => a ^ j)
        (A.B.disjoint_average_norm_dist_bounds ℓ (Z j)))
      (Finset.mem_range.2 hi)
  · obtain ⟨c, hc⟩ : a ^ (2 * R) ∣ a ^ (i : ℕ) * (b ^ (i : ℕ) * (Q : A.Pol_101) ^ (e - 1 - i)) :=
      (pow_dvd_pow a hi).mul_right _
    rw [hc, singleton_matrix_mul_1, A.B.op_mul]
    exact le_sup_of_le_right (prime_operator_mono A ℓ _ (average_operator_le A ℓ _ _))

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end
