module
public import P.DerivationMinorTerm_M40232

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.valuation_growth_bound.coefficient_valuation_condition_2
open MvPolynomial w_arith.V.EffectiveForm_1

variable {S : Type} [Field S]

theorem padic_int_cast_ne_zero {k : Type} [Ring k] (p : ℕ) [CharP k p] {c : ℤ} (hc : c ≠ 0) (hlt : c.natAbs < p) :
    (c : k) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff k p]
  intro h
  exact hc (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by simpa using hlt))

theorem nat_abs_coeff_le_of_unit_torus_bound {σ : Type} {s : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded_1 s P) (m : σ →₀ ℕ) :
    (P.coeff m).natAbs ≤ 2 ^ s := by
  by_cases hm : m ∈ P.support
  · exact le_trans (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm) h.2
  · simp [MvPolynomial.notMem_support_iff.mp hm]

theorem coeff_map_ne_zero_of_height_lt_char {σ k : Type} [Field k] (p : ℕ) [CharP k p] {s : ℕ} {P : MvPolynomial σ ℤ}
    (h : Bounded_1 s P) (hp : 2 ^ s < p) {m : σ →₀ ℕ} (hm : P.coeff m ≠ 0) :
    (map (Int.castRingHom k) P).coeff m ≠ 0 := by
  rw [coeff_map]
  simpa using padic_int_cast_ne_zero (k := k) p hm (lt_of_le_of_lt (nat_abs_coeff_le_of_unit_torus_bound h m) hp)

theorem bounded_polynomial_map_ne_zero {σ k : Type} [Field k] (p : ℕ) [CharP k p] {s : ℕ} {P : MvPolynomial σ ℤ}
    (h : Bounded_1 s P) (hp : 2 ^ s < p) (hP : P ≠ 0) : map (Int.castRingHom k) P ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hP
  intro h0
  exact coeff_map_ne_zero_of_height_lt_char p h hp hm (by rw [h0]; simp)

theorem map_aeval_int {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (x : σ → A)
    (g : MvPolynomial σ ℤ) : φ (aeval x g) = aeval (fun i => φ (x i)) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

theorem inv_nat_cast_mem_valuation_subring_1 (p : ℕ) [Fact p.Prime] [CharP S p] (O : ValuationSubring S) (n : ℕ) :
    (n : S)⁻¹ ∈ O := by
  have : (n : S)⁻¹ = (((n : ZMod p)⁻¹).val : S) := by
    rw [← map_natCast (ZMod.castHom (dvd_refl p) S) n, ← map_inv₀, ← map_natCast (ZMod.castHom (dvd_refl p) S),
      ZMod.natCast_zmod_val]
  rw [this]
  exact natCast_mem O _

theorem frobenius_derivation_nat_mem {A : Type} [CommRing A] {p : ℕ} (O : ValuationSubring S) {π : A →+* S} {δ : A → S}
    (h : valuation_level_condition.FrobeniusDerivation p π 1 δ) (n : ℕ) : δ n ∈ O := by
  induction n with
  | zero => rw [Nat.cast_zero, h.map_zero_1]; exact zero_mem O
  | succ n ih =>
    rw [Nat.cast_succ, h.map_add, h.map_one_1, map_natCast, map_one]
    refine sub_mem (add_mem ih (zero_mem _)) (mul_mem (one_mem _) ?_)
    unfold valuation_level_condition.compare_local_sections
    exact sum_mem fun i _ => mul_mem (mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem (one_mem _) _)) (natCast_mem _ _)

theorem frobenius_derivation_mem_of_multiple {A : Type} [CommRing A] (p : ℕ) [Fact p.Prime] [CharP S p] (O : ValuationSubring S)
    {π : A →+* S} {δ : A → S} (h : valuation_level_condition.FrobeniusDerivation p π 1 δ) (n : ℕ) (e : A) (hn : (n : S) ≠ 0)
    (he : π e ∈ O) (eva_108 : δ (n * e) ∈ O) : δ e ∈ O := by
  have key : δ e = (δ (n * e) - π e ^ p * δ n) * ((n : S)⁻¹) ^ p := by
    rw [h.map_mul, map_natCast, add_sub_cancel_right, inv_pow, mul_comm ((n : S) ^ p),
      mul_inv_cancel_right₀ (pow_ne_zero p hn)]
  rw [key]
  exact mul_mem (sub_mem eva_108 (mul_mem (pow_mem he _) (frobenius_derivation_nat_mem O h n))) (pow_mem (inv_nat_cast_mem_valuation_subring_1 p O n) _)

theorem mem_valuation_subring_of_monic_root (O : ValuationSubring S) {q : Polynomial S} (hq : q.Monic) (hc : ∀ i, q.coeff i ∈ O)
    {r : S} (hr : q.eval r = 0) : r ∈ O := by
  have hl : q ∈ Polynomial.lifts (algebraMap O S) :=
    (Polynomial.lifts_iff_coeff_lifts q).2 fun i => ⟨⟨q.coeff i, hc i⟩, rfl⟩
  obtain ⟨q', h_loc_2510, -, hq'⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hq
  have hint : IsIntegral O r := ⟨q', hq', by rw [← Polynomial.eval_map, h_loc_2510, hr]⟩
  obtain ⟨a, ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← ha]
  exact a.2

theorem polynomial_relation_of_residue_condition {κ μ : Type} [Fintype κ] [DecidableEq κ] (O : ValuationSubring S) (r : ℕ)
    (rel : μ → MvPolynomial κ ℤ) (z : κ → O) (h : integer_polynomial_relations_at_tuple r rel (fun k => IsLocalRing.residue O (z k)) (· ≠ 0)) :
    integer_polynomial_relations_at_tuple r rel (fun k => (z k : S)) (O.valuation · = 1) := by
  obtain ⟨B, e, hcard, dif_105⟩ := h
  refine ⟨B, e, hcard, ?_⟩
  set MonomialPhaseOperator : Matrix B B O := Matrix.of fun i j : B => aeval z (pderiv (j : κ) (rel (e i)))
  have hS : (Matrix.of fun i j : B => aeval (fun k => (z k : S)) (pderiv (j : κ) (rel (e i)))).det =
      algebraMap O S MonomialPhaseOperator.det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, MonomialPhaseOperator]
    rw [map_aeval_int]
    rfl
  have hR : IsLocalRing.residue O MonomialPhaseOperator.det ≠ 0 := by
    rw [RingHom.map_det]
    convert dif_105 using 2
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, MonomialPhaseOperator]
    rw [map_aeval_int]
  rw [hS]
  refine le_antisymm (O.valuation_le_one _) (not_lt.mp fun hlt => hR ?_)
  exact (IsLocalRing.residue_eq_zero_iff _).2 ((O.valuation_lt_one_iff _).2 hlt)

theorem exists_unit_term_of_weighted_sum {Q : Type} [Fintype Q] (O : ValuationSubring S) (e : Q → S) (l : Q → ℤ)
    (he : ∀ q, e q ∈ O) (h : ¬ O.valuation (∑ q, (l q : S) * e q) < 1) : ∃ q, O.valuation (e q) = 1 := by
  by_contra eva_108
  push_neg at eva_108
  apply h
  refine Valuation.map_sum_lt _ one_ne_zero fun q _ => ?_
  rw [map_mul]
  calc O.valuation (l q : S) * O.valuation (e q) ≤ 1 * O.valuation (e q) :=
        mul_le_mul_left ((O.valuation_le_one_iff _).2 (intCast_mem O _)) _
    _ = O.valuation (e q) := one_mul _
    _ < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (he q)) (eva_108 q)

theorem integrality_of_power_relations (O : ValuationSubring S) (p : ℕ) {m xa filtration_height_data h_loc_11921 h_loc_12104 μ : S} (hM : O.valuation (m * xa) = 1)
    (h_loc_17364 : m ^ p * h_loc_11921 + xa ^ p * μ ∈ O) (h_loc_3752 : m ^ p * h_loc_12104 + filtration_height_data ^ p * μ ∈ O) (qua_113 : m * filtration_height_data ∈ O) :
    (xa ^ p * h_loc_12104 - filtration_height_data ^ p * h_loc_11921) / xa ^ (2 * p) ∈ O := by
  have first_period_eq : m * xa ≠ 0 := by
    intro h
    rw [h, map_zero] at hM
    exact zero_ne_one hM
  have hm : m ≠ 0 := left_ne_zero_of_mul first_period_eq
  have hxa : xa ≠ 0 := right_ne_zero_of_mul first_period_eq
  have hinv : (m * xa)⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, hM, inv_one]
  have h_mem_1248 : m * xa ∈ O := O.mem_of_valuation_le_one _ hM.le
  have key : (xa ^ p * h_loc_12104 - filtration_height_data ^ p * h_loc_11921) / xa ^ (2 * p) =
      ((m * xa) ^ p * (m ^ p * h_loc_12104 + filtration_height_data ^ p * μ) - (m * filtration_height_data) ^ p * (m ^ p * h_loc_11921 + xa ^ p * μ)) *
        (m * xa)⁻¹ ^ (2 * p) := by
    rw [inv_pow, ← div_eq_mul_inv, div_eq_div_iff (pow_ne_zero _ hxa) (pow_ne_zero _ first_period_eq)]
    ring
  rw [key]
  exact mul_mem (sub_mem (mul_mem (pow_mem h_mem_1248 _) h_loc_3752) (mul_mem (pow_mem qua_113 _) h_loc_17364)) (pow_mem hinv _)

theorem valuation_bound_of_power_comparison (O : ValuationSubring S) (p ρ b : ℕ) {c' definable_exists_coordinates matrix_lattice_of_coprime_level ta small_range_measure_transfer h_loc_3851 T : S}
    (eval2_smul_of_is_homogeneous : O.valuation (c' * definable_exists_coordinates ^ p) ≤ O.valuation (h_loc_3851 ^ p * ta ^ (p * ρ + b)))
    (hθ : O.valuation matrix_lattice_of_coprime_level ≤ O.valuation ta) (h1 : 1 ≤ O.valuation ta)
    (hs1 : T * h_loc_3851 * ta ^ ρ * ta ∈ O) (det_eq_weight_two_minor : T * small_range_measure_transfer * ta ^ ρ * ta ∈ O) :
    c' * (definable_exists_coordinates * matrix_lattice_of_coprime_level) ^ p * small_range_measure_transfer ^ b * T ^ (p + b) ∈ O := by
  rw [← O.valuation_le_one_iff]
  have e1 : c' * (definable_exists_coordinates * matrix_lattice_of_coprime_level) ^ p * small_range_measure_transfer ^ b * T ^ (p + b) * ta ^ (ρ * b) =
      (c' * definable_exists_coordinates ^ p) * (matrix_lattice_of_coprime_level ^ p * small_range_measure_transfer ^ b * T ^ (p + b) * ta ^ (ρ * b)) := by ring
  have e2 : (h_loc_3851 ^ p * ta ^ (p * ρ + b)) * (ta ^ p * small_range_measure_transfer ^ b * T ^ (p + b) * ta ^ (ρ * b)) =
      (T * h_loc_3851 * ta ^ ρ * ta) ^ p * (T * small_range_measure_transfer * ta ^ ρ * ta) ^ b := by ring
  have hle : O.valuation (c' * (definable_exists_coordinates * matrix_lattice_of_coprime_level) ^ p * small_range_measure_transfer ^ b * T ^ (p + b) * ta ^ (ρ * b)) ≤ 1 := by
    rw [e1, map_mul]
    calc O.valuation (c' * definable_exists_coordinates ^ p) * O.valuation (matrix_lattice_of_coprime_level ^ p * small_range_measure_transfer ^ b * T ^ (p + b) * ta ^ (ρ * b))
        ≤ O.valuation (h_loc_3851 ^ p * ta ^ (p * ρ + b)) *
            O.valuation (ta ^ p * small_range_measure_transfer ^ b * T ^ (p + b) * ta ^ (ρ * b)) := by
          refine mul_le_mul' eval2_smul_of_is_homogeneous ?_
          simp only [map_mul, map_pow]
          exact mul_le_mul_left (mul_le_mul_left (mul_le_mul_left (pow_le_pow_left' hθ p) _) _) _
      _ = O.valuation ((T * h_loc_3851 * ta ^ ρ * ta) ^ p * (T * small_range_measure_transfer * ta ^ ρ * ta) ^ b) := by rw [← map_mul, e2]
      _ ≤ 1 := by
          rw [map_mul, map_pow, map_pow]
          exact (mul_le_mul' (pow_le_one₀ zero_le' ((O.valuation_le_one_iff _).2 hs1))
            (pow_le_one₀ zero_le' ((O.valuation_le_one_iff _).2 det_eq_weight_two_minor))).trans_eq (one_mul 1)
  rw [map_mul] at hle
  calc O.valuation (c' * (definable_exists_coordinates * matrix_lattice_of_coprime_level) ^ p * small_range_measure_transfer ^ b * T ^ (p + b))
      = O.valuation (c' * (definable_exists_coordinates * matrix_lattice_of_coprime_level) ^ p * small_range_measure_transfer ^ b * T ^ (p + b)) * 1 := (mul_one _).symm
    _ ≤ O.valuation (c' * (definable_exists_coordinates * matrix_lattice_of_coprime_level) ^ p * small_range_measure_transfer ^ b * T ^ (p + b)) * O.valuation (ta ^ (ρ * b)) := by
        refine mul_le_mul_right ?_ _
        rw [map_pow]
        exact one_le_pow₀ h1
    _ ≤ 1 := hle

end w_arith.AbelianHeights_1.GradedOperatorExpansion.valuation_growth_bound.coefficient_valuation_condition_2
