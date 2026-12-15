import P.PolynomialDimensionBound_M41282
import P.TendstoOfFlatValuationTransfer_M27526
import P.SemilinearDegreeTransfer_M62341

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix w_arith.AbelianHeights_1 MvPolynomial

variable {g M n k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private noncomputable def specializes_to_endomorphism_polynomial (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (a : V (Fin g)) : ℂ :=
  ∑' l, ex (exists_uniform_model_threshold a l ⬝ᵥ Ω *ᵥ exists_uniform_model_threshold a l + 2 * (exists_uniform_model_threshold a l ⬝ᵥ (z + complex_of_rooted_direction_system a.2)))

private theorem lattice_term_eq_eval (z : Fin g → ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    theta_lattice_term M Ω z l = specializes_to_endomorphism_polynomial Ω z (torsion_card_le_degree_pow M l) := by
  rw [theta_lattice_term, theta_summand_1, specializes_to_endomorphism_polynomial, ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  generalize torsion_card_le_degree_pow M l = a
  have e : 2 * (exists_uniform_model_threshold a v ⬝ᵥ complex_of_rooted_direction_system a.2) = complex_of_rooted_direction_system a.1 ⬝ᵥ complex_of_rooted_direction_system a.2 + (fun i => 2 * (v i : ℂ) + a.1 i) ⬝ᵥ complex_of_rooted_direction_system a.2 := by
    simp only [dotProduct, exists_uniform_model_threshold, complex_of_rooted_direction_system, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [quadratic_feature_vector, ite_true, one_mul, term, ← ex_add, dotProduct_add]
  congr 1
  linear_combination -e

private theorem eval_endomorphism_shift (z : Fin g → ℂ) (a : V (Fin g)) (m : (Fin g → ℤ) × (Fin g → ℤ)) :
    specializes_to_endomorphism_polynomial Ω z (a + exists_kernel_vector_or_bounded_multiplier m) = ex (2 * (complex_of_rooted_direction_system a.1 ⬝ᵥ complex_of_rooted_direction_system (exists_kernel_vector_or_bounded_multiplier m).2)) * specializes_to_endomorphism_polynomial Ω z a := by
  rw [specializes_to_endomorphism_polynomial, specializes_to_endomorphism_polynomial, ← tsum_mul_left]
  refine .trans ?_ ((Equiv.addRight m.1).tsum_eq _)
  refine tsum_congr fun v => ?_
  have e₁ : exists_uniform_model_threshold (a + exists_kernel_vector_or_bounded_multiplier m) v = exists_uniform_model_threshold a (v + m.1) := funext fun i => by simp [exists_uniform_model_threshold, exists_kernel_vector_or_bounded_multiplier]; ring
  have e₂ : exists_uniform_model_threshold a (v + m.1) ⬝ᵥ complex_of_rooted_direction_system (exists_kernel_vector_or_bounded_multiplier m).2 = complex_of_rooted_direction_system a.1 ⬝ᵥ complex_of_rooted_direction_system (exists_kernel_vector_or_bounded_multiplier m).2 + ((v + m.1) ⬝ᵥ m.2 : ℤ) := by
    simp only [dotProduct, exists_uniform_model_threshold, complex_of_rooted_direction_system, exists_kernel_vector_or_bounded_multiplier, Int.cast_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [e₁, Equiv.coe_addRight, ← mul_one (ex _ * _), ← ex_even_int ((v + m.1) ⬝ᵥ m.2), ← ex_add,
    ← ex_add, Prod.snd_add, transcendence_estimate_add]
  simp only [dotProduct_add, e₂]
  congr 1
  ring

private theorem eval_endomorphism_add (h : Ω.IsSymm) (z : Fin g → ℂ) (a b : V (Fin g)) : specializes_to_endomorphism_polynomial Ω (z + eve_101 Ω a) b =
    ex (-(complex_of_rooted_direction_system a.1 ⬝ᵥ (Ω *ᵥ complex_of_rooted_direction_system a.1 + 2 • (z + complex_of_rooted_direction_system a.2)))) * ex (-(2 * (complex_of_rooted_direction_system a.1 ⬝ᵥ complex_of_rooted_direction_system b.2))) * specializes_to_endomorphism_polynomial Ω z (b + a) := by
  rw [specializes_to_endomorphism_polynomial, specializes_to_endomorphism_polynomial, ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  have e₁ : exists_uniform_model_threshold (b + a) v = exists_uniform_model_threshold b v + complex_of_rooted_direction_system a.1 := funext fun i => by simp [exists_uniform_model_threshold, complex_of_rooted_direction_system]; ring
  rw [e₁, ← ex_add, ← ex_add, Prod.snd_add, transcendence_estimate_add]
  simp only [eve_101, two_smul, mulVec_add, dotProduct_add, add_dotProduct, dot_mulvec_comm_of_symmetric h (complex_of_rooted_direction_system a.1) (exists_uniform_model_threshold b v)]
  congr 1
  ring

private theorem ex_zpow (t : ℂ) (n : ℤ) : ex t ^ n = ex (n * t) := by
  rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]

private theorem torsion_bound_add (l m : (Fin g → ℤ) × (Fin g → ℤ)) : torsion_card_le_degree_pow M (l + m) = torsion_card_le_degree_pow M l + torsion_card_le_degree_pow M m := by
  ext i <;> simp [torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier, mul_add]

theorem theta_lattice_term_add_level_smul (hM : M ≠ 0) (z : Fin g → ℂ) (l m : (Fin g → ℤ) × (Fin g → ℤ)) :
    theta_lattice_term M Ω z (l + (M : ℤ) • m) = ex (2 / M ^ 2) ^ (M * (l.1 ⬝ᵥ m.2)) * theta_lattice_term M Ω z l := by
  have h : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have h' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have e : torsion_card_le_degree_pow M (l + (M : ℤ) • m) = torsion_card_le_degree_pow M l + exists_kernel_vector_or_bounded_multiplier m := by
    ext i <;> simp [torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier, mul_add, inv_mul_cancel_left₀ h]
  rw [lattice_term_eq_eval, lattice_term_eq_eval, e, eval_endomorphism_shift, ex_zpow]
  congr 2
  simp only [dotProduct, complex_of_rooted_direction_system, torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by field_simp

theorem theta_term_scale (hk : k ≠ 0) (z : Fin g → ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    theta_lattice_term (M * k) Ω z ((k : ℤ) • l) = theta_lattice_term M Ω z l := by
  have h : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have e : torsion_card_le_degree_pow (M * k) ((k : ℤ) • l) = torsion_card_le_degree_pow M l := by
    ext i <;> simp [torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier, mul_comm _ (M : ℝ)⁻¹, mul_assoc, inv_mul_cancel_left₀ h]
  rw [lattice_term_eq_eval, lattice_term_eq_eval, e]

theorem orbit_approximation_theta_term (h : Adj_101 Ω) (z : Fin g → ℂ) (a l : (Fin g → ℤ) × (Fin g → ℤ)) :
    theta_lattice_term M Ω (z + eve_101 Ω (torsion_card_le_degree_pow M a)) l =
      ex (-(complex_of_rooted_direction_system (torsion_card_le_degree_pow M a).1 ⬝ᵥ (Ω *ᵥ complex_of_rooted_direction_system (torsion_card_le_degree_pow M a).1 + 2 • (z + complex_of_rooted_direction_system (torsion_card_le_degree_pow M a).2)))) *
        ex (2 / M ^ 2) ^ (-(a.1 ⬝ᵥ l.2)) * theta_lattice_term M Ω z (l + a) := by
  rw [lattice_term_eq_eval, lattice_term_eq_eval, torsion_bound_add, eval_endomorphism_add h.1, ex_zpow]
  congr 3
  simp only [dotProduct, complex_of_rooted_direction_system, torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, neg_mul, neg_inj]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem twisted_theta_one (h : Adj_101 Ω) (z : Fin g → ℂ) : twisted_theta_family M 1 Ω z = the_102 M Ω z := by
  funext c
  have e : torsion_card_le_degree_pow M (fun j => ((c.1 j : ℕ) : ℤ), fun j => ((1 * c.2 j : ℕ) : ℤ)) = field_range_le_of_ratios_generate c := by
    ext i <;> simp [torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier, field_range_le_of_ratios_generate, div_eq_inv_mul]
  rw [twisted_theta_family, theta_lattice_term, e]
  exact (congrFun (orbit_term_inr (P := (Ω, z)) h c) (.inl (.inl true))).symm

theorem twisted_theta_congr (hM : M ≠ 0) {n' : ℕ} (h : n ≡ n' [MOD M ^ 2]) :
    twisted_theta_family (g := g) M n = twisted_theta_family M n' := by
  obtain ⟨t, ht⟩ := h.symm.dvd
  funext Ω z c
  have e : ((fun j => ((c.1 j : ℕ) : ℤ), fun j => ((n * c.2 j : ℕ) : ℤ)) : (Fin g → ℤ) × (Fin g → ℤ)) =
      (fun j => ((c.1 j : ℕ) : ℤ), fun j => ((n' * c.2 j : ℕ) : ℤ)) +
        (M : ℤ) • (0, (M : ℤ) • fun j => t * (c.2 j : ℕ)) := by
    ext i
    · simp
    · push_cast at ht
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      linear_combination ((c.2 i : ℕ) : ℤ) * ht
  rw [twisted_theta_family, twisted_theta_family, e, theta_lattice_term_add_level_smul hM, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← sq,
    _root_.zpow_mul, ← Nat.cast_pow (α := ℤ), (is_primitive_root_ex_two_div_square hM).zpow_eq_one, _root_.one_zpow, one_mul]

private theorem primitive_root_pow_mod {ζ : ℂ} {N : ℕ} (hN : N ≠ 0) (hζ : IsPrimitiveRoot ζ N) (n : ℤ) :
    ζ ^ (n % N).toNat = ζ ^ n := by
  have h0 : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hN
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ h0)]
  conv_rhs => rw [← Int.emod_add_mul_ediv n N, zpow_add₀ (hζ.ne_zero hN),
    _root_.zpow_mul, hζ.zpow_eq_one, _root_.one_zpow, mul_one]

private def semilinear_degree_transfer (hM : M ≠ 0) (k : ℕ) (c : Der_100 g M) : Der_100 g M :=
  (c.1, fun i => ⟨k * c.2 i % M, Nat.mod_lt _ (Nat.pos_of_ne_zero hM)⟩)

private theorem degree_transfer_injective_of_coprime (hM : M ≠ 0) {k : ℕ} (hk : k.Coprime M) : Function.Injective (semilinear_degree_transfer (g := g) hM k) := by
  intro c c' h
  refine Prod.ext (congrArg Prod.fst h :) (funext fun i => Fin.ext ?_)
  have h1 : k * c.2 i ≡ k * c'.2 i [MOD M] := congrArg Fin.val (congrFun (congrArg Prod.snd h) i)
  exact Nat.ModEq.eq_of_lt_of_lt (h1.cancel_left_of_coprime hk.symm) (c.2 i).2 (c'.2 i).2

private theorem degree_transfer_snd_coe (hM : M ≠ 0) (k : ℕ) (c : Der_100 g M) (i : Fin g) :
    (((semilinear_degree_transfer hM k c).2 i : ℕ) : ℤ) = k * (c.2 i : ℕ) - M * (k * c.2 i / M : ℕ) := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast Nat.mod_add_div (k * c.2 i) M

private theorem relation_map_transfer (hM : M ≠ 0) {k : ℕ} (hk : Odd k) {χ : FiniteRelationWitnesses (Fin g) 2 → FiniteRelationWitnesses (Fin g) M}
    (h : relation_map_condition χ) : relation_map_condition (semilinear_degree_transfer hM k ∘ χ) := by
  intro q hq
  obtain ⟨c, l, hl⟩ := h q hq
  obtain ⟨n, rfl⟩ := level_zero_iff_exists_torsion.1 hq
  obtain ⟨j, rfl⟩ := hk
  refine ⟨c, (l.1, fun i => j * n.2 i + (2 * j + 1) * l.2 i - 2 * ((2 * j + 1) * (χ c).2 i / M : ℕ)),
    Prod.ext (congrArg Prod.fst hl :) (funext fun i => ?_)⟩
  have h1 := congrFun (congrArg Prod.snd hl) i
  have h2 := congrArg (Int.cast : ℤ → ℝ) (degree_transfer_snd_coe hM (2 * j + 1) (χ c) i)
  have h3 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [field_range_le_of_ratios_generate, torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier, Prod.snd_sub, Pi.sub_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    Function.comp] at h1 ⊢
  generalize (2 * j + 1) * (χ c).2 i / M = m at h2 ⊢
  push_cast at h1 h2 ⊢
  rw [h2, sub_div, mul_div_assoc, mul_div_cancel_left₀ _ h3]
  linear_combination (2 * j + 1) * h1

theorem theta_series_specialization (hM : M ≠ 0) (h₄ : 4 ∣ M) (hn : n.Coprime M) :
    ∃ (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ), (∀ c, ε c ^ M = 1) ∧
      (∀ χ, relation_map_condition χ → relation_map_condition (σ ∘ χ)) ∧ (∀ c, theta_power_series M (ex (2 / M ^ 2) ^ n) c =
        MvPowerSeries.C (ε c) * theta_power_series M (ex (2 / M ^ 2)) (σ c)) ∧
      ∀ Ω z c, Adj_101 Ω → twisted_theta_family M n Ω z c = ε c * the_102 M Ω z (σ c) := by
  have hN : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  have hζ := is_primitive_root_ex_two_div_square hM
  have hη := hζ.pow_of_coprime n (hn.pow_right 2)
  have hodd : Odd n := Nat.coprime_two_right.1 (hn.coprime_dvd_right (dvd_trans ⟨2, rfl⟩ h₄))
  have h0 := hζ.ne_zero hN
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (degree_transfer_injective_of_coprime hM hn)),
    fun c => ex (2 / M ^ 2) ^ (M * ∑ i, c.1 i * (n * c.2 i / M)), fun c => ?_,
    fun χ h => relation_map_transfer hM hodd h, fun c => ?_, fun Ω z c h => ?_⟩
  · rw [← pow_mul, mul_right_comm, ← sq, pow_mul, hζ.pow_eq_one, one_pow]
  · ext d
    rw [MvPowerSeries.coeff_C_mul]
    simp only [MvPowerSeries.coeff_apply, theta_power_series, Equiv.ofBijective_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v wed_100 => ?_
    choose w hw using (show ∀ i, (M : ℤ) ∣ v i - (c.1 i : ℕ) from (Finset.mem_filter.1 wed_100).2.1)
    generalize ex (2 / M ^ 2) = ζ at *
    rw [← Nat.cast_pow, primitive_root_pow_mod hN hη, primitive_root_pow_mod hN hζ, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul,
      ← zpow_add₀ h0]
    have e : (n : ℤ) * ∑ i, v i * (c.2 i : ℕ) = (M * ∑ i, c.1 i * (n * c.2 i / M) : ℕ) +
        ∑ i, v i * ((semilinear_degree_transfer hM n c).2 i : ℕ) + (M ^ 2 : ℕ) * ∑ i, w i * (n * c.2 i / M : ℕ) := by
      simp only [degree_transfer_snd_coe, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination (M * (n * c.2 i / M : ℕ)) * hw i
    rw [e, zpow_add₀ h0, _root_.zpow_mul, hζ.zpow_eq_one, _root_.one_zpow, mul_one]
  · have e : ((fun j => ((c.1 j : ℕ) : ℤ), fun j => ((n * c.2 j : ℕ) : ℤ)) : (Fin g → ℤ) × (Fin g → ℤ)) =
        (fun j => (((semilinear_degree_transfer hM n c).1 j : ℕ) : ℤ), fun j => ((1 * (semilinear_degree_transfer hM n c).2 j : ℕ) : ℤ)) +
          (M : ℤ) • (0, fun j => ((n * c.2 j / M : ℕ) : ℤ)) := by
      ext i
      · simp [semilinear_degree_transfer]
      · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, degree_transfer_snd_coe,
          Nat.cast_mul, sub_add_cancel]
    rw [← twisted_theta_one h, twisted_theta_family, twisted_theta_family, e, theta_lattice_term_add_level_smul hM]
    refine congrArg₂ _ (.trans ?_ (zpow_natCast _ _)) rfl
    simp only [Nat.cast_mul, Nat.cast_sum]
    rfl

end NumberFieldEmbeddings_1
