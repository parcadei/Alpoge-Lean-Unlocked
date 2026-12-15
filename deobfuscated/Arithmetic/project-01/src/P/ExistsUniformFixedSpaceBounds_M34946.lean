import P.EtaleSolutionProductRatio_M03217
import P.IsTermConditionalProd_M33718

set_option autoImplicit false
noncomputable section
namespace PolynomialMatrix_4.P
open SiegelGeometry Matrix Complex SiegelGeometry.number_field_prime_condition_16
open SiegelGeometry.finite_place_chordal_distance_properties (exists_common_pullback_ring hb has_sum_fourfold_product sum_binary_characters_eq_zero)
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym weight_submonoid)
variable {g : ℕ}

theorem bounded_integral_data_estimate {ι κ : Type} [Fintype ι] [Fintype κ] (D : ι → κ) (w : ι → ℂ) : ∃ z : κ → ℂ,
    (∀ d, z d ≠ 0 → ∃ p, D p = d) ∧ ∀ T : κ → ℂ, ∑ d, z d * T d = ∑ p, w p * T (D p) := by
  classical
  refine ⟨fun d => ∑ p with D p = d, w p, fun d h => ?_, fun T => ?_⟩
  · obtain ⟨p, hp, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨p, (Finset.mem_filter.1 hp).2⟩
  · rw [← Finset.sum_fiberwise Finset.univ D]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.1 hp).2]

def exists_uniform_fixed_space_bounds (τ : WittCoordinateLift g) (A B m : ConjugatePeriodLattice g) : ℂ := ex ((m - A) ⬝ᵥ τ *ᵥ (m - A) / 2 + (m - A) ⬝ᵥ B)
def period_lattice_pairing_1 (τ : WittCoordinateLift g) (A B : ConjugatePeriodLattice g) : ℂ := ∑' k, exists_uniform_fixed_space_bounds τ A B (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k)

theorem translated_pairing_norm {τ : WittCoordinateLift g} (h : τ ∈ exi_130 g) (A B : ConjugatePeriodLattice g) : Summable fun k => ‖exists_uniform_fixed_space_bounds τ A B (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k)‖ := by
  have e : ∀ k, exists_uniform_fixed_space_bounds τ A B (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k) = ex (-(A ⬝ᵥ B / 2)) * term τ (Sum.elim B A) k := fun k => by
    simp only [exists_uniform_fixed_space_bounds, term, ← determinant_product_equations_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
    congr 1; ring
  simpa only [e, norm_mul] using (summable_norm_theta_term h _).mul_left _
theorem translate_phase_formula (τ : WittCoordinateLift g) (A B a b m : ConjugatePeriodLattice g) :
    exists_uniform_fixed_space_bounds τ (A + a) (B + b) m = ex (b ⬝ᵥ m - b ⬝ᵥ (a + A)) * exists_uniform_fixed_space_bounds τ A B (m - a) := by
  simp only [exists_uniform_fixed_space_bounds, ← determinant_product_equations_add, add_comm A a, ← sub_sub]
  congr 1
  generalize _ ⬝ᵥ τ *ᵥ _ = s
  simp only [dotProduct_add, add_dotProduct, sub_dotProduct, dotProduct_comm b]
  ring
theorem four_term_addition_formula (τ : WittCoordinateLift g) (x y z w x' y' z' w' a b c d : ConjugatePeriodLattice g) :
    exists_uniform_fixed_space_bounds τ ((1 / 2 : ℂ) • (x + y + z + w)) ((1 / 2 : ℂ) • (x' + y' + z' + w')) ((1 / 2 : ℂ) • (a + b + c + d)) *
      exists_uniform_fixed_space_bounds τ ((1 / 2 : ℂ) • (x + y - z - w)) ((1 / 2 : ℂ) • (x' + y' - z' - w')) ((1 / 2 : ℂ) • (a + b - c - d)) *
      (exists_uniform_fixed_space_bounds τ ((1 / 2 : ℂ) • (x - y + z - w)) ((1 / 2 : ℂ) • (x' - y' + z' - w')) ((1 / 2 : ℂ) • (a - b + c - d)) *
      exists_uniform_fixed_space_bounds τ ((1 / 2 : ℂ) • (x - y - z + w)) ((1 / 2 : ℂ) • (x' - y' - z' + w')) ((1 / 2 : ℂ) • (a - b - c + d))) =
    exists_uniform_fixed_space_bounds τ x x' a * exists_uniform_fixed_space_bounds τ y y' b * (exists_uniform_fixed_space_bounds τ z z' c * exists_uniform_fixed_space_bounds τ w w' d) := by
  simp only [exists_uniform_fixed_space_bounds, ← determinant_product_equations_add]
  congr 1
  simp only [dotProduct, mulVec_sub, mulVec_add, mulVec_smul, Finset.sum_div,
    ← Finset.sum_add_distrib, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem theta_quartic_addition_formula (x y z w : ConjugatePeriodLattice g) : ∃ κ : (Fin g → Fin 2) → (Fin g → Fin 2) → ℂ, ∀ τ ∈ exi_130 g, ∀ x' y' z' w' : ConjugatePeriodLattice g,
    2 ^ g * (period_lattice_pairing_1 τ x x' * period_lattice_pairing_1 τ y y' * period_lattice_pairing_1 τ z z' * period_lattice_pairing_1 τ w w') = ∑ α, ∑ β, κ α β *
      (period_lattice_pairing_1 τ ((1 / 2 : ℂ) • (x + y + z + w) + hb α) ((1 / 2 : ℂ) • (x' + y' + z' + w') + hb β) *
      period_lattice_pairing_1 τ ((1 / 2 : ℂ) • (x + y - z - w) + hb α) ((1 / 2 : ℂ) • (x' + y' - z' - w') + hb β) *
      period_lattice_pairing_1 τ ((1 / 2 : ℂ) • (x - y + z - w) + hb α) ((1 / 2 : ℂ) • (x' - y' + z' - w') + hb β) *
      period_lattice_pairing_1 τ ((1 / 2 : ℂ) • (x - y - z + w) + hb α) ((1 / 2 : ℂ) • (x' - y' - z' + w') + hb β)) := by
  refine ⟨fun α β => ex (hb β ⬝ᵥ (hb α + (1 / 2 : ℂ) • (x + y + z + w)) + hb β ⬝ᵥ (hb α + (1 / 2 : ℂ) • (x + y - z - w)) +
    hb β ⬝ᵥ (hb α + (1 / 2 : ℂ) • (x - y + z - w)) + hb β ⬝ᵥ (hb α + (1 / 2 : ℂ) • (x - y - z + w))),
    fun τ h x' y' z' w' => ?_⟩
  let φ : (Fin g → Fin 2) × ((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ) × (Fin g → ℤ) → _ := fun p =>
    ((p.2.1.1 - exists_common_pullback_ring p.1, p.2.1.1 - p.2.2.1 - p.2.2.2), p.2.1.1 - p.2.1.2 - p.2.2.2, p.2.1.1 - p.2.1.2 - p.2.2.1)
  have hφ : φ.Bijective := by
    constructor
    · rintro ⟨α, ⟨a, b⟩, c, d⟩ ⟨α', ⟨a', b'⟩, c', d'⟩ h
      simp only [φ, Prod.mk.injEq, funext_iff, Pi.sub_apply, exists_common_pullback_ring, ← forall_and, Fin.ext_iff] at h ⊢
      intro i
      have := h i
      have := (α i).2
      have := (α' i).2
      omega
    · rintro ⟨⟨a, b⟩, c, d⟩
      have : ∀ i, ∃ (α : Fin 2) (p q r s : ℤ), (p - (α : ℕ) = a i ∧ p - r - s = b i) ∧ p - q - s = c i ∧ p - q - r = d i := by
        intro i
        obtain ⟨k, h | h⟩ := Int.even_or_odd' (a i + b i + c i + d i)
        · exact ⟨0, a i, k - c i - d i, k - b i - d i, k - b i - c i, by simp; omega⟩
        · exact ⟨1, a i + 1, k + 1 - c i - d i, k + 1 - b i - d i, k + 1 - b i - c i, by simp; omega⟩
      choose α p q r s h using this
      refine ⟨⟨α, ⟨p, q⟩, r, s⟩, ?_⟩
      simpa only [φ, Prod.mk.injEq, funext_iff, Pi.sub_apply, exists_common_pullback_ring, ← forall_and] using h
  have S := translated_pairing_norm h
  have L := (Equiv.ofBijective φ hφ).hasSum_iff.2 ((has_sum_fourfold_product (S x x') (S y y') (S z z') (S w w')).mul_left (2 ^ g))
  refine (L.prod_fiberwise fun α => ?_).unique (hasSum_fintype _)
  clear L
  have S' : ∀ β A B, Summable fun k => ‖ex (hb β ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k - hb β ⬝ᵥ (hb α + A)) * exists_uniform_fixed_space_bounds τ A B (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero k - hb α)‖ := fun β A B => by
    simp only [← translate_phase_formula]
    exact S _ _
  have integer_ring_criterion_of_saturation : ∀ β (a b c d : Fin g → ℤ) (p q r s A B C D : ℂ), ex (p + q + r + s) *
      (ex (hb β ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a - p) * A * (ex (hb β ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b - q) * B) * (ex (hb β ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero c - r) * C * (ex (hb β ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero d - s) * D))) =
      ex (hb β ⬝ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (a + b + c + d)) * (A * B * (C * D)) := by
    intro β a b c d p q r s A B C D
    rw [mul_mul_mul_comm _ A, mul_mul_mul_comm _ C, mul_mul_mul_comm _ (A * B), ← mul_assoc]
    simp only [← determinant_product_equations_add, map_add, dotProduct_add]
    congr 2
    ring
  simp only [period_lattice_pairing_1, translate_phase_formula τ _ _ (hb α)]
  let ψ : ((Fin g → ℤ) × (Fin g → ℤ)) × (Fin g → ℤ) × (Fin g → ℤ) → _ := fun p =>
    ((p.1.1 + p.1.1 - p.1.2 - p.2.1 - p.2.2, p.1.2), p.2)
  have hψ : ψ.Injective := by
    rintro ⟨⟨a, b⟩, c, d⟩ ⟨⟨a', b'⟩, c', d'⟩ h
    simp only [ψ, Prod.mk.injEq, funext_iff, Pi.sub_apply, Pi.add_apply, ← forall_and] at h ⊢
    exact fun i => by have := h i; omega
  refine HasSum.congr_fun ((hψ.hasSum_iff fun ⟨⟨a, b⟩, c, d⟩ hk => ?_).2 (hasSum_sum fun β _ =>
    (has_sum_fourfold_product (S' β _ _) (S' β _ _) (S' β _ _) (S' β _ _)).mul_left _)) fun ⟨⟨a, b⟩, c, d⟩ => ?_
  · obtain ⟨j, hj⟩ : ∃ j, Odd ((a + b + c + d) j) := by
      by_contra! H
      choose m hm using fun j => Int.not_odd_iff_even.1 (H j)
      exact hk ⟨((m, b), c, d), by simp [ψ, show m + m = a + b + c + d from (funext hm).symm]; abel⟩
    refine (Finset.sum_congr rfl fun β _ => integer_ring_criterion_of_saturation β _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
    rw [← Finset.sum_mul, sum_binary_characters_eq_zero _ hj, zero_mul]
  · refine Eq.trans ?_ (Finset.sum_congr rfl fun β _ => integer_ring_criterion_of_saturation β _ _ _ _ _ _ _ _ _ _ _ _).symm
    rw [← Finset.sum_mul, Finset.sum_congr rfl fun β _ => (ex_eq_of_sub_even (b := 0) (exists_common_pullback_ring β ⬝ᵥ a) (by
      simp only [ψ, ← cast_dot_product, map_add, map_sub, dotProduct_add, dotProduct_sub, smul_dotProduct, smul_eq_mul]
      ring)).trans ex_zero_2]
    refine congrArg₂ _ (by simp) ((four_term_addition_formula τ _ _ _ _ _ _ _ _ _ _ _ _).symm.trans ?_)
    congr 3 <;> simp only [Equiv.ofBijective_apply, φ, ψ, hb, map_add, map_sub] <;> module

theorem exists_shifted_theta_parameter (M : ℕ) (c : FiniteRelationWitnesses g M) : ∃ p, ∀ (v : invariant_forms_submodule g) (s : ConjugatePeriodLattice g), relation_witness_compatible M c (specialize_integer_variables s) v = ex p *
    period_lattice_pairing_1 (sym v) (fun j => ((c (.inr j) : ℕ) : ℂ) / M) fun j => ((c (.inl j) : ℕ) : ℂ) / M + s j / (2 * Real.pi * I) := by
  refine ⟨_, fun v s => congrArg _ (tsum_congr fun n => ?_)⟩
  have e : (fun j => ((-((c (.inr j) : ℕ) : ℝ) / M : ℝ) : ℂ) + (1 : ℕ) * n j) = prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n - fun j => ((c (.inr j) : ℕ) : ℂ) / M := by
    funext j; simp only [int_family_apply, Pi.sub_apply]; push_cast; ring
  simp only [e, exists_uniform_fixed_space_bounds, specialize_integer_variables, ex, ← exp_add]
  congr 1
  generalize _ ⬝ᵥ sym v *ᵥ _ = q
  generalize prime_dvd_of_deriv_eq_zero_of_residue_eq_zero n - _ = u
  have := two_pi_I_ne_zero
  simp only [dotProduct, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  push_cast
  rw [add_comm, add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by rw [mul_left_comm, mul_div_cancel₀ _ this]
theorem exists_period_pairing_coordinates {M : ℕ} (hM : 0 < M) (e : power_series_order_ideal g → ℤ) : ∃ (d : FiniteRelationWitnesses g M) (z : ℂ), ∀ (v : invariant_forms_submodule g) (s A B : ConjugatePeriodLattice g),
    (∀ j, A j = e (.inr j) / M) → (∀ j, B j = e (.inl j) / M + s j / (2 * Real.pi * I)) →
    period_lattice_pairing_1 (sym v) A B = z * relation_witness_compatible M d (specialize_integer_variables s) v := by
  have M0 : (0 : ℤ) < M := by exact_mod_cast hM
  let d : FiniteRelationWitnesses g M := fun i => ⟨(e i % M).toNat, by have := Int.emod_lt_of_pos (e i) M0; omega⟩
  have hd : ∀ i, (e i : ℂ) / M = ((d i : ℕ) : ℂ) / M + (e i / M : ℤ) := fun i => by
    have h : e i = (d i : ℕ) + M * (e i / M) := by
      rw [show ((d i : ℕ) : ℤ) = e i % M from Int.toNat_of_nonneg (Int.emod_nonneg _ M0.ne'), Int.emod_add_mul_ediv]
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    conv_lhs => rw [h]
    push_cast; field_simp
  obtain ⟨p, hp⟩ := exists_shifted_theta_parameter M d
  refine ⟨d, ex (-(prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (fun j => e (.inl j) / M) ⬝ᵥ fun j => ((d (.inr j) : ℕ) : ℂ) / M) - p), fun v s A B hA hB => ?_⟩
  rw [hp, ← mul_assoc, ← determinant_product_equations_add, sub_add_cancel,
    show A = (fun j => ((d (.inr j) : ℕ) : ℂ) / M) + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero fun j => e (.inr j) / M from funext fun j => (hA j).trans (hd _),
    show B = (fun j => ((d (.inl j) : ℕ) : ℂ) / M + s j / (2 * Real.pi * I)) + prime_dvd_of_deriv_eq_zero_of_residue_eq_zero fun j => e (.inl j) / M from
      funext fun j => (hB j).trans (by rw [hd, add_right_comm]; rfl), period_lattice_pairing_1, period_lattice_pairing_1, ← tsum_mul_left,
    ← (Equiv.addRight fun j => e (.inr j) / M).tsum_eq]
  refine tsum_congr fun k => ?_
  rw [translate_phase_formula, Equiv.coe_addRight, map_add, add_sub_cancel_right]
  congr 1
  refine ex_eq_of_sub_even ((fun j => e (.inl j) / M) ⬝ᵥ k) ?_
  rw [← cast_dot_product, dotProduct_add, dotProduct_add]; ring

theorem analytic_polynomial_condition_holds_4 : analytic_polynomial_condition_12 := by
  rintro g _ c hM ⟨Λ, rfl⟩ hc
  choose h hh using hc
  have h_loc_19327 : (Λ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e0 : ∀ i, ((c 0 i : ℕ) : ℂ) = 2 * h i - (c 1 i : ℕ) - (c 2 i : ℕ) - (c 3 i : ℕ) := fun i => by
    have := hh i
    rw [Fin.sum_univ_four] at this
    have : ((c 0 i : ℕ) : ℂ) + (c 1 i : ℕ) + (c 2 i : ℕ) + (c 3 i : ℕ) = 2 * h i := by exact_mod_cast this
    linear_combination this
  choose p hp using exists_shifted_theta_parameter (g := g) (2 * Λ)
  choose d z hd using exists_period_pairing_coordinates (g := g) hM
  obtain ⟨κ, hκ⟩ := theta_quartic_addition_formula (fun j => ((c 0 (.inr j) : ℕ) : ℂ) / (2 * Λ : ℕ)) (fun j => ((c 1 (.inr j) : ℕ) : ℂ) / (2 * Λ : ℕ))
    (fun j => ((c 2 (.inr j) : ℕ) : ℂ) / (2 * Λ : ℕ)) fun j => ((c 3 (.inr j) : ℕ) : ℂ) / (2 * Λ : ℕ)
  let e : (Fin g → Fin 2) × (Fin g → Fin 2) → Fin 4 → power_series_order_ideal g → ℤ := fun q r i => h i + Λ * Sum.elim (exists_common_pullback_ring q.2) (exists_common_pullback_ring q.1) i -
    ![0, (c 2 i : ℕ) + (c 3 i : ℕ), (c 1 i : ℕ) + (c 3 i : ℕ), (c 1 i : ℕ) + (c 2 i : ℕ)] r
  obtain ⟨Z, -, int_109⟩ := bounded_integral_data_estimate (fun q r => d (e q r)) fun q => ex (p (c 0)) * ex (p (c 1)) * ex (p (c 2)) * ex (p (c 3)) /
    2 ^ g * (κ q.1 q.2 * (z (e q 0) * z (e q 1) * z (e q 2) * z (e q 3)))
  refine ⟨Z, fun v wed_100 s t => ?_⟩
  rw [int_109, show (1 : ConjugatePeriodLattice g → ℂ) = specialize_integer_variables 0 from funext fun u => by simp [specialize_integer_variables], hp (c 0), hp (c 1), hp (c 2), hp (c 3),
    mul_mul_mul_comm (ex _), mul_mul_mul_comm (ex _ * ex _), mul_mul_mul_comm (ex _ * ex _ * ex _),
    ← div_mul_cancel₀ (ex _ * ex _ * ex _ * ex _) (pow_ne_zero g two_ne_zero), mul_assoc _ (2 ^ g), hκ _ wed_100,
    ← Fintype.sum_prod_type', Finset.mul_sum, div_mul_cancel₀ _ (pow_ne_zero g two_ne_zero)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hd (e q 0) v ((1 / 2 : ℂ) • (s + t)), hd (e q 1) v ((1 / 2 : ℂ) • (s + t)), hd (e q 2) v ((1 / 2 : ℂ) • (s - t)),
    hd (e q 3) v ((1 / 2 : ℂ) • (s - t))]
  · ring
  all_goals
    intro j
    simp only [e, hb, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, int_family_apply, e0, Sum.elim_inl,
      Sum.elim_inr, cons_val_zero, cons_val_one, cons_val]
    generalize 2 * (Real.pi : ℂ) * I = ω
    push_cast
    try simp only [div_eq_mul_inv _ ω]
    generalize ω⁻¹ = ω'
    field_simp
    ring

end PolynomialMatrix_4.P
