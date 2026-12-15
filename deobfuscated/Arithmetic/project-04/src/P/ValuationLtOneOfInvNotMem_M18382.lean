module
public import P.IntermediateValuationConditionHolds_M50325

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

variable {L' K : Type} [Field L'] [Field K] [Algebra L' K]

private theorem derivation_log_deriv_mul (D : Derivation L' K K) {x z : K} (hx : x ≠ 0)
    (hz : z ≠ 0) : (x * z)⁻¹ * D (x * z) = x⁻¹ * D x + z⁻¹ * D z := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_inv]
  field_simp
  ring

private theorem log_derivative_pow (D : Derivation L' K K) {x : K} (hx : x ≠ 0) (n : ℕ) :
    (x ^ n)⁻¹ * D (x ^ n) = n * (x⁻¹ * D x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, derivation_log_deriv_mul D (pow_ne_zero n hx) hx, ih]
    push_cast
    ring

private theorem valuation_lt_one_of_inv_not_mem (O : ValuationSubring K) {x : K} (hx : x ≠ 0)
    (h : x⁻¹ ∉ O) : O.valuation x < 1 := by
  rw [← O.valuation_le_one_iff, map_inv₀, not_le] at h
  have hpos : 0 < O.valuation x := by
    rw [zero_lt_iff]
    exact (Valuation.ne_zero_iff _).2 hx
  exact (one_lt_inv₀ hpos).1 h

private theorem inv_cast_mem_of_prime_not_dvd (O : ValuationSubring K) {l k : ℕ} (hl : l.Prime)
    (h_arg_10835 : (l : K)⁻¹ ∉ O) (hk : ¬ l ∣ k) : (k : K)⁻¹ ∈ O := by
  have hlo_200 : (l : K) ≠ 0 := by
    rintro h
    rw [h, inv_zero] at h_arg_10835
    exact h_arg_10835 O.zero_mem
  by_contra h_loc_6529
  have matrix_comparison_of_local_data : (k : K) ≠ 0 := by
    rintro h
    rw [h, inv_zero] at h_loc_6529
    exact h_loc_6529 O.zero_mem
  have h_ne_zero_17 := valuation_lt_one_of_inv_not_mem O hlo_200 h_arg_10835
  have h_loc_4643 := valuation_lt_one_of_inv_not_mem O matrix_comparison_of_local_data h_loc_6529
  have hcop : IsCoprime (k : ℤ) (l : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
    exact Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hl).2 hk)
  obtain ⟨a, b, hab⟩ := hcop
  have hK : (a : K) * k + (b : K) * l = 1 := by exact_mod_cast congrArg (fun z : ℤ => (z : K)) hab
  have hva : O.valuation (a : K) ≤ 1 := (O.valuation_le_one_iff _).2 (intCast_mem O a)
  have hvb : O.valuation (b : K) ≤ 1 := (O.valuation_le_one_iff _).2 (intCast_mem O b)
  have h1 : O.valuation ((a : K) * k) < 1 := by
    rw [map_mul]
    calc O.valuation (a : K) * O.valuation (k : K) ≤ 1 * O.valuation (k : K) :=
          mul_le_mul' hva le_rfl
      _ < 1 := by rwa [one_mul]
  have h2 : O.valuation ((b : K) * l) < 1 := by
    rw [map_mul]
    calc O.valuation (b : K) * O.valuation (l : K) ≤ 1 * O.valuation (l : K) :=
          mul_le_mul' hvb le_rfl
      _ < 1 := by rwa [one_mul]
  have h3 := Valuation.map_add_lt O.valuation h1 h2
  rw [hK, map_one] at h3
  exact lt_irrefl _ h3


def valuation_mem_iff_norm_mem : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] (F M : IntermediateField L' K)
    (O : ValuationSubring K) (h_le_5627 : F ≤ M), IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) →
    FiniteDimensional F (IntermediateField.extendScalars h_le_5627) →
    ∀ z : IntermediateField.extendScalars h_le_5627, (z : K) ∈ O ↔ ((Algebra.norm F z : F) : K) ∈ O

def scaled_derivation_integral_on_units : Prop :=
  ∀ (L' K : Type) [Field L'] [Field K] [Algebra L' K] [CharZero L'] (l c : ℕ), l.Prime →
    ∀ (F M : IntermediateField L' K) (O : ValuationSubring K), F ≤ M →
    IsDiscreteValuationRing (O.comap (algebraMap F K)) →
    HenselianLocalRing (O.comap (algebraMap F K)) → ¬ l ∣ IntermediateField.relfinrank F M →
    (l : K) ∈ O → (l : K)⁻¹ ∉ O →
    ∀ D : Derivation L' K K, (∀ y ∈ F, D y ∈ F) → (∀ y ∈ M, D y ∈ M) →
    derivation_valuation_condition_1 O D F ((l : K) ^ c) →
    ∀ u ∈ M, u ∈ O → u⁻¹ ∈ O → (l : K) ^ c * D u ∈ O

def valuation_mem_iff_norm_mem_reduction : Prop := valuation_unique_of_henselian_comap → valuation_mem_iff_norm_mem

def valuation_extension_hypothesis_15 : Prop :=
  valuation_mem_iff_norm_mem → scaled_derivation_integral_on_units → intermediate_valuation_hypothesis_2


private theorem valuation_extension_of_henselian_comap (hN : valuation_mem_iff_norm_mem) (F M : IntermediateField L' K)
    (O : ValuationSubring K) (h_le_5627 : F ≤ M) (h_loc_6526 : IsDiscreteValuationRing (O.comap (algebraMap F K)))
    (h_arg_7099 : HenselianLocalRing (O.comap (algebraMap F K)))
    (hfin : IntermediateField.relfinrank F M ≠ 0) {y : K} (hy : y ∈ M) (hy0 : y ≠ 0) :
    ∃ a ∈ F, a ≠ 0 ∧ y ^ IntermediateField.relfinrank F M * a⁻¹ ∈ O ∧
      a * (y ^ IntermediateField.relfinrank F M)⁻¹ ∈ O := by
  rw [IntermediateField.relfinrank_eq_finrank_of_le h_le_5627] at hfin ⊢
  have hfd : FiniteDimensional F (IntermediateField.extendScalars h_le_5627) :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hfin)
  set y' : IntermediateField.extendScalars h_le_5627 := ⟨y, (IntermediateField.mem_extendScalars h_le_5627).2 hy⟩
  have h_ne_zero_1007 : y' ≠ 0 := fun h => hy0 (congrArg Subtype.val h)
  have : Module.Free F (IntermediateField.extendScalars h_le_5627) := Module.Free.of_divisionRing _ _
  have lie_103 : Algebra.norm F y' ≠ 0 := (Algebra.norm_ne_zero_iff).2 h_ne_zero_1007
  set n := Module.finrank F (IntermediateField.extendScalars h_le_5627)
  set u' : IntermediateField.extendScalars h_le_5627 := y' ^ n * algebraMap F _ (Algebra.norm F y')⁻¹
  have h_le_634 : Algebra.norm F u' = 1 := by
    rw [map_mul, map_pow, Algebra.norm_algebraMap, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ lie_103)]
  have hu : (u' : K) = y ^ n * ((Algebra.norm F y' : F) : K)⁻¹ := rfl
  refine ⟨(Algebra.norm F y' : F), (Algebra.norm F y').2, ?_, ?_, ?_⟩
  · exact fun h => lie_103 (Subtype.val_injective h)
  · rw [← hu, hN L' K F M O h_le_5627 h_loc_6526 h_arg_7099 hfd, h_le_634]
    exact O.one_mem
  · have hinv : ((u'⁻¹ : IntermediateField.extendScalars h_le_5627) : K) =
        ((Algebra.norm F y' : F) : K) * (y ^ n)⁻¹ := by
      rw [IntermediateField.coe_inv, hu, mul_inv, inv_inv, mul_comm]
    have h_ne_zero_415 : u' ≠ 0 := mul_ne_zero (pow_ne_zero _ h_ne_zero_1007) ((map_ne_zero _).2 (inv_ne_zero lie_103))
    have h_loc_3586 : Algebra.norm F u'⁻¹ = 1 := by
      calc Algebra.norm F u'⁻¹ = Algebra.norm F u'⁻¹ * Algebra.norm F u' := by rw [h_le_634, mul_one]
        _ = 1 := by rw [← map_mul, inv_mul_cancel₀ h_ne_zero_415, map_one]
    rw [← hinv, hN L' K F M O h_le_5627 h_loc_6526 h_arg_7099 hfd, h_loc_3586]
    exact O.one_mem


theorem intermediate_valuation_estimate_2 : valuation_extension_hypothesis_15 := by
  intro hN hU L' K _ _ _ _ l c hl F M O h_le_5627 h_loc_6526 h_arg_7099 exists_weighted_homogeneous_monic_relation h_loc_23345 h_arg_10835 D hDF h_loc_17611 hF y hy hy0
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L' K).injective
  have hfin : IntermediateField.relfinrank F M ≠ 0 := fun h => exists_weighted_homogeneous_monic_relation (h ▸ dvd_zero l)
  obtain ⟨a, haF, ha0, hu1, hu2⟩ :=
    valuation_extension_of_henselian_comap hN F M O h_le_5627 h_loc_6526 h_arg_7099 hfin hy hy0
  set n := IntermediateField.relfinrank F M with hn
  set u := y ^ n * a⁻¹ with hu
  have hu0 : u ≠ 0 := mul_ne_zero (pow_ne_zero n hy0) (inv_ne_zero ha0)
  have h_mem_1160 : u ∈ M := M.mul_mem (pow_mem hy n) (M.inv_mem (h_le_5627 haF))
  have h_mem_1207 : u⁻¹ ∈ O := by rwa [hu, mul_inv, inv_inv, mul_comm]
  have h_loc_7254 : y ^ n = a * u := by rw [hu]; field_simp
  have hsum : (n : K) * (y⁻¹ * D y) = a⁻¹ * D a + u⁻¹ * D u := by
    rw [← log_derivative_pow D hy0, h_loc_7254, derivation_log_deriv_mul D ha0 hu0]
  have h_loc_6826 : (n : K)⁻¹ ∈ O := inv_cast_mem_of_prime_not_dvd O hl h_arg_10835 exists_weighted_homogeneous_monic_relation
  have hlo_169 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 hfin
  have key : (l : K) ^ c * (y⁻¹ * D y) =
      (n : K)⁻¹ * ((l : K) ^ c * (a⁻¹ * D a) + u⁻¹ * ((l : K) ^ c * D u)) := by
    rw [mul_left_comm u⁻¹, ← mul_add, ← hsum]
    field_simp
  rw [key]
  exact O.mul_mem _ _ h_loc_6826 (O.add_mem _ _ (hF a haF ha0) (O.mul_mem _ _ h_mem_1207
    (hU L' K l c hl F M O h_le_5627 h_loc_6526 h_arg_7099 exists_weighted_homogeneous_monic_relation h_loc_23345 h_arg_10835 D hDF h_loc_17611 hF u h_mem_1160 hu1 h_mem_1207)))


end w_arith.AbelianHeights_1
