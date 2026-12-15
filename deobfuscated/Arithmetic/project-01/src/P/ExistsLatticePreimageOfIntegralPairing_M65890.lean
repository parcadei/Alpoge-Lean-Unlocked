import P.ExistsNormalizedGenericPoint_M58505
import P.ReductionNeZeroOfEven_M89814

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix Complex

variable {ν : Type} [Fintype ν] [DecidableEq ν]

def derivation_coordinate_condition (Λ : AddSubgroup (V ν)) (b : V ν) : Prop := ∀ l ∈ Λ, ∃ n : ℤ, sym b l = n

theorem exists_lattice_preimage_of_integral_pairings {x : V ν} (h : ∀ l, ∃ n : ℤ, sym (exists_kernel_vector_or_bounded_multiplier l) x = n) : ∃ l, x = exists_kernel_vector_or_bounded_multiplier l := by
  choose n hn using h
  refine ⟨(fun i => -n (0, Pi.single i 1), fun i => n (Pi.single i 1, 0)), ?_⟩
  ext i
  · simpa [sym, exists_kernel_vector_or_bounded_multiplier, dotProduct, Pi.single_apply, neg_eq_iff_eq_neg] using hn (0, Pi.single i 1)
  · simpa [sym, exists_kernel_vector_or_bounded_multiplier, dotProduct, Pi.single_apply] using hn (Pi.single i 1, 0)

theorem mem_lattice_of_integral_pairings {Λ : AddSubgroup (V ν)} (hΛ : ∀ y ∈ Λ, ∃ l, y = exists_kernel_vector_or_bounded_multiplier l) {x : V ν}
    (h : ∀ b, derivation_coordinate_condition Λ b → ∃ n : ℤ, sym b x = n) : x ∈ Λ := by
  obtain ⟨x, rfl⟩ := exists_lattice_preimage_of_integral_pairings fun l => h _ fun y hy => (hΛ y hy).elim fun l' e => ⟨_, e ▸ AdjointGeneratingTriple.sym_lattice_embedding l l'⟩
  let H := Λ.comap (AddMonoidHom.mk' exists_kernel_vector_or_bounded_multiplier AdjointGeneratingTriple.weierstrass_p_add)
  by_contra hx
  obtain ⟨c, hc⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (a := (x : _ ⧸ H)) (mt (QuotientAddGroup.eq_zero_iff x).1 hx)
  let χ : _ →+ AddCircle (1 : ℚ) := AddMonoidHom.comp c (QuotientAddGroup.mk' H)
  choose q hq using fun l => QuotientAddGroup.mk_surjective (χ l)
  have key (l : (ν → ℤ) × (ν → ℤ)) : (∃ n : ℤ, sym (fun i => q (0, Pi.single i 1), fun i => -q (Pi.single i 1, 0))
      (exists_kernel_vector_or_bounded_multiplier l) = n) ↔ χ l = 0 := by
    have e : l = ∑ i, l.2 i • ((0, Pi.single i 1) : (ν → ℤ) × (ν → ℤ)) + ∑ i, l.1 i • (Pi.single i 1, 0) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    have e' : χ l = (∑ i, l.2 i • q (0, Pi.single i 1) + ∑ i, l.1 i • q (Pi.single i 1, 0) : ℚ) := by
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, hq, QuotientAddGroup.mk_add, QuotientAddGroup.mk_sum,
        QuotientAddGroup.mk_zsmul]
    rw [e', AddCircle.coe_eq_zero_iff]
    refine exists_congr fun n => ?_
    rw [eq_comm, ← Rat.cast_inj (α := ℝ)]
    simp [sym, exists_kernel_vector_or_bounded_multiplier, dotProduct, mul_comm]
  refine hc ((key x).1 (h _ fun y hy => ?_))
  obtain ⟨l, rfl⟩ := hΛ y hy
  exact (key l).2 ((congrArg c ((QuotientAddGroup.eq_zero_iff l).2 hy)).trans c.map_zero)

theorem derivation_coordinate_scaled_bound {Λ : AddSubgroup (V ν)} (hΛ : ∀ y ∈ Λ, ∃ l, y = exists_kernel_vector_or_bounded_multiplier l) (b : FiniteRelationWitnesses ν 2) :
    derivation_coordinate_condition Λ ((16 : ℝ) • field_range_le_of_ratios_generate b) := fun y hy => by
  obtain ⟨l, rfl⟩ := hΛ y hy
  rw [AdjointGeneratingTriple.integral_generator_mod_prime, smul_smul, AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_lattice_embedding]
  generalize (AdjointGeneratingTriple.up b).1 ⬝ᵥ l.2 - (AdjointGeneratingTriple.up b).2 ⬝ᵥ l.1 = n
  exact ⟨8 * n, by push_cast; ring⟩

omit [DecidableEq ν] in
theorem derivation_coordinate_condition.add {Λ : AddSubgroup (V ν)} {b b' : V ν} (h : derivation_coordinate_condition Λ b) (h' : derivation_coordinate_condition Λ b') : derivation_coordinate_condition Λ (b + b') :=
  fun y hy => (h y hy).elim fun n e => (h' y hy).elim fun n' e' =>
    ⟨n + n', by rw [AdjointGeneratingTriple.sym_add_left_2, e, e', Int.cast_add]⟩

theorem automorphic_value_proportionality {Ω : Matrix ν ν ℂ} (h : Adj_101 Ω) {Λ : AddSubgroup (V ν)} (hΛ : ∀ y ∈ Λ, ∃ l, y = exists_kernel_vector_or_bounded_multiplier l)
    {a a' : V ν} {c : ℂ} (k : ∀ t, derivation_coordinate_condition Λ ((16 : ℝ) • t) →
      trdeg_of_independent_coordinate_polynomials 1 t (EvenAutomorphicFunctionConditions Ω) ((16 : ℝ) • a) = c * trdeg_of_independent_coordinate_polynomials 1 t (EvenAutomorphicFunctionConditions Ω) ((16 : ℝ) • a')) : a - a' ∈ Λ := by
  have e (y : V ν) : ((2 : ℕ) : ℝ) • (8 : ℝ) • y = (16 : ℝ) • y := by
    rw [smul_smul]
    norm_num
  obtain ⟨l, hl⟩ := h.has_lattice_difference_of_proportional (a := (8 : ℝ) • a) (a' := (8 : ℝ) • a') (c := c)
    (funext fun b => by simpa only [ComplexArithmetic.K.exi_110, e, Pi.smul_apply, smul_eq_mul] using k _ (derivation_coordinate_scaled_bound hΛ b))
  have e' : (16 : ℝ) • a = (16 : ℝ) • a' + exists_kernel_vector_or_bounded_multiplier ((2 : ℤ) • l) := by
    rw [← e, hl, smul_add, e, AdjointGeneratingTriple.period_pair_smul_1]
    norm_num
  have key (t) (ht : derivation_coordinate_condition Λ ((16 : ℝ) • t)) : (-1 : ℂ) ^ (((2 : ℤ) • l).1 ⬝ᵥ ((2 : ℤ) • l).2) *
      ex (-(sym (exists_kernel_vector_or_bounded_multiplier ((2 : ℤ) • l)) ((16 : ℝ) • a') : ℝ)) * ex ((2 * sym t (exists_kernel_vector_or_bounded_multiplier ((2 : ℤ) • l)) : ℝ) : ℂ) = c := by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (h.reduction_ne_zero_of_even even_two two_ne_zero ((2 : ℝ)⁻¹ • ((16 : ℝ) • a' + t)))
    have h₁ := k (t + field_range_le_of_ratios_generate b) (smul_add (16 : ℝ) t _ ▸ ht.add (derivation_coordinate_scaled_bound hΛ b))
    have h₂ : trdeg_of_independent_coordinate_polynomials 1 (t + field_range_le_of_ratios_generate b) (EvenAutomorphicFunctionConditions Ω) ((16 : ℝ) • a') ≠ 0 := mul_ne_zero (AdjointGeneratingTriple.ex_pow_succ_ne_zero _) fun z => hb (by
      simp [ComplexArithmetic.K.exi_110, trdeg_of_independent_coordinate_polynomials, smul_smul, add_assoc, z])
    rw [e', automorphic_lattice_translate h, mul_left_inj' h₂] at h₁
    rw [← h₁, AdjointGeneratingTriple.sym_add_left_2, AdjointGeneratingTriple.integral_generator_mod_prime, AdjointGeneratingTriple.sym_smul_left _ _ (_⁻¹), AdjointGeneratingTriple.period_pair_smul_1, AdjointGeneratingTriple.sym_smul_right_2 (exists_kernel_vector_or_bounded_multiplier _), AdjointGeneratingTriple.sym_lattice_embedding]
    generalize (AdjointGeneratingTriple.up b).1 ⬝ᵥ l.2 - (AdjointGeneratingTriple.up b).2 ⬝ᵥ l.1 = n
    congr 1
    refine (AdjointGeneratingTriple.ex_eq_of_sub_even n ?_).symm
    push_cast
    ring
  refine mem_lattice_of_integral_pairings hΛ fun b hb => ?_
  have h₁ := (key ((16 : ℝ)⁻¹ • b) (by simpa [smul_smul] using hb)).trans
    (key 0 fun y _ => ⟨0, by simp [sym]⟩).symm
  rw [mul_right_inj' (mul_ne_zero (zpow_ne_zero _ (by norm_num)) (AdjointGeneratingTriple.ex_pow_succ_ne_zero _))] at h₁
  obtain ⟨n, hn⟩ := exists_int_of_ex_two_mul_eq_one (h₁.trans (by simp [sym, ex]))
  refine ⟨n, ?_⟩
  rw [← hn, ← sub_eq_iff_eq_add'.2 e', ← smul_sub, AdjointGeneratingTriple.sym_smul_left, AdjointGeneratingTriple.sym_smul_right_2, inv_mul_cancel_left₀ (by norm_num)]

end NumberFieldEmbeddings_1
