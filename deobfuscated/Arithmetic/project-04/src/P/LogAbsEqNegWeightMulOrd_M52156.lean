import P.NumberFieldCoordinateConditions_M69038
import P.FactorialMemPrimeOfLogNormBound_M66226

set_option autoImplicit false
namespace UniformBounds_1.IntermediateFieldBases_1
open IntermediateField ValuedFieldExtensions_3.DifferentialGeneratingSystem.J

theorem log_abs_eq_neg_weight_mul_ord (dvd_of_frequently_pow_dvd : UniformBounds_1.valuation_minimal_transcendence_basis_criterion) (aev_100 : UniformBounds_1.coordinate_ratio_analyticity_and_matrix_ode) : UniformBounds_1.polynomial_relation_condition_18 := by
  intro k L _ _ _ _ fg σ _ _ z D hz O i π D' wed_100 hπ hD
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  obtain ⟨hO, -, -, up, -⟩ := dvd_of_frequently_pow_dvd k L fg σ O z i wed_100
  have keep : ∀ a, ∀ x ∈ O, D' a x ∈ O := by
    intro a x hx
    refine aev_100 k L fg σ O _ i ((D' a).restrictScalars ℤ) (up π hπ) (by rwa [Function.update_self]) ?_ x trivial hx
    rintro _ (⟨f, rfl⟩ | ⟨b, rfl⟩) _
    · show D' a (algebraMap k L f) ∈ O
      rw [Derivation.map_algebraMap]
      exact zero_mem O
    · show D' a (Function.update z i π b) ∈ O
      rw [hD.dual]
      split_ifs
      · exact one_mem O
      · exact zero_mem O
  obtain ⟨h_loc_21154, h_loc_14093, un⟩ := hπ
  obtain ⟨e, ε, h_loc_22067, specialize_integer_variables⟩ := factorial_mem_prime_of_log_norm_bound O hO.1 h_loc_14093 un (hz.tb.1.ne_zero i) wed_100.2.1
  obtain ⟨ε0, h_loc_2416, h_loc_9573⟩ := order_zero_inv O h_loc_22067
  have h_loc_22893 : ∀ a, D' a π = if a = i then 1 else 0 := fun a => by
    have h := hD.dual a i
    rwa [Function.update_self] at h
  have s1 : O.valuation (π * (D' i ε * ε⁻¹)) < 1 := small O h_loc_14093 (mul_mem (keep i ε h_loc_2416) h_loc_9573)
  have h_loc_19502 : D' i (z i) = (((e + 1 : ℕ) : L) + π * (D' i ε * ε⁻¹)) * ε * π ^ e := by
    rw [specialize_integer_variables, derivation_mul_pow_succ, h_loc_22893, if_pos rfl]
    field_simp
  refine ⟨⟨e + 1, e.succ_pos, ?_⟩, fun S _ _ φ w Δ lo hc hw hΔ j f => ?_⟩
  · have e1 : eval_complexity_bound D' z = D' i (z i) := det_identity_except_column _ i fun a b c => by
      have h := hD.dual a b
      rwa [Function.update_of_ne c] at h
    have e2 : eval_complexity_bound D' z * π / z i - ((e + 1 : ℕ) : L) = π * (D' i ε * ε⁻¹) := by
      rw [e1, h_loc_19502, specialize_integer_variables]
      field_simp
      ring
    rw [e2]
    exact s1
  · have := hD.tb.isAlgebraic_field
    have ch : ∀ x, D j.1 x = D' j.1 x + D j.1 π * D' i x := by
      intro x
      have h1 : ∀ b, D j.1 (Function.update z i π b) = (if j.1 = b then 1 else 0) + if b = i then D j.1 π else 0 := by
        intro b
        by_cases c : b = i
        · rw [c, Function.update_self, if_neg j.2, if_pos rfl, zero_add]
        · rw [Function.update_of_ne c, hz.dual, if_neg c, add_zero]
      have h2 : D j.1 x = ∑ b, D j.1 (Function.update z i π b) * D' b x :=
        value_direct_sum_ge_log_card (du := hD.dual) (j := AlgHom.id k L) (D j.1) x
      rw [h2]
      simp [h1, add_mul, Finset.sum_add_distrib]
    have v1 : O.valuation ((e + 1 : ℕ) : L) = 1 := by
      rw [← map_natCast (algebraMap k L)]
      exact constant_mem_and_eval O hO.2 (Nat.cast_ne_zero.2 e.succ_ne_zero)
    obtain ⟨eta_pos, -, h_arg_9276⟩ := order_zero_inv O ((O.valuation.map_add_eq_of_lt_left (s1.trans_eq v1.symm)).trans v1)
    have h3 := ch (z i)
    rw [hz.dual, if_neg j.2, h_loc_19502] at h3
    generalize ((e + 1 : ℕ) : L) + π * (D' i ε * ε⁻¹) = η at h3 eta_pos h_arg_9276
    rw [specialize_integer_variables, derivation_mul_pow_succ, h_loc_22893, if_neg j.2] at h3
    have h4 : D j.1 π = π * (-D' j.1 ε * ε⁻¹ * η⁻¹) := by
      have h5 : (π * D' j.1 ε + D j.1 π * η * ε) * π ^ e = 0 := by linear_combination -h3
      have abv_100 := (mul_eq_zero.1 h5).resolve_right (pow_ne_zero e h_loc_21154)
      field_simp
      linear_combination abv_100
    have s2 : O.valuation (D j.1 π) < 1 := by
      rw [h4]
      exact small O h_loc_14093 (mul_mem (mul_mem (neg_mem (keep _ ε h_loc_2416)) h_loc_9573) h_arg_9276)
    have valuation_specialization_of_integral_generator : ∀ x ∈ O, D j.1 x ∈ O := fun x hx => by
      rw [ch]
      exact add_mem (keep _ x hx) (mul_mem ((O.valuation_le_one_iff _).1 s2.le) (keep _ x hx))
    refine ⟨valuation_specialization_of_integral_generator f f.2, map_derivation_eq_derivation_map O (D j.1) (Δ j) φ lo valuation_specialization_of_integral_generator h_loc_14093 un s2 (fun j => z j.1) w hΔ.tb hc hw (fun b => ?_) f⟩
    rw [hz.dual, hΔ.dual]
    by_cases c : j = b
    · exact Or.inr ⟨if_pos (congrArg Subtype.val c), if_pos c⟩
    · exact Or.inl ⟨if_neg fun h => c (Subtype.ext h), if_neg c⟩

end UniformBounds_1.IntermediateFieldBases_1
