import P.ModelLiftingPrinciples_M55303

namespace w_arith.SmoothCurve_1.CyclicInvariantDivisor
open CategoryTheory AlgebraicGeometry Module NumberField Height Filter witt_homogeneous_certificate SchemeFamilyOverRationals

namespace GaloisLevelCompatibility
variable {X : Scheme.{0}} [IsIntegral X] {L : Type} [Field L] {p : Spec (.of L) ⟶ X} {f g : X.functionField} {a b : L}

theorem value_unique (hV : ded_100) (h : has_rational_function_value p f a) (h' : has_rational_function_value p f b) : a = b := by
  obtain ⟨ψ, hψ, -⟩ := (hV X L p).1
  obtain ⟨_, rfl⟩ := (hψ f a).1 h
  obtain ⟨_, rfl⟩ := (hψ f b).1 h'
  rfl

theorem value_ne_zero_iff_is_unit_at (hV : ded_100) (h : has_rational_function_value p f a) : a ≠ 0 ↔ is_unit_at (combine_projector_height_bounds p) f := by
  obtain ⟨ψ, hψ, h2⟩ := (hV X L p).1
  obtain ⟨_, rfl⟩ := (hψ f a).1 h
  exact h2 _

theorem exists_value_of_mem_local_ring (h : f ∈ localRing_1 (combine_projector_height_bounds p)) : ∃ a, has_rational_function_value p f a :=
  let ⟨u, hu⟩ := h
  ⟨_, u, hu, rfl⟩

theorem theta_eq_base_mul_eval (h : has_rational_function_value p f a) (h' : has_rational_function_value p g b) : has_rational_function_value p (f * g) (a * b) := by
  obtain ⟨u, rfl, rfl⟩ := h
  obtain ⟨v, rfl, rfl⟩ := h'
  exact ⟨u * v, map_mul _ _ _, map_mul _ _ _⟩

theorem theta_evaluation_formula (h : has_rational_function_value p f a) (n : ℕ) : has_rational_function_value p (f ^ n) (a ^ n) := by
  obtain ⟨u, rfl, rfl⟩ := h
  exact ⟨u ^ n, map_pow _ _ _, map_pow _ _ _⟩

end GaloisLevelCompatibility
open GaloisLevelCompatibility

theorem geometric_number_field_principle : auxiliary_bound_condition_7 := by
  intro hK Φ P U a m hm h_le_5373 hu N
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hm
  obtain ⟨d, hd⟩ := hK.witt_absolute_value_bound _ _ P.δ P.delta_condition a
  refine ⟨d + 1, N, fun E _ _ φ τ κ H hH complex_function_pairing _ => ?_⟩
  by_cases hU : combine_projector_height_bounds φ.q ∈ U
  swap
  · exact ⟨∅, by simp, by simp, fun β η η' _ hb _ => absurd hb.1 hU⟩
  obtain ⟨t, ρ, hres⟩ := (hK.algebra_condition_3 Φ E φ P.toFinitePadicDifferentialData).1 (h_le_5373 hU)
  obtain ⟨hgen, -⟩ := (hK.algebra_condition_3 Φ E φ P.toFinitePadicDifferentialData).2 t ρ hres
  have hV := hK.dedekind_integrality
  have h_loc_5603 := P.unit _ (h_le_5373 hU)
  obtain ⟨he, hc⟩ := div_ne_zero_iff.1 h_loc_5603.1
  obtain ⟨ε, hε⟩ := exists_value_of_mem_local_ring h_loc_5603.2.1
  have hε0 := (value_ne_zero_iff_is_unit_at hV hε).2 h_loc_5603
  have hδ := (value_ne_zero_iff_is_unit_at hV (hres.2.2 (P.δ a))).2 (hu _ hU)
  have hκ : κ ≠ 0 := fun h => complex_function_pairing.1 (by rw [h, zero_smul])
  have com_102 := theta_eq_base_mul_eval (hres.2.2 (P.δ a)) hε
  refine ⟨{(ρ a, ρ (P.δ a) * ε * κ, 1)}, by simp, fun z hz => ?_,
    fun β η η' hβ hb hη => ⟨_, Finset.mem_singleton_self _, Or.inr ?_⟩⟩
  · obtain rfl := Finset.mem_singleton.1 hz
    refine ⟨?_, mul_ne_zero (mul_ne_zero hδ hε0) hκ, (hd E _ t ρ hgen hδ).2.trans d.le_succ, one_ne_zero, by simpa⟩
    refine (complex_function_pairing.2 _ _ _ _ ?_ (hres.2.2 a) com_102).trans (smul_smul _ _ _)
    rw [ApproximateInvariantBounds, mul_assoc, div_mul_cancel₀ _ hc]
    exact P.slope a
  · obtain ⟨u, hu1, hu2⟩ := hb.2 _ (Set.mem_insert _ _)
    obtain rfl := value_unique hV (hres.2.2 a) hu2
    obtain ⟨w, hw1, exists_norm_reduction⟩ := hb.2 _ (Set.mem_insert_of_mem _ rfl)
    have h1 : w * (ρ (P.δ a) * ε) ^ (m + 1) = η' * ρ a ^ m := by
      refine value_unique hV (theta_eq_base_mul_eval exists_norm_reduction (theta_evaluation_formula com_102 _)) ?_
      convert theta_eq_base_mul_eval hη (theta_evaluation_formula hu2 m) using 1
      have := (hu _ hU).1
      rw [Nat.add_sub_cancel, mul_pow, mul_pow, div_pow]
      field_simp
    have h2 : η' * κ ^ (m + 1) * (ρ a / (ρ (P.δ a) * ε * κ)) ^ (m + 1) = w * ρ a := by
      rw [div_pow, mul_pow _ κ, ← mul_div_assoc,
        div_eq_iff (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hδ hε0)) (pow_ne_zero _ hκ))]
      linear_combination (-κ ^ (m + 1) * ρ a) * h1
    dsimp only
    rw [h2]
    refine ⟨hβ.mono _ _ hu1, hβ.mul _ _ _ hw1 _ hu1, hβ.mono _ _ ?_⟩
    by_cases h0 : ρ a = 0
    · rwa [h0, div_zero, ← h0]
    · rwa [mul_div_cancel_right₀ _ h0]

end w_arith.SmoothCurve_1.CyclicInvariantDivisor
