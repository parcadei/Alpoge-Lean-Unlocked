import P.EightDvdMatrixDimensionBound_M16494
import P.ThetaBoundSq_M22267

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.is_arithmetic_subgroup ExplicitBounds_1.ArithmeticBounds ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
    ExplicitBounds_1.IdealMatrices
namespace NumberFieldEmbeddings_1

open NumberField Module

variable {g M d m B : ℕ} {C : ℕ → ℕ}

theorem period_log_height_discriminant_bound.number_field_degree_estimate (h : period_log_height_discriminant_bound (8 * g) M C) (hM : M ≠ 0) (h_loc_9582 : 8 ∣ M)
    (hB : ∀ n ≤ number_field_degree_bound_5 (g + M + d), C n ≤ B) :
    degree_height_bound g M d (number_field_degree_bound_5 (g + M + d)) (number_field_degree_bound_5 (g + M + d) * B) := by
  rintro K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : rational_alg_closure →+* ℂ, e.comp (algebraMap K rational_alg_closure) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ rational_alg_closure := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K rational_alg_closure := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : rational_alg_closure →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := operator_compatibility.exists_algebraic_phase_lift e
  obtain ⟨_, _, X, ρ, k⟩ :=
    dedekind_domain_field_condition_2.exists_torsion_uniformization (g := faltings_bound A) (dedekind_domain_field_condition_2.proper_model A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, h_le_817, h_le_1374, h_le_1766⟩ :=
    dedekind_domain_field_condition_2.exists_compatible_period_matrix (n := Fin (8 * faltings_bound A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ :=
    dedekind_domain_field_condition_2.inverse_parameter_map_lattice_compatibility k z.sg z₂ z₃ h_le_1374 h_le_817 h_le_1766 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, scaled_ball_mean_le_integral⟩ :=
    faltings_bound_of_good_reduction (n := faltings_bound A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) h_loc_9582 good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by
    positivity) scaled_ball_mean_le_integral⟩

theorem period_log_height_discriminant_bound.extended_degree_estimate (h : period_log_height_discriminant_bound g M C) (hM : M ≠ 0) (h_loc_9582 : 8 ∣ M) (hm : m ≠ 0)
    (hB : ∀ n ≤ number_field_degree_bound_5 (g + M + d + m), C n ≤ B) :
    uniform_ideal_bound_condition g M d m (number_field_degree_bound_5 (g + M + d + m)) (number_field_degree_bound_5 (g + M + d + m) * B) := by
  rintro K _ A S σ U t u Ω N hK rfl good x h_mem_2487 hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ :=
    dedekind_domain_field_condition_2.abelian_exponential_periods (A := dedekind_domain_field_condition_2.proper_model A) (g := faltings_bound A)
    (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_mem_2487 hN hm ker exp
  obtain ⟨L, _, y, e, deg, scaled_ball_mean_le_integral⟩ :=
    faltings_bound_of_good_reduction (n := faltings_bound A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) h_loc_9582 good (b.period_compatibility_of_lattice hm q) (by omega) hm (by
      omega) fun _ => b.compatibility_of_fixes_torsion hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) scaled_ball_mean_le_integral⟩

attribute [local irreducible] Computable number_field_degree_bound_5 degree_growth_bound_8 sequence_bound_1 in
theorem computable_finite_bound {e : ℕ → ℕ} {C : ℕ → ℕ →
    ℕ} (he : Computable e) (hC : Computable₂ C) :
    Computable (triple_growth_bound e C) := by
  have hM := computable_sequence_bound he
  have hP : Computable fun x : ℕ × ℕ => number_field_degree_bound_5 x.2 := computable_number_field_degree_bound.comp .snd
  have hB : Computable₂ (recursive_extension_bound_1 e C) :=
    IntegerArithmetic_1.computable_pointwise_add_2 hP (IntegerArithmetic_1.computable_mul_3 hP
    (IntegerArithmetic_1.computable_list_sum (IntegerArithmetic_1.computable_list_map_2
    (IntegerArithmetic_1.computable_list_range (Computable.succ.comp hP)) (h := fun x n =>
      degree_growth_bound_8 e C x.1 n)
      ((computable_degree_growth_bound_1 he hC).comp (Computable.fst.comp .fst) .snd))))
  exact IntegerArithmetic_1.computable_pointwise_add_2 (hB.comp (by fun_prop) (by fun_prop)) (hB.comp .fst (by
    fun_prop))

end NumberFieldEmbeddings_1
