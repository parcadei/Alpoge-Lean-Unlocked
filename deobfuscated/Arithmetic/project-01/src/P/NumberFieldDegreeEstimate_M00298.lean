import P.DifferentialMembershipIff_M69118
import P.EightDvdMatrixDimensionBound_M33226

namespace NumberFieldEmbeddings_1

open IdealMatrices NumberField Module int_106 finite_place_sum finite_place_sum.ControlledFiberMap PlaneCurveParametrizationData

variable {g M d m B : ℕ} {C : ℕ → ℕ}

theorem period_log_height_discriminant_bound.number_field_degree_estimate (h : period_log_height_discriminant_bound (8 * g) M C) (hM : M ≠ 0) (h_loc_9582 : 8 ∣ M)
    (hB : ∀ n ≤ number_field_degree_bound_5 (g + M + d), C n ≤ B) :
    degree_height_bound g M d (number_field_degree_bound_5 (g + M + d)) (number_field_degree_bound_5 (g + M + d) * B) := by
  rintro K _ A S σ U t u hK rfl good x
  obtain ⟨e, rfl⟩ : ∃ e : Alg_100 →+* ℂ, e.comp (algebraMap K Alg_100) = σ := by
    let _ := σ.toAlgebra
    have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
    have : Algebra.IsAlgebraic K Alg_100 := .tower_top (K := ℚ) K
    exact ⟨_, (IsAlgClosed.lift : Alg_100 →ₐ[K] ℂ).comp_algebraMap⟩
  obtain ⟨ε, hε⟩ := finite_place_sum.K.exists_algebraic_lift_ex e
  obtain ⟨_, _, X, ρ, k⟩ := torsion_uniformization (g := Eff_100.dim A) (commuting_span_involution_bound A) hε rfl
  obtain ⟨W, φ, l, ψ, χ, z, z₁, z₂, z₃, h_le_817, h_le_1374, h_le_1766⟩ := exists_upper_triangular_factor (n := Fin (8 * Eff_100.dim A)) k
    (Fintype.equivOfCardEq (by simp))
  obtain ⟨N, P, p₁, p₂, p₃⟩ := torsion_orbit_compatibility k z.sg z₂ z₃ h_le_1374 h_le_817 h_le_1766 (U := U) (t := t) (u := u)
    ⟨x.1, x.2, x.3, x.4⟩
  obtain ⟨L, _, y, rfl, deg, scaled_ball_mean_le_integral⟩ := frobenius_lift_bound (n := Eff_100.dim A + M + d) (hK.trans (by omega))
    (by omega) hM (by omega) h_loc_9582 good z (by omega) one_ne_zero (by omega) fun γ a b => z₁ γ ⟨b, a⟩
  exact ⟨L, inferInstance, y, N, P, deg.trans le_self_add, p₁, p₂, p₃, h.le hB y deg (by positivity) scaled_ball_mean_le_integral⟩

theorem period_log_height_discriminant_bound.extended_degree_estimate (h : period_log_height_discriminant_bound g M C) (hM : M ≠ 0) (h_loc_9582 : 8 ∣ M) (hm : m ≠ 0)
    (hB : ∀ n ≤ number_field_degree_bound_5 (g + M + d + m), C n ≤ B) :
    uniform_ideal_bound_condition g M d m (number_field_degree_bound_5 (g + M + d + m)) (number_field_degree_bound_5 (g + M + d + m) * B) := by
  rintro K _ A S σ U t u Ω N hK rfl good x h_mem_2487 hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ := abelian_uniformization_of_dimension (A := commuting_span_involution_bound A) (g := Eff_100.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_mem_2487 hN hm ker exp
  obtain ⟨L, _, y, e, deg, scaled_ball_mean_le_integral⟩ := frobenius_lift_bound (n := Eff_100.dim A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) h_loc_9582 good (b.bounded_doubled_coordinates hm q) (by omega) hm (by omega) fun _ => b.affine_lie_morphism_of_torsion_fixed hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) scaled_ball_mean_le_integral⟩

def recursive_extension_bound_1 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (g n : ℕ) : ℕ :=
  number_field_degree_bound_5 n + number_field_degree_bound_5 n * ((List.range (number_field_degree_bound_5 n + 1)).map (degree_growth_bound_8 e C g)).sum

def triple_growth_bound (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (x : ℕ × ℕ × ℕ) : ℕ :=
  recursive_extension_bound_1 e C (8 * x.1) (x.1 + sequence_bound_1 e (8 * x.1) + x.2.1) +
    recursive_extension_bound_1 e C x.1 (x.1 + sequence_bound_1 e x.1 + x.2.1 + x.2.2)

theorem jet_compatibility_of_coefficient_bounds {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (h : NumberFieldPolynomials_2.degree_coefficient_bounds e C) :
    shafarevich_finiteness_3.polynomial_jet_compatibility (triple_growth_bound e C) :=
  have h := polynomial_growth_of_coeff_bounds h
  shafarevich_finiteness_3.polynomial_jet_compatibility_add
    (fun g => ⟨_, (h _).1, (h _).2.1, fun _ _ => (h (8 * g)).2.2.number_field_degree_estimate (h _).1 (h _).2.1 fun _ => le_sum_range_of_le _⟩)
    fun g => ⟨_, (h g).1, (h g).2.1, fun _ _ hk => (h g).2.2.extended_degree_estimate (h g).1 (h g).2.1 hk fun _ => le_sum_range_of_le _⟩

attribute [local irreducible] Computable number_field_degree_bound_5 degree_growth_bound_8 sequence_bound_1 in
theorem computable_finite_bound {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (he : Computable e) (hC : Computable₂ C) :
    Computable (triple_growth_bound e C) := by
  have hM := computable_sequence_bound he
  have hP : Computable fun x : ℕ × ℕ => number_field_degree_bound_5 x.2 := computable_number_field_degree_bound.comp .snd
  have hB : Computable₂ (recursive_extension_bound_1 e C) := ind_102.val_166.add hP (ind_102.val_166.mul hP (ind_102.val_166.computable_list_sum_3 (ind_102.val_166.map
    (ind_102.val_166.exists_preimage_of_polynomial_relation (Computable.succ.comp hP)) (h := fun x n => degree_growth_bound_8 e C x.1 n)
      ((computable_degree_growth_bound_1 he hC).comp (Computable.fst.comp .fst) .snd))))
  exact ind_102.val_166.add (hB.comp (by fun_prop) (by fun_prop)) (hB.comp .fst (by fun_prop))

end NumberFieldEmbeddings_1
