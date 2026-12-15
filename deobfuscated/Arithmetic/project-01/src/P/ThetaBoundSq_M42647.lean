import P.FrobeniusLiftBound_M01129
import P.ExistsUniformTraceBound_M06476
import P.PeriodMapEqMulVec_M96398
import P.ExistsUpperTriangularFactor_M27885
import P.NumberFieldIdealCondition_M38924

namespace NumberFieldEmbeddings_1

open IdealMatrices NumberField Module Real int_106 finite_place_sum finite_place_sum.ControlledFiberMap PlaneCurveParametrizationData

def number_field_degree_bound_5 (n : ℕ) : ℕ := number_field_degree_bound n + towerConst_1 (number_field_degree_bound n)

theorem computable_number_field_degree_bound : Computable number_field_degree_bound_5 := by
  have hc : Computable number_field_degree_bound := by
    unfold number_field_degree_bound
    fun_prop
  exact Primrec.nat_add.to_comp.comp hc (computable_tower_constant.comp hc)

theorem period_log_height_discriminant_bound.le {g M n B : ℕ} {C : ℕ → ℕ} (h : period_log_height_discriminant_bound g M C) (hB : ∀ k ≤ number_field_degree_bound_5 n, C k ≤ B) {L : Equ_100}
    [NumberField L] (y : AlgebraicPeriodData g M L) (deg : finrank ℚ L ≤ number_field_degree_bound n) {s : ℝ} {a : ℤ} (hs : 0 ≤ s)
    (scaled_ball_mean_le_integral : log |(discr L : ℝ)| ≤ towerConst_1 (number_field_degree_bound n) * (s + log |(a : ℝ)| + 1)) :
    Height.logHeight y.y ≤ (number_field_degree_bound_5 n * B : ℕ) * (s + log |(a : ℝ)| + 1) := by
  have hD (a : ℤ) : 0 ≤ log |(a : ℝ)| := log_abs (a : ℝ) ▸ log_intCast_nonneg a
  have h1 : (1 : ℝ) ≤ number_field_degree_bound n := Nat.one_le_cast.2 (finrank_pos.trans_le deg)
  rw [Nat.cast_mul, mul_comm _ (B : ℝ), mul_assoc, number_field_degree_bound_5, Nat.cast_add]
  exact (h L y).trans (mul_le_mul (Nat.cast_le.2 (hB _ (deg.trans le_self_add)))
    (by nlinarith [mul_nonneg (number_field_degree_bound n).cast_nonneg (add_nonneg hs (hD a))]) (add_nonneg zero_le_one (hD _))
    B.cast_nonneg)

theorem theta_bound_sq : number_field_ideal_condition_15 := by
  refine ⟨_, computable_number_field_degree_bound, ?_⟩
  rintro _ M d B C hM h_loc_9582 h hB K _ A S σ U t u hK rfl good x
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

theorem number_field_computability_1 : computable_uniform_ideal_bound := by
  refine ⟨_, computable_number_field_degree_bound, ?_⟩
  rintro _ M d m B C hM h_loc_9582 hm h hB K _ A S σ U t u Ω N hK rfl good x h_mem_2487 hN ker exp
  obtain ⟨e, ε, _, _, X, ρ, b, rfl, -, q⟩ := abelian_uniformization_of_dimension (A := commuting_span_involution_bound A) (g := Eff_100.dim A) (u := u) rfl
    ⟨x.1, x.2, x.3, x.4⟩ h_mem_2487 hN hm ker exp
  obtain ⟨L, _, y, e, deg, scaled_ball_mean_le_integral⟩ := frobenius_lift_bound (n := Eff_100.dim A + M + d + m) (hK.trans (by omega))
    (by omega) hM (by omega) h_loc_9582 good (b.bounded_doubled_coordinates hm q) (by omega) hm (by omega) fun _ => b.affine_lie_morphism_of_torsion_fixed hm q
  exact ⟨L, inferInstance, y, e, deg.trans le_self_add, h.le hB y deg (by positivity) scaled_ball_mean_le_integral⟩

end NumberFieldEmbeddings_1
