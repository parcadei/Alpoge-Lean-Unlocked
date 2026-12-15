import P.HeightOneBoundScaled_M88427
import P.DedekindFieldProperty_M51481

namespace NumberFieldEmbeddings_1

open IdealMatrices NumberField Module Real int_106 finite_place_sum finite_place_sum.ControlledFiberMap PlaneCurveParametrizationData w_arith.AbelianHeights_1

theorem polynomial_coordinate_degree_bound :
    w_arith.AbelianHeights_1.RealPolynomialCoordinates.dedekind_degree_bound_condition fun g M d => number_field_degree_bound (g + M + d) := by
  intro g M hM h_loc_9582 d
  beta_reduce
  rintro K _ B S σ U t u hK rfl good x
  let A : Eff_100.Abe_100 K := ⟨B.toOver, B.grp, B.proper, B.integral⟩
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
  obtain ⟨L, _, y, rfl, deg, le, fix⟩ := frobenius_family_bound (A := A) (n := Eff_100.dim A + M + d) (S := S)
    (hK.trans (by omega)) (by omega) hM.ne' (by omega) h_loc_9582 (fun w hw γ ⟨F, h⟩ n Q nd =>
      good w hw (.ofRingEquiv (f := γ.1) (map_ratCast γ.1)) (fun z => γ.2 z z.2) ⟨F.p, F.prime, F.e, F.above,
        fun z q => (congrArg (‖F.e <| γ.1 z - ·‖) (pow_one z)).ge.trans_lt (h z q)⟩ n Q
        fun c => nd ((Int.cast_natCast (R := 𝓞 K) n).symm ▸ c :)) z (by omega) one_ne_zero (by omega)
    fun γ a b => z₁ γ ⟨b, a⟩
  obtain ⟨v, wed_100, -⟩ := y.exists_theta_coordinates_same_height hM.ne'
  refine ⟨L, ‹_›, y.i, y.Ω, v, N, P, le, y.exi_130, wed_100, deg, ⟨p₁, p₂, p₃⟩, fun w hw nd γ hγ ⟨p, _, ι, a, h⟩ => ?_⟩
  simpa using fix w hw (fun c => nd (Int.cast_natCast (R := 𝓞 K) _ ▸ c)) ⟨γ.toRingEquiv, fun z m => hγ ⟨z, m⟩⟩
    ⟨⟨p, ι, a⟩, fun z q => (congrArg (‖ι <| γ z - ·‖) (pow_one z)).trans_lt (h z q)⟩


end NumberFieldEmbeddings_1

