import P.ExistsRightInverseMinorBound_M05259
import P.ExistsExponentialCountingParameters_M28784

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open DenseRationalPlaceSystem
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private theorem boundary_flags_id (U : BoundaryClosedFlags X n) : U.Isc_100 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  have : Subsingleton (id ⁻¹' ({x} : Set X)) :=
    ⟨fun a b => Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans (Set.mem_singleton_iff.mp b.2).symm)⟩
  refine ⟨Subsingleton.discreteTopology, univ, mem_univ x, isOpen_univ, isOpen_univ, ?_⟩
  refine ⟨{ toFun := fun e => (⟨e.1, trivial⟩, ⟨x, rfl⟩)
            invFun := fun p => ⟨p.1.1, trivial⟩
            left_inv := fun e => rfl
            right_inv := fun p => Prod.ext rfl (Subsingleton.elim _ _)
            continuous_toFun := (continuous_subtype_val.subtype_mk _).prodMk continuous_const
            continuous_invFun := (continuous_subtype_val.comp continuous_fst).subtype_mk _ }, fun e => rfl⟩

private theorem norm_sq_bound_on_closure {A S : Set X} {f : X → ℂ} {φ : X → ℝ} {D : ℝ} (hf : ContinuousOn f A)
    (hφ : ContinuousOn φ A) (hSA : S ⊆ A) (h_le_13 : A ⊆ closure S)
    (h : ∀ x ∈ S, ‖f x‖ ^ 2 ≤ D * Real.exp (φ x)) : ∀ x ∈ A, ‖f x‖ ^ 2 ≤ D * Real.exp (φ x) := by
  intro x hx
  have h1 : ContinuousWithinAt (fun y => ‖f y‖ ^ 2) S x := ((hf x hx).norm.pow 2).mono hSA
  have h2 : ContinuousWithinAt (fun y => D * Real.exp (φ y)) S x :=
    (continuousWithinAt_const.mul (hφ x hx).rexp).mono hSA
  exact h1.closure_le (h_le_13 hx) h2 h

private theorem sum_norm_sq_le_of_mem_ball {c ζ : Space_1 n} {r : ℝ} (h : ζ ∈ ball c r) :
    exists_bounded_radical_certificate ζ ≤ n * (‖c‖ + r) ^ 2 := by
  have hζ : ‖ζ‖ ≤ ‖c‖ + r := by
    have := mem_ball_iff_norm.mp h
    calc ‖ζ‖ = ‖c + (ζ - c)‖ := by rw [add_sub_cancel]
      _ ≤ ‖c‖ + ‖ζ - c‖ := norm_add_le _ _
      _ ≤ ‖c‖ + r := by linarith
  calc exists_bounded_radical_certificate ζ = ∑ i, ‖ζ i‖ ^ 2 := rfl
    _ ≤ ∑ _i : Fin n, (‖c‖ + r) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm ζ i).trans hζ) 2
    _ = n * (‖c‖ + r) ^ 2 := by simp

private theorem period_mem_substitution_relations {U : BoundaryClosedFlags X n} {T : PowerSeriesFrobeniusLift X n} (hT : T.FiniteLeftContinuousFiltration U) {x : X} (hx : x ∈ T.V.Ω)
    (hb : T.V.p x ∈ ball T.c T.r) : T.V.p x ∈ T.prime_quotient_substitution_relations := by
  refine ⟨ball_subset_ball (by linarith [hT.2.1]) hb, hT.1.1.2.1 x hx⟩

private theorem product_bound_of_auxiliary_inequalities {S G2 mutual_dependence_and_separation_1 h_arg_11783 B K : ℝ} (hS : 0 ≤ S) (blo_104 : 0 < mutual_dependence_and_separation_1) (hB : 0 ≤ B)
    (qua_113 : G2 * mutual_dependence_and_separation_1 ≤ B * h_arg_11783) (hj : S * h_arg_11783 ≤ K * mutual_dependence_and_separation_1) : S * G2 ≤ B * K := by
  refine le_of_mul_le_mul_right ?_ blo_104
  calc S * G2 * mutual_dependence_and_separation_1 = S * (G2 * mutual_dependence_and_separation_1) := by ring
    _ ≤ S * (B * h_arg_11783) := mul_le_mul_of_nonneg_left qua_113 hS
    _ = B * (S * h_arg_11783) := by ring
    _ ≤ B * (K * mutual_dependence_and_separation_1) := mul_le_mul_of_nonneg_left hj hB
    _ = B * K * mutual_dependence_and_separation_1 := by ring

private theorem exp_le_mul_norm_pow {a H t : ℝ} {m : ℕ} {z : ℂ} (hz : z ≠ 0) (h : |a - Real.log (‖z‖ ^ 2)| ≤ H)
    (ht : 0 ≤ t) : t * Real.exp (m * a) ≤ Real.exp (m * H) * (t * ‖z‖ ^ (2 * m)) := by
  have hz2 : 0 < ‖z‖ ^ 2 := by positivity
  have hle : Real.exp (a - H) ≤ ‖z‖ ^ 2 := by
    rw [← Real.exp_log hz2]
    exact Real.exp_le_exp.mpr (by linarith [le_abs_self (a - Real.log (‖z‖ ^ 2))])
  have ten_101 : Real.exp (m * (a - H)) ≤ ‖z‖ ^ (2 * m) := by
    rw [Real.exp_nat_mul, pow_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hle m
  calc t * Real.exp (m * a) = t * (Real.exp (m * H) * Real.exp (m * (a - H))) := by
        rw [← Real.exp_add]; ring_nf
    _ ≤ t * (Real.exp (m * H) * ‖z‖ ^ (2 * m)) := by gcongr
    _ = Real.exp (m * H) * (t * ‖z‖ ^ (2 * m)) := by ring

private theorem weighted_integral_comparison (exists_bihomogeneous_coordinates : EquivariantRadialContraction) {U V : BoundaryClosedFlags X n} {J : X → ℂ} (hU : U.radial_contraction_and_connected)
    (hV : U.has_unit_multiplier V J) (h_loc_13536 : volume (U.p '' {x ∈ U.Ω | x ∉ V.Ω}) = 0) {G g : X → ℂ} {φ : X → ℝ}
    (hG : ContinuousOn G V.Ω) (hφ : ContinuousOn φ V.Ω) (h_le_7478 : ∀ x ∈ V.Ω, g x = G x * J x) :
    U.paired_integrals_eq_diagonal (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) ≤
      V.paired_integrals_eq_diagonal (fun x => ‖G x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) := by
  classical
  obtain ⟨-, -, -, hcov⟩ := exists_bihomogeneous_coordinates.change n X U V J hU hV
  obtain ⟨-, -, -, h_loc_18941, -⟩ := hcov X id 1 (boundary_flags_id U)
  set h : X → ℝ≥0∞ := fun x => ‖G x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)) with hh
  have complex_function_pairing : ∀ x, h x = ENNReal.ofReal (‖G x‖ ^ 2 * Real.exp (-φ x)) := by
    intro x
    rw [hh, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hcont : ContinuousOn h (id ⁻¹' V.Ω) := by
    have : h = fun x => ENNReal.ofReal (‖G x‖ ^ 2 * Real.exp (-φ x)) := funext complex_function_pairing
    rw [this]
    exact ENNReal.continuous_ofReal.comp_continuousOn ((hG.norm.pow 2).mul hφ.neg.rexp)
  have hV' : V.paired_integrals_eq_diagonal h = U.paired_integrals_eq_diagonal (fun z => ‖J z‖ₑ ^ 2 * h z) := h_loc_18941 h hcont
  rw [hV']
  have hae : ∀ᵐ ξ ∂(volume : Measure (Space_1 n)), ξ ∉ U.p '' {x ∈ U.Ω | x ∉ V.Ω} :=
    measure_eq_zero_iff_ae_notMem.1 h_loc_13536
  unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
  refine lintegral_mono_ae (hae.mono fun ξ hξ => ENNReal.tsum_le_tsum fun x => le_of_eq ?_)
  have hxV : (x : X) ∈ V.Ω := by
    by_contra hx
    exact hξ ⟨x, ⟨x.2.1, hx⟩, x.2.2⟩
  dsimp only
  rw [h_le_7478 x hxV, enorm_mul, mul_pow]
  simp only [hh]
  ring

omit [TopologicalSpace X] in
private theorem shifted_weight_estimate {V : BoundaryClosedFlags X n} {r k c : ℕ} (s : Fin r → X → ℂ) (σ F : X → ℂ) (φ φ₁ α : X → ℝ)
    {A P t : ℝ} (hk : 0 < k) (hA : 0 < A) (hP : 0 ≤ P) (ht : 0 ≤ t)
    (hφ₁ : ∀ x, φ₁ x = φ x + ((c * (n + 1) : ℕ) : ℝ) * α x)
    (hs : ∀ x ∈ V.Ω, sq_le_sum_norm_pow_sq s x ≤ A * Real.exp (k * φ x))
    (h_mem_573 : ∀ x ∈ V.Ω, ‖σ x‖ ^ (2 * c) * (1 + exists_bounded_radical_certificate (V.p x)) ≤ P * Real.exp (c * α x)) :
    V.paired_integrals_eq_diagonal (fun x => ‖((Real.sqrt t : ℝ) : ℂ) * σ x ^ (c * (n + 1)) * F x‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (-φ₁ x))) ≤
      ENNReal.ofReal (t * P ^ (n + 1) * A ^ (k : ℝ)⁻¹) *
        V.paired_integrals_eq_diagonal (fun x => ‖F x‖ₑ ^ 2 * V.vanishing_of_torsion_vanishing s (k : ℝ)⁻¹ (n + 1) x) := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ x ∈ V.Ω, ‖((Real.sqrt t : ℝ) : ℂ) * σ x ^ (c * (n + 1)) * F x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-φ₁ x)) ≤
        ENNReal.ofReal (t * P ^ (n + 1) * A ^ (k : ℝ)⁻¹) * (‖F x‖ₑ ^ 2 * V.vanishing_of_torsion_vanishing s (k : ℝ)⁻¹ (n + 1) x) := by
    intro x hx
    have hN : 0 < 1 + exists_bounded_radical_certificate (V.p x) := by unfold exists_bounded_radical_certificate; positivity
    have hL : ‖((Real.sqrt t : ℝ) : ℂ) * σ x ^ (c * (n + 1)) * F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ₁ x)) =
        ENNReal.ofReal (t * (‖σ x‖ ^ (2 * c)) ^ (n + 1) * ‖F x‖ ^ 2 * Real.exp (-φ₁ x)) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        mul_pow, Real.sq_sqrt ht, ← pow_mul, ← pow_mul]
      ring_nf
    rw [hL]
    have mem_adjoint_orbit_approximation_1 : (‖σ x‖ ^ (2 * c)) ^ (n + 1) * (1 + exists_bounded_radical_certificate (V.p x)) ^ (n + 1) ≤
        P ^ (n + 1) * Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x) := by
      rw [← mul_pow]
      calc _ ≤ (P * Real.exp (c * α x)) ^ (n + 1) := pow_le_pow_left₀ (by positivity) (h_mem_573 x hx) _
        _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    set S := (‖σ x‖ ^ (2 * c)) ^ (n + 1) with h_loc_17124
    have hS : 0 ≤ S := by positivity
    by_cases house_zero_2 : t * S * ‖F x‖ ^ 2 * Real.exp (-φ₁ x) = 0
    · rw [house_zero_2, ENNReal.ofReal_zero]; exact zero_le
    have ht' : 0 < t := by
      rcases ht.eq_or_lt with h | h
      · exact absurd (by rw [← h]; ring) house_zero_2
      · exact h
    have hP' : 0 < P := by
      rcases hP.eq_or_lt with h | h
      · exfalso; apply house_zero_2
        have : S * (1 + exists_bounded_radical_certificate (V.p x)) ^ (n + 1) ≤ 0 := by
          simpa [← h, zero_pow (Nat.succ_ne_zero n)] using mem_adjoint_orbit_approximation_1
        have hS0 : S = 0 := le_antisymm (nonpos_of_mul_nonpos_left this (by positivity)) hS
        rw [hS0]; ring
      · exact h
    have hK : 0 < t * P ^ (n + 1) * A ^ (k : ℝ)⁻¹ := by
      have := Real.rpow_pos_of_pos hA (k : ℝ)⁻¹
      positivity
    have hF : F x ≠ 0 := by
      intro h; apply house_zero_2; rw [h]; simp
    unfold BoundaryClosedFlags.vanishing_of_torsion_vanishing
    set q := sq_le_sum_norm_pow_sq s x with h_arg_1052
    have tan_101 : 0 ≤ q := by simp only [q, sq_le_sum_norm_pow_sq, exists_bounded_radical_certificate]; positivity
    rcases tan_101.eq_or_lt with hq | hq
    · rw [← hq, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by simpa using hk'),
        ENNReal.top_mul (by simp [ENNReal.ofReal_eq_zero, not_le]; positivity),
        ENNReal.mul_top (by simpa using hF), ENNReal.mul_top (by simpa [ENNReal.ofReal_eq_zero, not_le] using hK)]
      exact le_top
    rw [ENNReal.ofReal_rpow_of_pos hq, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul hK.le]
    apply ENNReal.ofReal_le_ofReal
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (-φ x) ≤ A ^ (k : ℝ)⁻¹ * q ^ (-(k : ℝ)⁻¹) := by
      have h1 : q ^ (k : ℝ)⁻¹ ≤ A ^ (k : ℝ)⁻¹ * Real.exp (φ x) := by
        calc q ^ (k : ℝ)⁻¹ ≤ (A * Real.exp (k * φ x)) ^ (k : ℝ)⁻¹ :=
              Real.rpow_le_rpow tan_101 (hs x hx) (by positivity)
          _ = A ^ (k : ℝ)⁻¹ * Real.exp (φ x) := by
            rw [Real.mul_rpow hA.le (Real.exp_pos _).le, ← Real.exp_mul]
            congr 2; field_simp
      have hu : 0 < q ^ (k : ℝ)⁻¹ := Real.rpow_pos_of_pos hq _
      rw [Real.rpow_neg tan_101, ← div_eq_mul_inv, le_div_iff₀ hu]
      calc Real.exp (-φ x) * q ^ (k : ℝ)⁻¹ ≤ Real.exp (-φ x) * (A ^ (k : ℝ)⁻¹ * Real.exp (φ x)) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = A ^ (k : ℝ)⁻¹ := by
          rw [mul_comm, mul_assoc, ← Real.exp_add]; simp
    have h_loc_20245 : S * Real.exp (-(((c * (n + 1) : ℕ) : ℝ) * α x)) ≤ P ^ (n + 1) * ((1 + exists_bounded_radical_certificate (V.p x)) ^ (n + 1))⁻¹ := by
      have h_lt_359 : 0 < (1 + exists_bounded_radical_certificate (V.p x)) ^ (n + 1) := by positivity
      rw [← div_eq_mul_inv, le_div_iff₀ h_lt_359, Real.exp_neg]
      calc S * (Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x))⁻¹ * (1 + exists_bounded_radical_certificate (V.p x)) ^ (n + 1)
            = S * (1 + exists_bounded_radical_certificate (V.p x)) ^ (n + 1) * (Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x))⁻¹ := by ring
        _ ≤ P ^ (n + 1) * Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x) *
              (Real.exp (((c * (n + 1) : ℕ) : ℝ) * α x))⁻¹ :=
            mul_le_mul_of_nonneg_right mem_adjoint_orbit_approximation_1 (by positivity)
        _ = P ^ (n + 1) := by field_simp
    rw [hφ₁, neg_add, Real.exp_add]
    have hA' : 0 ≤ A ^ (k : ℝ)⁻¹ := by positivity
    calc t * S * ‖F x‖ ^ 2 * (Real.exp (-φ x) * Real.exp (-(((c * (n + 1) : ℕ) : ℝ) * α x)))
          = t * ‖F x‖ ^ 2 * (S * Real.exp (-(((c * (n + 1) : ℕ) : ℝ) * α x))) * Real.exp (-φ x) := by ring
      _ ≤ t * ‖F x‖ ^ 2 * (P ^ (n + 1) * ((1 + exists_bounded_radical_certificate (V.p x)) ^ (n + 1))⁻¹) *
            (A ^ (k : ℝ)⁻¹ * q ^ (-(k : ℝ)⁻¹)) := by
          gcongr
      _ = _ := by ring
  unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun x => exists_ad_nilpotent_eigenvector_of_row_pairings x x.2.1

private theorem differentiable_germ_integral_bound (bound : weighted_norm_sq_le_jacobian_bound) {U : BoundaryClosedFlags X n} {T : PowerSeriesFrobeniusLift X n} {φ : X → ℝ}
    (hU : U.radial_contraction_and_connected) (hT : T.FiniteLeftContinuousFiltration U) (hφ : ContinuousOn φ U.Ω) (hP : T.ideal_character_condition φ) :
    ∃ C ≥ (0 : ℝ), ∀ (g : X → ℂ) (M : ℝ≥0), U.DifferentiablePointGerm g →
      U.paired_integrals_eq_diagonal (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) ≤ M →
      ∀ x ∈ T.V.Ω, T.V.p x ∈ ball T.c T.r → T.ι (T.V.p x) = x →
        ‖g x‖ ^ 2 ≤ C * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 := by
  obtain ⟨C, analytic_geometry, hC⟩ := bound n X U T φ hU hT hφ hP
  have hr : 0 < T.r := hT.2.1
  refine ⟨C / T.r ^ (2 * n), by positivity, ?_⟩
  intro g M hg h_loc_18941 x hx hb hι
  have h_loc_14876 : map_pow_and_aeval_of_map_mul_right (T.V.p x) (fun _ => T.r) = ball (T.V.p x) T.r := by
    ext ζ
    simp only [map_pow_and_aeval_of_map_mul_right, mem_ofPred_eq, mem_ball, dist_eq_norm, pi_norm_lt_iff hr, Pi.sub_apply]
  have exists_mvpolynomial_of_bivariate : map_pow_and_aeval_of_map_mul_right (T.V.p x) (fun _ => T.r) ⊆ ball T.c (2 * T.r) := by
    rw [h_loc_14876]
    refine ball_subset_ball' ?_
    have := mem_ball.1 hb
    linarith
  have h_loc_20222 := hT.2.2
  have h_exists_69 : (T.V.pull id).evaluation_chart_condition (map_pow_and_aeval_of_map_mul_right (T.V.p x) (fun _ => T.r) ∩ T.prime_quotient_substitution_relations) T.ι := by
    refine ⟨?_, h_loc_20222.2.1.mono inter_subset_right, fun ξ hξ => h_loc_20222.2.2 ξ hξ.2⟩
    rw [h_loc_14876]
    exact isOpen_ball.inter h_loc_20222.1
  have key := hC X id 1 g M (T.V.p x) (fun _ => T.r) T.ι (boundary_flags_id U) hg h_loc_18941 (fun _ => hr)
    (period_mem_substitution_relations hT hx hb) exists_mvpolynomial_of_bivariate h_exists_69 (fun _ _ => rfl)
  rw [hι, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] at key
  have hR : 0 < T.r ^ (2 * n) := by positivity
  calc ‖g x‖ ^ 2 = ‖g x‖ ^ 2 * T.r ^ (2 * n) / T.r ^ (2 * n) := by field_simp
    _ ≤ C * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 / T.r ^ (2 * n) := div_le_div_of_nonneg_right key hR.le
    _ = C / T.r ^ (2 * n) * M * Real.exp (φ x) * ‖T.J x‖ ^ 2 := by ring

private theorem radial_contraction_measure_bound (exists_bihomogeneous_coordinates : EquivariantRadialContraction) (point : weighted_sq_integral_interpolation) (common : quotient_differential_continuity_condition)
    (bound : weighted_norm_sq_le_jacobian_bound) {d N c : ℕ} {U : BoundaryClosedFlags X n} {y : X → Space_1 d} {κ : X → ℝ} {T : Fin N → PowerSeriesFrobeniusLift X n}
    {σ : Fin N → X → ℂ} {a : Fin N → Fin n → ℕ} (hU : U.radial_contraction_and_connected) (hA : SmoothValuationAtlas U y κ T σ a c) {Λ : X → ℝ}
    (hc₁ : ContinuousOn (fun x => Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) U.Ω)
    (hp₁ : ∀ γ, (T γ).ideal_character_condition (fun x => Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x))
    (hc₂ : ContinuousOn (fun x => Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) U.Ω) :
    ∀ (k r : ℕ) (s : Fin r → X → ℂ), 0 < k → (∀ i, s i ∈ U.derivation_coordinate_valuation ((k : ℝ) • Λ)) → ∃ C : ℝ, ∀ x₀ ∈ U.Ω,
      (∀ γ, x₀ ∈ (T γ).V.Ω) → ∃ f, U.DifferentiablePointGerm f ∧
        (∀ x ∈ U.Ω, ‖f x‖ ^ 2 ≤ C * Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x)) ∧
        sq_le_sum_norm_pow_sq s x₀ ^ (k : ℝ)⁻¹ * Real.exp (((c * (n + 2) : ℕ) : ℝ) * U.α x₀) ≤ ‖f x₀‖ ^ 2 := by
  intro k r s hk hs
  classical
  have hon : ∀ γ, (T γ).FiniteLeftContinuousFiltration U := hA.covers.1
  have h_loc_22205 : ∀ γ, U.has_unit_multiplier (T γ).V (T γ).J := fun γ => (hon γ).1
  have hVU : ∀ γ, (T γ).V.Ω ⊆ U.Ω := fun γ x hx => by
    obtain ⟨h, -, h_mem_2487, -⟩ := (h_loc_22205 γ).2.2.1
    rw [h_mem_2487] at hx
    exact hx.1
  obtain ⟨h_loc_13536, -, h_loc_17519⟩ := common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU h_loc_22205
  have h_mem_1233 : U.Ω ⊆ closure {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} := h_loc_17519 X id 1 (boundary_flags_id U)
  obtain ⟨h_arg_9389, h_arg_6423⟩ := point n
  choose BoundedProjectionData hCs using fun i => (hs i).2.2
  choose val_166 h_loc_5678 using hA.evaluation_at_injective_places
  choose ScaledLaurentMonomialData h_le_3895 using fun γ => hA.associated_cartier_divisor γ
  choose RationalAndLocalMatrixData h_mem_803 using hA.jacobian
  choose h_arg_838 h_arg_1599 h_arg_496 using fun γ => differentiable_germ_integral_bound bound hU (hon γ) hc₁ (hp₁ γ)
  set A : ℝ := ∑ i, |BoundedProjectionData i| with h_arg_14139
  have h_ne_zero_861 : 0 ≤ A := Finset.sum_nonneg fun i _ => abs_nonneg _
  set M₀ : ℝ := ∑ γ, |h_arg_9389| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n * |val_166 γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹
    with h_arg_5740
  have h_loc_3537 : 0 ≤ M₀ := Finset.sum_nonneg fun γ _ => by positivity
  set D : ℝ := ∑ γ, ∑ γ', h_arg_838 γ' * M₀ * |RationalAndLocalMatrixData γ γ'| with h_arg_1973
  have hD : 0 ≤ D := Finset.sum_nonneg fun γ _ => Finset.sum_nonneg fun γ' _ =>
    mul_nonneg (mul_nonneg (h_arg_1599 γ') h_loc_3537) (abs_nonneg _)
  set H : ℝ := ∑ γ, |ScaledLaurentMonomialData γ| with h_arg_11003
  set K : ℝ := Real.exp (((c * (n + 2) : ℕ) : ℝ) * H) with h_loc_10744
  refine ⟨K * D, fun x₀ hx₀ szp_100 => ?_⟩
  have tan_101 : 0 ≤ sq_le_sum_norm_pow_sq s x₀ := show 0 ≤ ∑ i, ‖s i x₀‖ ^ 2 from Finset.sum_nonneg fun i _ => by positivity
  rcases tan_101.eq_or_lt with hq | hq
  · refine ⟨0, fun O τ _ => by simp [Function.comp_def], fun x _ => ?_, ?_⟩
    · simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · rw [← hq, Real.zero_rpow (by positivity)]
      simp

  obtain ⟨γ, h_arg_10795, h_inj_177⟩ := hA.covers.2 x₀ hx₀ szp_100
  have h_mem_900 : x₀ ∈ (T γ).V.Ω := szp_100 γ
  have h_loc_16428 : (T γ).V.radial_contraction_condition := (h_loc_22205 γ).1
  obtain ⟨-, -, -, hcov⟩ := exists_bihomogeneous_coordinates.change n X U (T γ).V (T γ).J hU (h_loc_22205 γ)
  obtain ⟨-, h_loc_22819, -, -, h_arg_11537⟩ := hcov X id 1 (boundary_flags_id U)
  have h_loc_1037 : ∀ f, U.DifferentiablePointGerm f → (T γ).V.DifferentiablePointGerm f := fun f hf => h_loc_22819 f hf
  obtain ⟨F, hF, dimension_eq, -, h_le_7651⟩ := h_arg_6423 X (T γ).V (Fin r) s (k : ℝ)⁻¹ h_loc_16428
    (fun i => h_loc_1037 _ (hs i).1) (by positivity) x₀ h_mem_900 hq
  set t : ℝ := sq_le_sum_norm_pow_sq s x₀ ^ (k : ℝ)⁻¹ with h_arg_10601
  have ht : 0 ≤ t := by positivity
  set G : X → ℂ := fun x => ((Real.sqrt t : ℝ) : ℂ) * σ γ x ^ (c * (n + 1)) * F x with h_loc_7129
  have h_le_1695 : (T γ).V.DifferentiablePointGerm (σ γ) := h_loc_1037 _ (hA.integral_of_derivation_valuation_bounds γ)
  have h_loc_12094 : (T γ).V.DifferentiablePointGerm G := fun O τ hτ =>
    ((differentiableOn_const _).mul ((h_le_1695 O τ hτ).pow _)).mul (hF.1 O τ hτ)
  have h_le_1103 : ∀ x ∈ (T γ).V.Ω, sq_le_sum_norm_pow_sq s x ≤ A * Real.exp (k * Λ x) := by
    intro x hx
    show ∑ i, ‖s i x‖ ^ 2 ≤ _
    rw [h_arg_14139, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => (hCs i x (hVU γ hx)).trans ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
  have hpV : ∀ x ∈ (T γ).V.Ω, ‖σ γ x‖ ^ (2 * c) * (1 + exists_bounded_radical_certificate ((T γ).V.p x)) ≤ |val_166 γ| * Real.exp (c * U.α x) :=
    fun x hx => (h_loc_5678 γ x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)
  have h_loc_14392 : (T γ).V.paired_integrals_eq_diagonal (fun x => ‖G x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x)))) ≤ ENNReal.ofReal M₀ := by
    have h_ne_zero_1198 : 0 < A := lt_of_le_of_ne h_ne_zero_861 fun h0 => by
      have := h_le_1103 x₀ h_mem_900
      rw [← h0, zero_mul] at this
      linarith
    refine (shifted_weight_estimate s (σ γ) F (Λ) _ U.α hk h_ne_zero_1198 (abs_nonneg _) ht (fun x => rfl) h_le_1103 hpV).trans ?_
    refine (mul_le_mul' le_rfl h_le_7651).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h_loc_16538 : 1 + exists_bounded_radical_certificate ((T γ).V.p x₀) ≤ 1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2 := by
      have := sum_norm_sq_le_of_mem_ball h_arg_10795
      linarith
    have even_theta_relations_of_arithmetic_data : t * sq_le_sum_norm_pow_sq s x₀ ^ (-(k : ℝ)⁻¹) = 1 := by
      rw [h_arg_10601, Real.rpow_neg tan_101, mul_inv_cancel₀ (Real.rpow_pos_of_pos hq _).ne']
    calc t * |val_166 γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹ * (h_arg_9389 * (1 + exists_bounded_radical_certificate ((T γ).V.p x₀)) ^ n * sq_le_sum_norm_pow_sq s x₀ ^ (-(k : ℝ)⁻¹))
        = (t * sq_le_sum_norm_pow_sq s x₀ ^ (-(k : ℝ)⁻¹)) * (h_arg_9389 * (1 + exists_bounded_radical_certificate ((T γ).V.p x₀)) ^ n * |val_166 γ| ^ (n + 1) *
          A ^ (k : ℝ)⁻¹) := by ring
      _ ≤ 1 * (|h_arg_9389| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n * |val_166 γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹) := by
          rw [even_theta_relations_of_arithmetic_data, one_mul, one_mul]
          have form_nonneg_of_mem : 0 ≤ exists_bounded_radical_certificate ((T γ).V.p x₀) := show 0 ≤ ∑ i, ‖(T γ).V.p x₀ i‖ ^ 2 from
            Finset.sum_nonneg fun i _ => by positivity
          have h1 : h_arg_9389 * (1 + exists_bounded_radical_certificate ((T γ).V.p x₀)) ^ n ≤ |h_arg_9389| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n :=
            mul_le_mul (le_abs_self _) (pow_le_pow_left₀ (by linarith) h_loc_16538 n) (by positivity) (abs_nonneg _)
          have h2 : 0 ≤ |val_166 γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹ := by positivity
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h1 h2
      _ ≤ M₀ := by
          rw [one_mul, h_arg_5740]
          exact Finset.single_le_sum (f := fun γ => |h_arg_9389| * (1 + n * (‖(T γ).c‖ + (T γ).r) ^ 2) ^ n *
            |val_166 γ| ^ (n + 1) * A ^ (k : ℝ)⁻¹) (fun γ _ => by positivity) (Finset.mem_univ γ)

  have h_cont_110 : ContinuousOn G (T γ).V.Ω := (exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X (T γ).V h_loc_16428).2.2.2.2.2.1 G h_loc_12094
  have h_cont_136 : ContinuousOn (σ γ) (T γ).V.Ω := (exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X (T γ).V h_loc_16428).2.2.2.2.2.1 _ h_le_1695
  have h_mem_226 : G ∈ (T γ).V.exists_spanning_families_of_power_bound (fun x => Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) :=
    ⟨h_loc_12094, fun x hx => by simp [h_loc_7129, hF.2.1 x hx], lt_of_le_of_lt h_loc_14392 ENNReal.ofReal_lt_top⟩
  obtain ⟨hadj, -, -, -⟩ := h_arg_11537 _ hc₁
  obtain ⟨g, hg, h_le_7478⟩ := hadj G h_mem_226
  have h_loc_23470 : U.paired_integrals_eq_diagonal (fun x => ‖g x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x)))) ≤
      ((Real.toNNReal M₀ : ℝ≥0) : ℝ≥0∞) := by
    refine le_trans (weighted_integral_comparison exists_bihomogeneous_coordinates hU (h_loc_22205 γ) ?_ h_cont_110 (hc₁.mono (hVU γ)) h_le_7478) h_loc_14392
    refine measure_mono_null (image_mono ?_) h_loc_13536
    exact fun x hx => ⟨hx.1, γ, hx.2⟩
  set f₁ : X → ℂ := fun x => σ γ x ^ c * G x with h_arg_3550
  have h_loc_6263 : (T γ).V.DifferentiablePointGerm f₁ := fun O τ hτ => ((h_le_1695 O τ hτ).pow _).mul (h_loc_12094 O τ hτ)
  have h_cont_102 : ContinuousOn f₁ (T γ).V.Ω := (h_cont_136.pow c).mul h_cont_110
  have h_mem_93 : ∀ x ∈ {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω},
      ‖f₁ x‖ ^ 2 ≤ D * Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) := by
    rintro x ⟨hxU, h_le_6336⟩
    obtain ⟨γ', hxb, h_loc_12110⟩ := hA.covers.2 x hxU h_le_6336
    have qua_113 := h_arg_496 γ' g (Real.toNNReal M₀) hg.1 h_loc_23470 x (h_le_6336 γ') hxb h_loc_12110
    rw [Real.coe_toNNReal _ h_loc_3537] at qua_113
    have hj := h_mem_803 γ γ' _ (period_mem_substitution_relations (hon γ') (h_le_6336 γ') hxb) x (h_le_6336 γ) h_loc_12110.symm
    have blo_104 : 0 < ‖(T γ).J x‖ ^ 2 := by
      have := (h_loc_22205 γ).2.2.2.2.2.1 x (h_le_6336 γ)
      positivity
    have hgx : g x = G x * (T γ).J x := h_le_7478 x (h_le_6336 γ)
    have key := product_bound_of_auxiliary_inequalities (S := ‖σ γ x‖ ^ (2 * c)) (G2 := ‖G x‖ ^ 2) (by positivity) blo_104
      (mul_nonneg (mul_nonneg (h_arg_1599 γ') h_loc_3537) (Real.exp_pos _).le)
      (by rw [hgx, norm_mul, mul_pow] at qua_113; exact qua_113) hj
    have h_loc_3814 : ‖f₁ x‖ ^ 2 = ‖σ γ x‖ ^ (2 * c) * ‖G x‖ ^ 2 := by
      rw [h_arg_3550, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm c 2]
    have h_loc_5629 : h_arg_838 γ' * M₀ * |RationalAndLocalMatrixData γ γ'| ≤ D := by
      rw [h_arg_1973]
      refine le_trans ?_ (Finset.single_le_sum (f := fun γ => ∑ γ', h_arg_838 γ' * M₀ * |RationalAndLocalMatrixData γ γ'|)
        (fun γ _ => Finset.sum_nonneg fun γ' _ => mul_nonneg (mul_nonneg (h_arg_1599 γ') h_loc_3537) (abs_nonneg _))
        (Finset.mem_univ γ))
      exact Finset.single_le_sum (f := fun γ' => h_arg_838 γ' * M₀ * |RationalAndLocalMatrixData γ γ'|)
        (fun γ' _ => mul_nonneg (mul_nonneg (h_arg_1599 γ') h_loc_3537) (abs_nonneg _)) (Finset.mem_univ γ')
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp (Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) * Real.exp (c * U.α x) =
        Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [h_loc_3814]
    refine key.trans ?_
    calc h_arg_838 γ' * M₀ * Real.exp (Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) *
          (RationalAndLocalMatrixData γ γ' * Real.exp (c * U.α x))
        = (h_arg_838 γ' * M₀ * RationalAndLocalMatrixData γ γ') * (Real.exp (Λ x + ((c * (n + 1) : ℕ) : ℝ) * U.α x) *
          Real.exp (c * U.α x)) := by ring
      _ ≤ D * Real.exp (Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) := by
          rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
          refine mul_le_mul_of_nonneg_right (le_trans ?_ h_loc_5629) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (h_arg_1599 γ') h_loc_3537)

  have h_loc_24902 := norm_sq_bound_on_closure h_cont_102 (hc₂.mono (hVU γ)) (fun x hx => hx.2 γ) ((hVU γ).trans h_mem_1233) h_mem_93
  have h_mem_1147 : f₁ ∈ (T γ).V.derivation_coordinate_valuation (fun x => Λ x + ((c * (n + 2) : ℕ) : ℝ) * U.α x) :=
    ⟨h_loc_6263, fun x hx => by simp [h_arg_3550, h_loc_7129, hF.2.1 x hx], D, h_loc_24902⟩
  obtain ⟨-, hbdd, -, -⟩ := h_arg_11537 _ hc₂
  obtain ⟨fU, hfU, h_arg_12941⟩ := hbdd f₁ h_mem_1147
  have h_cont_9 : ContinuousOn fU U.Ω := (exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X U hU.1).2.2.2.2.2.1 fU hfU.1
  have h_loc_10045 := norm_sq_bound_on_closure h_cont_9 hc₂ (fun x hx => hx.1) h_mem_1233 fun x hx => by
    rw [h_arg_12941 (hx.2 γ)]
    exact h_mem_93 x hx
  have hK : 0 ≤ K := (Real.exp_pos _).le
  refine ⟨fun x => ((Real.sqrt K : ℝ) : ℂ) * fU x, fun O τ hτ => (differentiableOn_const _).mul (hfU.1 O τ hτ),
    fun x hx => ?_, ?_⟩
  · rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hK, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h_loc_10045 x hx) hK
  · have h_loc_12746 := period_mem_substitution_relations (hon γ) h_mem_900 h_arg_10795
    obtain ⟨h_le_6533, hH⟩ := h_le_3895 γ _ h_loc_12746
    simp only [Function.comp_apply, h_inj_177] at h_le_6533 hH
    have h_le_121 : |U.α x₀ - Real.log (‖σ γ x₀‖ ^ 2)| ≤ H := hH.trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun γ => |ScaledLaurentMonomialData γ|) (fun γ _ => abs_nonneg _) (Finset.mem_univ γ)))
    have com_102 : ‖fU x₀‖ ^ 2 = t * ‖σ γ x₀‖ ^ (2 * (c * (n + 2))) := by
      rw [h_arg_12941 h_mem_900, h_arg_3550, h_loc_7129]
      simp only [dimension_eq, mul_one, norm_mul, norm_pow, mul_pow, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt ht]
      ring
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hK, com_102]
    exact exp_le_mul_norm_pow h_le_6533 h_le_121 ht

theorem valuation_differential_measure_continuity : principal_parts_exactness := by
  intro h principal n d N c X _ U y κ T σ a hU hy hA Λ hΛ hP
  have exists_bihomogeneous_coordinates := h.exists_bihomogeneous_coordinates
  have mod := exists_bihomogeneous_coordinates.germ_control_of_bounded_norm n X U hU.1
  have hα : U.SeparatedBasisData U.α := mod.2.2.2.2.2.2.1
  have h_loc_3113 : ∀ m : ℕ, U.IsMeromorphicUnitAtCusp (fun x => Λ x + (m : ℝ) * U.α x) := by
    intro m
    have : (fun x => Λ x + (m : ℝ) * U.α x) = Λ + (m : ℝ) • U.α := by
      funext x
      simp [smul_eq_mul]
    rw [this]
    exact add_mem hΛ (Submodule.smul_mem _ _ (Submodule.subset_span hα))
  have hcont : ∀ m : ℕ, ContinuousOn (fun x => Λ x + (m : ℝ) * U.α x) U.Ω :=
    fun m => (mod.2.2.2.2.2.2.2.2 _ (h_loc_3113 m)).1
  have hPα : ∀ γ, (T γ).ideal_character_condition U.α := by
    intro γ
    obtain ⟨hch, -, h_exists_69⟩ := hA.covers.1 γ
    refine ⟨σ γ ∘ (T γ).ι, ?_, hA.associated_cartier_divisor γ⟩
    exact ((exists_bihomogeneous_coordinates.change n X U (T γ).V (T γ).J hU hch).2.2.2 X id 1 (boundary_flags_id U)).2.1 _ (hA.integral_of_derivation_valuation_bounds γ) _ _ h_exists_69
  have h_loc_7585 : ∀ (m : ℕ) γ, (T γ).ideal_character_condition (fun x => Λ x + (m : ℝ) * U.α x) := by
    intro m γ
    have := ((principal n X U Λ U.α).2.1 (T γ) (m : ℤ)).2 (hP γ) (hPα γ)
    convert this using 2 with x
  intro k r s hk hs
  obtain ⟨C, hC⟩ := radial_contraction_measure_bound exists_bihomogeneous_coordinates h.point h.common h.analytic_family_specialization_1 hU hA (hcont _) (h_loc_7585 _ ·)
    (hcont _) k r s hk hs
  refine ⟨C, fun x₀ hx₀ => ?_⟩
  have hon : ∀ γ, (T γ).FiniteLeftContinuousFiltration U := hA.covers.1
  obtain ⟨-, -, h_loc_17519⟩ := h.common n N X U (fun γ => (T γ).V) (fun γ => (T γ).J) hU fun γ => (hon γ).1
  have h_mem_1233 : U.Ω ⊆ closure {x ∈ U.Ω | ∀ γ, x ∈ (T γ).V.Ω} := h_loc_17519 X id 1 (boundary_flags_id U)
  have aev_102 : ∀ i, ContinuousOn (s i) U.Ω := fun i => (exists_bihomogeneous_coordinates.analytic_family_specialization_1 n X U hU.1).2.2.2.2.2.1 _ (hs i).1
  have h_cont_131 : ContinuousOn U.α U.Ω := (mod.2.2.2.2.2.2.2.2 _ (Submodule.subset_span hα)).1
  have hsq : ContinuousOn (sq_le_sum_norm_pow_sq s) U.Ω := by
    show ContinuousOn (fun x => ∑ i, ‖s i x‖ ^ 2) U.Ω
    exact continuousOn_finsetSum _ fun i _ => ((aev_102 i).norm.pow 2)
  have hG : ContinuousOn (fun x => sq_le_sum_norm_pow_sq s x ^ (k : ℝ)⁻¹ * Real.exp (((c * (n + 2) : ℕ) : ℝ) * U.α x)) U.Ω :=
    (hsq.rpow_const fun _ _ => Or.inr (by positivity)).mul (continuousOn_const.mul h_cont_131).rexp
  exact h.limit n X U _ _ _ C hU.1 (h_loc_3113 _) hG (fun x hx => hx.1) (fun x hx => hC x hx.1 hx.2) x₀
    ⟨hx₀, h_mem_1233 hx₀⟩

end w_arith.PolynomialLinearAlgebra_1.Cone
