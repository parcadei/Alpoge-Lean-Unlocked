import P.MemLocalRingOfMemChart_M79517
import P.GradientVarSubOne_M53121

noncomputable section

open MvPolynomial TensorProduct w_arith.V.SchemeSetting_1 w_arith.Hyperbolic_1.PrimeFieldPolynomial

namespace w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K]

theorem exists_projective_equations_over_base {n : ℕ} (Y : ProjectiveImageCriterion k K) (hK : HasTrdeg_1 k K n)
    (hsmooth : ∀ b, Algebra.Smooth k (Y.exists_chart_for_parameter_fiber b)) :
    ∃ (C : Cone (Y.M + 1) n) (G : Fin C.count → MvPolynomial (Fin (Y.M + 1)) k),
      (∀ j, C.eqn j = map (algebraMap k ℂ) (G j)) ∧
      (∀ j, ∃ e, (G j).IsHomogeneous e ∧ aeval Y.x (G j) = 0) ∧ coordinate_locus_condition (k := k) Y.x C.homogeneous_system_of_integral_extension := by
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨r, G, h_loc_24264, h_arg_7002⟩ := exists_finite_ideal_generators (k := k) Y.x
  choose e he using fun j => (h_loc_24264 j).1
  let π : ∀ b, MvPolynomial (Fin (Y.M + 1)) k →ₐ[k] Y.exists_chart_for_parameter_fiber b := fun b =>
    aeval fun i => ⟨Y.x i / Y.x b, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have h_loc_7243 : ∀ b p, ((π b p : Y.exists_chart_for_parameter_fiber b) : K) = aeval (fun i => Y.x i / Y.x b) p := by
    intro b p
    change (Y.exists_chart_for_parameter_fiber b).val (π b p) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have hπ : ∀ b, Function.Surjective (π b) := by
    rintro b ⟨a, ha⟩
    have ha' : a ∈ (aeval (R := k) fun i => Y.x i / Y.x b).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact ha
    obtain ⟨p, hp⟩ := ha'
    exact ⟨p, Subtype.ext ((h_loc_7243 b p).trans hp)⟩
  let g : ∀ b, Option (Fin r) → MvPolynomial (Fin (Y.M + 1)) k := fun b o => o.elim (X b - 1) G
  have exists_det_difference_representation : ∀ b, Ideal.span (Set.range (g b)) = RingHom.ker (π b) := by
    intro b
    have h1 : RingHom.ker (π b) = RingHom.ker (aeval (R := k) fun i => Y.x i / Y.x b) := by
      ext p
      simp only [RingHom.mem_ker, ← h_loc_7243]
      exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
    rw [h1, ker_aeval_normalized _ _ (Y.x_ne b), Option.range_eq, Ideal.span_insert, Ideal.span_insert,
      ← h_arg_7002]
    rfl
  have hN : n + 1 ≤ Y.M + 1 := by
    have hlo_136 := ideal_generators_of_surjective (F := K) (π 0) (hπ 0) (g 0) (exists_det_difference_representation 0)
    rw [finrank_chart_differentials Y hK 0] at hlo_136
    have eva_108 : Submodule.span K (Set.range fun j =>
        polynomial_map_coordinates ((IsScalarTower.toAlgHom k (Y.exists_chart_for_parameter_fiber 0) K).comp (π 0)) (g 0 j)) ≠ ⊥ := by
      intro h0
      have := (Submodule.span_eq_bot.mp h0) _ ⟨none, rfl⟩
      simp [g, gradient_var_sub_one] at this
    have hpos := Nat.pos_of_ne_zero fun h0 => eva_108 (Submodule.finrank_eq_zero.mp h0)
    omega
  refine ⟨{ count := r
            order_2 := Y.M + 1 - (n + 1)
            eqn := fun j => map (algebraMap k ℂ) (G j)
            dim := by omega
            homogeneous := fun j => ⟨e j, (he j).map _⟩
            smooth := ?_ }, G, fun _ => rfl, fun j => ⟨e j, he j, (h_loc_24264 j).2⟩, ?_⟩
  · intro y hy0 hy
    have h_loc_24887 : ∀ j, aeval y (G j) = 0 := fun j => by
      simpa [MvPolynomial.eval_map, aeval_def] using hy j
    obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := Function.ne_iff.mp hy0
    set z : Fin (Y.M + 1) → ℂ := (y b)⁻¹ • y with hz
    have hzb : z b = 1 := by simp [z, hb]
    have h_loc_9730 : ∀ j, aeval z (G j) = 0 := fun j => by
      rw [hz, aeval_smul_of_is_homogeneous (he j), h_loc_24887 j, mul_zero]
    have hle : RingHom.ker (π b) ≤ RingHom.ker (aeval (R := k) z) := by
      rw [← exists_det_difference_representation b, Ideal.span_le]
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => simp [g, hzb]
      | some j => exact h_loc_9730 j
    let χ : Y.exists_chart_for_parameter_fiber b →ₐ[k] ℂ := (Ideal.Quotient.liftₐ _ (aeval z) hle).comp
      (Ideal.quotientKerAlgEquivOfSurjective (hπ b)).symm.toAlgHom
    have hχ : ∀ p, χ (π b p) = aeval z p := by
      intro p
      have : (Ideal.quotientKerAlgEquivOfSurjective (hπ b)).symm (π b p) =
          Ideal.Quotient.mk _ p := by
        rw [AlgEquiv.symm_apply_eq]
        rfl
      change Ideal.Quotient.liftₐ _ (aeval z) hle
        ((Ideal.quotientKerAlgEquivOfSurjective (hπ b)).symm (π b p)) = _
      rw [this]
      rfl
    let : Algebra (Y.exists_chart_for_parameter_fiber b) ℂ := χ.toRingHom.toAlgebra
    have : IsScalarTower k (Y.exists_chart_for_parameter_fiber b) ℂ :=
      IsScalarTower.of_algebraMap_eq fun a => (χ.commutes a).symm
    have hφ : (IsScalarTower.toAlgHom k (Y.exists_chart_for_parameter_fiber b) ℂ).comp (π b) = aeval z := by
      ext i
      exact hχ (X i)
    have hlo_136 := ideal_generators_of_surjective (F := ℂ) (π b) (hπ b) (g b) (exists_det_difference_representation b)
    rw [differential_rank_bound (L := K) (finrank_chart_differentials Y hK b), hφ] at hlo_136
    set w : Fin r → Fin (Y.M + 1) → ℂ := fun j => polynomial_map_coordinates (aeval z) (G j) with hw
    have h_loc_21209 : (Set.range fun o => polynomial_map_coordinates (aeval z) (g b o)) =
        insert (Pi.single b 1) (Set.range w) := by
      rw [Option.range_eq]
      simp only [g, Option.elim, gradient_var_sub_one]
      rfl
    have hW : Module.finrank ℂ (Submodule.span ℂ (Set.range w)) = Y.M + 1 - (n + 1) := by
      have := finrank_span_insert_of_orthogonal z (Pi.single b 1) w
        (by simp [Pi.single_apply, hzb])
        (fun j => homogeneous_gradient_dot_eq_zero (he j) (h_loc_9730 j))
      rw [← h_loc_21209] at this
      omega
    obtain ⟨μ, h_arg_6498, h_arg_8082⟩ := exists_independent_spanning_subfamily_2 w hW
    obtain ⟨h, log_height_linear_family, hh⟩ := formally_smooth_presentation (F := ℂ) (π b) (hπ b) (g b) (exists_det_difference_representation b)
      (Option.map μ) (by
        rw [hφ]
        intro o
        cases o with
        | none => exact Submodule.subset_span ⟨none, rfl⟩
        | some j =>
          have hj : w j ∈ Submodule.span ℂ (Set.range (w ∘ μ)) :=
            h_arg_8082 ▸ Submodule.subset_span ⟨j, rfl⟩
          refine Submodule.span_mono ?_ hj
          rintro _ ⟨a, rfl⟩
          exact ⟨some a, rfl⟩)
    have h_loc_1622 : aeval z h ≠ 0 := by
      rw [← hφ, AlgHom.comp_apply]
      exact log_height_linear_family
    have hmem : ∀ j, h * G j ∈ Ideal.span (insert (X b - 1) (Set.range (G ∘ μ))) := by
      intro j
      have hj := hh (some j)
      rw [Option.range_eq] at hj
      exact hj
    have hH : ∀ j, ∃ H, aeval y H ≠ 0 ∧ H * G j ∈ Ideal.span (Set.range (G ∘ μ)) := fun j =>
      homogeneous_vanishing_on_chart (f := G ∘ μ) (fun a => ⟨e (μ a), he (μ a)⟩) ⟨e j, he j⟩ hb h_loc_1622
        (hmem j)
    choose H h_mem_1209 h_mem_1459 using hH
    refine ⟨μ, ?_, map (algebraMap k ℂ) (∏ j, H j), ?_, ?_⟩
    · have hgr : ∀ j, prime_factors_at_chart (map (algebraMap k ℂ) (G j)) y = (y b) ^ (e j - 1) • w j := by
        intro j
        rw [hw, ← homogeneous_gradient_rescale (he j) hb]
        funext i
        simp [prime_factors_at_chart, pderiv_map, MvPolynomial.eval_map, aeval_def]
      convert h_arg_6498.units_smul fun a => Units.mk0 ((y b) ^ (e (μ a) - 1)) (pow_ne_zero _ hb) using 1
      funext a
      simp [hgr, Units.smul_def]
    · rw [MvPolynomial.eval_map, ← aeval_def, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => h_mem_1209 j
    · intro j
      have h1 : (∏ i, H i) * G j ∈ Ideal.span (Set.range (G ∘ μ)) := by
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem H (Finset.mem_univ j)
        rw [hc, mul_comm (H j) c, mul_assoc]
        exact Ideal.mul_mem_left _ _ (h_mem_1459 j)
      have h2 := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap k ℂ)) h1
      rw [Ideal.map_span, ← Set.range_comp, map_mul] at h2
      exact h2
  · intro y
    constructor
    · rintro ⟨hy0, hy⟩
      refine ⟨hy0, fun G' d hG' hx => ?_⟩
      have h_loc_24887 : ∀ j, aeval y (G j) = 0 := fun j => by
        simpa [MvPolynomial.eval_map, aeval_def] using hy j
      have hmem : G' ∈ Ideal.span (Set.range G) := h_arg_7002 ▸ Ideal.subset_span ⟨⟨d, hG'⟩, hx⟩
      have hle : Ideal.span (Set.range G) ≤ RingHom.ker (aeval (R := k) y) := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact h_loc_24887 j
      exact hle hmem
    · rintro ⟨hy0, hy⟩
      refine ⟨hy0, fun j => ?_⟩
      have := hy (G j) (e j) (he j) (h_loc_24264 j).2
      simpa [MvPolynomial.eval_map, aeval_def] using this

end w_arith.Hyperbolic_1.Log_1.PolynomialValuations_3
