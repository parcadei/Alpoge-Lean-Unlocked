import P.IdealGeneratorsOfSurjective_M48769
import P.FormallySmoothPresentation_M78510
import P.FinrankChartDifferentials_M11888
import P.AevalSmulOfIsHomogeneous_M51295

namespace w_arith.Hyperbolic_1.PrimeFieldPolynomial

open MvPolynomial TensorProduct w_arith.V.SchemeSetting_1

variable {k : Type} [Field k] {N : ℕ}

theorem gradient_var_sub_one {F : Type} [CommRing F] [Algebra k F]
    (φ : MvPolynomial (Fin N) k →ₐ[k] F) (b : Fin N) :
    polynomial_map_coordinates φ (X b - 1) = Pi.single b 1 := by
  funext i
  by_cases h : i = b
  · subst h; simp [polynomial_map_coordinates, pderiv_X]
  · simp [polynomial_map_coordinates, pderiv_X, h, Ne.symm h]

theorem homogeneous_gradient_dot_eq_zero {F : Type} [CommRing F] [Algebra k F] {G : MvPolynomial (Fin N) k}
    {e : ℕ} (hG : G.IsHomogeneous e) {z : Fin N → F} (hz : aeval z G = 0) :
    ∑ i, z i * polynomial_map_coordinates (aeval z) G i = 0 := by
  have := congrArg (aeval z) hG.sum_X_mul_pderiv
  simpa [polynomial_map_coordinates, map_sum, hz] using this

theorem homogeneous_gradient_rescale {F : Type} [Field F] [Algebra k F] {G : MvPolynomial (Fin N) k}
    {e : ℕ} (hG : G.IsHomogeneous e) {y : Fin N → F} {b : Fin N} (hb : y b ≠ 0) :
    (fun i => aeval y (pderiv i G)) = (y b) ^ (e - 1) • polynomial_map_coordinates (aeval ((y b)⁻¹ • y)) G := by
  funext i
  simp only [polynomial_map_coordinates, Pi.smul_apply, smul_eq_mul]
  rw [aeval_smul_of_is_homogeneous (hG.pderiv (i := i)), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb,
    one_pow, one_mul]

theorem finrank_span_insert_of_orthogonal {F : Type} [Field F] {ι : Type} (z v : Fin N → F)
    (w : ι → Fin N → F) (wed_100 : ∑ i, z i * v i ≠ 0) (hw : ∀ j, ∑ i, z i * w j i = 0) :
    Module.finrank F (Submodule.span F (insert v (Set.range w))) =
      Module.finrank F (Submodule.span F (Set.range w)) + 1 := by
  classical
  let f : (Fin N → F) →ₗ[F] F := ∑ i, z i • LinearMap.proj i
  have hf : ∀ u, f u = ∑ i, z i * u i := fun u => by simp [f]
  have height_cons_one_le_sum : v ≠ 0 := by rintro rfl; simp at wed_100
  have h_le_18 : v ∉ Submodule.span F (Set.range w) := by
    intro hmem
    have hle : Submodule.span F (Set.range w) ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      simp [hf, hw j]
    exact wed_100 (by simpa [hf] using hle hmem)
  have hdis : Submodule.span F {v} ⊓ Submodule.span F (Set.range w) = ⊥ := by
    rw [← disjoint_iff]
    exact ((Submodule.disjoint_span_singleton' height_cons_one_le_sum).mpr h_le_18).symm
  rw [Submodule.span_insert]
  have := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F {v})
    (Submodule.span F (Set.range w))
  rw [hdis, finrank_bot, add_zero, finrank_span_singleton height_cons_one_le_sum] at this
  omega

theorem exists_independent_spanning_subfamily_2 {F V ι : Type} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (v : ι → V) {c : ℕ}
    (hc : Module.finrank F (Submodule.span F (Set.range v)) = c) :
    ∃ μ : Fin c → ι, LinearIndependent F (v ∘ μ) ∧
      Submodule.span F (Set.range (v ∘ μ)) = Submodule.span F (Set.range v) := by
  classical
  obtain ⟨s, hs, hlo_136, hli⟩ := exists_linearIndependent F (Set.range v)
  have : Fintype s := hli.setFinite.fintype
  have hcard : Fintype.card s = c := by
    rw [← hc, ← hlo_136, finrank_span_set_eq_card hli, Set.toFinset_card]
  let e : Fin c ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hpre : ∀ a : Fin c, ∃ j, v j = (e a : V) := fun a => hs (e a).2
  choose μ hμ using hpre
  have h_loc_25155 : v ∘ μ = Subtype.val ∘ e := funext hμ
  refine ⟨μ, ?_, ?_⟩
  · rw [h_loc_25155]
    exact hli.comp e e.injective
  · have hr : Set.range (v ∘ μ) = s := by
      rw [h_loc_25155, Set.range_comp, e.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hr, hlo_136]

end w_arith.Hyperbolic_1.PrimeFieldPolynomial

namespace w_arith.Hyperbolic_1

open MvPolynomial TensorProduct w_arith.V.SchemeSetting_1 PrimeFieldPolynomial

theorem bombieri_lang_conjecture_holds_3 : bombieri_lang_conjecture_1 := by
  intro k K _ _ _ _ n Y hK hsmooth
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
            smooth := ?_ }, ?_⟩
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

end w_arith.Hyperbolic_1
