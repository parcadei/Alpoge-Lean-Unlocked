import Mathlib
import P.TrdegOfIndependentCoordinatePolynomial_M92900
import P.AnalyticCriterionOfFieldTower_M84265
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelGeometry.holds_for_admissible_forms
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem has_polynomial_relation_on.congr {E d : Type} {D : Set E} {a : E → d → ℂ} {φ ψ : E → ℂ} (h : has_polynomial_relation_on D a φ)
    (hD : ∀ w ∈ D, φ w = ψ w) : has_polynomial_relation_on D a ψ := h.imp fun _ hP => ⟨hP.1, fun w hw => hD w hw ▸ hP.2 w hw⟩

theorem has_polynomial_relation_on.exists_bounded_stabilizer_lift {E d : Type} {D D' : Set E} {a : E → d → ℂ} {φ : E → ℂ} (h : has_polynomial_relation_on D a φ) (hD : D' ⊆ D) :
    has_polynomial_relation_on D' a φ := h.imp fun _ hP => ⟨hP.1, fun w hw => hP.2 w (hD hw)⟩

theorem analytic_linear_independence_3 : analytic_span_condition := by
  intro a2 _ n0 analytic_independence_3 analytic_independence number_field_polynomial_data_2 core_condition_22 g M 𝒯 hL c₀ T hT U ⟨hΓ, h_mem_2487, hx⟩ f
  obtain ⟨𝓗, hH, co_mul_vec_eq_map_of_real_mul_vec, has_deriv_at_radial_eval⟩ := analytic_independence g
  have h_loc_3150 : ∀ c, (fun v => number_field_evaluation_estimate M (sym v) c) ∈ 𝓗 := fun c => (hH _).2 (analytic_independence_3 g _).1
  set θ : invariant_forms_submodule g → ℂ := fun v => number_field_evaluation_estimate M (sym v) c₀ with hθ
  have hmem : ∀ v, v ∈ U.Ω ↔ v ∈ weight_submonoid g ∧ θ v ≠ 0 ∧ exists_bounded_eliminant_of_invariant_family M T (sym v) ≠ 0 := fun v => by rw [h_mem_2487]; rfl
  have hlo_148 : ∀ k, θ ^ k ∈ 𝓗 := fun k => 𝓗.pow_mem (h_loc_3150 c₀) k
  let 𝓜 : Subalgebra ℂ (invariant_forms_submodule g → ℂ) :=
    { carrier := {φ | ∃ (k : ℕ) (F : invariant_forms_submodule g → ℂ), F ∈ 𝓗 ∧ ∀ v ∈ U.Ω, φ v * θ v ^ k = F v}
      mul_mem' := by
        rintro φ ψ ⟨k, F, hF, h⟩ ⟨k', F', hF', h'⟩
        refine ⟨k + k', F * F', 𝓗.mul_mem hF hF', fun v wed_100 => ?_⟩
        simp only [Pi.mul_apply, ← h v wed_100, ← h' v wed_100]
        ring
      add_mem' := by
        rintro φ ψ ⟨k, F, hF, h⟩ ⟨k', F', hF', h'⟩
        refine ⟨k + k', F * θ ^ k' + F' * θ ^ k, 𝓗.add_mem (𝓗.mul_mem hF (hlo_148 _)) (𝓗.mul_mem hF' (hlo_148 _)),
          fun v wed_100 => ?_⟩
        simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, ← h v wed_100, ← h' v wed_100]
        ring
      algebraMap_mem' := fun c => ⟨0, _, 𝓗.algebraMap_mem c, fun v _ => by simp⟩ }
  have h_mem_1900 : ∀ F ∈ 𝓗, ∀ v ∈ U.Ω, AnalyticAt ℂ F v := fun F hF v wed_100 => ((hH F).1 hF).1 v ((hmem v).1 wed_100).1
  have han : ∀ φ ∈ 𝓜, AnalyticOnNhd ℂ φ U.Ω := by
    rintro φ ⟨k, F, hF, h⟩ v wed_100
    refine ((h_mem_1900 F hF v wed_100).div (h_mem_1900 _ (hlo_148 k) v wed_100) (pow_ne_zero k ((hmem v).1 wed_100).2.1)).congr ?_
    filter_upwards [U.isOpen.mem_nhds wed_100] with y hy
    rw [Pi.div_apply, ← h y hy, Pi.pow_apply, mul_div_cancel_right₀ _ (pow_ne_zero k ((hmem y).1 hy).2.1)]
  have hx' : (fun v p => U.x v (some (f p))) = fun v p => tangent_minor_cross_identity M c₀ (sym v) (f p) := by rw [hx]; rfl
  have h4 : ∀ b u, InvariantPeriodFunction M b u → has_polynomial_relation_on U.Ω (fun v p => U.x v (some (f p))) fun v => u (sym v) / θ v ^ b :=
    fun b u hu => hx' ▸ (number_field_polynomial_data_2 g M 𝒯 hL b u c₀ f hu).exists_bounded_stabilizer_lift fun v wed_100 => ⟨((hmem v).1 wed_100).1, ((hmem v).1 wed_100).2.1⟩
  obtain ⟨-, -, h_loc_16034, hiv, -⟩ := n0 _ _ U.Ω fun v p => U.x v (some (f p))
  have hnone : has_polynomial_relation_on U.Ω (fun v p => U.x v (some (f p))) fun v => θ v ^ 4 ^ g / exists_bounded_eliminant_of_invariant_family M T (sym v) := by
    refine (hiv _ (h4 _ _ (core_condition_22 g M 𝒯 hL T hT 0 1 ((hH _).1 𝓗.one_mem) fun _ _ _ _ _ _ _ => by simp))
      fun v wed_100 => ?_).congr fun v _ => by simp
    simpa using ⟨((hmem v).1 wed_100).2.2, ((hmem v).1 wed_100).2.1⟩
  refine ⟨𝓜, ⟨han, ?_, fun p => ⟨⟨0, _, co_mul_vec_eq_map_of_real_mul_vec p, fun v _ => by simp⟩, 1, _, h_loc_3150 (f p), fun v wed_100 => ?_⟩, ?_, ?_⟩,
    fun F hF => ⟨0, F, (hH F).2 hF, fun v _ => by simp⟩, 1, 1, 𝓗.one_mem, fun v wed_100 => ?_⟩
  · intro φ hφ z
    obtain ⟨k, F, hF, h⟩ := id hφ
    refine ⟨k + k, _, 𝓗.sub_mem (𝓗.mul_mem (has_deriv_at_radial_eval F hF z) (hlo_148 k)) (𝓗.mul_mem hF (has_deriv_at_radial_eval _ (hlo_148 k) z)), fun v wed_100 => ?_⟩
    have h1 : F =ᶠ[𝓝 v] φ * θ ^ k := Filter.mem_of_superset (U.isOpen.mem_nhds wed_100) fun y hy => (h y hy).symm
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [h1.fderiv_eq, fderiv_mul (han φ hφ v wed_100).differentiableAt (h_mem_1900 _ (hlo_148 k) v wed_100).differentiableAt, ← h v wed_100]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.pow_apply]
    ring
  · rw [hx, pow_one]
    exact div_mul_cancel₀ _ ((hmem v).1 wed_100).2.1
  · rintro φ ⟨k, F, hF, h⟩ hinv
    have h5 := core_condition_22 g M 𝒯 hL T hT (k + 1) (θ * F) ((hH _).1 (𝓗.mul_mem (h_loc_3150 c₀) hF)) fun γ hγ v wed_100 s hs hχ => by
      have h1 : θ (act_on_analytic_coordinates γ v) = s * θ v := congrFun hs c₀
      by_cases h0 : θ v = 0
      · simp [h1, h0]
      · have hv' : v ∈ U.Ω := (hmem v).2 ⟨wed_100, h0, hχ⟩
        simp only [Pi.mul_apply]
        rw [← h v hv', ← h _ (U.der_100 γ (hΓ ▸ hγ) v hv').1, hinv γ (hΓ ▸ hγ) v hv', h1]
        ring
    refine (h_loc_16034 _ _ (h4 _ _ h5) hnone).2.congr fun v wed_100 => ?_
    obtain ⟨-, h1, h2⟩ := (hmem v).1 wed_100
    simp only [comparison_sym, Pi.mul_apply, ← h v wed_100]
    field_simp
    ring
  · rintro (_ | c)
    · exact hnone.congr fun v _ => by rw [hx]; rfl
    · refine (h4 1 _ ((a2 g M 𝒯 hL).2.2.2.2.2.2.2 1 (MvPolynomial.X c) (MvPolynomial.isHomogeneous_X ℂ c))).congr
        fun v _ => ?_
      rw [hx, MvPolynomial.eval_X, pow_one]
      rfl
  · rw [pow_one]
    exact inv_mul_cancel₀ ((hmem v).1 wed_100).2.1

theorem residue_eval_aeval {d κ : Type} (F : κ → Polynomial (MvPolynomial d ℂ)) (R : MvPolynomial κ ℂ) (w : d → ℂ) (y : ℂ) :
    residue_weighted_subobject (MvPolynomial.aeval F R) w y = MvPolynomial.eval (fun k => residue_weighted_subobject (F k) w y) R := by
  unfold residue_weighted_subobject
  induction R using MvPolynomial.induction_on with
  | C a => simp [Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, hp, hq]
  | mul_X p k hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

theorem analytic_derivative_independence : analytic_index_list_of_independence := by
  intro a2 a7 full g M 𝒯 hL b u c₀ f hu
  by_cases eva_108 : ∃ v, v ∈ weight_submonoid g
  swap
  · exact ⟨1, one_ne_zero, fun v wed_100 => absurd ⟨v, wed_100.1⟩ eva_108⟩
  obtain ⟨v0, height_cons_one_le_sum⟩ := eva_108
  obtain ⟨𝔩, h_loc_12790, hws, h_le_3771⟩ := full g _ height_cons_one_le_sum
  have h_loc_3150 : ∀ c, InvariantPeriodFunction M 1 fun τ : WittCoordinateLift g => number_field_evaluation_estimate M τ c := fun c => by
    simpa using (a2 g M 𝒯 hL).2.2.2.2.2.2.2 1 (MvPolynomial.X c) (MvPolynomial.isHomogeneous_X ℂ c)
  let b' : Option (Option (right_index_finset g)) → ℕ := fun k => k.elim 1 fun k => k.elim b fun _ => 1
  let u' : Option (Option (right_index_finset g)) → WittCoordinateLift g → ℂ :=
    fun k => k.elim (fun τ => number_field_evaluation_estimate M τ c₀) fun k => k.elim u fun p τ => number_field_evaluation_estimate M τ (f p)
  obtain ⟨e⟩ : Nonempty (Fin (dyadic_quadratic_valuation_bound 𝔩 (sym v0) + 1 + 1) ↪ Option (Option (right_index_finset g))) :=
    Function.Embedding.nonempty_of_card_le (by simp only [Fintype.card_fin, Fintype.card_option]; omega)
  obtain ⟨R, hR, h_mem_816⟩ := (a7 g M 𝒯 hL 𝔩 _ h_loc_12790 _ b' u' (by
    rintro (_ | _ | p)
    exacts [h_loc_3150 _, hu, h_loc_3150 _])).2 (MvPolynomial.X ∘ e)
  rw [hws, ← MvPolynomial.rename_eq_aeval] at h_mem_816
  have hR' : MvPolynomial.rename e R * MvPolynomial.X none ≠ 0 := mul_ne_zero
    (fun h => hR (MvPolynomial.rename_injective e e.injective (by rw [h, map_zero]))) (MvPolynomial.X_ne_zero _)
  obtain ⟨y, hy⟩ : ∃ y, MvPolynomial.eval y (MvPolynomial.rename e R * MvPolynomial.X none) ≠ 0 := by
    by_contra h
    exact hR' (MvPolynomial.funext fun y => (not_not.1 (not_exists.1 h y)).trans (map_zero _).symm)
  rw [map_mul, MvPolynomial.eval_X, mul_ne_zero_iff] at hy
  obtain ⟨hy, ht⟩ := hy
  let F : Option (Option (right_index_finset g)) → Polynomial (MvPolynomial (right_index_finset g) ℂ) := fun k =>
    k.elim (Polynomial.C (MvPolynomial.C (y none))) fun k =>
      k.elim (Polynomial.C (MvPolynomial.C (y none ^ b)) * Polynomial.X) fun p =>
        Polynomial.C (MvPolynomial.C (y none) * MvPolynomial.X p)
  refine ⟨MvPolynomial.aeval F (MvPolynomial.rename e R), fun h => hy ?_, fun v wed_100 => ?_⟩
  · have := residue_eval_aeval F (MvPolynomial.rename e R) (fun p => y (some (some p)) / y none) (y (some none) / y none ^ b)
    rw [h] at this
    have h2 : (fun k => residue_weighted_subobject (F k) (fun p => y (some (some p)) / y none) (y (some none) / y none ^ b)) = y := by
      funext k
      rcases k with _ | _ | p <;> simp [F, residue_weighted_subobject] <;> field_simp
    rw [h2] at this
    rw [← this]
    simp [residue_weighted_subobject]
  · rw [residue_eval_aeval]
    have h0 := wed_100.2
    refine h_mem_816 _ ⟨y none / number_field_evaluation_estimate M (sym v) c₀, div_ne_zero ht h0, sym v, wed_100.1, ?_⟩
    rintro (_ | _ | p) <;> simp [F, residue_weighted_subobject, b', u', tangent_minor_cross_identity, div_pow] <;> field_simp

theorem analytic_extension_continuous : analytic_family_continuity_condition := by
  intro fill f2 g m _ U n P i h S Γ hP hind halg hΓ hcov ⟨p0, hp0⟩ hS z hz h0
  obtain ⟨hnorm, h_linIndep_45⟩ := f2 m n P i hP hind halg
  have hloc : ∀ wei_121, MvPolynomial.eval wei_121 h ≠ 0 → ∃ r > 0, ∃ 𝓑 : Set ((Fin n → ℂ) → m → ℂ), 𝓑.Finite ∧
      (∀ φ ∈ 𝓑, AnalyticOnNhd ℂ φ (ball wei_121 r) ∧
        ∀ w ∈ ball wei_121 r, φ w ∈ (fun p : conjugate_point_condition g (Fin n) Empty => U.x p.2.1) '' S ∧ φ w ∘ i = w) ∧
      ∀ y ∈ (fun p : conjugate_point_condition g (Fin n) Empty => U.x p.2.1) '' S, y ∘ i ∈ ball wei_121 r → ∃ φ ∈ 𝓑, φ (y ∘ i) = y := by
    intro wei_121 hw0
    obtain ⟨r, hr, 𝓑, hfin, hB, hc⟩ := hcov.loc wei_121 hw0
    refine ⟨r, hr, (fun σ w => U.x (σ w).1) '' 𝓑, hfin.image _, ?_, ?_⟩
    · rintro _ ⟨σ, hσ, rfl⟩
      obtain ⟨h1, h2⟩ := hB σ hσ
      exact ⟨fun w hw => AnalyticAt.comp (f := fun y => (σ y).1) (U.ana_103 _ (hS _ (h2 w hw)).1)
        (analyticAt_fst.comp (h1 w hw)), fun w hw => ⟨⟨_, h2 w hw, rfl⟩, (hS _ (h2 w hw)).2.2⟩⟩
    · rintro _ ⟨p, hp, rfl⟩ hy
      simp only [(hS p hp).2.2] at hy ⊢
      obtain ⟨γ, hγ, σ, hσ, h1⟩ := hc p hp hy
      refine ⟨_, ⟨σ, hσ, rfl⟩, ?_⟩
      rw [h1]
      exact (U.der_100 γ (hΓ hγ) _ (hS _ ((hB σ hσ).2 _ hy)).1).2.symm
  set A := (fun p : conjugate_point_condition g (Fin n) Empty => U.x p.2.1) '' S with hA
  have h_le_1240 : ∀ y ∈ A, y ∈ MvPolynomial.zeroLocus ℂ P := by
    rintro _ ⟨p, hp, rfl⟩
    exact (hS p hp).2.1
  have hci : Continuous fun y : m → ℂ => y ∘ i := continuous_pi fun k => continuous_apply (i k)
  refine fill m P (MvPolynomial.rename i h) n A hP (le_antisymm (fun f hf => ?_) fun f hf y hy => h_le_1240 y hy f hf)
    h_linIndep_45 (fun x hx hh => ?_) (fun x hx hh => ?_) z hz (by rwa [MvPolynomial.eval_rename])
  · by_contra hf'
    obtain ⟨R, hR, hlo_118⟩ := hnorm f hf'
    obtain ⟨r, hr, 𝓑, -, hB, hc⟩ := hloc p0.1 (hcov.mem p0 hp0).1
    obtain ⟨φ, hφ, -⟩ := hc _ ⟨p0, hp0, rfl⟩ (by simp only [(hS p0 hp0).2.2]; exact mem_ball_self hr)
    have := (AnalyticOnNhd.eval_mvPolynomial R).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ p0.1) (Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => by
        obtain ⟨h1, h2⟩ := (hB φ hφ).2 w hw
        have := hlo_118 _ (h_le_1240 _ h1) (hf _ h1)
        rwa [h2] at this)
    exact hR (MvPolynomial.funext fun w => by simpa using this (Set.mem_univ w))
  · rw [MvPolynomial.eval_rename] at hh
    obtain ⟨r, hr, 𝓑, hfin, hB, hc⟩ := hloc _ hh
    by_contra hxA
    have h1 : ∀ᶠ y in 𝓝 x, ∀ φ ∈ 𝓑, φ (y ∘ i) - y ≠ 0 := (eventually_all_finite hfin).2 fun φ hφ =>
      ((ContinuousAt.comp (f := fun y : m → ℂ => y ∘ i) ((hB φ hφ).1 _ (mem_ball_self hr)).continuousAt
        hci.continuousAt).sub continuousAt_id).eventually_ne fun h2 =>
          hxA (by
            have h3 : φ (x ∘ i) = x := sub_eq_zero.1 h2
            exact h3 ▸ ((hB φ hφ).2 _ (mem_ball_self hr)).1)
    obtain ⟨y, hy, h2, h3⟩ := ((mem_closure_iff_frequently.1 hx).and_eventually
      (h1.and (hci.continuousAt.eventually (ball_mem_nhds _ hr)))).exists
    obtain ⟨φ, hφ, h4⟩ := hc y hy h3
    exact h2 φ hφ (sub_eq_zero.2 h4)
  · rw [MvPolynomial.eval_rename] at hh
    obtain ⟨r, hr, 𝓑, -, hB, hc⟩ := hloc _ hh
    obtain ⟨φ, hφ, h1⟩ := hc x hx (mem_ball_self hr)
    have hb : ∀ w ∈ ball (0 : Fin n → ℂ) r, x ∘ i + w ∈ ball (x ∘ i) r := fun w hw => by simpa using hw
    have hd : ∀ w ∈ ball (0 : Fin n → ℂ) r, DifferentiableAt ℂ (fun w => φ (x ∘ i + w)) w := fun w hw =>
      ((hB φ hφ).1 _ (hb w hw)).differentiableAt.comp w (by fun_prop)
    refine ⟨fun w => φ (x ∘ i + w), r, hr, by simpa using h1, fun w hw => (hd w hw).differentiableWithinAt, ?_,
      fun w hw => ((hB φ hφ).2 _ (hb w hw)).1⟩
    have h2 : ∀ a k, fderiv ℂ (fun w => φ (x ∘ i + w)) 0 a (i k) = a k := fun a k => by
      have h3 := hasFDerivAt_pi'.1 (hd 0 (mem_ball_self hr)).hasFDerivAt (i k)
      have h4 : HasFDerivAt (fun w : Fin n → ℂ => φ (x ∘ i + w) (i k))
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k) 0 :=
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) k).hasFDerivAt.const_add (x (i k))).congr_of_eventuallyEq
          (Filter.mem_of_superset (ball_mem_nhds _ hr) fun w hw => congrFun ((hB φ hφ).2 _ (hb w hw)).2 k)
      exact congrArg (fun L => L a) (h3.unique h4)
    intro a a' idempotent_1
    funext k
    rw [← h2 a k, idempotent_1, h2]

end SiegelGeometry.holds_for_admissible_forms
