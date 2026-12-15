import Mathlib
import P.AdjointRelationOfLocalCoordinates_M22227

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.GL.PolynomialReduction_5

noncomputable section

open Filter Topology AnalyticFieldExtensions_1.F AnalyticFieldExtensions_1.GL

theorem imaginary_part_rational_sum {ι : Type} [Fintype ι] (q : ι → ℚ) (w : ι → ℂ) :
    (∑ j, ((q j : ℚ) : ℂ) * w j).im = ∑ j, ((q j : ℚ) : ℝ) * (w j).im := by
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_im]

theorem multiplier_le_cubic {t η : ℝ} (ht : 1 ≤ t) (hη : 0 < η) : Real.log t ^ 2 ≤ 4 / η ^ 2 * t ^ η := by
  have exc_101 : 0 ≤ t := by linarith
  have h0 : 0 ≤ Real.log t := Real.log_nonneg ht
  have h1 := Real.log_le_rpow_div exc_101 (half_pos hη)
  calc Real.log t ^ 2 ≤ (t ^ (η / 2) / (η / 2)) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 4 / η ^ 2 * (t ^ (η / 2)) ^ 2 := by field_simp; ring
    _ = 4 / η ^ 2 * t ^ η := by
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul exc_101]
        congr 1
        push_cast
        ring

theorem eval_bind_eq_eval_comp {σ τ : Type} (a : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (φ : MvPolynomial σ ℂ) :
    MvPolynomial.eval a (MvPolynomial.bind₁ f φ) =
      MvPolynomial.eval (fun i => MvPolynomial.eval a (f i)) φ :=
  MvPolynomial.eval₂Hom_bind₁ _ _ _ _

theorem total_degree_bind_linear_le_2 {σ τ : Type} (f : σ → MvPolynomial τ ℂ)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (φ : MvPolynomial σ ℂ) :
    (MvPolynomial.bind₁ f φ).totalDegree ≤ φ.totalDegree := by
  conv_lhs => rw [φ.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  refine Finset.sup_le fun d hd => ?_
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hd)
  rw [Finsupp.sum]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  calc d i * (f i).totalDegree ≤ d i * 1 := Nat.mul_le_mul_left _ (hf i)
    _ = d i := mul_one _

theorem vars_linear_factor_subset {E : Type} [DecidableEq E] (e : E) (c r : ℂ) :
    ((MvPolynomial.X e - MvPolynomial.C c) * MvPolynomial.C r : MvPolynomial E ℂ).vars ⊆ {e} := by
  intro v wed_100
  have h1 := MvPolynomial.vars_mul _ _ wed_100
  rw [Finset.mem_union, MvPolynomial.vars_C] at h1
  rcases h1 with h1 | h1
  · have h2 := MvPolynomial.vars_sub_subset _ h1
    rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty] at h2
    exact h2
  · simp at h1

theorem total_degree_linear_factor_le_one {E : Type} (e : E) (c r : ℂ) :
    ((MvPolynomial.X e - MvPolynomial.C c) * MvPolynomial.C r : MvPolynomial E ℂ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, add_zero]
  exact (MvPolynomial.totalDegree_sub _ _).trans
    (by simp [MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_C])

section frame

variable {D : ModularDivisibilityData} {T : ℕ → ℝ} {N : ℕ → Fin D.n → ℕ} {S : UltrafilterSpecialization D.n 0} {g : projective_image_data D.n}
  {Λ : Submodule ℚ (Fin D.n → ℚ)} {Pm : complex_function_condition_2 D.n → ℕ → MvPolynomial (complex_function_condition_2 D.n) ℂ} {DifferentialGeneratingSystem : EmbeddingParameters D}

theorem mem_pull_iff {S' : UltrafilterSpecialization DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ} {m : ℕ} {x : X D.n 0} :
    x ∈ DifferentialGeneratingSystem.pull S S' m ↔ x ∈ S m ∧ DifferentialGeneratingSystem.emb m x ∈ S' m := by
  unfold EmbeddingParameters.pull
  exact Finset.mem_filter

theorem mem_initial_specialization_iff {m : ℕ} {y : X DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ} : y ∈ DifferentialGeneratingSystem.induced_specialization S m ↔ ∃ x ∈ S m, DifferentialGeneratingSystem.emb m x = y := by
  unfold EmbeddingParameters.induced_specialization
  exact Finset.mem_image

theorem card_induced_specialization (hF : DifferentialGeneratingSystem.Spec T N S g Λ Pm) (m : ℕ) : (DifferentialGeneratingSystem.induced_specialization S m).card = (S m).card := by
  classical
  unfold EmbeddingParameters.induced_specialization
  convert Finset.card_image_of_injOn (hF.inj m)

theorem card_le_card_pull {S' : UltrafilterSpecialization DifferentialGeneratingSystem.GeometricallyPrimeLinearPresentation DifferentialGeneratingSystem.ℓ} (hS' : presentation_transform_compatible S' (DifferentialGeneratingSystem.induced_specialization S)) (m : ℕ) :
    (S' m).card ≤ (DifferentialGeneratingSystem.pull S S' m).card := by
  classical
  calc (S' m).card ≤ ((DifferentialGeneratingSystem.pull S S' m).image (DifferentialGeneratingSystem.emb m)).card := by
        apply Finset.card_le_card
        intro y hy
        obtain ⟨x, hx, rfl⟩ := mem_initial_specialization_iff.mp (hS' m hy)
        exact Finset.mem_image_of_mem _ (mem_pull_iff.mpr ⟨hx, hy⟩)
    _ ≤ _ := Finset.card_image_le

theorem embedding_coordinate_affine_identity (hF : DifferentialGeneratingSystem.Spec T N S g Λ Pm) {m : ℕ} {x : X D.n 0} (hx : x ∈ S m) (e : complex_function_condition_2 D.n) :
    matrix_complex_factor (g m x) e = (DifferentialGeneratingSystem.symmetric_shear_conjugation m e : ℂ) + ((T m : ℝ) : ℂ) * (DifferentialGeneratingSystem.emb m x).1 (DifferentialGeneratingSystem.eg e) := by
  unfold matrix_complex_factor
  rw [← hF.embedding_eval_eq m x hx]
  exact hF.coordinate_eq_affine m _ e

theorem embedding_second_coordinate_eq_sum (hF : DifferentialGeneratingSystem.Spec T N S g Λ Pm) {m : ℕ} {x : X D.n 0} (hx : x ∈ S m) (i : Fin DifferentialGeneratingSystem.ℓ) :
    (DifferentialGeneratingSystem.emb m x).2 i = ∑ j, ((DifferentialGeneratingSystem.ThetaOrbitSeparation i j : ℚ) : ℂ) * x.1 j := by
  rw [hF.coeff_derivative_recurrence m (DifferentialGeneratingSystem.emb m x), hF.zeta_emb_eq_fst m x hx]

theorem eventually_imaginary_sum_concentration {n : ℕ} {T : ℕ → ℝ} {S : UltrafilterSpecialization n 0} {μ : Fin n → ℚ} :
    μ ∈ Loc T S ↔ ∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ᶠ m in IrreducibleChartCriterion, ∃ c : ℝ, ∀ x ∈ S m,
      |∑ j, (μ j : ℝ) * (x.1 j).im - c| ≤ C * T m ^ η := Iff.rfl

end frame

theorem analytic_family_polynomial_condition : AnalyticFieldExtensions_1.GL.pullback_special_linear_condition := by
  intro D T N S g Λ Pm DifferentialGeneratingSystem hT hF
  refine ⟨fun hB => ?_, fun k h_loc_19206 => ?_, fun S' hS' hB' =>
    ⟨fun m x hx => (mem_pull_iff.mp hx).1, ?_⟩⟩
  · obtain ⟨η, hη, h⟩ := hB
    refine ⟨η, hη, h.mono fun m hm => ?_⟩
    rw [card_induced_specialization hF m]
    exact hm
  · refine Filter.Eventually.of_forall fun m y hy => ?_
    obtain ⟨x, hx, rfl⟩ := mem_initial_specialization_iff.mp hy
    intro i
    refine ⟨g m x (h_loc_19206 i).1 (h_loc_19206 i).2.1 (h_loc_19206 i).2.2 - DifferentialGeneratingSystem.symmetric_shear_conjugation m (h_loc_19206 i), ?_⟩
    have h1 := embedding_coordinate_affine_identity hF hx (h_loc_19206 i)
    have h2 : matrix_complex_factor (g m x) (h_loc_19206 i) = ((g m x (h_loc_19206 i).1 (h_loc_19206 i).2.1 (h_loc_19206 i).2.2 : ℤ) : ℂ) := rfl
    rw [h2] at h1
    simp only [Function.comp_apply]
    push_cast
    linear_combination -h1
  · obtain ⟨η, hη, h⟩ := hB'
    refine ⟨η, hη, h.mono fun m hm => hm.trans ?_⟩
    exact_mod_cast card_le_card_pull hS' m

theorem analytic_family_degree_bound : AnalyticFieldExtensions_1.GL.analytic_polynomial_vanishing := by
  intro D T N S g Λ Pm DifferentialGeneratingSystem hT hF S' hS' hW
  obtain ⟨κ, hκ, hw⟩ := hW
  refine ⟨∑ i, κ i • DifferentialGeneratingSystem.ThetaOrbitSeparation i, hF.rational_sum_not_mem_lattice κ hκ, ?_⟩
  rw [eventually_imaginary_sum_concentration]
  intro η hη
  refine ⟨4 / η ^ 2, ?_⟩
  filter_upwards [hw] with m hm
  obtain ⟨c, hc⟩ := hm
  refine ⟨c, fun x hx => ?_⟩
  obtain ⟨hxS, h_loc_1283⟩ := mem_pull_iff.mp hx
  have e1 : (∑ i, ((κ i : ℚ) : ℂ) * (DifferentialGeneratingSystem.emb m x).2 i) =
      ∑ j, (((∑ i, κ i • DifferentialGeneratingSystem.ThetaOrbitSeparation i) j : ℚ) : ℂ) * x.1 j := by
    simp only [embedding_second_coordinate_eq_sum hF hxS, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h3 := hc _ h_loc_1283
  rw [e1, imaginary_part_rational_sum] at h3
  exact h3.trans (multiplier_le_cubic (hT.2 m) hη)

theorem analytic_family_polynomial_condition_2 : AnalyticFieldExtensions_1.GL.affine_relation_analytic_regularity_condition := by
  intro D T N S g Λ Pm DifferentialGeneratingSystem hT hF level_ne_one hl S' hS' h_arg_13126
  set i0 : Fin DifferentialGeneratingSystem.ℓ := ⟨0, hl⟩ with mul_vec_mem_kernel
  have eva_108 : (Pi.single i0 (1 : ℚ) : Fin DifferentialGeneratingSystem.ℓ → ℚ) ≠ 0 := fun h => by
    simpa using congrFun h i0
  have hs : (∑ i, (Pi.single i0 (1 : ℚ) : Fin DifferentialGeneratingSystem.ℓ → ℚ) i • DifferentialGeneratingSystem.ThetaOrbitSeparation i) = DifferentialGeneratingSystem.ThetaOrbitSeparation i0 := by
    simp [Pi.single_apply]
  have wed_100 := hF.rational_sum_not_mem_lattice _ eva_108
  rw [hs] at wed_100
  refine ⟨DifferentialGeneratingSystem.ThetaOrbitSeparation i0, wed_100, ?_⟩
  obtain ⟨C0, analytic_geometry⟩ := hF.h_bound level_ne_one
  rw [eventually_imaginary_sum_concentration]
  intro η hη
  refine ⟨2, ?_⟩
  filter_upwards [analytic_geometry, hF.eventually_constant_on, h_arg_13126 C0] with m hb hc nonvanishing_on_closed_ball_of_frequently
  obtain ⟨t0, exc_101⟩ := nonvanishing_on_closed_ball_of_frequently
  rcases (S' m).eq_empty_or_nonempty with he | ⟨h_loc_8510, h_loc_24277⟩
  · refine ⟨0, fun x hx => ?_⟩
    simp [mem_pull_iff, he] at hx
  refine ⟨(h_loc_8510.2 i0).im, fun x hx => ?_⟩
  obtain ⟨hxS, hy⟩ := mem_pull_iff.mp hx
  have e0 : ∑ j, ((DifferentialGeneratingSystem.ThetaOrbitSeparation i0 j : ℚ) : ℝ) * (x.1 j).im = ((DifferentialGeneratingSystem.emb m x).2 i0).im := by
    rw [embedding_second_coordinate_eq_sum hF hxS, imaginary_part_rational_sum]
  rw [e0]
  have hh : DifferentialGeneratingSystem.h m (DifferentialGeneratingSystem.emb m x) = DifferentialGeneratingSystem.h m h_loc_8510 := hc _ (hS' m hy) _ (hS' m h_loc_24277)
  have hb' := hb (DifferentialGeneratingSystem.emb m x) h_loc_8510
  rw [hh, sub_self, norm_zero, add_zero] at hb'
  have mem_base_of_mem_dvr_localizations := exc_101 _ hy
  have height_pair_one := exc_101 _ h_loc_24277
  have pol_110 : 1 ≤ T m := hT.2 m
  have h_loc_18580 : 0 < T m := by linarith
  have hd : ‖(DifferentialGeneratingSystem.emb m x).1 - h_loc_8510.1‖ ≤ 2 * T m ^ (-C0) := by
    calc ‖(DifferentialGeneratingSystem.emb m x).1 - h_loc_8510.1‖ = ‖((DifferentialGeneratingSystem.emb m x).1 - t0) - (h_loc_8510.1 - t0)‖ := by
          rw [sub_sub_sub_cancel_right]
      _ ≤ ‖(DifferentialGeneratingSystem.emb m x).1 - t0‖ + ‖h_loc_8510.1 - t0‖ := norm_sub_le _ _
      _ ≤ 2 * T m ^ (-C0) := by linarith
  have height_bound_prod : T m ^ C0 * (2 * T m ^ (-C0)) = 2 := by
    rw [mul_left_comm, ← Real.rpow_add h_loc_18580, add_neg_cancel, Real.rpow_zero, mul_one]
  have hE : ‖(DifferentialGeneratingSystem.emb m x).2 - h_loc_8510.2‖ ≤ 2 :=
    hb'.trans ((mul_le_mul_of_nonneg_left hd (Real.rpow_pos_of_pos h_loc_18580 C0).le).trans height_bound_prod.le)
  have hi : |((DifferentialGeneratingSystem.emb m x).2 i0).im - (h_loc_8510.2 i0).im| ≤ 2 := by
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm ((DifferentialGeneratingSystem.emb m x).2 - h_loc_8510.2) i0).trans hE)
  have h1 := Real.one_le_rpow pol_110 hη.le
  linarith

theorem analytic_family_coordinate_condition : AnalyticFieldExtensions_1.GL.analytic_exponent_condition := by
  intro D T N S g Λ Pm DifferentialGeneratingSystem hT hF k h_loc_19206 blo_104 S' hS' hrel
  obtain ⟨Dg, hG⟩ := hrel
  refine ⟨Dg, ?_⟩
  filter_upwards [hG] with m hm
  obtain ⟨G, hne_106, h_loc_19712, h_loc_3456⟩ := hm
  have hTm : ((T m : ℝ) : ℂ) ≠ 0 := by
    have h1 := hT.2 m
    exact_mod_cast (by linarith : T m ≠ 0)
  let σ : Fin k → MvPolynomial (complex_function_condition_2 D.n) ℂ := fun i =>
    (MvPolynomial.X (h_loc_19206 i) - MvPolynomial.C ((DifferentialGeneratingSystem.symmetric_shear_conjugation m (h_loc_19206 i) : ℤ) : ℂ)) *
      MvPolynomial.C (((T m : ℝ) : ℂ)⁻¹)
  have hσ : ∀ (a : complex_function_condition_2 D.n → ℂ) (i : Fin k),
      MvPolynomial.eval a (σ i) = (a (h_loc_19206 i) - ((DifferentialGeneratingSystem.symmetric_shear_conjugation m (h_loc_19206 i) : ℤ) : ℂ)) * ((T m : ℝ) : ℂ)⁻¹ := by
    intro a i
    simp only [σ, map_mul, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
  have hcan : ∀ (u y : ℂ), (u + ((T m : ℝ) : ℂ) * y - u) * ((T m : ℝ) : ℂ)⁻¹ = y := by
    intro u y
    rw [add_sub_cancel_left, mul_comm, ← mul_assoc, inv_mul_cancel₀ hTm, one_mul]
  refine ⟨MvPolynomial.bind₁ σ G, ?_, ?_, ?_, ?_⟩
  · intro h0
    apply hne_106
    apply MvPolynomial.funext
    intro b
    have h1 := congrArg (MvPolynomial.eval (Function.extend h_loc_19206
      (fun i => ((DifferentialGeneratingSystem.symmetric_shear_conjugation m (h_loc_19206 i) : ℤ) : ℂ) + ((T m : ℝ) : ℂ) * b i) 0)) h0
    rw [eval_bind_eq_eval_comp, map_zero] at h1
    rw [map_zero, ← h1]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, blo_104.extend_apply, hcan]
  · intro v wed_100
    have h1 := MvPolynomial.vars_bind₁ σ G wed_100
    rw [Finset.mem_biUnion] at h1
    obtain ⟨i, -, hi⟩ := h1
    have h2 := vars_linear_factor_subset (h_loc_19206 i) _ _ hi
    rw [Finset.mem_singleton] at h2
    rw [h2]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · exact (total_degree_bind_linear_le_2 σ (fun i => total_degree_linear_factor_le_one _ _ _) G).trans h_loc_19712
  · intro x hx
    obtain ⟨hxS, h_loc_1283⟩ := mem_pull_iff.mp hx
    rw [eval_bind_eq_eval_comp, ← h_loc_3456 _ h_loc_1283]
    refine congrArg (fun a => MvPolynomial.eval a G) (funext fun i => ?_)
    rw [hσ, embedding_coordinate_affine_identity hF hxS, hcan]

end

end AnalyticFieldExtensions_1.GL.PolynomialReduction_5
