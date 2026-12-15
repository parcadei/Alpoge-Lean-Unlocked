import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



namespace number_field_subextension
open MvPolynomial IntermediateField Height Filter Module

theorem adjoin_top_of_base_extension {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (M : IntermediateField K Ω)
    (S : Set M) (h : adjoin K (Subtype.val '' S) = M) : adjoin K S = ⊤ :=
  lift_injective M (by rw [lift_adjoin, IntermediateField.lift_top, h])

theorem map_eval_int_polynomial_2 {ι R S : Type} [CommRing R] [CommRing S] (P : Polynomial (MvPolynomial ι ℤ))
    (W : ι → R) (f : R →+* S) :
    (P.map (eval₂Hom (Int.castRingHom R) W)).map f =
      P.map (eval₂Hom (Int.castRingHom S) fun i => f (W i)) := by
  rw [Polynomial.map_map, comp_eval₂Hom,
    RingHom.ext_int (f.comp (Int.castRingHom R)) (Int.castRingHom S)]

theorem sum_coeff_log_height_le_bivariate_height {E : Type} [Field E] [NumberField E] (G : MvPolynomial (Fin 2) E)
    (s : Finset (Fin 2 →₀ ℕ)) : ∑ m ∈ s, logHeight₁ (G.coeff m) ≤ bivariate_height_1 G := by
  classical
  calc ∑ m ∈ s, logHeight₁ (G.coeff m) ≤ ∑ m ∈ s ∪ G.support, logHeight₁ (G.coeff m) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun _ _ _ => zero_le_logHeight₁ _)
    _ = bivariate_height_1 G := by
      unfold bivariate_height_1
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro m _ hm
      rw [notMem_support_iff.mp hm, logHeight₁_zero]

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

structure CoprimeTripleSequence (g a : A) (w : B) (n k : ℕ) : Type 1 where
  E : Type
  L : Type
  [even_coordinate_form : Field E]
  [prime_power_coordinate_2 : NumberField E]
  [fL : Field L]
  [h_arg_6447 : Algebra E L]
  t : A →+* E
  ρ : B →+* L
  z : Fin 2 → L
  G : MvPolynomial (Fin 2) E
  tr : Algebra.Transcendental E L
  gen : projective_polynomial_condition t ρ
  hw : ρ w ≠ 0
  hg : t g ≠ 0
  pl : QuadraticAlgebraPresentation n z G
  exi_138 : (k : ℝ) * (bivariate_height_1 G + finrank ℚ E) < logHeight₁ (t a)

attribute [instance] CoprimeTripleSequence.even_coordinate_form CoprimeTripleSequence.prime_power_coordinate_2 CoprimeTripleSequence.fL CoprimeTripleSequence.h_arg_6447

theorem prime_specialization_of_uniformizer (hLE : number_field_absolute_norm_condition) (hLP : bivariate_coefficient_and_eval_transfer) (h_arg_1441 : global_height_estimate_1) (h_arg_13460 : rational_exponent_condition)
    (relative_integrality_2 : chart_good_locus) (h_loc_1282 : specialized_root_height_bound) (g a : A) (u w : B) (N n : ℕ)
    (hft : Algebra.FiniteType A B) (exists_weighted_homogeneous_monic_relation : boundary_control A u w N) (h_loc_7943 : linear_forms_subspace_condition B g)
    (hb : ∀ k, Nonempty (CoprimeTripleSequence g a w n k)) : False := by
  let X : ∀ k, CoprimeTripleSequence g a w n k := fun k => Classical.choice (hb k)
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  obtain ⟨K, _, e, he⟩ := (hLE 𝒰 (fun k => (X k).E)).1
  obtain ⟨Ω, _, ℓ, hℓ⟩ := (hLE 𝒰 (fun k => (X k).L)).1
  obtain ⟨hK0, ψ, hψ⟩ := (hLE 𝒰 (fun k => (X k).L)).2 (fun k => (X k).E) K Ω e ℓ
    (fun k => algebraMap (X k).E (X k).L) he hℓ
  have : CharZero K := hK0 (fun k => inferInstance)
  let _ : Algebra K Ω := ψ.toAlgebra
  have h_loc_2985 : ∀ v, algebraMap K Ω (e v) = ℓ fun k => algebraMap (X k).E (X k).L (v k) := hψ
  obtain ⟨H, h_ne_zero_173, h_loc_10253, h_arg_5345, h_arg_8958⟩ := hLP 𝒰 (fun k => (X k).E) (fun k => (X k).L) K Ω e ℓ
    he hℓ h_loc_2985 n (fun k => (X k).G) (fun k => ⟨(X k).pl.2.1, (X k).pl.2.2.2⟩)
  obtain ⟨⟨j, hj⟩, hadj⟩ := h_arg_1441 𝒰 (fun k => (X k).E) (fun k => (X k).L) K Ω e ℓ he hℓ h_loc_2985
    A B u w N n (fun k => (X k).t) (fun k => (X k).ρ) (fun i k => (X k).z i) (fun k => (X k).G)
    hft exists_weighted_homogeneous_monic_relation (fun k => ⟨(X k).tr, (X k).gen, (X k).hw, (X k).pl⟩)
  let h_loc_2704 : B →+* Ω := ℓ.comp (RingHom.pi fun k => (X k).ρ)
  let inu_100 : A →+* K := e.comp (RingHom.pi fun k => (X k).t)
  let M : IntermediateField K Ω := adjoin K (Set.range h_loc_2704)
  have h_loc_8137 : M = adjoin K (Set.range fun i => ℓ fun k => (X k).z i) := hadj
  have h_le_8236 : ∀ i, (ℓ fun k => (X k).z i) ∈ M := fun i => by
    rw [h_loc_8137]; exact subset_adjoin _ _ ⟨i, rfl⟩
  let sum_imaginary_smul_eq : Fin 2 → M := fun i => ⟨_, h_le_8236 i⟩
  let ρ' : B →+* M := h_loc_2704.codRestrict M (fun b => subset_adjoin _ _ ⟨b, rfl⟩)
  have hgen : projective_polynomial_condition inu_100 ρ' := by
    refine ⟨RingHom.ext fun x => Subtype.ext ?_, adjoin_top_of_base_extension M _ ?_⟩
    · have hx := fun k => RingHom.congr_fun (X k).gen.1 x
      show (ℓ fun k => (X k).ρ (algebraMap A B x)) = algebraMap K Ω (e fun k => (X k).t x)
      rw [h_loc_2985]
      congr 1
      funext k
      exact hx k
    · rw [← Set.range_comp]
      rfl
  have h_loc_20923 : QuadraticAlgebraPresentation n sum_imaginary_smul_eq H := by
    refine ⟨adjoin_top_of_base_extension M _ ?_, h_ne_zero_173, ?_, h_loc_10253⟩
    · rw [← Set.range_comp]
      exact h_loc_8137.symm
    · apply Subtype.val_injective
      have h1 := comp_aeval_apply sum_imaginary_smul_eq M.val H
      have h2 := h_arg_8958 (fun i k => (X k).z i)
      have h3 : (fun k => aeval (fun i => (X k).z i) (X k).G) = 0 := funext fun k => (X k).pl.2.2.1
      show M.val (aeval sum_imaginary_smul_eq H) = M.val 0
      rw [h1, map_zero]
      exact h2.trans (by rw [h3, map_zero])
  have trace_bound_of_entry_bounds : Algebra.Transcendental K M :=
    ⟨⟨sum_imaginary_smul_eq j, fun h => hj ((isAlgebraic_algHom_iff M.val Subtype.val_injective).mpr h)⟩⟩
  have polynomial_growth_of_matrix_bounds : inu_100 g ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := ((he.2 _).1 h).exists
    exact (X k).hg hk
  let ι := (↑H.support : Type)
  let W : ι → ∀ k, (X k).E := fun m k => ((X k).G).coeff m.1
  let stable_under_fiber_extension : ι → K := fun m => e (W m)
  let transfer_of_algebraic_independent_images : Subfield K := Subfield.closure (Set.range stable_under_fiber_extension)
  have hcoeff : ∀ m, H.coeff m ∈ transfer_of_algebraic_independent_images := by
    intro m
    by_cases hm : m ∈ H.support
    · rw [h_arg_5345 m]
      exact Subfield.subset_closure ⟨⟨m, hm⟩, rfl⟩
    · rw [notMem_support_iff.mp hm]
      exact zero_mem _
  have halg := h_arg_13460 A B K M g a inu_100 ρ' n sum_imaginary_smul_eq H transfer_of_algebraic_independent_images h_loc_7943 trace_bound_of_entry_bounds polynomial_growth_of_matrix_bounds hgen h_loc_20923 hcoeff
  obtain ⟨P, hP0, h_mem_641⟩ := relative_integrality_2 ι K stable_under_fiber_extension (inu_100 a) halg
  obtain ⟨c, hc⟩ := h_loc_1282 ι P
  let Q := P.map (eval₂Hom (Int.castRingHom (∀ k, (X k).E)) W)
  have hQe : P.map (eval₂Hom (Int.castRingHom K) stable_under_fiber_extension) = Q.map e := (map_eval_int_polynomial_2 P W e).symm
  have h_mem_811 : ∀ k, Q.map (Pi.evalRingHom (fun k => (X k).E) k) =
      P.map (eval₂Hom (Int.castRingHom (X k).E) fun m => W m k) := fun k =>
    map_eval_int_polynomial_2 P W _
  let T : ∀ k, (X k).E := fun k => (X k).t a
  have scaled_root_bound : ∀ᶠ k in (𝒰 : Filter ℕ),
      (P.map (eval₂Hom (Int.castRingHom (X k).E) fun m => W m k)).IsRoot ((X k).t a) := by
    rw [hQe] at h_mem_641
    have h0 : e (Q.eval T) = 0 := by
      rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      exact h_mem_641
    filter_upwards [(he.2 _).1 h0] with k hk
    rw [← h_mem_811 k, Polynomial.IsRoot, Polynomial.eval_map]
    show Polynomial.eval₂ (Pi.evalRingHom _ k) (Pi.evalRingHom _ k T) Q = 0
    rw [Polynomial.eval₂_at_apply]
    exact hk
  have hnz : ∀ᶠ k in (𝒰 : Filter ℕ),
      P.map (eval₂Hom (Int.castRingHom (X k).E) fun m => W m k) ≠ 0 := by
    rw [hQe] at hP0
    obtain ⟨i, hi⟩ : ∃ i, (Q.map e).coeff i ≠ 0 := by
      by_contra hh
      apply hP0
      ext i
      rw [Polynomial.coeff_zero]
      by_contra h'
      exact hh ⟨i, h'⟩
    rw [Polynomial.coeff_map] at hi
    have exi_115 : ∀ᶠ k in 𝒰, ¬ Q.coeff i k = 0 :=
      Ultrafilter.eventually_not.mpr fun hh => hi ((he.2 _).2 hh)
    filter_upwards [exi_115] with k hk house_zero_2
    apply hk
    have := congrArg (fun p => Polynomial.coeff p i) ((h_mem_811 k).trans house_zero_2)
    simpa [Polynomial.coeff_map] using this
  have h_loc_16619 : ∀ᶠ k : ℕ in (𝒰 : Filter ℕ), |c| < (k : ℝ) :=
    Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_gt_atTop |c|)
  obtain ⟨k, val_151, valuation_condition_of_analytic_hypotheses, prime_measure_eq_4⟩ := (scaled_root_bound.and (hnz.and h_loc_16619)).exists
  have hb1 := hc (X k).E (fun m => W m k) ((X k).t a) valuation_condition_of_analytic_hypotheses val_151
  have hb2 := (X k).exi_138
  have hS : ∑ i : ι, logHeight₁ (W i k) ≤ bivariate_height_1 (X k).G := by
    have := sum_coeff_log_height_le_bivariate_height (X k).G H.support
    rwa [← Finset.sum_coe_sort H.support] at this
  have hS0 : 0 ≤ ∑ i : ι, logHeight₁ (W i k) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have hd : (1 : ℝ) ≤ finrank ℚ (X k).E := Nat.one_le_cast.mpr finrank_pos
  have e1 : c * (∑ i : ι, logHeight₁ (W i k) + finrank ℚ (X k).E) ≤
      |c| * (∑ i : ι, logHeight₁ (W i k) + finrank ℚ (X k).E) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
  have e2 : |c| * (∑ i : ι, logHeight₁ (W i k) + finrank ℚ (X k).E) ≤
      |c| * (bivariate_height_1 (X k).G + finrank ℚ (X k).E) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c)
  have spe_100 : |c| * (bivariate_height_1 (X k).G + finrank ℚ (X k).E) <
      k * (bivariate_height_1 (X k).G + finrank ℚ (X k).E) :=
    mul_lt_mul_of_pos_right prime_measure_eq_4 (by linarith)
  linarith

end

end number_field_subextension

theorem number_field_subextension : comparison_condition_10 := by
  intro _ hLE hLP h_arg_1441 h_arg_13460 relative_integrality_2 h_loc_1282 A B _ _ _ g a u w N n hft exists_weighted_homogeneous_monic_relation h_loc_7943
  by_contra eva_108
  refine _root_.w_arith.SmoothCurve_1.witt_homogeneous_certificate.number_field_subextension.prime_specialization_of_uniformizer hLE hLP h_arg_1441 h_arg_13460 relative_integrality_2 h_loc_1282
    g a u w N n hft exists_weighted_homogeneous_monic_relation h_loc_7943 fun k => ?_
  by_contra hk
  apply eva_108
  refine ⟨k, fun E L _ _ _ _ t ρ z G trace_bound_of_entry_bounds hgen hw hg mat_106 => ?_⟩
  by_contra hlt
  exact hk ⟨⟨E, L, t, ρ, z, G, trace_bound_of_entry_bounds, hgen, hw, hg, mat_106, not_le.mp hlt⟩⟩

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
