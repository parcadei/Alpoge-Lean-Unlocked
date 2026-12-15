module
public import P.SmoothHomogeneousPresentation_M58529

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory Filter IntermediateFieldDifferential

private lemma mem_of_locally_mem {L K : Type*} [Field L] [Field K] [Algebra L K]
    (R : Subalgebra L K) (r : K)
    (h : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → ∃ t : R, t ∉ 𝔪 ∧ r * (t : K) ∈ R) : r ∈ R := by
  let I : Ideal R :=
    { carrier := {t | r * (t : K) ∈ R}
      add_mem' := by
        intro a b ha hb
        simpa [mul_add] using R.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := by
        intro c x hx
        simp only [Set.mem_ofPred_eq, smul_eq_mul, Subalgebra.coe_mul] at hx ⊢
        rw [mul_left_comm]
        exact R.mul_mem c.2 hx }
  by_contra hr
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ I := htop ▸ Submodule.mem_top
    exact hr (by simpa [I] using h1)
  obtain ⟨𝔪, h_ne_224, hle⟩ := Ideal.exists_le_maximal I hI
  obtain ⟨t, ht, exists_log_height_bound_of_monic⟩ := h 𝔪 h_ne_224
  exact ht (hle exists_log_height_bound_of_monic)

private lemma ae_constant_unique {g : ℕ} {f : (Fin g → ℂ) → ℂ} {a b : ℂ}
    (ha : ∀ᵐ z, f z = a) (hb : ∀ᵐ z, f z = b) : a = b := by
  obtain ⟨z, h1, h2⟩ := (ha.and hb).exists
  exact h1.symm.trans h2

variable {g M : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} {L : Type} [Field L] {i : L →+* ℂ}
  {F : Type} [Field F] [Algebra L F] {ρ : MvPolynomial (Der_100 g M) L →ₐ[L] F}
  {hM : 0 < M}

private lemma analytic_on_complex_polynomial_evaluation
    (hθ : ∀ c : Der_100 g M, AnalyticOnNhd ℂ (fun z => the_102 M τ z c) Set.univ)
    (P : MvPolynomial (Der_100 g M) L) : AnalyticOnNhd ℂ (complex_polynomial_evaluation i τ P) Set.univ := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : complex_polynomial_evaluation i τ (MvPolynomial.C a : MvPolynomial (Der_100 g M) L) =
        fun _ => i a :=
      funext fun z => by simp [twisted_theta_evaluation]
    rw [this]
    exact analyticOnNhd_const
  | add p q hp hq =>
    have : complex_polynomial_evaluation i τ (p + q) = fun z => complex_polynomial_evaluation i τ p z + complex_polynomial_evaluation i τ q z :=
      funext fun z => complex_eval_add p q z
    rw [this]
    exact hp.add hq
  | mul_X p c hp =>
    have : complex_polynomial_evaluation i τ (p * MvPolynomial.X c) =
        fun z => complex_polynomial_evaluation i τ p z * the_102 M τ z c := by
      funext z
      rw [complex_polynomial_evaluation_mul]
      simp [complex_polynomial_evaluation, twisted_theta_evaluation]
    rw [this]
    exact hp.mul (hθ c)

private lemma eventually_eval_aeval (hS : SmoothHomogeneousPresentation i τ ρ) (a : evaluation_field hM ρ) (p : Polynomial L) :
    ∀ᶠ z in complex_vector_filter g,
      evaluation_field_function i τ (Polynomial.aeval a p) z = (p.map i).eval (evaluation_field_function i τ a z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    filter_upwards [hp, hq, evaluation_field_function_add hS (Polynomial.aeval a p) (Polynomial.aeval a q)]
      with z h1 h2 h3
    rw [map_add, h3, h1, h2, Polynomial.map_add, Polynomial.eval_add]
  | monomial n c =>
    filter_upwards [evaluation_field_mul hS (algebraMap L _ c) (a ^ n),
      evaluation_extends_embedding (hM := hM) hS c, eventually_evaluation_pow hS a n] with z h1 h2 h3
    rw [Polynomial.aeval_monomial, h1, h2, h3, Polynomial.map_monomial, Polynomial.eval_monomial]

private lemma ae_constant_of_is_algebraic (hS : SmoothHomogeneousPresentation i τ ρ)
    (hθ : ∀ c : Der_100 g M, AnalyticOnNhd ℂ (fun z => the_102 M τ z c) Set.univ)
    (h_loc_622 : analytic_number_field_condition_2) {k : evaluation_field hM ρ} (hk : IsAlgebraic L k) :
    ∃ w : ℂ, ∀ᵐ z, evaluation_field_function i τ k z = w := by
  classical
  obtain ⟨p, hp0, hpk⟩ := hk
  obtain ⟨P, Q, hQ, hPQ⟩ := exists_local_quotient_1 k
  have scaled_root_bound : ∀ᶠ z in complex_vector_filter g, evaluation_field_function i τ k z ∈ (p.map i).roots.toFinset := by
    filter_upwards [eventually_eval_aeval hS k p, evaluation_extends_embedding (hM := hM) hS 0] with z h1 h2
    rw [hpk] at h1
    rw [map_zero, map_zero] at h2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hp0),
      Polynomial.IsRoot, ← h1, h2]
  let f : ℂ → (Fin g → ℂ) → ℂ := fun w z => complex_polynomial_evaluation i τ P z - w * complex_polynomial_evaluation i τ Q z
  have hf : ∀ w, AnalyticOnNhd ℂ (f w) Set.univ := fun w =>
    (analytic_on_complex_polynomial_evaluation hθ P).sub (analyticOnNhd_const.mul (analytic_on_complex_polynomial_evaluation hθ Q))
  have height_ratio_le := evaluation_div hS hQ hPQ
  by_cases hex : ∃ w ∈ (p.map i).roots.toFinset, ∀ z, f w z = 0
  · obtain ⟨w, -, hw⟩ := hex
    refine ⟨w, ae_of_eventually ?_⟩
    filter_upwards [height_ratio_le] with z hz
    have e : evaluation_field_function i τ k z = complex_polynomial_evaluation i τ P z / complex_polynomial_evaluation i τ Q z := hz.2
    rw [e, div_eq_iff hz.1]
    exact sub_eq_zero.1 (hw z)
  · push Not at hex
    have hae : ∀ w ∈ (p.map i).roots.toFinset, ∀ᵐ z, f w z ≠ 0 := fun w hw => by
      rw [ae_iff]
      simp only [ne_eq, not_not]
      exact h_loc_622 g (f w) (hf w) (hex w hw)
    have szp_100 := (eventually_all_finset _).2 hae
    obtain ⟨z, coordinate_height_bound_one, hz2, hz3⟩ :=
      (szp_100.and ((ae_of_eventually scaled_root_bound).and (ae_of_eventually height_ratio_le))).exists
    refine absurd ?_ (coordinate_height_bound_one _ hz2)
    have e : evaluation_field_function i τ k z = complex_polynomial_evaluation i τ P z / complex_polynomial_evaluation i τ Q z := hz3.2
    simp only [f]
    rw [e, div_mul_cancel₀ _ hz3.1, sub_self]

private lemma chart_finite_type_over_integral_closure (b : Der_100 g M) :
    Algebra.FiniteType (integralClosure L (affine_chart_to_sections hM ρ b)) (affine_chart_to_sections hM ρ b) := by
  classical
  let gen : Der_100 g M → affine_chart_to_sections hM ρ b := fun c =>
    ⟨evaluation_coordinate hM ρ c / evaluation_coordinate hM ρ b, Algebra.subset_adjoin (Or.inr ⟨c, rfl⟩)⟩
  have key : ∀ (x : evaluation_field hM ρ) (hx : x ∈ affine_chart_to_sections hM ρ b),
      (⟨x, hx⟩ : affine_chart_to_sections hM ρ b) ∈
        Algebra.adjoin (integralClosure L (affine_chart_to_sections hM ρ b)) (Set.range gen) := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x h =>
      rcases h with h | ⟨c, rfl⟩
      · exact Subalgebra.algebraMap_mem _
          (⟨⟨x, Algebra.subset_adjoin (Or.inl h)⟩, (isIntegral_algHom_iff
            (affine_chart_to_sections hM ρ b).val Subtype.val_injective).1 (isAlgebraic_iff_isIntegral.1 h)⟩ :
            integralClosure L (affine_chart_to_sections hM ρ b))
      · exact Algebra.subset_adjoin ⟨c, rfl⟩
    | algebraMap a =>
      exact Subalgebra.algebraMap_mem _
        (algebraMap L (integralClosure L (affine_chart_to_sections hM ρ b)) a)
    | add x y hx hy ihx ihy => exact Subalgebra.add_mem _ ihx ihy
    | mul x y hx hy ihx ihy => exact Subalgebra.mul_mem _ ihx ihy
  have htop : Algebra.adjoin (integralClosure L (affine_chart_to_sections hM ρ b)) (Set.range gen) = ⊤ :=
    eq_top_iff.2 fun x _ => key x.1 x.2
  exact ⟨⟨(Set.finite_range gen).toFinset, by rw [Set.Finite.coe_toFinset, htop]⟩⟩

private lemma exists_residue_field_embedding {C R : Type} [CommRing C] [IsDomain C] [CommRing R]
    [Algebra C R] [IsJacobsonRing C] [Algebra.FiniteType C R]
    (hinv : ∀ c : C, c ≠ 0 → ∃ d : C, c * d = 1) (σ : C →+* ℂ) (𝔪 : Ideal R)
    (h_ne_224 : 𝔪.IsMaximal) :
    ∃ φ : R →+* ℂ, (∀ c, φ (algebraMap C R c) = σ c) ∧ ∀ t, φ t = 0 ↔ t ∈ 𝔪 := by
  have h_inj_80 : Function.Injective σ := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hc0
    obtain ⟨d, hd⟩ := hinv c hc0
    have h := congrArg σ hd
    rw [map_mul, hc, zero_mul, map_one] at h
    exact zero_ne_one h
  let : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  let : Algebra C ℂ := σ.toAlgebra
  let q : R →ₐ[C] R ⧸ 𝔪 := Ideal.Quotient.mkₐ C 𝔪
  have : Algebra.FiniteType C (R ⧸ 𝔪) :=
    Algebra.FiniteType.of_surjective q (Ideal.Quotient.mkₐ_surjective C 𝔪)
  have : Module.Finite C (R ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing C (R ⧸ 𝔪)
  have : Algebra.IsAlgebraic C (R ⧸ 𝔪) := Algebra.IsIntegral.isAlgebraic
  have hq : ∀ c : C, algebraMap C (R ⧸ 𝔪) c = Ideal.Quotient.mk 𝔪 (algebraMap C R c) :=
    fun c => (q.commutes c).symm
  have h_inj_155 : Function.Injective (algebraMap C (R ⧸ 𝔪)) := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    by_contra hc0
    obtain ⟨d, hd⟩ := hinv c hc0
    rw [hq, Ideal.Quotient.eq_zero_iff_mem] at hc
    apply h_ne_224.ne_top
    rw [Ideal.eq_top_iff_one]
    have h := 𝔪.mul_mem_right (algebraMap C R d) hc
    rwa [← map_mul, hd, map_one] at h
  have : Module.IsTorsionFree C (R ⧸ 𝔪) := Module.isTorsionFree_iff_algebraMap_injective.2 h_inj_155
  have : Module.IsTorsionFree C ℂ := Module.isTorsionFree_iff_algebraMap_injective.2 h_inj_80
  let ψ : (R ⧸ 𝔪) →ₐ[C] ℂ := IsAlgClosed.lift
  refine ⟨(ψ : (R ⧸ 𝔪) →+* ℂ).comp (Ideal.Quotient.mk 𝔪), fun c => ?_, fun t => ?_⟩
  · rw [RingHom.comp_apply, ← hq]
    exact ψ.commutes c
  · rw [RingHom.comp_apply, map_eq_zero_iff _ (ψ : (R ⧸ 𝔪) →+* ℂ).injective,
      Ideal.Quotient.eq_zero_iff_mem]

private lemma exists_chart_hom_of_maximal (hS : SmoothHomogeneousPresentation i τ ρ)
    (hθ : ∀ c : Der_100 g M, AnalyticOnNhd ℂ (fun z => the_102 M τ z c) Set.univ)
    (h_loc_622 : analytic_number_field_condition_2) (b : Der_100 g M) (𝔪 : Ideal (affine_chart_to_sections hM ρ b))
    (h_ne_224 : 𝔪.IsMaximal) :
    ∃ φ : affine_chart_to_sections hM ρ b →+* ℂ, (∀ a : L, φ (algebraMap L (affine_chart_to_sections hM ρ b) a) = i a) ∧
      (∀ k : affine_chart_to_sections hM ρ b, IsAlgebraic L (k : evaluation_field hM ρ) →
        ∀ᵐ z, evaluation_field_function i τ (k : evaluation_field hM ρ) z = φ k) ∧
      ∀ t, φ t = 0 ↔ t ∈ 𝔪 := by
  classical
  have h_loc_6063 : ∀ c : integralClosure L (affine_chart_to_sections hM ρ b),
      IsAlgebraic L ((c : affine_chart_to_sections hM ρ b) : evaluation_field hM ρ) := fun c =>
    (IsIntegral.map (affine_chart_to_sections hM ρ b).val c.2).isAlgebraic
  have h_loc_10218 : ∀ k : affine_chart_to_sections hM ρ b, IsAlgebraic L (k : evaluation_field hM ρ) →
      IsIntegral L k :=
    fun k hk => (isIntegral_algHom_iff (affine_chart_to_sections hM ρ b).val Subtype.val_injective).1
      (isAlgebraic_iff_isIntegral.1 hk)
  have hinv : ∀ c : integralClosure L (affine_chart_to_sections hM ρ b), c ≠ 0 → ∃ d, c * d = 1 := by
    intro c hc
    have hc' : ((c : affine_chart_to_sections hM ρ b) : evaluation_field hM ρ) ≠ 0 := fun h =>
      hc (Subtype.ext (Subtype.ext h))
    have halg : IsAlgebraic L ((c : affine_chart_to_sections hM ρ b) : evaluation_field hM ρ)⁻¹ :=
      IsAlgebraic.inv_iff.2 (h_loc_6063 c)
    let d₀ : affine_chart_to_sections hM ρ b := ⟨_, Algebra.subset_adjoin (Or.inl halg)⟩
    refine ⟨⟨d₀, h_loc_10218 d₀ halg⟩, ?_⟩
    apply Subtype.ext
    apply Subtype.ext
    exact mul_inv_cancel₀ hc'
  have hconst : ∀ c : integralClosure L (affine_chart_to_sections hM ρ b), ∃ w : ℂ,
      ∀ᵐ z, evaluation_field_function i τ ((c : affine_chart_to_sections hM ρ b) : evaluation_field hM ρ) z = w :=
    fun c => ae_constant_of_is_algebraic hS hθ h_loc_622 (h_loc_6063 c)
  choose σf h_loc_23633 using hconst
  have h_loc_13210 : ∀ a : L, σf (algebraMap L (integralClosure L (affine_chart_to_sections hM ρ b)) a) = i a :=
    fun a => ae_constant_unique (h_loc_23633 _) (ae_of_eventually (evaluation_extends_embedding (hM := hM) hS a))
  let σ : integralClosure L (affine_chart_to_sections hM ρ b) →+* ℂ :=
    { toFun := σf
      map_one' := by simpa using h_loc_13210 1
      map_mul' := fun x y => ae_constant_unique (h_loc_23633 (x * y)) (by
        filter_upwards [h_loc_23633 x, h_loc_23633 y, ae_of_eventually (evaluation_field_mul hS
          ((x : affine_chart_to_sections hM ρ b) : evaluation_field hM ρ)
          ((y : affine_chart_to_sections hM ρ b) : evaluation_field hM ρ))] with z h1 h2 h3
        rw [← h1, ← h2, ← h3]
        rfl)
      map_zero' := by simpa using h_loc_13210 0
      map_add' := fun x y => ae_constant_unique (h_loc_23633 (x + y)) (by
        filter_upwards [h_loc_23633 x, h_loc_23633 y, ae_of_eventually (evaluation_field_function_add hS
          ((x : affine_chart_to_sections hM ρ b) : evaluation_field hM ρ)
          ((y : affine_chart_to_sections hM ρ b) : evaluation_field hM ρ))] with z h1 h2 h3
        rw [← h1, ← h2, ← h3]
        rfl) }
  have : IsJacobsonRing (integralClosure L (affine_chart_to_sections hM ρ b)) :=
    isJacobsonRing_of_isIntegral (R := L)
  have : Algebra.FiniteType (integralClosure L (affine_chart_to_sections hM ρ b)) (affine_chart_to_sections hM ρ b) :=
    chart_finite_type_over_integral_closure b
  obtain ⟨φ, h_loc_18825, exists_det_difference_representation⟩ := exists_residue_field_embedding hinv σ 𝔪 h_ne_224
  refine ⟨φ, fun a => ?_, fun k hk => ?_, exists_det_difference_representation⟩
  · rw [IsScalarTower.algebraMap_apply L (integralClosure L (affine_chart_to_sections hM ρ b))
      (affine_chart_to_sections hM ρ b) a]
    exact (h_loc_18825 _).trans (h_loc_13210 a)
  · filter_upwards [h_loc_23633 ⟨k, h_loc_10218 k hk⟩] with z hz
    exact hz.trans (h_loc_18825 ⟨k, h_loc_10218 k hk⟩).symm

theorem analytic_measure_bound_3 : arithmetic_function_condition := by
  intro hAn h_loc_622 h_loc_2886 h_loc_5826 h_loc_20694 g
  obtain ⟨M₁, hM₁, hP⟩ := h_loc_5826 g
  obtain ⟨M₂, hM₂, hL⟩ := h_loc_20694 g
  refine ⟨M₁ * M₂, Nat.mul_pos hM₁ hM₂, ?_⟩
  intro M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ b r ⟨H, hH, h_arg_11834⟩
  have hd₁ : M₁ ∣ M := (Nat.dvd_mul_right M₁ M₂).trans hdvd
  have hd₂ : M₂ ∣ M := (Nat.dvd_mul_left M₂ M₁).trans hdvd
  have hθ : ∀ c : Der_100 g M, AnalyticOnNhd ℂ (fun z => the_102 M τ z c) Set.univ :=
    hAn g M τ hτ
  have hS : SmoothHomogeneousPresentation i τ ρ :=
    ⟨hρ, fun c => differentiableOn_univ.1 (hθ c).differentiableOn, h_loc_2886 g M τ hτ L i⟩
  refine mem_of_locally_mem (affine_chart_to_sections hM ρ b) (r : evaluation_field hM ρ) fun 𝔪 h_ne_224 => ?_
  obtain ⟨φ, h_loc_8339, h_arg_5492, exists_det_difference_representation⟩ := exists_chart_hom_of_maximal hS hθ h_loc_622 b 𝔪 h_ne_224
  obtain ⟨z₀, hz₀, h_loc_17709⟩ := hP M hM hd₁ τ hτ L i y hy F ρ hρ b φ h_loc_8339 h_arg_5492
  have hU : IsOpen {z : Fin g → ℂ | the_102 M τ z b ≠ 0} :=
    isOpen_ne_fun (continuousOn_univ.1 (hθ b).continuousOn) continuous_const
  obtain ⟨s, t, hφt, exists_log_height_bound_of_monic⟩ := hL M hM hd₂ τ hτ L i y hy F ρ hρ b φ z₀ h_loc_8339 h_arg_5492 hz₀ h_loc_17709 r
    ⟨H, _, hU, hz₀, hH, ae_restrict_of_ae h_arg_11834⟩
  refine ⟨t, fun ht => hφt ((exists_det_difference_representation t).2 ht), ?_⟩
  rw [exists_log_height_bound_of_monic]
  exact s.2

end w_arith.AbelianHeights_1
