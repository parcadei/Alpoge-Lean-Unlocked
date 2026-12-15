import P.Algebraic_M91589

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
open Hyperbolic_1

section Lemmas

variable {n : ℕ}

private lemma radical_certificate_nonneg_on_complex_family {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ exists_bounded_radical_certificate v :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma sum_norm_sq_smul {ι : Type} [Fintype ι] (d : ℂ) (v : ι → ℂ) :
    exists_bounded_radical_certificate (fun i => d * v i) = ‖d‖ ^ 2 * exists_bounded_radical_certificate v := by
  simp only [exists_bounded_radical_certificate, norm_mul, mul_pow, Finset.mul_sum]

private lemma differentiable_mv_polynomial_eval (P : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ζ : Space_1 n => MvPolynomial.eval ζ P := fun ζ =>
  ((AnalyticOnNhd.eval_continuousLinearMap (ContinuousLinearMap.id ℂ (Space_1 n)) P) ζ
    (mem_univ _)).differentiableAt

private lemma exists_independent_coefficients (k : Type) [Field k] [Algebra k ℂ]
    (S : Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (N : ℕ) (c : Fin N → ℂ) (F : Fin N → Polynomial (MvPolynomial (Fin n) k)), LinearIndependent k c ∧
      S = ∑ i, Polynomial.C (MvPolynomial.C (c i)) * complexify_polynomial (F i) := by
  classical
  set T : Finset ℂ := S.support.biUnion fun r => (S.coeff r).support.image fun m => (S.coeff r).coeff m
  set V : Submodule k ℂ := Submodule.span k (T : Set ℂ)
  set b := Module.finBasis k V
  set co : ℂ → Fin (Module.finrank k V) → k := fun z i => if hz : z ∈ V then b.repr ⟨z, hz⟩ i else 0
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ z ∈ V, ∑ i, (b i : ℂ) * algebraMap k ℂ (co z i) = z := by
    intro z hz
    have h2 := congrArg Subtype.val (b.sum_repr ⟨z, hz⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
    conv_rhs => rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [co, hz, ↓reduceDIte]
    rw [Algebra.smul_def, mul_comm]
  let W : AddSubmonoid (Polynomial (MvPolynomial (Fin n) ℂ)) :=
    { carrier := {P | ∃ F : Fin (Module.finrank k V) → Polynomial (MvPolynomial (Fin n) k),
        P = ∑ i, Polynomial.C (MvPolynomial.C (b i : ℂ)) * complexify_polynomial (F i)}
      add_mem' := by
        rintro _ _ ⟨F, rfl⟩ ⟨G, rfl⟩
        exact ⟨F + G, by simp [complexify_polynomial, Polynomial.map_add, mul_add, Finset.sum_add_distrib]⟩
      zero_mem' := ⟨0, by simp [complexify_polynomial]⟩ }
  have hmono : ∀ (r : ℕ) (v : Fin n →₀ ℕ) (z : ℂ), z ∈ V →
      Polynomial.monomial r (MvPolynomial.monomial v z) ∈ W := by
    intro r v z hz
    refine ⟨fun i => Polynomial.monomial r (MvPolynomial.monomial v (co z i)), ?_⟩
    simp only [complexify_polynomial, Polynomial.map_monomial, MvPolynomial.map_monomial, Polynomial.C_mul_monomial,
      MvPolynomial.C_mul_monomial]
    rw [← map_sum, ← map_sum, co_mul_vec_eq_map_of_real_mul_vec z hz]
  have hS : S ∈ W := by
    rw [S.as_sum_support]
    refine AddSubmonoid.sum_mem _ fun r hr => ?_
    rw [(S.coeff r).as_sum, map_sum]
    refine AddSubmonoid.sum_mem _ fun v wed_100 => hmono r v _ (Submodule.subset_span ?_)
    exact Finset.mem_biUnion.2 ⟨r, hr, Finset.mem_image.2 ⟨v, wed_100, rfl⟩⟩
  obtain ⟨F, hF⟩ := hS
  exact ⟨Module.finrank k V, fun i => (b i : ℂ), F, b.linearIndependent.map' V.subtype V.ker_subtype, hF⟩

private lemma clopen_local_extension {X : Type} [TopologicalSpace X] [Nonempty X] (Z : SeparatingFormFamily n)
    (e : X → Space_1 n × ℂ) (he : Topology.IsEmbedding e) (hrange : range e = Z.homogeneous_system_of_integral_extension) {Ω : Set X}
    (h_mem_2487 : IsClopen Ω) (H : X → ℂ)
    (hH : ∀ (O : Set (Space_1 n)) (σ : Space_1 n → X), IsOpen O → ContinuousOn σ O →
      (∀ ζ ∈ O, σ ζ ∈ Ω ∧ (e (σ ζ)).1 = ζ) → DifferentiableOn ℂ (H ∘ σ) O) :
    Z.complex_kernel_condition fun p => Ω.indicator H (Function.invFun e p) := by
  intro U' t' ⟨hU', ht', h_mem_946⟩
  set σ : Space_1 n → X := fun ζ => Function.invFun e (ζ, t' ζ) with hσ
  have h_mem_184 : ∀ ζ ∈ U', e (σ ζ) = (ζ, t' ζ) := fun ζ hζ =>
    Function.invFun_eq (show (ζ, t' ζ) ∈ range e from hrange ▸ h_mem_946 ζ hζ)
  have h_cont_80 : ContinuousOn σ U' :=
    he.isInducing.continuousOn_iff.2 ((continuousOn_id.prodMk ht'.continuousOn).congr fun ζ hζ => h_mem_184 ζ hζ)
  intro ζ hζ
  by_cases h_arg_2894 : σ ζ ∈ Ω
  · have hO : IsOpen (U' ∩ σ ⁻¹' Ω) := h_cont_80.isOpen_inter_preimage hU' h_mem_2487.isOpen
    have hd := hH _ σ hO (h_cont_80.mono inter_subset_left) fun ζ' h' => ⟨h'.2, by rw [h_mem_184 ζ' h'.1]⟩
    refine ((hd.differentiableAt (hO.mem_nhds ⟨hζ, h_arg_2894⟩)).congr_of_eventuallyEq ?_).differentiableWithinAt
    exact Filter.eventually_of_mem (hO.mem_nhds ⟨hζ, h_arg_2894⟩) fun ζ' h' => Set.indicator_of_mem (show σ ζ' ∈ Ω from h'.2) H
  · have hO : IsOpen (U' ∩ σ ⁻¹' Ωᶜ) := h_cont_80.isOpen_inter_preimage hU' h_mem_2487.isClosed.isOpen_compl
    refine ((differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq ?_).differentiableWithinAt
    exact Filter.eventually_of_mem (hO.mem_nhds ⟨hζ, h_arg_2894⟩) fun ζ' h' => Set.indicator_of_notMem (show σ ζ' ∉ Ω from h'.2) H

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private lemma eval_section_mul (ξ : Fin n → K) (t : K) (A B : Polynomial (MvPolynomial (Fin n) k)) :
    eval_section_at_point ξ t (A * B) = eval_section_at_point ξ t A * eval_section_at_point ξ t B := by
  simp only [eval_section_at_point, Polynomial.eval₂_mul]

private lemma eval_const_1 (ξ : Fin n → K) (t : K) (q : MvPolynomial (Fin n) k) :
    eval_section_at_point ξ t (Polynomial.C q) = MvPolynomial.aeval ξ q := by
  simp only [eval_section_at_point, Polynomial.eval₂_C]; rfl

variable [Algebra k ℂ]

private lemma torus_value_zero {R : Subalgebra k K} (φ : TorusCoordinateRealization R) : φ.val (0 : K) = 0 := by
  unfold TorusCoordinateRealization.val
  simp only [R.zero_mem, ↓reduceDIte]
  exact map_zero (show R →ₐ[k] ℂ from φ)

private lemma coordinate_value_mul {R : Subalgebra k K} (φ : TorusCoordinateRealization R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) :
    φ.val (x * y) = φ.val x * φ.val y := by
  unfold TorusCoordinateRealization.val
  simp only [R.mul_mem hx hy, hx, hy, ↓reduceDIte]
  exact map_mul (show R →ₐ[k] ℂ from φ) ⟨x, hx⟩ ⟨y, hy⟩

private lemma valuation_pow_mul {R : Subalgebra k K} (φ : TorusCoordinateRealization R) {x y : K} (hx : x ∈ R) (hy : y ∈ R) (m : ℕ) :
    φ.val (x ^ m * y) = φ.val x ^ m * φ.val y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_assoc, coordinate_value_mul φ hx (R.mul_mem (R.pow_mem hx m) hy), ih, pow_succ', mul_assoc]

end Lemmas

theorem analytic_valuation_bound : auxiliary_estimate := by
  intro finrank_span_aeval_le dominating_valuation_eq_local_ring points k K _ _ _ _ n ξ t Δ Z int_109 Ω h_mem_2487 h orbit_height eva_108
  obtain ⟨h_loc_6245, hrange, hΔ, com_102, exi_115⟩ := points k K n ξ t Δ Z int_109
  obtain ⟨φ₀, h_arg_5186, hφ₀⟩ := eva_108
  have : Nonempty (TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ)) := ⟨φ₀⟩
  set e : TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ) → Space_1 n × ℂ := fun φ => (φ.exi_110 ξ, φ.val t) with h_arg_13085
  have hinj : Function.Injective e := h_loc_6245.injective
  have hdisc : Z.scaled_ball_mean_le_integral = MvPolynomial.map (algebraMap k ℂ) Δ := int_109.1
  have h_mem_1423 : ∀ φ, e φ ∈ Z.homogeneous_system_of_integral_extension := fun φ => hrange ▸ mem_range_self φ
  have h_ne_zero_216 : ∀ φ, MvPolynomial.eval (e φ).1 Z.scaled_ball_mean_le_integral ≠ 0 := fun φ => (h_mem_1423 φ).2
  have h_ne_zero_1093 : MvPolynomial.aeval ξ Δ ∈ localized_coordinate_algebra ξ t Δ := by
    simpa [eval_const_1] using (com_102 (Polynomial.C Δ)).1
  have hδ : ∀ φ : TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ), φ.val (MvPolynomial.aeval ξ Δ) = MvPolynomial.eval (e φ).1 Z.scaled_ball_mean_le_integral := by
    intro φ
    have h1 := (com_102 (Polynomial.C Δ)).2 φ
    rw [eval_const_1] at h1
    rw [h1, hdisc]
    simp [eval_nested_mv_polynomial, complexify_polynomial, e]
  obtain ⟨e₀, he₀⟩ := finrank_span_aeval_le n Z
  obtain ⟨h_loc_23680, a, C, hC⟩ := orbit_height
  set H₀ : TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ) → ℂ := fun φ => MvPolynomial.eval (e φ).1 Z.scaled_ball_mean_le_integral ^ a * h φ with h_loc_107
  set H : Space_1 n × ℂ → ℂ := fun p => Ω.indicator H₀ (Function.invFun e p) with hH
  have h_mem_1351 : ∀ φ, H (e φ) = Ω.indicator H₀ φ := fun φ => by
    simp only [H, Function.leftInverse_invFun hinj φ]
  have h_loc_10893 : Z.complex_kernel_condition H := by
    refine clopen_local_extension Z e h_loc_6245 hrange h_mem_2487 H₀ fun O σ hO hσ h_mem_537 => ?_
    have hs : DifferentiableOn ℂ (h ∘ σ) O :=
      h_loc_23680 O σ ⟨hO, hσ, fun ζ hζ => ⟨(h_mem_537 ζ hζ).1, (h_mem_537 ζ hζ).2⟩⟩
    refine (((differentiable_mv_polynomial_eval Z.scaled_ball_mean_le_integral).pow a).differentiableOn.mul hs).congr fun ζ hζ => ?_
    simp only [Function.comp_apply, H₀, (h_mem_537 ζ hζ).2]
    rfl
  have h_exists_97 : ∃ (B : ℝ) (b : ℕ), ∀ p ∈ Z.homogeneous_system_of_integral_extension, ‖H p‖ ≤ B * (1 + exists_bounded_radical_certificate p.1) ^ b := by
    refine ⟨max C 0, a * ((MvPolynomial.map (algebraMap k ℂ) Δ).totalDegree + 1), ?_⟩
    intro p hp
    rw [← hrange] at hp
    obtain ⟨φ, rfl⟩ := hp
    have hpos : 0 ≤ (1 + exists_bounded_radical_certificate (e φ).1) ^ (a * ((MvPolynomial.map (algebraMap k ℂ) Δ).totalDegree + 1)) := by
      have := radical_certificate_nonneg_on_complex_family (e φ).1
      positivity
    rw [h_mem_1351]
    by_cases hφ : φ ∈ Ω
    · rw [Set.indicator_of_mem hφ]
      have h1 := hC φ hφ
      simp only [H₀, norm_mul, norm_pow, hdisc]
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hpos)
    · rw [Set.indicator_of_notMem hφ, norm_zero]
      exact mul_nonneg (le_max_right _ _) hpos
  obtain ⟨S, -, hS⟩ := he₀ H h_loc_10893 h_exists_97
  obtain ⟨N, c, F, hc, h_mem_130⟩ := exists_independent_coefficients k S
  have hsum : ∀ φ : TorusCoordinateRealization (localized_coordinate_algebra ξ t Δ), ∑ i, c i * φ.val (eval_section_at_point ξ t (F i)) =
      MvPolynomial.eval (e φ).1 Z.scaled_ball_mean_le_integral ^ e₀ * Ω.indicator H₀ φ := by
    intro φ
    have h1 := hS (e φ) (h_mem_1423 φ)
    rw [h_mem_1351] at h1
    rw [← h1, h_mem_130]
    simp only [eval_nested_mv_polynomial, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C, MvPolynomial.eval_C]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(com_102 (F i)).2 φ]
    rfl
  obtain ⟨i₀, hi₀⟩ : ∃ i, eval_section_at_point ξ t (F i) ≠ 0 := by
    by_contra! szp_100
    have h1 := hsum φ₀
    have h_mem_955 : φ₀ ∈ Ω := h_arg_5186
    rw [Set.indicator_of_mem h_mem_955, show H₀ φ₀ = MvPolynomial.eval (e φ₀).1 Z.scaled_ball_mean_le_integral ^ a * h φ₀ from rfl] at h1
    simp only [szp_100, torus_value_zero, mul_zero, Finset.sum_const_zero] at h1
    exact mul_ne_zero (pow_ne_zero _ (h_ne_zero_216 φ₀)) (mul_ne_zero (pow_ne_zero _ (h_ne_zero_216 φ₀)) hφ₀) h1.symm
  refine ⟨eval_section_at_point ξ t (F i₀) / MvPolynomial.aeval ξ Δ ^ (e₀ + a), div_ne_zero hi₀ (pow_ne_zero _ hΔ), ?_⟩
  intro ι _ _ g s B hg hs hB
  obtain ⟨m, ⟨InvariantLieSubalgebra, h_mem_2445⟩, hG⟩ := ((exi_115 s hs).and (eventually_all.2 fun j => exi_115 (g j) (hg j))).exists
  choose G hG using hG
  have h_loc_12629 : ∀ i, eval_section_at_point ξ t (F i * InvariantLieSubalgebra) = eval_section_at_point ξ t (F i) * (MvPolynomial.aeval ξ Δ ^ m * s) := fun i => by
    rw [eval_section_mul, h_mem_2445]
  have h_loc_2787 : ∀ j, eval_section_at_point ξ t (Polynomial.C (Δ ^ (e₀ + a)) * G j) =
      MvPolynomial.aeval ξ Δ ^ (e₀ + a + m) * g j := fun j => by
    rw [eval_section_mul, eval_const_1, hG j, map_pow, pow_add _ (e₀ + a) m, mul_assoc]
  have hbound : ∀ p ∈ Z.homogeneous_system_of_integral_extension, ‖∑ i, c i * eval_nested_mv_polynomial (complexify_polynomial (F i * InvariantLieSubalgebra)) p‖ ^ 2 ≤
      max B 0 * exists_bounded_radical_certificate fun j => eval_nested_mv_polynomial (complexify_polynomial (Polynomial.C (Δ ^ (e₀ + a)) * G j)) p := by
    intro p hp
    rw [← hrange] at hp
    obtain ⟨φ, rfl⟩ := hp
    have hL : ∑ i, c i * eval_nested_mv_polynomial (complexify_polynomial (F i * InvariantLieSubalgebra)) (e φ) =
        MvPolynomial.eval (e φ).1 Z.scaled_ball_mean_le_integral ^ e₀ * Ω.indicator H₀ φ *
          (MvPolynomial.eval (e φ).1 Z.scaled_ball_mean_le_integral ^ m * φ.val s) := by
      rw [← hsum φ, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← (com_102 (F i * InvariantLieSubalgebra)).2 φ, h_loc_12629, coordinate_value_mul φ (com_102 (F i)).1 (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ h_ne_zero_1093 m) hs),
        valuation_pow_mul φ h_ne_zero_1093 hs, hδ, mul_assoc]
    have hR : (fun j => eval_nested_mv_polynomial (complexify_polynomial (Polynomial.C (Δ ^ (e₀ + a)) * G j)) (e φ)) =
        fun j => MvPolynomial.eval (e φ).1 Z.scaled_ball_mean_le_integral ^ (e₀ + a + m) * φ.val (g j) := by
      funext j
      rw [← (com_102 _).2 φ, h_loc_2787, valuation_pow_mul φ h_ne_zero_1093 (hg j), hδ]
    rw [hL, hR, sum_norm_sq_smul]
    have hpos : 0 ≤ ‖MvPolynomial.eval (e φ).1 Z.scaled_ball_mean_le_integral ^ (e₀ + a + m)‖ ^ 2 := by positivity
    by_cases hφ : φ ∈ Ω
    · rw [Set.indicator_of_mem hφ, show H₀ φ = MvPolynomial.eval (e φ).1 Z.scaled_ball_mean_le_integral ^ a * h φ from rfl]
      have h1 : ∀ δ : ℂ, δ ^ e₀ * (δ ^ a * h φ) * (δ ^ m * φ.val s) = δ ^ (e₀ + a + m) * (h φ * φ.val s) :=
        fun δ => by ring
      rw [h1, norm_mul, mul_pow]
      calc ‖MvPolynomial.eval (e φ).1 Z.scaled_ball_mean_le_integral ^ (e₀ + a + m)‖ ^ 2 * ‖h φ * φ.val s‖ ^ 2
          ≤ ‖MvPolynomial.eval (e φ).1 Z.scaled_ball_mean_le_integral ^ (e₀ + a + m)‖ ^ 2 * (max B 0 * exists_bounded_radical_certificate (φ.exi_110 g)) :=
            mul_le_mul_of_nonneg_left ((hB φ hφ).trans
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (radical_certificate_nonneg_on_complex_family _))) hpos
        _ = _ := by rw [show exists_bounded_radical_certificate (φ.exi_110 g) = exists_bounded_radical_certificate fun j => φ.val (g j) from rfl]; ring
    · rw [Set.indicator_of_notMem hφ, mul_zero, zero_mul, norm_zero, zero_pow two_ne_zero]
      exact mul_nonneg (le_max_right _ _) (mul_nonneg hpos (radical_certificate_nonneg_on_complex_family _))
  have hD := dominating_valuation_eq_local_ring k K ι (Fin N) n ξ t Δ Z c (fun i => F i * InvariantLieSubalgebra)
    (fun j => Polynomial.C (Δ ^ (e₀ + a)) * G j) (max B 0) int_109 hc hbound i₀
  intro O hO
  obtain ⟨j, hj⟩ := hD O hO
  refine ⟨j, ?_⟩
  simp only [h_loc_12629, h_loc_2787] at hj
  have hx : O.valuation (MvPolynomial.aeval ξ Δ ^ (e₀ + a + m)) ≠ 0 := by
    exact (Valuation.ne_zero_iff _).2 (pow_ne_zero _ hΔ)
  have e1 : eval_section_at_point ξ t (F i₀) * (MvPolynomial.aeval ξ Δ ^ m * s) =
      eval_section_at_point ξ t (F i₀) / MvPolynomial.aeval ξ Δ ^ (e₀ + a) * s * MvPolynomial.aeval ξ Δ ^ (e₀ + a + m) := by
    field_simp
    ring
  rw [e1, mul_comm (MvPolynomial.aeval ξ Δ ^ (e₀ + a + m)) (g j), map_mul, map_mul] at hj
  exact le_of_mul_le_mul_right hj (zero_lt_iff.2 hx)

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
