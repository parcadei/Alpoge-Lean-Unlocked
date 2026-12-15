import P.IntegralMatrixWitness_M04338
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import P.EvVariable_M70746
import P.CompEvalNested_M41422
import P.MapCoeffProdLinearFactors_M86079

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 Polynomial
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

private def extend_relation_term_left {σ ι ψ : Type} (n : ℕ) (v : RelationTerm fun _ : σ => n) : RelationTerm fun _ : (σ ⊕ ι) ⊕ ψ => n :=
  ⟨(.inl (.inl v.1.1), v.1.2), v.2⟩

private def lift_relation_term_to_tagged_sum {ι φ ζ : Type} (n : ℕ) (f : φ) (v : RelationTerm fun _ : ζ => n) :
    RelationTerm fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  ⟨(.inr (.inl (f, v.1.1)), v.1.2), v.2⟩

private def extend_atlas_at_index {ι φ ζ : Type} (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : 0 < n) (f : φ)
    (R : Pol_101 (padic_matrix_set_transform p) fun _ : ζ => n) : Pol_101 (padic_matrix_set_transform p) fun _ : ι ⊕ (φ × ζ ⊕ φ) => n :=
  MvPolynomial.X ⟨(.inr (.inr f), 0), hn⟩ ^ p ^ (n - 1) * MvPolynomial.rename (lift_relation_term_to_tagged_sum n f) R

private theorem eval_reindex_relation_terms {ι κ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (padic_matrix_set_transform p) S]
    {n : ℕ} (z : WittCoordinateLift p κ S) (g : RelationTerm (fun _ : ι => n) → RelationTerm fun _ : κ => n)
    (Q : Pol_101 (padic_matrix_set_transform p) fun _ : ι => n) :
    ev (padic_matrix_set_transform p) _ z (MvPolynomial.rename g Q) =
      MvPolynomial.aeval (fun v => (z (g v).1.1).coeff (g v).1.2) Q :=
  MvPolynomial.aeval_rename _ _ _

private theorem eval_lift_relation {ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (padic_matrix_set_transform p) S]
    {n : ℕ} (hn : 0 < n) (x : WittCoordinateLift p ι S) (Z : φ → WittCoordinateLift p ζ S) (β : φ → WittVector p S) (f : φ)
    (R : Pol_101 (padic_matrix_set_transform p) fun _ : ζ => n) :
    ev (padic_matrix_set_transform p) _ (NumberFieldPolynomials_7.derivation_iterate_bound.extended_witt_coordinate_lift x Z β) (extend_atlas_at_index p hn f R) =
        padic_coordinate_eval (β f) R (Z f) := by
  rw [extend_atlas_at_index, map_mul, map_pow, eval_reindex_relation_terms]
  exact congrArg₂ (· * ·) (congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)) rfl

private theorem padic_evaluation_formula {σ ι φ ζ S : Type} {p : ℕ} [Fact p.Prime] [CommRing S] [Algebra (padic_matrix_set_transform p) S]
    {n : ℕ} (x : WittCoordinateLift p (σ ⊕ ι) S) (Z : φ → WittCoordinateLift p ζ S) (β : φ → WittVector p S)
    (Q : Pol_101 (padic_matrix_set_transform p) fun _ : σ => n) :
    ev (padic_matrix_set_transform p) _ (NumberFieldPolynomials_7.derivation_iterate_bound.extended_witt_coordinate_lift x Z β) (MvPolynomial.rename (extend_relation_term_left n) Q) =
      ev (padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q :=
  eval_reindex_relation_terms _ _ _

private theorem invariant_family_extension {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : ParametricPolynomialData γ (σ ⊕ ν) ζ φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : ParametricPolynomialData γ (σ ⊕ Option ν) (PolynomialAlgebra_2.polynomial_grid 𝒜.W.natDegree M ζ) φ} (hn : 0 < n)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (exists_unique_adic_variable_lift : 𝒜.OpenFlagRestriction I)
    (hτ : PolynomialAlgebra_2.integer_mv_polynomial_size_bound E τ) (hℬ : PolynomialAlgebra_2.TrivialPolynomialSpecialization 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : Pol_101 K fun _ : ζ => n), (∀ i, (PolynomialAlgebra_2.coordinate_factor_1 ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ weight_filtration_1 p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (PolynomialAlgebra_2.coordinate_factor_1 ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈
          PolynomialAlgebra_2.witt_evaluation_submodule p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (padic_matrix_set_transform p)} (hc : vanishes_on_ideal I c) {m : ℕ}
    (A : Fin m → Pol_101 (padic_matrix_set_transform p) fun _ : σ => n) (R : Fin m → φ → Pol_101 (padic_matrix_set_transform p) fun _ : ζ => n)
    (hR : ∀ i f, R i f ∈ weight_filtration_1 p _ _ 1 k) (hh : MvPolynomial σ (padic_matrix_set_transform p))
    (H : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (padic_matrix_set_transform p) S] (x : WittCoordinateLift p (σ ⊕ ν) S)
      (Θ : WittVector p S) (β : φ → WittVector p S) (Z : φ → WittCoordinateLift p ζ S),
      let c' := fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) S) (c g)
      (eval_sum_vars c' x 𝒜.D).coeff 0 ≠ 0 → eval_parameter_polynomial c' x Θ 𝒜.W = 0 →
      (∀ f i, eval_sum_vars c' x 𝒜.D * Z f i = eval_parameter_polynomial c' x Θ (𝒜.z f i)) →
      (∀ f, eval_sum_vars c' x 𝒜.D * β f = eval_parameter_polynomial c' x Θ (𝒜.β f)) →
      ∃ q : Fin m → S, (∀ i f, q i = padic_coordinate_eval (β f) (R i f) (Z f)) ∧
        ev (padic_matrix_set_transform p) _ (fun l => x (.inl l)) (disjoint_average_norm_dist_bounds p (fun _ : σ => n) _ hh) =
          ∑ i, ev (padic_matrix_set_transform p) _ (fun l => x (.inl l)) (A i) * q i)
    (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (padic_matrix_set_transform p) Ω] (x : WittCoordinateLift p (σ ⊕ Option ν) Ω)
    (hinj : Function.Injective (ev (padic_matrix_set_transform p) (fun _ : σ ⊕ Option ν => n) x))
    (hD : (eval_sum_vars
        (fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) Ω) (c g)) x ℬ.D).coeff 0 ≠ 0) :
    ∃ q : Fin m → Ω, (∀ i f (AnalyticActionHypotheses : WittCoordinateLift p (PolynomialAlgebra_2.polynomial_grid 𝒜.W.natDegree M ζ) Ω) (β : WittVector
        p Ω),
      (∀ w, eval_sum_vars (fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) Ω) (c g)) x ℬ.D * AnalyticActionHypotheses w =
        eval_parameter_polynomial (fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) Ω) (c g)) x 0 (ℬ.z f w)) →
      eval_sum_vars (fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) Ω) (c g)) x ℬ.D * β =
        eval_parameter_polynomial (fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) Ω) (c g)) x 0 (ℬ.β f) →
      ∃ P ∈ weight_filtration_1 p
          (fun _ : PolynomialAlgebra_2.polynomial_grid 𝒜.W.natDegree M ζ => n) (padic_matrix_set_transform p) 1 ((k' + 1 : ℕ) : ℝ),
        q i = padic_coordinate_eval β P AnalyticActionHypotheses) ∧
      ev (padic_matrix_set_transform p) _ (fun l => x (.inl l)) (disjoint_average_norm_dist_bounds p (fun _ : σ => n) _ hh) =
        ∑ i, ev (padic_matrix_set_transform p) _ (fun l => x (.inl l)) (A i) * q i := by
  classical
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (padic_matrix_set_transform p) Ω).injective p
  set c' : γ → WittVector p Ω := fun g => WittVector.map (algebraMap (padic_matrix_set_transform p) Ω) (c g) with hc'
  have hunit : IsUnit (eval_sum_vars c' x ℬ.D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD
  obtain ⟨u, hu, h_loc_14607, hf⟩ := hℬ.values (WittVector p Ω) c' x hunit
  set cc : WittVector p Ω →+* Ω := WittVector.constantCoeff with hcc
  set x' : WittCoordinateLift p (σ ⊕ ν) Ω := x ∘ Sum.map id some with hx'
  set χ := eval_sum_vars c' x' with hχ
  set ϑ := x (.inr none) with theta_pos_1
  have h_loc_9611 : cc.comp χ = eval_sum_vars (cc ∘ c') (cc ∘ x') := PolynomialAlgebra_2.comp_eval_nested cc c' x'
  have hc0 : vanishes_on_ideal I (cc ∘ c') :=
    PolynomialAlgebra_2.solution_map (cc.comp (WittVector.map (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω))) hc
  have hD0 : cc (χ 𝒜.D) ≠ 0 := (h_loc_14607.map cc).ne_zero
  have hsep : ((𝒜.W.map χ).map cc).Separable := by
    rw [Polynomial.map_map, h_loc_9611, Polynomial.separable_def]
    refine (isCoprime_iff_aeval_ne_zero_of_isAlgClosed Ω Ω _ _).2 fun a => ?_
    rw [Polynomial.coe_aeval_eq_eval, Polynomial.derivative_map, Polynomial.eval_map,
      Polynomial.eval_map]
    by_contra! h
    have h_loc_7325 : eval_sum_vars (cc ∘ c') (cc ∘ x') 𝒜.D ≠ 0 := by rw [← h_loc_9611]; exact hD0
    exact exists_unique_adic_variable_lift Ω (cc ∘ c') (cc ∘ x') a hc0 h_loc_7325 h.1 h.2
  obtain ⟨h_arg_11094, h_arg_14598, h_inj_61⟩ := PolynomialAlgebra_2.polynomial_specialization_bound_holds p Ω (𝒜.W.map χ) (𝒜.monic.map χ) hsep
  have exists_weighted_homogeneous_monic_relation : (𝒜.W.map χ).natDegree = 𝒜.W.natDegree := 𝒜.monic.natDegree_map χ
  set Θ : Fin 𝒜.W.natDegree → WittVector p Ω := fun i => h_arg_11094 (finCongr exists_weighted_homogeneous_monic_relation.symm i) with hΘ
  have hW : 𝒜.W.map χ = ∏ i, (X - C (Θ i)) :=
    h_arg_14598.trans (Fintype.prod_equiv (finCongr exists_weighted_homogeneous_monic_relation) _ _ fun i => rfl)
  have h_inj_150 : Function.Injective fun i => cc (Θ i) := h_inj_61.comp (finCongr exists_weighted_homogeneous_monic_relation.symm).injective
  have hu0 : cc u ≠ 0 := fun h0 => by
    have := congrArg cc hu
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have h_ne_zero_73 : cc ((𝒜.W.map χ).eval ϑ) ≠ 0 := by
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, h_loc_9611]
    have e1 : cc ∘ c' = algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) Ω ∘ fun g => (c g).coeff 0 :=
      funext fun g => WittVector.map_coeff _ _ _
    rw [e1]
    exact PolynomialAlgebra_2.evaluation_injective_of_omit_coordinate p (PrimeLocalAnalysis.padic_matrix_set_transform p) hn x hinj (Sum.map id some)
        (.inr none)
      (by rintro (l | l) <;> simp) (fun g => (c g).coeff 0) 𝒜.W 𝒜.monic
  have hlt_103 : cc ((∏ i, (X - C (Θ i))).eval ϑ * u) ≠ 0 := by
    rw [← hW, map_mul]
    exact mul_ne_zero h_ne_zero_73 hu0
  have hu' : u * (derivative (∏ i, (X - C (Θ i)))).eval ϑ = 1 := by rw [← hW]; exact hu
  obtain ⟨hε, h_loc_16179, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := PolynomialSpecialization_15.linear_factor_product_identity Θ ϑ u hu'
    fun h0 => hlt_103 (by rw [h0, map_zero])
  set ε : Fin 𝒜.W.natDegree → WittVector p Ω :=
    fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u with h_arg_3884
  have hε0 : ∀ i, cc (ε i) ≠ 0 := fun i h0 => hlt_103 (by rw [← hε i, map_mul, h0, zero_mul])
  have h_inj_108 : Function.Injective fun i => cc (ε i) := by
    intro i j hij
    have hi := congrArg cc (hε i)
    have hj := congrArg cc (hε j)
    rw [map_mul, map_sub] at hi hj
    dsimp only at hij
    have : cc ϑ - cc (Θ i) = cc ϑ - cc (Θ j) := mul_left_cancel₀ (hε0 i) (by rw [hi, hij, hj])
    exact h_inj_150 (sub_right_inj.1 this)
  have hwt : ∀ i, (PolynomialAlgebra_2.coordinate_factor_1 ε i).coeff 0 ≠ 0 :=
      PolynomialAlgebra_2.coordinate_factor_constant_coeff_ne_zero p ε hε0 h_inj_108
  have hne_103 : (eval_sum_vars c' x' 𝒜.D).coeff 0 ≠ 0 := hD0
  set Isr_100 := h_loc_14607.unit with h_loc_17076
  have h_loc_7527 : (Isr_100 : WittVector p Ω) = χ 𝒜.D := h_loc_14607.unit_spec
  have scaled_root_bound : ∀ i, eval_parameter_polynomial c' x' (Θ i) 𝒜.W = 0 := fun i => by
    rw [eval_parameter_polynomial, ← Polynomial.eval_map, hW, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have h_loc_5685 : ∀ j f w,
      χ 𝒜.D * (↑Isr_100⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) = eval_parameter_polynomial c' x' (Θ j) (𝒜.z f w) :=
    fun j f w => by rw [← h_loc_7527, Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have h_loc_5392 : ∀ j f, χ 𝒜.D * (↑Isr_100⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) = eval_parameter_polynomial c' x' (Θ j)
      (𝒜.β f) :=
    fun j f => by rw [← h_loc_7527, Units.mul_inv_cancel_left, Polynomial.eval_map]; rfl
  have H1 := fun j => H Ω x' (Θ j) (fun f => ↑Isr_100⁻¹ * ((𝒜.β f).map χ).eval (Θ j))
    (fun f w => ↑Isr_100⁻¹ * ((𝒜.z f w).map χ).eval (Θ j)) hne_103 (scaled_root_bound j)
  have H2 : ∀ j, _ := fun j => H1 j (fun f w => h_loc_5685 j f w) (fun f => h_loc_5392 j f)
  choose twisted_power_sum_condition h_ne_zero_254 h_mem_721 using H2
  have h_loc_21008 : ∀ (AnalyticActionHypotheses : WittCoordinateLift p (PolynomialAlgebra_2.polynomial_grid 𝒜.W.natDegree M ζ) Ω) f, (∀ w, eval_sum_vars
      c' x ℬ.D * AnalyticActionHypotheses w =
      eval_parameter_polynomial c' x 0 (ℬ.z f w)) →
      ∀ j : Fin 𝒜.W.natDegree, (∏ i, (X - C (ε i))).coeff j = AnalyticActionHypotheses (.inl j) := by
    intro AnalyticActionHypotheses f h_le_452 j
    obtain ⟨-, -, h_arg_5916⟩ := hf f
    obtain ⟨h_arg_14794, -, -, -⟩ := h_arg_5916 AnalyticActionHypotheses h_le_452
    rw [hW] at h_arg_14794
    exact (h_loc_16179 j j.2).trans (h_arg_14794 j).symm
  have hTU : ∀ (AnalyticActionHypotheses : WittCoordinateLift p (PolynomialAlgebra_2.polynomial_grid 𝒜.W.natDegree M ζ) Ω) f, (∀ w, eval_sum_vars c' x
      ℬ.D * AnalyticActionHypotheses w =
      eval_parameter_polynomial c' x 0 (ℬ.z f w)) → cc (∑ i, PolynomialAlgebra_2.coordinate_factor_1 ε i ^ E) * cc (AnalyticActionHypotheses
          (.inr (.inr ()))) = 1 := by
    intro AnalyticActionHypotheses f h_le_452
    obtain ⟨-, -, h_arg_5916⟩ := hf f
    obtain ⟨-, -, -, h_mem_1241⟩ := h_arg_5916 AnalyticActionHypotheses h_le_452
    rw [← map_mul, ← hτ (WittVector p Ω) ε, funext (h_loc_21008 AnalyticActionHypotheses f h_le_452), h_mem_1241, map_one]
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  obtain ⟨IsTraceDualFrame, h_loc_23688⟩ := hunit
  have h_loc_2559 : ∀ w, eval_sum_vars c' x ℬ.D * ((↑IsTraceDualFrame⁻¹ : WittVector p Ω) * eval_parameter_polynomial c' x 0
      (ℬ.z f₀ w)) =
      eval_parameter_polynomial c' x 0 (ℬ.z f₀ w) := fun w => by rw [← h_loc_23688, Units.mul_inv_cancel_left]
  have h_ne_zero_245 : cc (∑ i, PolynomialAlgebra_2.coordinate_factor_1 ε i ^ E) ≠ 0 := fun h0 => by
    have := hTU _ f₀ h_loc_2559
    rw [h0, zero_mul] at this
    exact zero_ne_one this
  have h_loc_3418 : cc (∑ i, PolynomialAlgebra_2.coordinate_factor_1 ε i ^ E) ^ p ^ (n - 1) =
      ∑ j, (PolynomialAlgebra_2.coordinate_factor_1 ε j).coeff 0 ^ (E * p ^ (n - 1)) := by
    rw [map_sum, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_pow, pow_mul]
    rfl
  refine ⟨fun i => (cc (∑ i, PolynomialAlgebra_2.coordinate_factor_1 ε i ^ E) ^ p ^ (n - 1))⁻¹ *
    ∑ j, (PolynomialAlgebra_2.coordinate_factor_1 ε j).coeff 0 ^ (E * p ^ (n - 1)) * twisted_power_sum_condition j i, ?_, ?_⟩
  · intro i f AnalyticActionHypotheses β h_le_452 hβ
    obtain ⟨h_mem_1330, h_arg_703, h_arg_5916⟩ := hf f
    obtain ⟨h_arg_14794, h_arg_11939, h_arg_12291, -⟩ := h_arg_5916 AnalyticActionHypotheses h_le_452
    rw [hW] at h_arg_14794 h_arg_11939 h_arg_12291
    set h_loc_16508 := h_mem_1330.unit with h_loc_23535
    have h_loc_16023 : (h_loc_16508 : WittVector p Ω) = ((𝒜.β f).map χ).eval ϑ := h_mem_1330.unit_spec
    set Z' : Fin 𝒜.W.natDegree → Option ζ → WittVector p Ω := fun j o => o.elim
      (↑h_loc_16508⁻¹ * ((𝒜.β f).map χ).eval (Θ j)) fun w => ↑Isr_100⁻¹ * ((𝒜.z f w).map χ).eval (Θ j) with h_arg_8169
    have hβ' : β = ↑Isr_100⁻¹ * ↑h_loc_16508 := by
      have := h_arg_703 β hβ
      rw [← h_loc_7527, ← h_loc_16023] at this
      rw [← this, Units.inv_mul_cancel_left]
    have h_loc_19291 : ∀ j, (↑Isr_100⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω).coeff 0 =
        (Z' j none).coeff 0 * β.coeff 0 := fun j => by
      have e : (↑Isr_100⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω) = Z' j none * β := by
        simp only [hβ', h_arg_8169, Option.elim]
        calc (↑Isr_100⁻¹ * ((𝒜.β f).map χ).eval (Θ j) : WittVector p Ω)
            = ↑Isr_100⁻¹ * ((𝒜.β f).map χ).eval (Θ j) * (↑h_loc_16508⁻¹ * ↑h_loc_16508) := by rw [Units.inv_mul, mul_one]
          _ = _ := by ring
      rw [e, WittVector.mul_coeff_zero]
    set R' : Pol_101 (padic_matrix_set_transform p) (fun _ : Option ζ => n) :=
      MvPolynomial.rename (PolynomialAlgebra_2.relation_term_map_some n) (R i f) * MvPolynomial.X ⟨(none, 0), hn⟩ ^ p ^ (n
          - 1)
      with hR'
    have h_mem_221 : R' ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 ((k + 1 : ℕ) : ℝ) := by
      push_cast
      exact mul_mem_weight_filtration_add_2 (PolynomialAlgebra_2.rename_lift_relation_mem_weight_filtration p _ (hR i f)) (PolynomialAlgebra_2.frobenius_pow_mem_weight_filtration p _
          hn none)
    have hy : ∀ j, twisted_power_sum_condition j i = β.coeff 0 ^ p ^ (n - 1) * ev (padic_matrix_set_transform p) (fun _ : Option ζ => n) (Z' j) R' :=
        fun j => by
      have e1 : ev (padic_matrix_set_transform p) (fun _ : Option ζ => n) (Z' j) R' =
          ev (padic_matrix_set_transform p) (fun _ : ζ => n) (fun w => (↑Isr_100⁻¹ : WittVector p Ω) *
          ((𝒜.z f w).map χ).eval (Θ j)) (R i f) * (Z' j none).coeff 0 ^ p ^ (n - 1) := by
        rw [hR', map_mul, map_pow]
        congr 1
        · exact MvPolynomial.aeval_rename _ _ _
        · exact congrArg (· ^ p ^ (n - 1)) (MvPolynomial.aeval_X _ _)
      rw [h_ne_zero_254 j i f, padic_coordinate_eval, h_loc_19291 j, e1, mul_pow]
      ring
    have h_loc_15492 : ∀ j w, ε j ^ M * Z' j w = ∑ l, AnalyticActionHypotheses (.inr (.inl (w, l))) * ε j ^ (M - l) := by
      intro j w
      cases w with
      | none =>
        exact PolynomialSpecialization_15.interpolate_after_unit_division h_loc_16508 (ε j) _ _ _
          (parabolic_lie_automorphism_exp_of_nilpotent_ad M ((𝒜.β f).map χ) j (Polynomial.natDegree_map_le.trans (hM f).1)) h_arg_12291
      | some w =>
        exact PolynomialSpecialization_15.interpolate_after_unit_division Isr_100 (ε j) _ _ _
          (parabolic_lie_automorphism_exp_of_nilpotent_ad M ((𝒜.z f w).map χ) j (Polynomial.natDegree_map_le.trans ((hM f).2 w))) (h_arg_11939 w)
    have key := tr p (padic_matrix_set_transform p) (PolynomialAlgebra_2.polynomial_grid 𝒜.W.natDegree M ζ) (Option ζ) Ω AnalyticActionHypotheses ε Z'
      (fun w j => .inr (.inl (w, j)))
      R' hwt (fun j hj => ⟨.inl ⟨j, hj⟩, h_loc_21008 AnalyticActionHypotheses f h_le_452 ⟨j, hj⟩⟩) h_loc_15492 h_mem_221
    obtain ⟨P₁, hP₁, h_loc_7798⟩ := Submodule.mem_map.1 key
    refine ⟨MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩ ^ p ^ (n - 1) * P₁, ?_, ?_⟩
    · have := mul_mem_weight_filtration_add_2 (PolynomialAlgebra_2.frobenius_pow_mem_weight_filtration p (padic_matrix_set_transform p) hn (.inr (.inr ()) :
        PolynomialAlgebra_2.polynomial_grid 𝒜.W.natDegree M ζ)) hP₁
      convert this using 2
      push_cast
      ring
    · have hX : ev (padic_matrix_set_transform p) (fun _ : PolynomialAlgebra_2.polynomial_grid 𝒜.W.natDegree M ζ => n) AnalyticActionHypotheses
          (MvPolynomial.X ⟨(.inr (.inr ()), 0), hn⟩) = (AnalyticActionHypotheses (.inr (.inr ()))).coeff 0 :=
        MvPolynomial.aeval_X _ _
      have ht : (AnalyticActionHypotheses (.inr (.inr ()))).coeff 0 ^ p ^ (n - 1) =
          (cc (∑ i, PolynomialAlgebra_2.coordinate_factor_1 ε i ^ E) ^ p ^ (n - 1))⁻¹ := by
        rw [← inv_pow, ← eq_inv_of_mul_eq_one_right (hTU AnalyticActionHypotheses f h_le_452)]
        rfl
      rw [padic_coordinate_eval, map_mul, map_pow, hX, ht]
      erw [h_loc_7798]
      simp only [hy, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
  · have e : ∀ j, ev (padic_matrix_set_transform p) _ (fun l => x (.inl l)) (disjoint_average_norm_dist_bounds p (fun _ : σ => n) _ hh) =
        ∑ i, ev (padic_matrix_set_transform p) _ (fun l => x (.inl l)) (A i) * twisted_power_sum_condition j i := h_mem_721
    symm
    calc ∑ i, ev (padic_matrix_set_transform p) _ (fun l => x (.inl l)) (A i) *
          ((cc (∑ i, PolynomialAlgebra_2.coordinate_factor_1 ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (PolynomialAlgebra_2.coordinate_factor_1 ε j).coeff 0 ^ (E * p ^ (n - 1)) * twisted_power_sum_condition j i)
        = (cc (∑ i, PolynomialAlgebra_2.coordinate_factor_1 ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (PolynomialAlgebra_2.coordinate_factor_1 ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ∑ i, ev (padic_matrix_set_transform p) _ (fun l => x (.inl l)) (A i) * twisted_power_sum_condition j i := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      _ = (cc (∑ i, PolynomialAlgebra_2.coordinate_factor_1 ε i ^ E) ^ p ^ (n - 1))⁻¹ *
          ∑ j, (PolynomialAlgebra_2.coordinate_factor_1 ε j).coeff 0 ^ (E * p ^ (n - 1)) *
          ev (padic_matrix_set_transform p) _ (fun l => x (.inl l)) (disjoint_average_norm_dist_bounds p (fun _ : σ => n) _ hh) := by
          simp only [← e]
      _ = _ := by
          rw [← Finset.sum_mul, ← h_loc_3418, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ h_ne_zero_245), one_mul]

private theorem invariant_family_iterated_extension {γ σ ν ζ φ : Type} [Nonempty φ] {𝒜 : ParametricPolynomialData γ (σ ⊕ ν) ζ
    φ}
    {I : Ideal (MvPolynomial γ ℤ)} {M E n k k' kt e : ℕ} {τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ}
    {ℬ : ParametricPolynomialData γ (σ ⊕ Option ν) (PolynomialAlgebra_2.polynomial_grid 𝒜.W.natDegree M ζ) φ} (hn : 0 < n)
        (hk : k ≤ kt)
    (hk' : k' + 1 ≤ kt)
    (hM : ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) (exists_unique_adic_variable_lift : 𝒜.OpenFlagRestriction I)
    (hτ : PolynomialAlgebra_2.integer_mv_polynomial_size_bound E τ) (hℬ : PolynomialAlgebra_2.TrivialPolynomialSpecialization 𝒜 M τ ℬ)
    (tr : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η ζ Ω : Type) [Field Ω]
      [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin 𝒜.W.natDegree → WittVector p Ω)
      (Z : Fin 𝒜.W.natDegree → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η)
      (R : Pol_101 K fun _ : ζ => n), (∀ i, (PolynomialAlgebra_2.coordinate_factor_1 ε i).coeff 0 ≠ 0) →
      (∀ j < 𝒜.W.natDegree, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
      (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) →
      R ∈ weight_filtration_1 p _ K 1 ((k + 1 : ℕ) : ℝ) →
      ∑ i, (PolynomialAlgebra_2.coordinate_factor_1 ε i).coeff 0 ^ (E * p ^ (n - 1)) * ev K _ (Z i) R ∈
          PolynomialAlgebra_2.witt_evaluation_submodule p K n x k')
    {p : ℕ} [Fact p.Prime] {c : γ → WittVector p (padic_matrix_set_transform p)} (hc : vanishes_on_ideal I c)
    (imp : witt_family_condition 𝒜 p n k e c) : witt_family_condition ℬ p n kt e c := by
  obtain ⟨m, A, R, hh, h0, he, h_le_1577, H⟩ := imp
  have hA : ∀ i, A i ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 ((kt : ℕ) : ℝ) := fun i =>
    mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 (h_le_1577 i).1 a ha).trans (Nat.cast_le.2 hk)
  rcases NumberFieldPolynomials_7.derivation_iterate_bound.invariant_family_over_algebraic_closure ℬ hℬ.trivial p n hn c with
    house_zero_2 | ⟨Ω, _, _, _, x₀, Z₀, β₀, hinj, h_loc_8654, h_le_8020, hβ₀, hG⟩
  · refine ⟨m, A, fun _ _ => 0, hh, h0, he, fun i => ⟨hA i, fun _ => Submodule.zero_mem _⟩, ?_⟩
    intro S _ _ _ x Θ β Z _ hD
    exact absurd (house_zero_2 S x) hD
  obtain ⟨q₀, hq₀, h_loc_11045⟩ :=
    invariant_family_extension hn hM exists_unique_adic_variable_lift hτ hℬ tr hc A R (fun i f => (h_le_1577 i).2 f) hh H Ω x₀ hinj h_loc_8654
  choose P hP h_loc_3991 using fun i f => hq₀ i f (Z₀ f) (β₀ f) (h_le_8020 f) (hβ₀ f)
  obtain ⟨f₀⟩ := ‹Nonempty φ›
  refine ⟨m, A, P, hh, h0, he, fun i => ⟨hA i, fun f =>
    mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 (hP i f) a ha).trans (Nat.cast_le.2 hk')⟩, ?_⟩
  intro S _ _ _ x Θ β Z _ hD hΘ int_109 hβ
  have key := fun G hG₀ => hG G hG₀ S x Θ Z β hD hΘ int_109 hβ
  refine ⟨fun i => padic_coordinate_eval (β f₀) (P i f₀) (Z f₀), fun i f => ?_, ?_⟩
  · have := key (extend_atlas_at_index p hn f₀ (P i f₀) - extend_atlas_at_index p hn f (P i f))
      (by rw [map_sub, eval_lift_relation, eval_lift_relation, ← h_loc_3991, ← h_loc_3991, sub_self])
    rwa [map_sub, eval_lift_relation, eval_lift_relation, sub_eq_zero] at this
  · have := key (MvPolynomial.rename (extend_relation_term_left n) (disjoint_average_norm_dist_bounds p _ _ hh) -
        ∑ i, MvPolynomial.rename (extend_relation_term_left n) (A i) * extend_atlas_at_index p hn f₀ (P i f₀))
      (by simp only [map_sub, map_sum, map_mul, padic_evaluation_formula, eval_lift_relation, ← h_loc_3991]; rw [h_loc_11045, sub_self])
    simpa only [map_sub, map_sum, map_mul, padic_evaluation_formula, eval_lift_relation, sub_eq_zero] using this

private theorem pow_coeff_zero {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (w : WittVector p S)
    (m : ℕ) :
    (w ^ m).coeff 0 = w.coeff 0 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, WittVector.mul_coeff_zero, ih, pow_succ]

private theorem is_monotone_majorant.add_two_le_majorant_1 {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b : ℕ) : b + 2 ≤ G b := by
  have h1 : a + b + 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.le_self_pow (by positivity) _
  have h2 := hG.2 b
  unfold power_growth_bound at h2
  omega

private theorem is_monotone_majorant.double_exponential_shift_bound {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b : ℕ) : 2 * b + 4 ≤ G b := by
  have h0 : 2 * b + 4 ≤ (b + 2) ^ 2 := by nlinarith
  have h1 : (b + 2) ^ 2 ≤ (a + b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have he : 2 ≤ (a + 10) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 10 ≤ a + 10 by omega) 2)
  have h2 : (a + b + 2) ^ 2 ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
  have h3 : (a + b + 2) ^ (a + 10) ^ 2 ≤ G b := hG.2 b
  exact h0.trans (h1.trans (h2.trans h3))

private theorem is_monotone_majorant.iterate_mono_of_prime_power_window {a : ℕ} {G : ℕ → ℕ} (hG : is_monotone_majorant a G) (b : ℕ) :
    Monotone fun i => G^[i] b := by
  refine monotone_nat_of_le_succ fun i => ?_
  rw [Function.iterate_succ_apply']
  exact (Nat.le_add_right _ 2).trans (hG.add_two_le_majorant_1 _)

private theorem SiegelGeneratorStep.height_parameter_estimate_1 {a : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep a G G') (b : ℕ) :
    G (b + 1) + b + 1 ≤ G' b := by
  have hG := h.1
  have spe_100 : G^[3] b = G (G (G b)) := rfl
  have h3 : G^[3] b ≤ G^[9] b := hG.iterate_mono_of_prime_power_window b (by norm_num)
  have hb1 : G (b + 1) ≤ G (G b) := hG.1 ((Nat.le_add_right _ 1).trans (hG.add_two_le_majorant_1 b))
  have hy : G b + 2 ≤ G (G b) := hG.add_two_le_majorant_1 _
  have hb : b + 2 ≤ G b := hG.add_two_le_majorant_1 b
  have hd := hG.double_exponential_shift_bound (G (G b))
  have := h.2 b
  omega

theorem number_field_condition_of_siegel_step : field_condition_of_siegel_step_polynomials := by
  intro a G G' exists_square_parameter_configuration trace_bound_of_entry_bounds N M n k hna hn
  obtain ⟨E, k₀, h_loc_8860, hE, tr⟩ := trace_bound_of_entry_bounds N M n (k + 1) hna hn
  refine ⟨E, k + k₀ + 1, ?_, hE, by omega, ?_⟩
  · have := exists_square_parameter_configuration.height_parameter_estimate_1 (N + M + k)
    have e : N + M + (k + 1) = N + M + k + 1 := by omega
    rw [e] at h_loc_8860
    omega
  intro γ σ ν ζ φ _ _ 𝒜 I τ ℬ hN hM exists_unique_adic_variable_lift hτ hℬ p _ c e hc imp
  subst hN
  refine invariant_family_iterated_extension (k' := k₀) (kt := k + k₀ + 1) hn (by omega) (by omega) hM exists_unique_adic_variable_lift hτ hℬ ?_
    hc imp
  intro p _ K _ _ η ζ' Ω _ _ x ε Z b R hw h_loc_16179 parabolic_lie_automorphism_exp_of_nilpotent_ad hR
  have key := tr p K η ζ' Ω x ε Z b R hw h_loc_16179 parabolic_lie_automorphism_exp_of_nilpotent_ad hR
  convert key using 2 with i
  rw [pow_coeff_zero, pow_mul]

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
