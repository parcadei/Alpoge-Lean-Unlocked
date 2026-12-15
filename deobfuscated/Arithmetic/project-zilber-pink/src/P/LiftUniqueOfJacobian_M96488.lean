import P.ScaledAdjointWitness_M78153
import P.MulVecApplyMemSubring_M81192
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.analytic_slice_decomposition
open Matrix MvPowerSeries RankedValueSpace RankedValueSpace.BoundedLieFiltration RankedValueSpace.analytic_slice_decomposition
open W.IntegralLinearIndependence (mono integral_linear_independence exists_independent_subfamily_span_eq exists_bounded_local_ideal_expansion)

theorem lift_unique_of_jacobian (ρ α β : Type) [Fintype ρ] [Fintype α] [Fintype β] : ∃ K : ℕ, ∀ (B : ℝ) (M : Matrix ρ (Option α) ℂ)
    (M' : Matrix ρ β ℂ) (x : α → ℂ), 1 ≤ B → (∀ i j, tangent_size B (M i j)) → (∀ i j, tangent_size B (M' i j)) →
    (∀ u, (∃ c, M *ᵥ u = M' *ᵥ c) ↔ ∀ i, u (some i) = u none * x i) → ∀ i, tangent_size (K * B) (x i) := by
  obtain ⟨K, h⟩ := proj ρ (Option α) β
  set r := Fintype.card (Option α)
  refine ⟨r * (K + r), fun B M M' x vector_submodule_of_matrix a b c i => ?_⟩
  obtain ⟨L, l1, exists_square_decomposition_of_quartic⟩ := h B M M' vector_submodule_of_matrix a b
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := exists_independent_subfamily_span_eq (j := none) (integral_linear_independence _ _ L _ r (by positivity) l1
    ((Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℂ).le) (fun o => o.elim 1 x)
    (congrFun ((exists_square_decomposition_of_quartic _).1 ((c _).2 fun i => (one_mul _).symm)))) one_ne_zero
  refine algebra_bound_mono ⟨_, v0, v2 none, (c v).1 ((exists_square_decomposition_of_quartic v).2 (funext v1)) i ▸ v2 _⟩ ?_
  have tendsto_inv_pow_at_top_zero : (0 : ℝ) ≤ r := r.cast_nonneg
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left vector_submodule_of_matrix (mul_nonneg tendsto_inv_pow_at_top_zero tendsto_inv_pow_at_top_zero)]

section
variable {A : Type} [CommRing A]
theorem derivation_mem_ideal_pow (D : DualDerivationBasis A) {I : Ideal A} (k : ℕ) {f : A} (h : f ∈ I ^ (k + 1)) : D f ∈ I ^ k := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [pow_succ'] at h
    refine Submodule.mul_induction_on h (fun a ha b hb => ?_) fun a b ha hb => by rw [map_add]; exact add_mem ha hb
    rw [scaled_complexity_mul_powers]
    exact add_mem (frame_valuation_bound_2 ha (ih hb)) (Ideal.mul_mem_right _ _ hb)
theorem exists_linear_combination_derivation {κ : Type} [Fintype κ] (c : κ → A) (d : κ → DualDerivationBasis A) : ∃ D : DualDerivationBasis A, ∀ f, D f = ∑ j, c j * d j f :=
  ⟨∑ j, c j • d j, fun f => (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℤ) (A := A) (M := A)) (fun j => c j • d j) _) f).trans (Finset.sum_apply _ _ _)⟩
theorem mem_power_series_ideal_pow_iff {σ : Type} [Fintype σ] {k : ℕ} {f : MvPowerSeries σ A} : f ∈ power_series_ideal σ A ^ k ↔ ∀ ν : σ →₀ ℕ, ν.degree < k → coeff ν f = 0 := by
  have := aeval_mem_submodule_pow (σ := σ) (⊥ : Ideal A) k f
  rw [Ideal.map_bot, bot_sup_eq] at this
  refine this.trans (forall_congr' fun ν => ?_)
  by_cases h : ν.degree < k
  · rw [← Ideal.zero_eq_bot, zero_pow (by omega), Ideal.zero_eq_bot, Ideal.mem_bot, imp_iff_right h]
  · simp [h, Nat.sub_eq_zero_of_le (not_lt.1 h)]
end

variable (s : HomogeneousMonomialCircuit) {d : ℕ}
def FiniteComparisonData (W : complex_coordinate_condition s.s.N (BasePointFreeForms d ℂ)) (a : complex_coordinate_condition s.s.N ℂ) (c : Fin d → BasePointFreeForms d ℂ) : Prop := ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 →
  (ex s.H (-W) *ᵥ (C ∘ a)) i - ∑ j, c j * deriv_eval_eq_sum_linear_coeff_mul_deriv j (W i) ∈ power_series_ideal (Fin d) ℂ ^ 3
theorem complex_paired_representation_bounds : PairedRepresentationBounds s.H s.μ ℂ := (paired_bounds_of_monomial_circuit s).map (algebraMap ℚ ℂ)
variable {s} {Λ : growth_subalgebra.IntegralLieBracketBasis s.l} {q : transform_compatible s.s.N ℂ} {W Z : complex_coordinate_condition s.s.N (BasePointFreeForms d ℂ)} {a b : complex_coordinate_condition s.s.N ℂ} {c : Fin d → BasePointFreeForms d ℂ}
theorem filtration_chain_estimate {A B : Type} [CommRing A] [CommRing B] {u : complex_coordinate_condition s.s.N A} {v : complex_coordinate_condition s.s.N B} (h : wit_100 s.H s.μ Λ u)
    (e : ∀ i, u i = 0 → v i = 0) : wit_100 s.H s.μ Λ v := fun i z => h i (mt (e i) z)
theorem polynomial_subspace_top_1 {A : Type} [CommRing A] {u : complex_coordinate_condition s.s.N A} (h : wit_100 s.H s.μ Λ u) : wit_100 s.H s.μ ⊤ u := fun i z => ⟨(h i z).1, trivial⟩

theorem finite_comparison_change_basis (hq : Lie.ProductFieldAutomorphism s.H.L q) (hW : wit_100 s.H s.μ ⊤ W) (int_109 : wit_100 s.H s.μ ⊤ Z)
    (f : RingBifiltration s.H s.μ (ex s.H (-Z) * q.map C * ex s.H W)) : FiniteComparisonData s W a c ↔ FiniteComparisonData s Z (q *ᵥ a) c := by
  have G : PairedRepresentationBounds s.H s.μ (BasePointFreeForms d ℂ) := (complex_paired_representation_bounds s).map C
  have h_le_8611 : wit_100 s.H s.μ ⊤ (-Z) := filtration_chain_estimate int_109 fun i => neg_eq_zero.2
  have h_loc_20871 : wit_100 s.H s.μ ⊤ (-W) := filtration_chain_estimate hW fun i => neg_eq_zero.2
  obtain ⟨k, hk⟩ : ∃ k, k = ex s.H (-Z) * q.map C * ex s.H W := ⟨_, rfl⟩
  have ack_lower_bounds : valuation_transform_condition s.H ⊤ k := hk ▸ siegel_arithmetic_action_mul (siegel_arithmetic_action_mul (G.extension_condition_of_polynomial_subspace h_le_8611) (map_aeval_matrix (g := q) (Λ := ⊤) ⟨hq, fun _ _ _ => trivial⟩ C)) (G.extension_condition_of_polynomial_subspace hW)
  rw [← hk] at f
  have h1 : ∀ j i, s.H.wt i ⬝ᵥ s.μ = -1 → (k *ᵥ (deriv_eval_eq_sum_linear_coeff_mul_deriv j ∘ W)) i = deriv_eval_eq_sum_linear_coeff_mul_deriv j (Z i) := fun j i w => by
    have l1 : wit_100 s.H s.μ ⊤ (deriv_eval_eq_sum_linear_coeff_mul_deriv j ∘ (-Z)) := filtration_chain_estimate h_le_8611 fun i e => (congrArg (deriv_eval_eq_sum_linear_coeff_mul_deriv j) e).trans (map_zero _)
    have e : k.map (deriv_eval_eq_sum_linear_coeff_mul_deriv j) = ad s.H.L _ (k *ᵥ (deriv_eval_eq_sum_linear_coeff_mul_deriv j ∘ W) + deriv_eval_eq_sum_linear_coeff_mul_deriv j ∘ (-Z)) * k := by
      rw [L.ad_add_3, add_mul, ← ack_lower_bounds.1.2, hk, derivation_map_matrix_mul, derivation_map_matrix_mul, map_ex_eq_mul_ad G _ h_le_8611 l1, map_ex_eq_mul_ad G _ hW (filtration_chain_estimate hW fun i e =>
        (congrArg (deriv_eval_eq_sum_linear_coeff_mul_deriv j) e).trans (map_zero _)), show (q.map C).map (deriv_eval_eq_sum_linear_coeff_mul_deriv j) = 0 from Matrix.ext fun _ _ => deriv_const_eq_zero j _,
        (G.extension_condition_of_polynomial_subspace h_le_8611).1.2, G.extension_apply_lower h_le_8611 l1]
      noncomm_ring
    have := G.sum_mul_map_sub_sum (complex_eigenspace_factorization.1 (ring_bifiltration_of_mul_right f (analytic_at_det_of_entries ack_lower_bounds).isRegular (e ▸ show RingBifiltration s.H s.μ (k.map (deriv_eval_eq_sum_linear_coeff_mul_deriv j)) from fun a b h => (congrArg (deriv_eval_eq_sum_linear_coeff_mul_deriv j) (f a b h)).trans (map_zero _)))) i
    refine eq_of_add_neg_eq_zero ((congrArg _ (map_neg (deriv_eval_eq_sum_linear_coeff_mul_deriv j) (Z i)).symm).trans (by_contra fun z => ?_))
    have : 0 ≤ s.H.wt i ⬝ᵥ s.μ := this z
    omega
  have h2 : ∀ {g : transform_compatible _ (BasePointFreeForms d ℂ)} {v}, RingBifiltration s.H s.μ g → (∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → v i ∈ power_series_ideal (Fin d) ℂ ^ 3) →
      ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (g *ᵥ v) i ∈ power_series_ideal (Fin d) ℂ ^ 3 := fun f h i w => mul_vec_apply_mem_subring _ _ fun j z => h j (by
    have := not_lt.1 (mt (f i j) z)
    have := abs_le.1 (G.w j)
    omega)
  let v := ex s.H (-W) *ᵥ (C ∘ a) - ∑ j, c j • (deriv_eval_eq_sum_linear_coeff_mul_deriv j ∘ W)
  have h3 : ∀ i, v i = (ex s.H (-W) *ᵥ (C ∘ a)) i - ∑ j, c j * deriv_eval_eq_sum_linear_coeff_mul_deriv j (W i) := fun i => by simp [v]
  have h4 : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (k *ᵥ v) i = (ex s.H (-Z) *ᵥ (C ∘ (q *ᵥ a))) i - ∑ j, c j * deriv_eval_eq_sum_linear_coeff_mul_deriv j (Z i) := fun i w => by
    have := G.ex_mul_ex_eq_one_of_add_eq_zero h_loc_20871
    rw [neg_neg] at this
    rw [mulVec_sub, mulVec_sum, Pi.sub_apply, Finset.sum_apply]
    simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, h1 _ i w]
    rw [mulVec_mulVec, hk, mul_assoc, this, mul_one, ← mulVec_mulVec, map_mul_vec_comp_eq_comp_mul_vec]
  refine ⟨fun h i w => h4 i w ▸ h2 f (fun i w => (h3 i).symm ▸ h i w) i w, fun h i w => ?_⟩
  have := h2 (exists_nonzero_product_inv_mem f (analytic_at_det_of_entries ack_lower_bounds)) (fun i w => (h4 i w).symm ▸ h i w) i w
  rwa [mulVec_mulVec, nonsing_inv_mul _ (analytic_at_det_of_entries ack_lower_bounds), one_mulVec, h3] at this

section
variable (hd : det_linear_evaluations_eq_det_mul_det s Λ = d) (int_109 : wit_100 s.H s.μ Λ Z)
  (inj : Function.Injective (of fun a k => coeff (Finsupp.single k 1) (Z a)).mulVec)
include hd int_109 inj

theorem frobenius_semilinear_generation {v : complex_coordinate_condition s.s.N (BasePointFreeForms d ℂ)} (h : wit_100 s.H s.μ Λ v) : ∃ c : Fin d → BasePointFreeForms d ℂ, ∀ i, v i = ∑ j, c j * deriv_eval_eq_sum_linear_coeff_mul_deriv j (Z i) := by
  have e := (Finite.equivFinOfCardEq hd).symm
  have sj : ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ → ∃ a, (e a).1 = i := fun i w =>
    (e.surjective ⟨i, w⟩).imp fun _ => congrArg Subtype.val
  have z : ∀ i, ¬ (s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ) → Z i = 0 := fun i h => by_contra fun y => h (int_109 i y)
  have u : IsUnit (of fun a j => deriv_eval_eq_sum_linear_coeff_mul_deriv j (Z (e a).1)).det := by
    rw [isUnit_iff_constantCoeff, RingHom.map_det, ← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit,
      show constantCoeff.mapMatrix (of fun a j => deriv_eval_eq_sum_linear_coeff_mul_deriv j (Z (e a).1)) = of fun a j => coeff (Finsupp.single j 1) (Z (e a).1) from
        Matrix.ext fun a j => show constantCoeff (pderiv j (Z (e a).1)) = _ by simpa using coeff_pderiv (i := j) (Z (e a).1) 0]
    refine fun x y l => inj (funext fun i => ?_)
    by_cases w : s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ
    · obtain ⟨a, rfl⟩ := sj i w
      exact congrFun l a
    · simp [mulVec, dotProduct, z i w]
  obtain ⟨c, hc⟩ : ∃ c, (of fun a j => deriv_eval_eq_sum_linear_coeff_mul_deriv j (Z (e a).1)) *ᵥ c = fun a => v (e a).1 :=
    ⟨(of fun a j => deriv_eval_eq_sum_linear_coeff_mul_deriv j (Z (e a).1))⁻¹ *ᵥ fun a => v (e a).1, by rw [mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec]⟩
  refine ⟨c, fun i => ?_⟩
  by_cases w : s.H.wt i ⬝ᵥ s.μ = -1 ∧ s.H.wt i ∈ Λ
  · obtain ⟨a, rfl⟩ := sj i w
    rw [← show _ = v (e a).1 from congrFun hc a]
    simp only [mulVec, dotProduct, of_apply, mul_comm]
  · simp only [z i w, show v i = 0 from by_contra fun y => w (h i y), map_zero, mul_zero, Finset.sum_const_zero]

theorem frobenius_lift_approximation (ScaledDerivationConditions : ∀ i, constantCoeff (Z i) = 0) {i} (h : (ex s.H (-Z) *ᵥ (C ∘ b)) i ∈ power_series_ideal (Fin d) ℂ ^ 3) {Y : complex_coordinate_condition s.s.N ℂ}
    (hY : wit_100 s.H s.μ Λ Y) : (ex s.H Y *ᵥ b) i = 0 := by
  have G : PairedRepresentationBounds s.H s.μ (BasePointFreeForms d ℂ) := (complex_paired_representation_bounds s).map C
  have prime_exponent : wit_100 s.H s.μ Λ (C ∘ Y : complex_coordinate_condition _ (BasePointFreeForms d ℂ)) := filtration_chain_estimate hY fun i e => (congrArg C e).trans (map_zero _)
  obtain ⟨c, hc⟩ := frobenius_semilinear_generation hd int_109 inj (v := -(C ∘ Y)) (filtration_chain_estimate prime_exponent fun i => neg_eq_zero.2)
  obtain ⟨D, hD⟩ := exists_linear_combination_derivation c deriv_eval_eq_sum_linear_coeff_mul_deriv
  have e : D ∘ (-Z) = C ∘ Y := funext fun i => (map_neg D _).trans (by rw [hD, ← hc]; exact neg_neg _)
  have st : ∀ b : complex_coordinate_condition _ ℂ, D ((ex s.H (-Z) *ᵥ (C ∘ b)) i) = (ex s.H (-Z) *ᵥ (C ∘ (ad s.H.L ℂ Y *ᵥ b))) i := fun b => by
    have := congrFun (has_deriv_at_matrix_mul_vec D (ex s.H (-Z)) (C ∘ b)) i
    rwa [map_ex_eq_mul_ad G D (Z := -Z) (filtration_chain_estimate int_109 fun i => neg_eq_zero.2) (e ▸ prime_exponent), e, show D ∘ C ∘ b = 0 from funext fun j => by simp [hD, deriv_const_eq_zero],
      mulVec_zero, add_zero, ← mulVec_mulVec, map_matrix_ad, map_mul_vec_comp_eq_comp_mul_vec] at this
  have c0 : ∀ (b : complex_coordinate_condition _ ℂ) k, (ex s.H (-Z) *ᵥ (C ∘ b)) i ∈ power_series_ideal (Fin d) ℂ ^ (k + 1) → b i = 0 := fun b k h => by
    have := congrFun (map_mul_vec_comp_eq_comp_mul_vec constantCoeff (ex s.H (-Z)) (C ∘ b)) i
    rw [G.map_exp_sub_of_intertwines, show constantCoeff ∘ (-Z) = 0 from funext fun j => by simp [ScaledDerivationConditions],
      show ex s.H (0 : complex_coordinate_condition _ ℂ) = 1 by simp [ex, L.ad_zero_2], one_mulVec] at this
    exact (constantCoeff_C _).symm.trans (this.trans (mem_power_series_ideal_pow_iff.1 h 0 (by simp)))
  have h1 := derivation_mem_ideal_pow D _ h
  rw [st] at h1
  have h2 := derivation_mem_ideal_pow D _ h1
  rw [st] at h2
  simp only [ex, sq, add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, Pi.add_apply, Pi.smul_apply, c0 _ _ h, c0 _ _ h1,
    c0 _ 0 h2, smul_zero, add_zero]

theorem mem_automorphy_submodule_iff (ScaledDerivationConditions : ∀ i, constantCoeff (Z i) = 0) : automorphy_factor_submodule s Λ b ↔ ∃ c, FiniteComparisonData s Z b c := by
  classical
  refine ⟨fun h => ?_, fun ⟨c, h⟩ Y hY i w => not_imp_comm.1 fun z => frobenius_lift_approximation hd int_109 inj ScaledDerivationConditions ?_ (filtration_chain_estimate hY fun i => neg_eq_zero.2)⟩
  · refine (frobenius_semilinear_generation hd int_109 inj (v := fun i => if s.H.wt i ⬝ᵥ s.μ = -1 then (ex s.H (-Z) *ᵥ (C ∘ b)) i else 0) fun i z => ?_).imp
      fun c hc i w => by rw [← hc, if_pos w, sub_self]; exact zero_mem _
    obtain ⟨w, z⟩ := ite_ne_right_iff.1 z
    refine ⟨w, by_contra fun y => z ?_⟩
    let U : complex_coordinate_condition s.s.N (MvPolynomial (Fin s.s.N) ℂ) := fun a => if s.H.wt a ⬝ᵥ s.μ = -1 ∧ s.H.wt a ∈ Λ then .X a else 0
    have ev : ∀ {T : Type} [CommRing T] (τ : MvPolynomial (Fin s.s.N) ℂ →+* T), τ ((ex s.H (-U) *ᵥ (MvPolynomial.C ∘ b)) i) =
        (ex s.H (-(τ ∘ U)) *ᵥ (τ ∘ MvPolynomial.C ∘ b)) i := fun τ => by
      have := congrFun (map_mul_vec_comp_eq_comp_mul_vec τ (ex s.H (-U)) (MvPolynomial.C ∘ b)) i
      rw [((complex_paired_representation_bounds s).map MvPolynomial.C).map_exp_sub_of_intertwines, show τ ∘ (-U) = -(τ ∘ U) from funext fun j => map_neg τ _] at this
      exact this.symm
    have P0 : (ex s.H (-U) *ᵥ (MvPolynomial.C ∘ b)) i = 0 := MvPolynomial.funext fun x => by
      rw [ev, map_zero, show MvPolynomial.eval x ∘ MvPolynomial.C ∘ b = b from funext fun j => MvPolynomial.eval_C _]
      exact by_contra fun z => y (h _ (fun a e => by_contra fun n => e (by simp [U, n])) i w z)
    have := ev (MvPolynomial.eval₂Hom C Z)
    rw [P0, map_zero, show MvPolynomial.eval₂Hom C Z ∘ MvPolynomial.C ∘ b = C ∘ b from funext fun j =>
      MvPolynomial.eval₂Hom_C _ _ _, show MvPolynomial.eval₂Hom C Z ∘ U = Z from funext fun a => by
        simp only [U, Function.comp_apply]
        split_ifs with n
        · exact MvPolynomial.eval₂Hom_X' _ _ _
        · exact (map_zero _).trans (by_contra fun e => n (int_109 a (Ne.symm e)))] at this
    exact this.symm
  · simpa [show Z i = 0 from by_contra fun y => z (int_109 i y).2] using h i w
end

variable (d) in
abbrev ideal_tuple_condition := {ν : Fin d →₀ ℕ // ν.degree < 3}
instance : Fintype (ideal_tuple_condition d) := (Finsupp.finite_of_degree_lt 3).fintype
variable (s d) in
abbrev frame_kernel_comparison := {i // s.H.wt i ⬝ᵥ s.μ = -1} × ideal_tuple_condition d
variable (W) in
def M₁ : Matrix (frame_kernel_comparison s d) (Fin s.s.N) ℂ := of fun z a => coeff z.2.1 (ex s.H (-W) z.1.1 a)
variable (W) in
def M₂ : Matrix (frame_kernel_comparison s d) (Fin d × ideal_tuple_condition d) ℂ := of fun z y => coeff z.2.1 (monomial y.2.1 1 * deriv_eval_eq_sum_linear_coeff_mul_deriv y.1 (W z.1.1))
def exists_denominator_dual_derivation_basis (c : Fin d × ideal_tuple_condition d → ℂ) (j : Fin d) : BasePointFreeForms d ℂ := ∑ ν : ideal_tuple_condition d, C (c (j, ν)) * monomial ν.1 1
theorem comparison_iff_matrix_equation {c} : FiniteComparisonData s W a (exists_denominator_dual_derivation_basis c) ↔ M₁ W *ᵥ a = M₂ W *ᵥ c := by
  simp only [FiniteComparisonData, mem_power_series_ideal_pow_iff, funext_iff, Prod.forall, Subtype.forall, map_sub, sub_eq_zero, M₁, M₂, exists_denominator_dual_derivation_basis, mulVec, dotProduct, of_apply,
    map_sum, Function.comp_apply, coeff_mul_C, Finset.sum_mul, mul_assoc, coeff_C_mul, Fintype.sum_prod_type, mul_comm (c _)]
theorem comparison_of_equivalent_coefficients (c : Fin d → BasePointFreeForms d ℂ) : ∃ c', ∀ (W : complex_coordinate_condition s.s.N _) a, FiniteComparisonData s W a c → FiniteComparisonData s W a (exists_denominator_dual_derivation_basis c') := by
  refine ⟨fun y => coeff y.2.1 (c y.1), fun W a h i w => ?_⟩
  have := add_mem (h i w) (sum_mem (t := Finset.univ) fun j _ => Ideal.mul_mem_right (deriv_eval_eq_sum_linear_coeff_mul_deriv j (W i)) _
    (show c j - exists_denominator_dual_derivation_basis (fun y => coeff y.2.1 (c y.1)) j ∈ _ from mem_power_series_ideal_pow_iff.2 fun ν e => by
      rw [map_sub, exists_denominator_dual_derivation_basis, map_sum, Finset.sum_eq_single ⟨ν, e⟩ (fun ν' _ n => by
        rw [coeff_C_mul, coeff_monomial_ne fun e => n (Subtype.ext e.symm), mul_zero]) (by simp), coeff_C_mul,
        coeff_monomial_same, mul_one, sub_self]))
  simpa only [sub_mul, Finset.sum_sub_distrib, sub_add_sub_cancel] using this

variable (s d) in
theorem small : ∃ c : ℕ, ∀ (X : ℝ) (W : complex_coordinate_condition s.s.N (BasePointFreeForms d ℂ)), 2 ≤ X → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → tangent_size X ((W i).coeff ν)) →
    (∀ i j, tangent_size (X ^ c) (M₁ W i j)) ∧ ∀ i j, tangent_size (X ^ c) (M₂ W i j) := by
  let ι := {z : ℝ × complex_coordinate_condition s.s.N (BasePointFreeForms d ℂ) // 2 ≤ z.1 ∧ ∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → tangent_size z.1 ((z.2 i).coeff ν)}
  have hX : ∀ i : ι, 2 ≤ i.1.1 := fun i => i.2.1
  have a : ScaledAdjointWitness (AnalyticAutomorphyFactor (Fin d) (OrthogonalTripotentDecomposition hX) (3 + 1)) fun i => i.1.2 := fun a ν e =>
    ⟨1, fun i => by rw [pow_one]; exact i.2.2 a ν (Nat.le_of_lt_succ e)⟩
  have b := ScaledAdjointWitness.ad (H := s.H) (v := fun i : ι => -i.1.2) fun x => neg_mem (automorphy_factor_antitone (Nat.le_succ 3) (a x))
  have e : entrywise_intertwining_condition (AnalyticAutomorphyFactor (Fin d) (OrthogonalTripotentDecomposition hX) 3) fun i => ex s.H (-i.1.2) := fun x y => by
    simp only [ex, sq]
    exact add_mem (add_mem (matrix_function_condition_one x y) (b x y)) (mul_mem (inv_mem_analytic_automorphy_factor hX (b := fun _ => Ring.inverse 2) (ofNat_mem _ 2)
      (funext fun _ => (mul_comm _ _).trans ((complex_paired_representation_bounds s).map C).exists_rescaled_parameter_bounds)) (b.mul b x y))
  obtain ⟨c, hc⟩ := eventually_norm_sub_fderiv_le_second_variable hX (fun (z : frame_kernel_comparison s d × (Fin s.s.N ⊕ Fin d × ideal_tuple_condition d)) i => z.2.elim (M₁ i.1.2 z.1) (M₂ i.1.2 z.1)) (by
    rintro ⟨z, y | y⟩
    · exact e _ _ _ z.2.2
    · exact mul_mem (monomial_family_mem_automorphy_factor y.2.1 (one_mem _)) (pderiv_mem_analytic_automorphy_factor y.1 (a z.1.1)) _ z.2.2)
  exact ⟨c, fun X W h h' => ⟨fun i j => hc (i, .inl j) ⟨(X, W), h, h'⟩, fun i j => hc (i, .inr j) ⟨(X, W), h, h'⟩⟩⟩

theorem finsupp_comparison_of_core : bounded_kernel_presentation_of_series_data := fun s hs => by
  choose c hc using small s
  choose K hK using fun d => proj (frame_kernel_comparison s d) (Fin s.s.N) (Fin d × ideal_tuple_condition d)
  choose K' hK' using fun d => lift_unique_of_jacobian (frame_kernel_comparison s d ⊕ frame_kernel_comparison s d) (Fin s.s.N) (Fin d × ideal_tuple_condition d)
  obtain ⟨n, hn⟩ := Finite.exists_le fun d : Fin (s.s.N + 1) => c d + K d + K' d
  refine ⟨n, fun X Λ q W Z log_product_ratio_le_matrix_bound hq hW int_109 h0 inj f hW' => ?_⟩
  have n1 : c (det_linear_evaluations_eq_det_mul_det s Λ) + K (det_linear_evaluations_eq_det_mul_det s Λ) + K' (det_linear_evaluations_eq_det_mul_det s Λ) ≤ n :=
    hn ⟨det_linear_evaluations_eq_det_mul_det s Λ, Nat.lt_succ_of_le ((Finite.card_subtype_le _).trans (Nat.card_fin _).le)⟩
  have exists_minor_with_bounded_coordinates_1 : 1 ≤ X := by linarith
  have norm_sq_mul_pow_le_sum_of_squares : ∀ k : ℕ, c (det_linear_evaluations_eq_det_mul_det s Λ) + k ≤ n → k * X ^ c (det_linear_evaluations_eq_det_mul_det s Λ) ≤ X ^ n := fun k h => by
    linarith [exists_uniform_valuation_bound_of_is_algebraic log_product_ratio_le_matrix_bound k (c (det_linear_evaluations_eq_det_mul_det s Λ)), pow_le_pow_right₀ exists_minor_with_bounded_coordinates_1 h]
  have t1 := fun a c => finite_comparison_change_basis (a := a) (c := c) hq hW (polynomial_subspace_top_1 int_109) f
  have t2 := fun b => mem_automorphy_submodule_iff (b := b) rfl int_109 inj fun i => (h0 i).2
  obtain ⟨tez_100, twm_100⟩ := hc _ X W log_product_ratio_le_matrix_bound hW'
  refine ⟨?_, fun e hZ' i j => ?_⟩
  · obtain ⟨L, l1, exists_square_decomposition_of_quartic⟩ := hK _ _ _ _ (one_le_pow₀ exists_minor_with_bounded_coordinates_1) tez_100 twm_100
    refine ⟨L, fun i j => tangent_size_of_bounded_integer (mono (l1 i j) (norm_sq_mul_pow_le_sum_of_squares _ (by omega))) (by positivity), fun a => ?_⟩
    simp only [← exists_square_decomposition_of_quartic, ← comparison_iff_matrix_equation, t2, ← t1]
    exact ⟨fun ⟨c, h⟩ => (comparison_of_equivalent_coefficients c).imp fun _ e => e _ _ h, fun ⟨c, h⟩ => ⟨_, h⟩⟩
  obtain ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := hc _ X Z log_product_ratio_le_matrix_bound hZ'
  have q0 : tangent_size (X ^ c (det_linear_evaluations_eq_det_mul_det s Λ)) 0 := tangent_size_of_bounded_integer exists_bounded_local_ideal_expansion (by positivity)
  refine algebra_bound_mono (hK' _ _ (of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)))
    (fromRows (M₂ W) (M₂ Z)) (fun i => q i j) (one_le_pow₀ exists_minor_with_bounded_coordinates_1) ?_ ?_ (fun u => ?_) i) (norm_sq_mul_pow_le_sum_of_squares _ (by omega))
  · rintro (r | r) (_ | a)
    exacts [tez_100 _ _, q0, q0, map_zeta_ratio_inv_action _ _]
  · rintro (r | r) a
    exacts [twm_100 _ _, determinant_product_equations_of_fintype _ _]
  have m : of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)) *ᵥ u =
      Sum.elim (M₁ W *ᵥ Pi.single j (u none)) (M₁ Z *ᵥ (u ∘ some)) := funext (by
    clear * -
    rintro (r | r) <;> simp only [mulVec, dotProduct, Fintype.sum_option, Pi.single_apply, Sum.elim_inl, Sum.elim_inr, of_apply] <;>
      simp)
  have m' : (∀ i, u (some i) = u none * q i j) ↔ u ∘ some = q *ᵥ Pi.single j (u none) := by
    simp [funext_iff, mulVec, dotProduct, Pi.single_apply, mul_comm]
  simp only [m, m', fromRows_mulVec, Sum.elim_eq_iff, ← comparison_iff_matrix_equation]
  constructor
  · rintro ⟨c, h1, h2⟩
    refine sub_eq_zero.1 (hs _ fun Y hY i w => frobenius_lift_approximation rfl int_109 inj (fun i => (h0 i).2) ?_ (e ▸ hY))
    have := sub_mem (h2 i w) ((t1 _ _).1 h1 i w)
    rwa [sub_sub_sub_cancel_right, ← Pi.sub_apply, ← mulVec_sub, show C ∘ u ∘ some - C ∘ (q *ᵥ Pi.single j (u none)) =
      C ∘ (u ∘ some - q *ᵥ Pi.single j (u none)) from funext fun a => (map_sub _ _ _).symm] at this
  · intro h
    obtain ⟨c, h1⟩ := (t2 (u ∘ some)).1 fun _ _ _ _ _ => e ▸ trivial
    exact (comparison_of_equivalent_coefficients c).imp fun _ e => ⟨e _ _ ((t1 _ _).2 (h ▸ h1)), e _ _ h1⟩

end finite_scale_index.PadicLieComparison.analytic_slice_decomposition
