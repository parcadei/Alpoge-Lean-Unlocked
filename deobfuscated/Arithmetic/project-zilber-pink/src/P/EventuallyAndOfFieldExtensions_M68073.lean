import P.FieldRangeLeOfRatiosGenerate_M41910

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.N
open Matrix Complex Filter Topology finite_scale_index finite_scale_index.N finite_scale_index.N.AnalyticDerivatives MvPolynomial
open SiegelGeometry (WittCoordinateLift HomogeneousEliminationData)
open SiegelGeometry.Count_1 (matrix_intertwines_complexification polynomial_expression_bound_map_of_monomials Germ analytic_polynomial_comparison_1)
open finite_scale_index.N.AnalyticPolynomialMaps (polynomial_function_subalgebra field_range_le_of_ratios_generate)
open finite_scale_index.N.AnalyticDerivative_5 (transfer_derivation_bounds)

section
variable {A W Φ : Type} (ε : ℝ) (H : Φ → ℝ → A → W → Prop) (Res : Φ → A → W → Prop)
def prime_transform_condition (𝔊 : Set (A × W)) : Prop := ∃ C : ℝ, ∀ (f : Φ) (T : ℝ) (S : Finset A) (v : A → W), 1 ≤ T →
  (∀ p ∈ S, (p, v p) ∈ 𝔊 ∧ H f T p (v p)) → C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, Res f p (v p')
variable {ε H Res}
theorem prime_transform_condition.exists_ring_model_of_galois_rat_func {n : Type} [Fintype n] {𝔊 : n → Set (A × W)} (h : ∀ i, prime_transform_condition ε H Res (𝔊 i)) {h_arg_13473 : Set (A × W)}
    (hc : ∀ p ∈ h_arg_13473, ∃ i, p ∈ 𝔊 i) : prime_transform_condition ε H Res h_arg_13473 := by
  classical
  choose C hC using h
  refine ⟨∑ i, C i, fun f X S v hX hS hcard => ?_⟩
  have a1 : S.card ≤ ∑ i, (S.filter fun p => (p, v p) ∈ 𝔊 i).card := by
    refine le_trans (Finset.card_le_card fun p hp => ?_) Finset.card_biUnion_le
    obtain ⟨i, hi⟩ := hc _ (hS p hp).1
    exact Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_filter.2 ⟨hp, hi⟩⟩
  have a2 : ∑ i, C i * X ^ ε < ∑ i, ((S.filter fun p => (p, v p) ∈ 𝔊 i).card : ℝ) := by
    rw [← Finset.sum_mul]
    exact hcard.trans_le (by exact_mod_cast a1)
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt a2
  obtain ⟨p, hp, p', hp', hD⟩ := hC i f X _ v hX (fun p hp =>
    ⟨(Finset.mem_filter.1 hp).2, (hS p (Finset.mem_filter.1 hp).1).2⟩) hi
  exact ⟨p, (Finset.mem_filter.1 hp).1, p', (Finset.mem_filter.1 hp').1, hD⟩
end

section
variable {X σ κ : Type} {𝓡 : Subalgebra ℂ (X → ℂ)} {φ : X → σ → ℂ}
theorem eval_polynomial_mem_section_ring (h : local_section_family_1 𝓡 φ) (P : MvPolynomial σ ℂ) : (fun x => eval (φ x) P) ∈ 𝓡 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval_C]; exact 𝓡.algebraMap_mem c
  | add p q hp hq => simp only [map_add]; exact add_mem hp hq
  | mul_X p i hp => simp only [map_mul, eval_X]; exact mul_mem hp (h i)
theorem local_section_family_linear_map [Fintype σ] (h : local_section_family_1 𝓡 φ) (A : (σ → ℂ) →ₗ[ℂ] κ → ℂ) : local_section_family_1 𝓡 fun x => A (φ x) := by
  classical
  simpa only [← A.pi_apply_eq_sum_univ] using h.exists_equivariant_coordinate_algebra fun i => A fun j => if i = j then 1 else 0
theorem projection_mem_polynomial_subalgebra (i : σ) : (fun x => x i) ∈ polynomial_function_subalgebra σ := ⟨MvPolynomial.X i, fun _ => eval_X _⟩
variable (𝓡) in
def matrix_function_bound (Q : X → Prop) : Prop := ∃ (L : Type) (_ : Fintype L) (f : X → L → ℂ), local_section_family_1 𝓡 f ∧ ∀ x, Q x ↔ ∀ l, f x l = 0
theorem matrix_function_bound.eve_100 {Q Q' : X → Prop} (h : matrix_function_bound 𝓡 Q) (h' : matrix_function_bound 𝓡 Q') : matrix_function_bound 𝓡 fun x => Q x ∧ Q' x :=
  let ⟨_, _, f, a, b⟩ := h
  let ⟨_, _, f', a', b'⟩ := h'
  ⟨_, inferInstance, fun x => Sum.elim (f x) (f' x), Sum.rec a a', fun x => (and_congr (b x) (b' x)).trans
    (Sum.forall (p := fun l => Sum.elim (f x) (f' x) l = 0)).symm⟩
theorem matrix_bound_of_theta_conjugation [Fintype κ] {A : X → Matrix κ κ ℂ} (h : theta_conjugation_relation 𝓡 A) : matrix_function_bound 𝓡 fun x => A x = 0 :=
  ⟨κ × κ, inferInstance, fun x e => A x e.1 e.2, fun e => h e.1 e.2, fun x => Matrix.ext_iff.symm.trans
    (Prod.forall (p := fun e => A x e.1 e.2 = 0)).symm⟩
theorem weighted_matrix_function_bound {D : IsHypersurfacePresentation} {v : X → transform_compatible D.n ℂ} (h : theta_conjugation_relation 𝓡 v) (x₀ : complex_coordinate_condition D.n ℝ) : matrix_function_bound 𝓡 fun x => D.weighted_witt_matrix_condition (v x) x₀ :=
  (matrix_bound_of_theta_conjugation (((theta_conjugation_relation.const _).mul h).mul (theta_conjugation_relation.const _))).eve_100 (matrix_bound_of_theta_conjugation (((theta_conjugation_relation.const _).mul h).mul (theta_conjugation_relation.const _)))
theorem theta_relation_transfer {D : IsHypersurfacePresentation} {v : X → transform_compatible D.n ℂ} (h : theta_conjugation_relation 𝓡 v) : theta_conjugation_relation 𝓡 fun x => transfer_derivation_bounds (v x) := ((theta_conjugation_relation.const _).mul h.trdeg_of_independent_coordinate_polynomials).mul (theta_conjugation_relation.const _)
end

variable {K : ℕ} {κ : Type}
def complex_coordinate_admissibility (x : κ → ℂ) : Prop := ∀ k, x k ∈ (⊥ : Subring ℂ)
def linear_map_analytic_condition (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) : Prop := ∀ ζ, complex_coordinate_admissibility ζ → complex_coordinate_admissibility (A ζ)
def integer_matrix_linear_map (A : κ → Fin K → ℤ) : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ := (Matrix.of fun k j => (A k j : ℂ)).mulVecLin
theorem matrix_expression_eq_fraction_expression (A : κ → Fin K → ℤ) (s : Fin K → ℂ) : integer_matrix_linear_map A s = polynomial_expression_bound_map_of_monomials A s := rfl
theorem analytic_integer_matrix_map (A : κ → Fin K → ℤ) : linear_map_analytic_condition (integer_matrix_linear_map A) := fun ζ h k =>
  show ∑ j, (A k j : ℂ) * ζ j ∈ _ from sum_mem fun j _ => mul_mem (intCast_mem _ _) (h j)
theorem analytic_coordinate_single (j : Fin K) : complex_coordinate_admissibility (Pi.single j 1) := fun i => by
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]
def Box (c : ℝ) (ζ : Fin K → ℂ) : Prop := ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ c

theorem analytic_comparison_on_closure (h0 : analytic_polynomial_comparison_1) (δ : ℕ) {ι α : Type} (κ β : Type) [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
    {F : (Fin K → ℂ) → α → ℂ} {𝔉 : Set (Fin K → ℂ)} {c : ℝ} (box : ∀ ζ ∈ 𝔉, Box c ζ)
    (ana_103 : ∀ q ∈ closure (matrix_intertwines_complexification '' 𝔉), local_section_family_1 (analytic_at_subalgebra q) F) {CanonicalAnticommutationRelations : (ι → ℂ) → (Fin K → ℂ) → Prop}
    (hR : matrix_function_bound (polynomial_function_subalgebra (ι ⊕ Fin K)) fun x => CanonicalAnticommutationRelations (fun e => x (.inl e)) fun j => x (.inr j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ (T : ℝ) (S : Finset (Fin K → ℂ)) (v : (Fin K → ℂ) → ι → ℤ) (f : β → MvPolynomial α ℂ), 1 ≤ T →
      (∀ k, (f k).totalDegree ≤ δ) →
      (∀ p ∈ S, p ∈ 𝔉 ∧ (∀ k, eval (F (matrix_intertwines_complexification p)) (f k) = 0) ∧ CanonicalAnticommutationRelations (fun e => v p e) p ∧ ∀ e, |(v p e : ℝ)| ≤ T) →
      (∀ p' ∈ S, ∃ A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ, linear_map_analytic_condition A ∧ (∀ j k, ‖A (Pi.single j 1) k‖ ≤ T) ∧
        (∀ s ζ, A s = 0 → CanonicalAnticommutationRelations (fun e => v p' e) ζ → CanonicalAnticommutationRelations (fun e => v p' e) (ζ + s)) ∧
        ∀ p ∈ S, CanonicalAnticommutationRelations (fun e => v p' e) p → ∀ k, ‖A p k‖ ≤ T) →
      C * T ^ ε < S.card → ∃ p ∈ S, ∃ p' ∈ S, Germ (fun d ζ => (∀ k, eval (F (matrix_intertwines_complexification ζ)) (f k) = 0) ∧ CanonicalAnticommutationRelations d ζ) (v p') p := by
  classical
  obtain ⟨L, _, r, r1, r2⟩ := hR
  choose R hR using r1
  obtain rfl : CanonicalAnticommutationRelations = SiegelGeometry.Count_1.Bou_100 R := funext fun d => funext fun ζ => propext ((r2 (Sum.elim d ζ)).trans
    (forall_congr' fun l => Eq.congr_left (hR l _).symm))
  let J : Finset (α →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => δ)
  obtain ⟨C, hC⟩ := h0 K (Finset.univ.sup fun l => (R l).totalDegree) ι L κ J β (fun b x => ∏ k, F x k ^ b.1 k) 𝔉 c box
    (fun q hq b => Finset.analyticAt_fun_prod _ fun k _ => AnalyticAt.fun_pow (ana_103 q hq k) _) ε hε
  refine ⟨C, fun T S v f hT hf hS hA hc => ?_⟩
  have hE : ∀ ζ, (∀ k, eval (F (matrix_intertwines_complexification ζ)) (f k) = 0) ↔ SiegelGeometry.Count_1.BlockNormalFormConditions (fun (b : J) x => ∏ k, F x k ^ b.1 k)
      (fun k b => (f k).coeff b.1) ζ := fun ζ => forall_congr' fun k => by
    rw [eval_eq', Finset.sum_subset (s₂ := J) (fun b hb => Finset.mem_Iic.2 fun i =>
      ((monomial_le_degreeOf i hb).trans (degreeOf_le_totalDegree _ i)).trans (hf k))
      (fun b _ hb => by rw [notMem_support_iff.1 hb, zero_mul]), ← Finset.sum_coe_sort J]
  simp only [hE] at hS ⊢
  refine hC T S v _ R hT (fun l => Finset.le_sup (f := fun l => (R l).totalDegree) (Finset.mem_univ l)) hS
    (fun p' hp' => ?_) hc
  obtain ⟨A, a1, a2, a3, le_one_sub_inv_mul⟩ := hA p' hp'
  choose B hB using fun k j => Subring.mem_bot.1 (a1 _ (analytic_coordinate_single j) k)
  obtain rfl : A = integer_matrix_linear_map B := LinearMap.pi_ext' fun j => LinearMap.ext_ring (funext fun k => by simpa [integer_matrix_linear_map] using (hB k j).symm)
  exact ⟨B, fun k j => by simpa [← hB] using a2 j k, a3, fun p hp h =>
    (pi_norm_le_iff_of_nonneg (by linarith)).2 (le_one_sub_inv_mul p hp h)⟩

structure ThetaRestrictionData {G : ℕ} {α : Type} (θ : WittCoordinateLift G → α → ℂ) (Λ : (Fin K → ℂ) →ₗ[ℂ] WittCoordinateLift G) (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) (c₀ : κ → ℂ)
    (𝔉 : Set (Fin K → ℂ)) (c : ℝ) (F : (Fin K → ℂ) → α → ℂ) : Prop where
  int : (∀ ζ, complex_coordinate_admissibility ζ → ∀ a b, Λ ζ a b ∈ (⊥ : Subring ℂ)) ∧ linear_map_analytic_condition A
  auxiliary_polynomial_substitution_1 : ∀ ζ, (Λ ζ).IsSymm
  inj : Set.InjOn Λ {ζ | A ζ = c₀}
  box : ∀ ζ ∈ 𝔉, A ζ = c₀ ∧ Box c ζ
  par : ∀ ζ, HomogeneousEliminationData (F (matrix_intertwines_complexification ζ)) (θ (Λ ζ))
  ana_103 : ∀ q ∈ closure (matrix_intertwines_complexification '' 𝔉), local_section_family_1 (analytic_at_subalgebra q) F
def valuation_intertwining_error_le {G : ℕ} {α : Type} (θ : WittCoordinateLift G → α → ℂ) (𝔊 : Set (WittCoordinateLift G)) : Prop := ∃ (K : ℕ) (κ : Type) (_ : Fintype κ), ∃ Λ A c₀ 𝔉 c F,
  ThetaRestrictionData (K := K) (κ := κ) θ Λ A c₀ 𝔉 c F ∧ 𝔊 ⊆ Λ '' 𝔉
structure LocalCoordinateParametrization {D : IsHypersurfacePresentation} {α : Type} (θ : complex_coordinate_condition D.n ℝ → α → ℂ) (x₀ : complex_coordinate_condition D.n ℝ) (G : (Fin K → ℂ) → transform_compatible D.n ℂ)
    (Z : (Fin K → ℂ) →ₗ[ℂ] complex_coordinate_condition D.n ℂ) (A : (Fin K → ℂ) →ₗ[ℂ] κ → ℂ) (𝔉 : Set (Fin K → ℂ)) (c : ℝ)
    (F : (Fin K → ℂ) → α → ℂ) : Prop where
  mem : x₀ ∈ D.X
  int : linear_map_analytic_condition Z ∧ linear_map_analytic_condition A
  pm : ∀ (X : Type) (𝓡 : Subalgebra ℂ (X → ℂ)) ζ, local_section_family_1 𝓡 ζ → theta_conjugation_relation 𝓡 fun x => G (ζ x)
  aut : ∀ ζ, ProductFieldAutomorphism D (G ζ)
  add : ∀ ζ s, A s = 0 → G (ζ + s) = D.e2 (Z s) * G ζ
  box : ∀ ζ ∈ 𝔉, Box c ζ ∧ (∀ k, ‖A ζ k‖ ≤ c) ∧ ‖Z ζ + (2 * I) • block_mem_lie_algebra_iff (field_range_le_of_ratios_generate (G ζ) x₀)‖ ≤ c ∧ real_pair_transform_condition D (G ζ) x₀ (field_range_le_of_ratios_generate (G ζ) x₀)
  loc : ∀ p ∈ 𝔉, ∀ᶠ ζ in 𝓝 p, (real_pair_transform_condition D (G ζ) x₀ (field_range_le_of_ratios_generate (G p) x₀) → ζ = p) ∧ ∀ y, real_pair_transform_condition D (G ζ) x₀ y → HomogeneousEliminationData (F (matrix_intertwines_complexification ζ)) (θ y)
  ana_103 : ∀ q ∈ closure (matrix_intertwines_complexification '' 𝔉), local_section_family_1 (analytic_at_subalgebra q) F
def DirectSumDecomposition {D : IsHypersurfacePresentation} {α : Type} (θ : complex_coordinate_condition D.n ℝ → α → ℂ) (𝔊 : Set (complex_coordinate_condition D.n ℝ)) : Prop := ∃ (K : ℕ) (κ : Type) (_ : Fintype κ),
  ∃ x₀ G Z A 𝔉 c F, LocalCoordinateParametrization (K := K) (κ := κ) θ x₀ G Z A 𝔉 c F ∧ 𝔊 ⊆ (fun ζ => field_range_le_of_ratios_generate (G ζ) x₀) '' 𝔉
end ArithmeticMatrix.N
