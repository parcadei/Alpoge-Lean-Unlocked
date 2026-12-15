module
public import P.AuxiliaryCondition_M10469
public import P.WeightSingle_M81211

@[expose] public section

noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Loc
namespace arithmetic_system_criterion
open Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.Core

theorem complexify_bivariate_identity {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (F : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (normalized_residue_map c (X : ι → MvPolynomial ι ℤ) F) = normalized_residue_map c x F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [normalized_residue_map]
  | add F G hF hG => simp only [map_add, hF, hG]
  | mul_X F v hF =>
    rw [map_mul, map_mul, map_mul, hF]
    rcases v with g | l <;> simp [normalized_residue_map]

theorem cyclotomic_weight_estimate (hG : cyclotomic_coordinate_condition) (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (hn : 0 < n)
    (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n) (K : ℝ)
    (h : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) Ω] [CharP Ω p]
      (x : WittCoordinateLift p (σ ⊕ ν) Ω), (aeval x D).coeff 0 ≠ 0 →
      ∃ R ∈ weight_filtration_1 p (fun _ : ζ => n) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 K, ∃ y : WittCoordinateLift p ζ Ω,
        (∀ w, aeval x D * y w = aeval x (b w)) ∧
        ev _ _ (fun l => x (.inl l)) Q₀ = (x (.inr i)).coeff 0 ^ p ^ (n - 1) * ev _ _ y R) :
    ∃ R ∈ weight_filtration_1 p (fun _ : ζ => n) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 K, local_atlas_condition p n D b i Q₀ R := by
  classical
  let A := Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ ⊕ ν => n
  let Ω := AlgebraicClosure (FractionRing A)
  let j : A →ₐ[Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p] Ω :=
    (IsScalarTower.toAlgHom (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (FractionRing A) Ω).comp
      (IsScalarTower.toAlgHom (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) A (FractionRing A))
  have hj : Function.Injective j := fun a b hab =>
    IsFractionRing.injective A (FractionRing A) ((algebraMap (FractionRing A) Ω).injective hab)
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) Ω).injective p
  by_cases hD : (aeval (WittCoordinateLift.map j.toRingHom (exists_universal_support_polynomial p _ (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p))) D).coeff 0 = 0
  · exact ⟨0, zero_mem _, hG p n D b i Q₀ 0 Ω j 0 hn hj (Or.inl hD)⟩
  · obtain ⟨R, hR, y, hy, hq⟩ := h Ω _ hD
    exact ⟨R, hR, hG p n D b i Q₀ R Ω j y hn hj (Or.inr ⟨hy, hq⟩)⟩


theorem eval_reindex_relation_terms {p : ℕ} [Fact p.Prime] {K ι κ : Type} [CommRing K] {dep : ι → ℕ} {h_loc_2562 : κ → ℕ} {S : Type}
    [CommRing S] [Algebra K S] (φ : κ → ι) (h : ∀ k, h_loc_2562 k = dep (φ k)) (z : WittCoordinateLift p ι S) (Q : Pol_101 K h_loc_2562) :
    ev K dep z (rename (MultivariatePolynomials_1.map_val_1 φ h) Q) = ev K h_loc_2562 (fun k => z (φ k)) Q := by
  rw [ev, ev, aeval_rename]
  rfl

abbrev PolynomialVariable (σ φ : Type) (M : Option φ → ℕ) : Type := (Σ f : Option φ, Fin (M f)) ⊕ (σ ⊕ Unit)

section Data
variable {γ σ ν ζ φ : Type} [Fintype φ] {δ : ℕ} (D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ)
  (N M : Option φ → ℕ) (b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ)

def period_variable : γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ) := .inr (.inr (.inr (.inl ())))

def period_map_polynomial : MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ := ∏ f, D' f ^ (N f + 1)

def exists_common_polynomial_denominator : MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ := X period_variable * period_map_polynomial D' N

open Classical in
def auxiliary_variable_polynomial_transform (f : Option φ) : PolynomialVariable σ φ M → MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ :=
  Sum.elim (fun s => if s.1 = f then X period_variable * b' s.1 s.2 * D' s.1 * ∏ f' ∈ Finset.univ.erase s.1, D' f' ^ (N f' + 1) else 0)
    fun _ => 0

def paired_bounds_of_iterate_le : PolynomialVariable σ φ M → MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun l => exists_common_polynomial_denominator D' N * X (.inr (.inl l))) fun _ => period_map_polynomial D' N)

end Data

section DifferentialExactness
variable {γ σ ν ζ φ : Type} [Fintype φ] {δ : ℕ} (D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ)
  (N M : Option φ → ℕ) (b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ) (c : γ → ℤ)

theorem normalized_residue_product {S : Type} [CommRing S] (x : σ ⊕ NilpotentPeriodMap ν ζ φ δ → S) :
    normalized_residue_map c x (exists_common_polynomial_denominator D' N) = x (.inr (.inr (.inl ()))) * ∏ f, normalized_residue_map c x (D' f) ^ (N f + 1) := by
  simp only [exists_common_polynomial_denominator, period_map_polynomial, period_variable, normalized_residue_map, map_mul, map_prod, map_pow, eval₂Hom_X', Sum.elim_inr]

theorem denominator_coeff_zero_ne_zero {p : ℕ} [Fact p.Prime] {Ω : Type} [CommRing Ω] [IsDomain Ω] (x : WittCoordinateLift p (σ ⊕ NilpotentPeriodMap ν ζ φ δ) Ω)
    (h : (normalized_residue_map c x (exists_common_polynomial_denominator D' N)).coeff 0 ≠ 0) :
    (x (.inr (.inr (.inl ())))).coeff 0 ≠ 0 ∧ ∀ f, (normalized_residue_map c x (D' f)).coeff 0 ≠ 0 := by
  have key : ∀ a : WittVector p Ω, a.coeff 0 = WittVector.constantCoeff a := fun _ => rfl
  rw [normalized_residue_product, key, map_mul, map_prod] at h
  refine ⟨by rw [key]; exact left_ne_zero_of_mul h, fun f => ?_⟩
  have h2 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) f (Finset.mem_univ f)
  rw [map_pow] at h2
  rw [key]
  exact ne_zero_pow (Nat.succ_ne_zero _) h2

theorem cyclotomic_coordinate_estimate (hG : cyclotomic_coordinate_condition) {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : 0 < n) (f : Option φ)
    (Q₀ : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n) (K : ℝ)
    (hprime : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) Ω] [CharP Ω p]
      (x : WittCoordinateLift p (σ ⊕ NilpotentPeriodMap ν ζ φ δ) Ω) (r : WittCoordinateLift p (Fin (M f)) Ω),
      (normalized_residue_map c x (D' f)).coeff 0 ≠ 0 → (∀ a, normalized_residue_map c x (D' f) ^ N f * r a = normalized_residue_map c x (b' f a)) →
      ∃ R' ∈ weight_filtration_1 p (fun _ : Fin (M f) => n) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 K,
        ev _ _ (fun l => x (.inl l)) Q₀ = (x (slice_intersection_dimension_bound f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R') :
    ∃ R ∈ weight_filtration_1 p (fun _ : PolynomialVariable σ φ M => n) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 K,
      local_atlas_condition p n (normalized_residue_map c X (exists_common_polynomial_denominator D' N)) (fun w => normalized_residue_map c X (auxiliary_variable_polynomial_transform D' N M b' f w)) (.inr (.inr (f, .inr (.inr 1)))) Q₀ R := by
  classical
  refine cyclotomic_weight_estimate hG p n hn _ _ _ Q₀ K ?_
  intro Ω _ _ _ _ x hx
  rw [complexify_bivariate_identity] at hx
  obtain ⟨-, hd⟩ := denominator_coeff_zero_ne_zero D' N c x hx
  have hu : ∀ g, IsUnit (normalized_residue_map c x (D' g)) := fun g => WittVector.isUnit_of_coeff_zero_ne_zero _ (hd g)
  let r : ∀ g, Fin (M g) → WittVector p Ω := fun g a => Ring.inverse (normalized_residue_map c x (D' g)) ^ N g * normalized_residue_map c x (b' g a)
  have hr : ∀ g a, normalized_residue_map c x (D' g) ^ N g * r g a = normalized_residue_map c x (b' g a) := fun g a => by
    simp only [r]
    rw [← mul_assoc, ← mul_pow, Ring.mul_inverse_cancel _ (hu g), one_pow, one_mul]
  obtain ⟨R', hR', hq⟩ := hprime Ω x (r f) (hd f) (hr f)
  refine ⟨rename (MultivariatePolynomials_1.map_val_1 (fun a : Fin (M f) => (Sum.inl ⟨f, a⟩ : PolynomialVariable σ φ M)) fun _ => rfl) R',
    MultivariatePolynomials_1.rename_mem_weight_filtration (φ := fun a : Fin (M f) => (Sum.inl ⟨f, a⟩ : PolynomialVariable σ φ M)) (fun _ => rfl) hR', Sum.elim (fun s => if s.1 = f then r s.1 s.2 else 0) 0, ?_, ?_⟩
  · rintro (⟨g, a⟩ | w)
    · simp only [complexify_bivariate_identity, auxiliary_variable_polynomial_transform, Sum.elim_inl]
      split_ifs with hg
      · subst hg
        rw [map_mul, map_mul, map_mul, map_prod, normalized_residue_product, ← Finset.mul_prod_erase _ _ (Finset.mem_univ g)]
        have h1 := hr g a
        simp only [normalized_residue_map] at h1
        simp only [normalized_residue_map, eval₂Hom_X', period_variable, Sum.elim_inr, map_pow]
        rw [← h1]
        ring
      · simp
    · simp [auxiliary_variable_polynomial_transform]
  · rw [eval_reindex_relation_terms, hq]
    have e : (fun a => (Sum.elim (fun s : Σ g, Fin (M g) => if s.1 = f then r s.1 s.2 else 0) 0
        (Sum.inl ⟨f, a⟩ : PolynomialVariable σ φ M) : WittVector p Ω)) = r f := by
      funext a
      simp
    rw [e]
    rfl

theorem exists_weight_filtration_representative (hG : cyclotomic_coordinate_condition) {p : ℕ} [Fact p.Prime] (n : ℕ) (hn : 0 < n)
    (Q₀ : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n) (k : ℝ) (hQ : Q₀ ∈ weight_filtration_1 p _ (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k) :
    ∃ R ∈ weight_filtration_1 p (fun _ : PolynomialVariable σ φ M => n) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k + 1),
      local_atlas_condition p n (normalized_residue_map c X (exists_common_polynomial_denominator D' N)) (fun w => normalized_residue_map c X (paired_bounds_of_iterate_le D' N M w)) (.inr (.inl ())) Q₀ R := by
  classical
  refine cyclotomic_weight_estimate hG p n hn _ _ _ Q₀ (k + 1) ?_
  intro Ω _ _ _ _ x hx
  rw [complexify_bivariate_identity] at hx
  obtain ⟨hu0, -⟩ := denominator_coeff_zero_ne_zero D' N c x hx
  have hu := WittVector.isUnit_of_coeff_zero_ne_zero _ hu0
  let v : RelationTerm fun _ : PolynomialVariable σ φ M => n := ⟨(Sum.inr (Sum.inr ()), 0), hn⟩
  refine ⟨rename (MultivariatePolynomials_1.map_val_1 (fun l : σ => (Sum.inr (Sum.inl l) : PolynomialVariable σ φ M)) fun _ => rfl) Q₀ *
    X v ^ p ^ (n - 1), ?_,
    Sum.elim 0 (Sum.elim (fun l => x (.inl l)) fun _ => Ring.inverse (x (.inr (.inr (.inl ()))))), ?_, ?_⟩
  · have e : ((p ^ (n - 1) : ℕ) : ℝ) * ((1 : PolynomialVariable σ φ M → ℝ) v.1.1 * exists_monic_division_degree_bound p v) = 1 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      simp only [exists_monic_division_degree_bound, v, Pi.one_apply, one_mul, Nat.cast_pow]
      field_simp
      simp only [Nat.add_sub_cancel]
      ring
    have h1 : rename (MultivariatePolynomials_1.map_val_1 (fun l : σ => (Sum.inr (Sum.inl l) : PolynomialVariable σ φ M)) fun _ => rfl) Q₀ ∈
        weight_filtration_1 p (fun _ : PolynomialVariable σ φ M => n) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 k :=
      MultivariatePolynomials_1.rename_mem_weight_filtration (φ := fun l : σ => (Sum.inr (Sum.inl l) : PolynomialVariable σ φ M)) (fun _ => rfl) hQ
    have h2 : (X v ^ p ^ (n - 1) : Pol_101 (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : PolynomialVariable σ φ M => n) ∈
        weight_filtration_1 p (fun _ : PolynomialVariable σ φ M => n) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (((p ^ (n - 1) : ℕ) : ℝ) * ((1 : PolynomialVariable σ φ M → ℝ) v.1.1 * exists_monic_division_degree_bound p v)) :=
      MultivariatePolynomials_1.mem_weight_filtration_of_mem_unit_submodule (MultivariatePolynomials_1.weighted_coordinate_mem v (p ^ (n - 1)))
    have h := mul_mem_weight_filtration_add_2 h1 h2
    rwa [e] at h
  · rintro (s | l | w)
    · simp [paired_bounds_of_iterate_le]
    · simp only [paired_bounds_of_iterate_le, Sum.elim_inr, Sum.elim_inl, complexify_bivariate_identity, map_mul]
      simp [normalized_residue_map]
    · simp only [paired_bounds_of_iterate_le, Sum.elim_inr]
      rw [complexify_bivariate_identity, complexify_bivariate_identity, normalized_residue_product, period_map_polynomial, map_prod]
      simp only [map_pow]
      rw [mul_comm (x _), mul_assoc, Ring.mul_inverse_cancel _ hu, mul_one]
  · have hinv : (x (.inr (.inr (.inl ())))).coeff 0 * (Ring.inverse (x (.inr (.inr (.inl ()))))).coeff 0 = 1 := by
      rw [← WittVector.mul_coeff_zero, Ring.mul_inverse_cancel _ hu, WittVector.one_coeff_zero]
    rw [map_mul, map_pow, eval_reindex_relation_terms, ev_variable]
    simp only [v, Sum.elim_inr, Sum.elim_inl]
    rw [← mul_assoc, mul_comm (_ ^ _), mul_assoc, ← mul_pow, hinv, one_pow, mul_one]

end DifferentialExactness

section independent_ratios_iff_of_scalar_extension
variable {γ σ ν ζ φ : Type} [Fintype φ] {δ : ℕ} (D' : Option φ → MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ)
  (N M : Option φ → ℕ) (b' : ∀ f, Fin (M f) → MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ) (c : γ → ℤ)
  (t : σ ⊕ NilpotentPeriodMap ν ζ φ δ → ℚ)

open Classical in
theorem normalized_residue_map_formula (hu : t (.inr (.inr (.inl ()))) = 1) (hD : ∀ f, normalized_residue_map c t (D' f) ≠ 0) (f : Option φ)
    (s : Σ g, Fin (M g)) : normalized_residue_map c t (auxiliary_variable_polynomial_transform D' N M b' f (.inl s)) / normalized_residue_map c t (exists_common_polynomial_denominator D' N) =
      if s.1 = f then normalized_residue_map c t (b' s.1 s.2) / normalized_residue_map c t (D' s.1) ^ N s.1 else 0 := by
  classical
  simp only [auxiliary_variable_polynomial_transform, Sum.elim_inl]
  split_ifs with h
  · rw [normalized_residue_product, hu, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s.1)]
    simp only [map_mul, map_prod, map_pow, normalized_residue_map, eval₂Hom_X', period_variable, Sum.elim_inr, hu]
    have h1 : ∏ f' ∈ Finset.univ.erase s.1, (eval₂Hom (Int.castRingHom ℚ) (Sum.elim (fun g => (c g : ℚ)) t)) (D' f') ^ (N f' + 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f' _ => pow_ne_zero _ (hD f')
    have h2 := hD s.1
    simp only [normalized_residue_map] at h2
    field_simp
    ring
  · simp

theorem normalized_quotient_eq_coordinate (hd : normalized_residue_map c t (exists_common_polynomial_denominator D' N) ≠ 0) (l : σ) :
    normalized_residue_map c t (paired_bounds_of_iterate_le D' N M (.inr (.inl l))) / normalized_residue_map c t (exists_common_polynomial_denominator D' N) = t (.inl l) := by
  simp only [paired_bounds_of_iterate_le, Sum.elim_inr, Sum.elim_inl, map_mul]
  rw [mul_div_right_comm, div_self hd, one_mul]
  simp [normalized_residue_map]

theorem normalized_quotient_eq_one (hu : t (.inr (.inr (.inl ()))) = 1) (hd : normalized_residue_map c t (exists_common_polynomial_denominator D' N) ≠ 0) :
    normalized_residue_map c t (paired_bounds_of_iterate_le D' N M (.inr (.inr ()))) / normalized_residue_map c t (exists_common_polynomial_denominator D' N) = 1 := by
  have e : normalized_residue_map c t (exists_common_polynomial_denominator D' N) = normalized_residue_map c t (period_map_polynomial D' N) := by
    rw [exists_common_polynomial_denominator, map_mul]
    simp [normalized_residue_map, period_variable, hu]
  simp only [paired_bounds_of_iterate_le, Sum.elim_inr]
  rw [e] at hd ⊢
  exact div_self hd

end independent_ratios_iff_of_scalar_extension

theorem mem_weight_filtration_mono_2 {p : ℕ} {ι K : Type} [CommRing K] {dep : ι → ℕ} {ω : ι → ℝ} {a b : ℝ} (hab : a ≤ b)
    {Q : Pol_101 K dep} (h : Q ∈ weight_filtration_1 p dep K ω a) : Q ∈ weight_filtration_1 p dep K ω b :=
  fun _ hm => le_trans (h hm) hab

theorem negligible_height_mono {ι : Type} {k k' Q : ℕ} {J : ℝ} {F : MvPolynomial ι ℤ} (hk : k ≤ k') (h : has_negligible_height k Q J F) :
    has_negligible_height k' Q J F := by
  obtain ⟨h1, h2⟩ := h
  exact ⟨h1.trans hk, h2⟩

theorem le_exp_of_mul_log_le {a J Q : ℝ} (hQ : 0 < Q) (h : Q * Real.log (max 1 a) ≤ J) : a ≤ Real.exp (J / Q) := by
  have h1 : Real.log (max 1 a) ≤ J / Q := by rw [le_div_iff₀ hQ]; linarith
  calc a ≤ max 1 a := le_max_right _ _
    _ = Real.exp (Real.log (max 1 a)) := (Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.2 h1

end arithmetic_system_criterion

open arithmetic_system_criterion Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.Core in
theorem arithmetic_system_criterion_holds : arithmetic_system_criterion := by
  classical
  intro h_arg_4990 h_loc_9444 filtered_interpolant finite_point_modification h_loc_8050 h_le_1859 h_loc_22416 δ n hn
  obtain ⟨isa_101, h_loc_24499⟩ := h_loc_9444 δ n
  refine ⟨δ * (δ + 1) ^ 4 * (isa_101 + 1), ?_⟩
  intro γ σ ν η ζ φ _ _ _ _ _ _ 𝒜 infinite_place_bounds_1 k hk h_loc_999 h_arg_7604
  have hC : ∀ f : Option φ, ∃ (D' : MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ) (M N : ℕ)
      (b : Fin M → MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ), polynomial_list_bound (period_polynomial_bounds 𝒜 δ f) (isa_101 * infinite_place_bounds_1) (mul_106 isa_101 infinite_place_bounds_1 k) D' N b :=
    fun f => h_arg_4990 _ _ _ (period_polynomial_bounds 𝒜 δ f) _ _ (𝒜.monic.1.map _) fun i => (𝒜.monic.2 _ i).map _
  choose D' M N b' h_loc_16015 using hC
  have hk₂ : 0 < mul_106 isa_101 infinite_place_bounds_1 k := Nat.succ_pos _
  have h_monic_44 := fun g : φ => filtered_interpolant γ σ ν η ζ φ 𝒜 δ k (isa_101 * infinite_place_bounds_1) (mul_106 isa_101 infinite_place_bounds_1 k) (M (some g)) (N (some g)) g
    (D' (some g)) (b' (some g)) hk₂ (h_loc_16015 (some g))
  choose upper_half_plane_twist hF using h_monic_44
  obtain ⟨even_height_reindex, hI⟩ := finite_point_modification γ σ ν η ζ φ 𝒜 δ k (isa_101 * infinite_place_bounds_1) (mul_106 isa_101 infinite_place_bounds_1 k) (M none) (N none) (D' none) (b' none) hk₂
    (h_loc_16015 none)
  let h_loc_11901 : Option (Option φ) → PolynomialVariable σ φ M → MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ := fun o =>
    o.elim (auxiliary_variable_polynomial_transform D' N M b' none) fun o' => o'.elim (paired_bounds_of_iterate_le D' N M) fun g => auxiliary_variable_polynomial_transform D' N M b' (some g)
  let h_loc_10878 : Option (Option φ) → NilpotentPeriodMap ν ζ φ δ := fun o =>
    o.elim (.inr (.inr (none, .inr (.inr 1)))) fun o' => o'.elim (.inr (.inl ())) fun g => .inr (.inr (some g, .inr (.inr 1)))
  let exists_integral_polynomial_lifts : Option (Option (Option φ) × PolynomialVariable σ φ M) → MvPolynomial (γ ⊕ (σ ⊕ NilpotentPeriodMap ν ζ φ δ)) ℤ := fun o =>
    o.elim (exists_common_polynomial_denominator D' N) fun w => h_loc_11901 w.1 w.2
  choose integer_component_hom hS using fun i => h_le_1859 γ (σ ⊕ NilpotentPeriodMap ν ζ φ δ) (exists_integral_polynomial_lifts i)
  set k' := 2 * k + 2 * mul_106 isa_101 infinite_place_bounds_1 k + 2 + ∑ g, upper_half_plane_twist g + even_height_reindex + ∑ i, integer_component_hom i with hk'
  have h_loc_4649 : ∀ g, upper_half_plane_twist g ≤ k' := fun g => by
    have := Finset.single_le_sum (f := upper_half_plane_twist) (fun _ _ => Nat.zero_le _) (Finset.mem_univ g); omega
  have h_mem_802 : ∀ i, integer_component_hom i ≤ k' := fun i => by
    have := Finset.single_le_sum (f := integer_component_hom) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
  obtain ⟨κ, hκ⟩ := h_loc_22416 σ (NilpotentPeriodMap ν ζ φ δ) (PolynomialVariable σ φ M) (Option φ) n k' hn (by omega)
  refine ⟨κ, fun m => ?_⟩
  obtain ⟨J₀', Q', h_loc_14065⟩ := hκ m
  choose h_arg_10834 uniform_recursive_witness_bound hS' using fun i => hS i Q'
  refine ⟨J₀' + 2 * k + 2 * Q' * even_height_reindex + 1 + ∑ i, h_arg_10834 i, 2 * Q' * even_height_reindex + 1 + ∑ i, uniform_recursive_witness_bound i, ?_⟩
  intro J c t entrywise_intertwining_condition blo_104 hc h_loc_22819 h_loc_3150 hD0 hsep hM hMb L _ _ _ ϑ Ps cls w τ h_loc_19729 hWs h_arg_5096 theta_pos_1 hbv hPs h_loc_1950 h_arg_2134 hyv bounded_specialize_integer_variables
    h_loc_4271 complex_function_pairing
  set FilteredSectionBounds : ℝ := ((2 * Q' * even_height_reindex + 1 + ∑ i, uniform_recursive_witness_bound i : ℕ) : ℝ) with h_arg_8476
  have hJ' := blo_104
  push_cast at hJ'
  have h_le_3003 : 0 ≤ ∑ i, (h_arg_10834 i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h_le_313 : 0 ≤ ∑ i, (uniform_recursive_witness_bound i : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h_ne_zero_301 : (0 : ℝ) ≤ Q' * even_height_reindex := by positivity
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hJ1 : 1 ≤ J := by linarith
  have h_loc_16021 : 0 ≤ J := by linarith
  have h_loc_3705 : 1 ≤ FilteredSectionBounds := by rw [h_arg_8476]; push_cast; linarith
  have h_lt_421 : 0 < FilteredSectionBounds := by linarith
  have mul_map_div_of_fixed : ∀ z : ℤ, 0 ≤ derivation_finset_prod z := fun z => Real.log_nonneg (le_max_left _ _)
  have h_loc_7048 : ∀ g, derivation_finset_prod (c g) ≤ J := fun g => le_trans (le_mul_of_one_le_left (mul_map_div_of_fixed _) h_loc_3705) (hc g)
  have h_lt_508 : ∀ i, (uniform_recursive_witness_bound i : ℝ) ≤ FilteredSectionBounds := fun i => by
    rw [h_arg_8476]
    exact_mod_cast (by have := Finset.single_le_sum (f := uniform_recursive_witness_bound) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega)
  have h_loc_8545 : ∀ i, (h_arg_10834 i : ℝ) ≤ J := fun i => by
    have := Finset.single_le_sum (f := fun i => (h_arg_10834 i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)
    linarith
  have h_mem_621 : ∀ i g, (uniform_recursive_witness_bound i : ℝ) * derivation_finset_prod (c g) ≤ J := fun i g => (mul_le_mul_of_nonneg_right (h_lt_508 i) (mul_map_div_of_fixed _)).trans (hc g)
  have h_loc_11712 : ParametricSpecializationBounds 𝒜 δ k J c t L ϑ := ⟨⟨h_loc_999, h_arg_7604⟩, ⟨hJ1, h_loc_7048, h_loc_3150⟩, ⟨h_loc_22819, hD0, hsep⟩, ⟨h_loc_19729, hWs, h_arg_5096, theta_pos_1⟩, hbv⟩
  have hY := fun g : φ => hF g J c t L ϑ (Ps.filter fun q => cls q = g) w h_loc_11712
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun q _ _ => Real.log_natCast_nonneg _).trans
      h_loc_1950) (fun q hq => by obtain ⟨hq', rfl⟩ := Finset.mem_filter.1 hq; exact h_arg_2134 q hq')
  choose valued_extension_condition_3 h_le_4025 h_ne_zero_726 h_mem_868 h_loc_24746 using hY
  set h := J / FilteredSectionBounds with hh
  have log_height_linear_family : 0 ≤ h := div_nonneg h_loc_16021 h_lt_421.le
  obtain ⟨prime_place_data, h_arg_4177, h_arg_2080, h_arg_384, h_arg_566⟩ := hI J c t L ϑ τ h h_loc_11712 log_height_linear_family (fun i => le_exp_of_mul_log_le h_lt_421 (hyv i))
    (fun i => le_exp_of_mul_log_le h_lt_421 (bounded_specialize_integer_variables i))
  let t' : σ ⊕ NilpotentPeriodMap ν ζ φ δ → ℚ :=
    Sum.elim (fun l => t (.inl l)) (Sum.elim (fun l => t (.inr l)) (Sum.elim (fun _ => 1) fun s => s.1.elim prime_place_data valued_extension_condition_3 s.2))
  have h_loc_780 : t' ∘ padic_complex_valuation_partial_deriv = t := by funext l; rcases l with l | l <;> rfl
  have h_le_7677 : ∀ f, normalized_residue_map c t' (D' f) ≠ 0 := fun f => by
    cases f with
    | none => exact (h_arg_566 t' h_loc_780 fun _ => rfl).1
    | some g => exact (h_loc_24746 g t' h_loc_780 fun _ => rfl).1
  have hu : t' (.inr (.inr (.inl ()))) = 1 := rfl
  have hden : normalized_residue_map c t' (exists_common_polynomial_denominator D' N) ≠ 0 := by
    rw [normalized_residue_product, hu, one_mul]
    exact Finset.prod_ne_zero_iff.2 fun f _ => pow_ne_zero _ (h_le_7677 f)
  have h_loc_13875 : 0 < 𝒜.W.natDegree := by
    rcases Nat.eq_zero_or_pos 𝒜.W.natDegree with h0 | h0
    · exfalso
      rw [Polynomial.eq_one_of_monic_natDegree_zero 𝒜.monic.1 h0] at theta_pos_1
      simp [residue_weighted_subobject] at theta_pos_1
    · exact h0
  have h_le_515 : (k : ℝ) ≤ k' := by exact_mod_cast (by omega : k ≤ k')
  refine h_loc_14065 J t' (normalized_residue_map c X (exists_common_polynomial_denominator D' N)) (fun o w => normalized_residue_map c X (h_loc_11901 o w)) h_loc_10878
    (fun q => if q ∈ Ps then some (cls q) else none) entrywise_intertwining_condition ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hM ?_ ?_
  · linarith
  · rintro (l | l | ⟨⟩ | ⟨_ | g, v⟩)
    · exact (h_loc_3150 (.inl l)).trans (mul_le_mul_of_nonneg_right h_le_515 h_loc_16021)
    · exact (h_loc_3150 (.inr l)).trans (mul_le_mul_of_nonneg_right h_le_515 h_loc_16021)
    · show Height.logHeight₁ (1 : ℚ) ≤ _
      rw [Height.logHeight₁_one]
      positivity
    · exact (h_arg_4177 v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : even_height_reindex ≤ k')) h_loc_16021)
    · exact (h_le_4025 g v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_4649 g) h_loc_16021)
  · exact negligible_height_mono (h_mem_802 none) (hS' none J c (h_loc_8545 _) (h_mem_621 _))
  · intro o w'
    exact negligible_height_mono (h_mem_802 (some (o, w'))) (hS' (some (o, w')) J c (h_loc_8545 _) (h_mem_621 _))
  · rw [complexify_bivariate_identity]
    exact hden
  · rintro (_ | _ | g)
    · exact h_arg_2080
    · exact one_ne_zero
    · exact h_ne_zero_726 g
  · intro q w'
    rw [complexify_bivariate_identity, complexify_bivariate_identity]
    by_cases hq : q ∈ Ps
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l
      · show 0 ≤ padicValRat q (normalized_residue_map c t' (auxiliary_variable_polynomial_transform D' N M b' (some (cls q)) (.inl s)) / normalized_residue_map c t' (exists_common_polynomial_denominator D' N))
        rw [normalized_residue_map_formula D' N M b' c t' hu h_le_7677]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (h_loc_24746 (cls q) t' h_loc_780 fun _ => rfl).2 q (Finset.mem_filter.2 ⟨hq, rfl⟩) a
        · simp
      · show 0 ≤ padicValRat q (normalized_residue_map c t' 0 / _)
        simp
    · simp only [hq, ↓reduceIte]
      rcases w' with s | l | u
      · show 0 ≤ padicValRat q (normalized_residue_map c t' 0 / _)
        simp
      · show 0 ≤ padicValRat q (normalized_residue_map c t' (paired_bounds_of_iterate_le D' N M (.inr (.inl l))) / _)
        rw [normalized_quotient_eq_coordinate D' N M c t' hden]
        exact hPs q hq l
      · show 0 ≤ padicValRat q (normalized_residue_map c t' (paired_bounds_of_iterate_le D' N M (.inr (.inr ()))) / _)
        rw [normalized_quotient_eq_one D' N M c t' hu hden]
        simp
  · have h_loc_4795 : 2 * ((Q' : ℝ) * even_height_reindex) ≤ FilteredSectionBounds := by rw [h_arg_8476]; push_cast; linarith
    have e2 : h * FilteredSectionBounds = J := by rw [hh]; field_simp
    have hQe : (Q' : ℝ) * (even_height_reindex * (h + 1)) ≤ J :=         by nlinarith [mul_le_mul_of_nonneg_left h_loc_4795 log_height_linear_family]
    intro w'
    rw [complexify_bivariate_identity, complexify_bivariate_identity]
    have hbound : |((normalized_residue_map c t' (h_loc_11901 none w') / normalized_residue_map c t' (exists_common_polynomial_denominator D' N) : ℚ) : ℝ)| ≤ Real.exp (even_height_reindex * (h + 1)) := by
      rcases w' with s | l
      · show |((normalized_residue_map c t' (auxiliary_variable_polynomial_transform D' N M b' none (.inl   s)) / normalized_residue_map c t' (exists_common_polynomial_denominator D' N) : ℚ) : ℝ)| ≤ _
        rw [normalized_residue_map_formula D' N M b' c t' hu h_le_7677]
        split_ifs with hs
        · obtain ⟨g', a⟩ := s
          simp only at hs
          subst hs
          exact (h_arg_566 t' h_loc_780 fun _ => rfl).2          a
        · simp only [Rat.cast_zero, abs_zero]
          positivity
      · show |((normalized_residue_map c t' 0 / _ : ℚ) : ℝ)| ≤ _
        simp only [map_zero, zero_div, Rat.cast_zero,        abs_zero]
        positivity
    have hmax : max 1 |((normalized_residue_map c t' (h_loc_11901 none w')      / normalized_residue_map c t' (exists_common_polynomial_denominator D' N) : ℚ) : ℝ)| ≤ Real.exp (even_height_reindex * (h + 1)) :=
      max_le (Real.one_le_exp (by positivity)) hbound
    calc (Q' : ℝ) * Real.log (max 1 |((normalized_residue_map c t'          (h_loc_11901 none w') / normalized_residue_map c t' (exists_common_polynomial_denominator D' N) : ℚ) : ℝ)|)
        ≤ Q' * (even_height_reindex * (h + 1)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc _ ≤ Real.log (Real.exp (even_height_reindex * (h +        1))) := Real.log_le_log (by positivity) hmax
            _ = _ := Real.log_exp _
      _ ≤ J := hQe
  · have hfin : ∑ᶠ q : Nat.Primes, (padicValRat q (t' (.inr (h_loc_10878 (some (if q ∈ Ps then some (cls q) else none))))) : ℝ) *
        Real.log (q : ℕ) = ∑ q ∈ Ps, (padicValRat q (valued_extension_condition_3 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Ps) ?_]
      · refine Finset.sum_congr rfl fun q hq => ?_
        simp only [hq, ↓reduceIte]
        rfl
      · intro q hq
        rw [Function.mem_support] at hq
        by_contra hq'
        apply hq
        simp only [Finset.mem_coe] at hq'
        simp only [hq', ↓reduceIte]
        show (padicValRat q (1 : ℚ) : ℝ) * _ = 0
        simp
    rw [hfin]
    have h_loc_5629 : ∀ q ∈ Ps, (exists_invariant_of_bounded_degree (w q) q (𝒜.bilinear_map_mem_of_compatible c t ϑ (cls q)) - 1 -
        if 𝒜.ideal_multiplicity_le (cls q) then ((δ * (δ + 1) ^ 4 * (isa_101 + 1) : ℕ) : ℝ) * (infinite_place_bounds_1 + 1) else 0) * Real.log (q : ℕ) ≤
        (padicValRat q (valued_extension_condition_3 (cls q) (.inr (.inr 1))) : ℝ) * Real.log (q : ℕ) := by
      intro q hq
      refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
      have h1 := h_mem_868 (cls q) q (Finset.mem_filter.2 ⟨hq, rfl⟩)
      refine le_trans ?_ h1
      have : (complex_structure_intertwine δ (𝒜.ideal_multiplicity_le (cls q)) : ℝ) * (((isa_101 * infinite_place_bounds_1 : ℕ) : ℝ) + 1) ≤
          if 𝒜.ideal_multiplicity_le (cls q) then ((δ * (δ + 1) ^ 4 * (isa_101 + 1) : ℕ) : ℝ) * (infinite_place_bounds_1 + 1) else 0 := by
        unfold complex_structure_intertwine
        split_ifs
        · push_cast
          have hd : (0 : ℝ) ≤ δ * (δ + 1) ^ 4 := by positivity
          have hc0 : (0 : ℝ) ≤ isa_101 := Nat.cast_nonneg _
          have h_loc_8506 : (0 : ℝ) ≤ infinite_place_bounds_1 := Nat.cast_nonneg _
          nlinarith [mul_nonneg hd hc0, mul_nonneg hd h_loc_8506]
        · simp
      push_cast at this ⊢
      linarith
    have hsum := Finset.sum_le_sum h_loc_5629
    have h_lt_633 : 0 < ‖τ (𝒜.bilinear_map_mem_of_compatible c t ϑ 𝒜.inf)‖ := norm_pos_iff.2 ((map_ne_zero τ).2 (hbv _))
    have h_loc_20638 : 0 < |(prime_place_data (.inr (.inr 1)) : ℝ)| := abs_pos.2 (by exact_mod_cast h_arg_2080)
    have exh_100 : Real.log |(prime_place_data (.inr (.inr 1)) : ℝ)| ≤ Real.log 2 + Real.log ‖τ (𝒜.bilinear_map_mem_of_compatible c t ϑ 𝒜.inf)‖ := by
      rw [← Real.log_mul two_ne_zero h_lt_633.ne']
      exact Real.log_le_log h_loc_20638 h_arg_384
    have exc_100 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have h_lt_380 : (0 : ℝ) < k := by exact_mod_cast hk
    have valuation_condition_of_analytic_hypotheses : 2 * (k : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * k ≤ k')
    have h_le_4501 : 2 * (k : ℝ) ≤ J := by linarith
    have height_ratio_le : J / k' ≤ J / (2 * k) := div_le_div_of_nonneg_left h_loc_16021 (by positivity) valuation_condition_of_analytic_hypotheses
    have h_loc_2946 : J / (2 * k) = J / k - J / (2 * k) := by field_simp; ring
    have h1 : 1 ≤ J / (2 * k) := by rw [le_div_iff₀ (by positivity)]; linarith
    show J / k' ≤ _ - Real.log |((prime_place_data (.inr (.inr 1)) : ℚ) : ℝ)|
    linarith
  · exact hMb.trans (mul_le_mul_of_nonneg_right h_le_515 h_loc_16021)
  · intro p _ hp h_loc_18412
    obtain ⟨Q₀, R, h_ne_zero_368, h_mem_811, hR⟩ := complex_function_pairing p (by omega) h_loc_18412
    have hprime : ∀ f : Option φ, ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) Ω] [CharP Ω p]
        (x : WittCoordinateLift p (σ ⊕ NilpotentPeriodMap ν ζ φ δ) Ω) (r : WittCoordinateLift p (Fin (M f)) Ω), (normalized_residue_map c x (D' f)).coeff 0 ≠ 0 →
        (∀ a, normalized_residue_map c x (D' f) ^ N f * r a = normalized_residue_map c x (b' f a)) →
        ∃ R' ∈ weight_filtration_1 p (fun _ : Fin (M f) => n) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 ((2 * mul_106 isa_101 infinite_place_bounds_1 k + 2 : ℕ) : ℝ),
          ev _ _ (fun l => x (.inl l)) Q₀ = (x (slice_intersection_dimension_bound f (.inr (.inr 1)))).coeff 0 ^ p ^ (n - 1) * ev _ _ r R' :=
      fun f Ω _ _ _ _ x r hx hr => h_loc_24499 γ σ ν η ζ φ 𝒜 infinite_place_bounds_1 k (M f) (N f) f (D' f) (b' f) c p Ω x r Q₀
        (R (f.getD 𝒜.inf)) hn h_loc_13875 (fun i => h_arg_7604 _ i) (h_loc_16015 f) h_loc_22819 (hR _).1 (hR _).2.1 (hR _).2.2 hx hr
    have hK1 : ((2 * mul_106 isa_101 infinite_place_bounds_1 k + 2 : ℕ) : ℝ) ≤ k' := by exact_mod_cast (by omega : 2 * mul_106 isa_101 infinite_place_bounds_1 k + 2 ≤ k')
    have hK2 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast (by omega : k + 1 ≤ k')
    have h_mem_1036 : ∀ o : Option (Option φ), ∃ R' ∈ weight_filtration_1 p (fun _ : PolynomialVariable σ φ M => n) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) 1 (k' : ℝ),
        local_atlas_condition p n (normalized_residue_map c X (exists_common_polynomial_denominator D' N)) (fun w => normalized_residue_map c X (h_loc_11901 o w)) (h_loc_10878 o) Q₀ R' := by
      rintro (_ | _ | g)
      · obtain ⟨R', h1, h2⟩ := cyclotomic_coordinate_estimate D' N M b' c h_loc_8050 n hn none Q₀ _ (hprime none)
        exact ⟨R', mem_weight_filtration_mono_2 hK1 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := exists_weight_filtration_representative D' N M c h_loc_8050 n hn Q₀ k h_mem_811
        exact ⟨R', mem_weight_filtration_mono_2 hK2 h1, h2⟩
      · obtain ⟨R', h1, h2⟩ := cyclotomic_coordinate_estimate D' N M b' c h_loc_8050 n hn (some g) Q₀ _ (hprime (some g))
        exact ⟨R', mem_weight_filtration_mono_2 hK1 h1, h2⟩
    choose h_arg_3844 h_arg_223 using h_mem_1036
    exact ⟨Q₀, h_arg_3844, h_ne_zero_368, mem_weight_filtration_mono_2 h_le_515 h_mem_811, h_arg_223⟩

end w_arith.exists_symplectic_action_with_shift.Loc
