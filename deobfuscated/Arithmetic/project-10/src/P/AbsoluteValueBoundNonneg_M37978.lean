module
public import P.ExistsJointModularModel_M48907

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.MatrixImplicationChain
open Module AbcStatement_1 Filter w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion w_arith.V.weighted_order_bound.is_surjective_mod_prime

namespace Order

def iterated_derivation_value {𝒮 : SmoothHomogeneousPresentation} (X : MonicPolynomialSystem 𝒮) {r n k m : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (t : Fin n → X.K)
    (y : (Fin n → Fin k) → 𝒮.𝔸.L) (a : Fin m → Fin r) : 𝒮.𝔸.L :=
  ∑ b, y b * X.ι (exists_eventual_affine_exponent (v ∘ a) (exists_joint_modular_model t b))

def subset_coordinate_term {K : Type} [Field K] {n : ℕ} (t : Fin n → K) (k : ℕ) (T : Finset (Fin n)) : K :=
  ∏ j, if j ∈ T then t j ^ k else 1

def witness_monomial_polynomial {K : Type} [Field K] {n : ℕ} (t : Fin n → K) (k : ℕ) (T : Finset (Fin n)) (b : Fin n → Fin k) :
    K :=
  ∏ j, if j ∈ T then (t j)⁻¹ ^ (k - b j) else t j ^ (b j : ℕ)

def rational_absolute_size (x : ℚ) : ℝ := ∑ᶠ w, Real.log (max 1 (rational_place_norm w x))

theorem joint_model_eq_coordinate_mul_witness {K : Type} [Field K] {n k : ℕ} (t : Fin n → K) (ht : ∀ j, t j ≠ 0) (T : Finset (Fin n))
    (b : Fin n → Fin k) : exists_joint_modular_model t b = subset_coordinate_term t k T * witness_monomial_polynomial t k T b := by
  unfold exists_joint_modular_model subset_coordinate_term witness_monomial_polynomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · have hb : (b j : ℕ) ≤ k := (b j).isLt.le
    rw [← pow_sub_mul_pow (t j) hb, inv_pow, mul_comm (t j ^ (k - (b j : ℕ))), mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ (ht j)), mul_one]
  · rw [one_mul]

theorem subset_coordinate_term_ne_zero {K : Type} [Field K] {n : ℕ} (t : Fin n → K) (ht : ∀ j, t j ≠ 0) (k : ℕ)
    (T : Finset (Fin n)) : subset_coordinate_term t k T ≠ 0 := by
  unfold subset_coordinate_term
  rw [Finset.prod_ne_zero_iff]
  intro j _
  split_ifs
  · exact pow_ne_zero _ (ht j)
  · exact one_ne_zero

theorem modular_model_vanishing {𝒮 : SmoothHomogeneousPresentation} (X : MonicPolynomialSystem 𝒮) {r n k m : ℕ} (t : Fin n → X.K)
    (v : Fin r → Derivation ℚ X.K X.K) (y : (Fin n → Fin k) → 𝒮.𝔸.L)
    (hei_109 : ∀ j < m, ∀ a : Fin j → Fin r, ∑ b, y b * X.ι (exists_eventual_affine_exponent (v ∘ a) (exists_joint_modular_model t b)) = 0)
    {φ : X.K →ₗ[ℚ] X.K} (hφ : φ ∈ differential_operator_span v m) : ∑ b, y b * X.ι (φ (exists_joint_modular_model t b)) = 0 := by
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, a, rfl⟩ := hx
    exact hei_109 j hj a
  | zero => simp
  | add x x' _ _ hx hx' =>
    simp only [LinearMap.add_apply, map_add, mul_add, Finset.sum_add_distrib, hx, hx', add_zero]
  | smul c x _ hx =>
    simp only [LinearMap.smul_apply, smul_eq_mul, map_mul]
    calc ∑ b, y b * (X.ι c * X.ι (x (exists_joint_modular_model t b))) = X.ι c * ∑ b, y b * X.ι (x (exists_joint_modular_model t b)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      _ = 0 := by rw [hx, mul_zero]

theorem sum_prod_matrix_mul {L : Type} [CommRing L] {r m : ℕ} (A B : Matrix (Fin r) (Fin r) L)
    (F : (Fin m → Fin r) → L) (I : Fin m → Fin r) :
    ∑ a : Fin m → Fin r, (∏ j, (A * B) (I j) (a j)) * F a =
      ∑ κ : Fin m → Fin r, (∏ j, A (I j) (κ j)) * ∑ a : Fin m → Fin r, (∏ j, B (κ j) (a j)) * F a := by
  simp only [Matrix.mul_apply, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun a _ => by ring

theorem exists_nonzero_tensor_transform {L : Type} [Field L] {r m : ℕ} (e : Matrix (Fin r) (Fin r) L) (he : e.det ≠ 0)
    (F : (Fin m → Fin r) → L) (hF : ∃ a, F a ≠ 0) :
    ∃ I : Fin m → Fin r, ∑ a, (∏ j, e (I j) (a j)) * F a ≠ 0 := by
  by_contra h
  push Not at h
  obtain ⟨a₀, ha₀⟩ := hF
  apply ha₀
  have key := sum_prod_matrix_mul e⁻¹ e F a₀
  rw [Matrix.nonsing_inv_mul e (isUnit_iff_ne_zero.2 he)] at key
  have bounded_field_representation_one : ∑ a, (∏ j, (1 : Matrix (Fin r) (Fin r) L) (a₀ j) (a j)) * F a = F a₀ := by
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro b _ hb
      obtain ⟨j, hj⟩ : ∃ j, a₀ j ≠ b j := by
        by_contra hc
        push Not at hc
        exact hb (funext hc).symm
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_mul]
    · simp
  rw [← bounded_field_representation_one, key]
  simp [h]

theorem moment_vanishing_relation (leading : joint_modular_model_polynomial_relation) {𝒮 : SmoothHomogeneousPresentation} (X : MonicPolynomialSystem 𝒮) {r n k m : ℕ} (t : Fin n → X.K)
    (ht : ∀ j, t j ≠ 0) (v : Fin r → Derivation ℚ X.K X.K) (y : (Fin n → Fin k) → 𝒮.𝔸.L)
    (hei_109 : ∀ j < m, ∀ a : Fin j → Fin r, ∑ b, y b * X.ι (exists_eventual_affine_exponent (v ∘ a) (exists_joint_modular_model t b)) = 0)
    (C : Matrix (Fin r) (Fin r) X.K) (T : Finset (Fin n)) (κ : Fin m → Fin r) :
    ∑ a : Fin m → Fin r, (∏ j, C.map X.ι (κ j) (a j)) * iterated_derivation_value X v t y a =
      X.ι (subset_coordinate_term t k T) *
        ∑ b, y b * X.ι (exists_eventual_affine_exponent (fun j => ∑ a, C (κ j) a • v a) (witness_monomial_polynomial t k T b)) := by
  set g := subset_coordinate_term t k T with hg
  have hg0 : g ≠ 0 := subset_coordinate_term_ne_zero t ht k T
  set lead : X.K →ₗ[ℚ] X.K := ∑ a : Fin m → Fin r, (∏ j, C (κ j) (a j)) • (exists_eventual_affine_exponent (v ∘ a) : X.K →ₗ[ℚ] X.K)
    with hlead
  have rational_function_derivation_identity : ∑ a : Fin m → Fin r, (∏ j, C.map X.ι (κ j) (a j)) * iterated_derivation_value X v t y a =
      ∑ b, y b * X.ι (lead (exists_joint_modular_model t b)) := by
    simp only [iterated_derivation_value, Matrix.map_apply, hlead, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, map_sum, map_mul, map_prod, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  have hmem := leading X.K r m v (fun j a => C (κ j) a) g⁻¹
  set φ := (exists_eventual_affine_exponent fun j => ∑ a, C (κ j) a • v a) ∘ₗ LinearMap.mulLeft ℚ g⁻¹ -
    g⁻¹ • ∑ a : Fin m → Fin r, (∏ j, C (κ j) (a j)) • (exists_eventual_affine_exponent (v ∘ a) : X.K →ₗ[ℚ] X.K) with hφ
  have rat_func_derivation_identity : ∀ b, lead (exists_joint_modular_model t b) =
      g * ((exists_eventual_affine_exponent fun j => ∑ a, C (κ j) a • v a) (witness_monomial_polynomial t k T b) - φ (exists_joint_modular_model t b)) := by
    intro b
    have hp := joint_model_eq_coordinate_mul_witness t ht T b
    rw [hφ, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.smul_apply,
      smul_eq_mul, ← hlead, hp, ← mul_assoc, inv_mul_cancel₀ hg0, one_mul, ← hp]
    field_simp
    ring
  have house_zero_2 := modular_model_vanishing X t v y hei_109 hmem
  rw [rational_function_derivation_identity]
  simp only [rat_func_derivation_identity, map_mul, map_sub]
  calc ∑ b, y b * (X.ι g * (X.ι ((exists_eventual_affine_exponent fun j => ∑ a, C (κ j) a • v a) (witness_monomial_polynomial t k T b)) -
        X.ι (φ (exists_joint_modular_model t b))))
      = X.ι g * (∑ b, y b * X.ι ((exists_eventual_affine_exponent fun j => ∑ a, C (κ j) a • v a) (witness_monomial_polynomial t k T b)) -
          ∑ b, y b * X.ι (φ (exists_joint_modular_model t b))) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by ring
    _ = _ := by rw [house_zero_2, sub_zero]

theorem moment_vanishing_estimate (leading : joint_modular_model_polynomial_relation) {𝒮 : SmoothHomogeneousPresentation} (X : MonicPolynomialSystem 𝒮) {r n k m : ℕ}
    (t : Fin n → X.K) (ht : ∀ j, t j ≠ 0) (v : Fin r → Derivation ℚ X.K X.K) (y : (Fin n → Fin k) → 𝒮.𝔸.L)
    (hei_109 : ∀ j < m, ∀ a : Fin j → Fin r, ∑ b, y b * X.ι (exists_eventual_affine_exponent (v ∘ a) (exists_joint_modular_model t b)) = 0)
    (e : Matrix (Fin r) (Fin r) 𝒮.𝔸.L) (f : Fin r → X.K) (C : Matrix (Fin r) (Fin r) X.K)
    (hC : C * Matrix.of (fun a q => v a (f q) / f q) = 1) (T : Finset (Fin n)) (I : Fin m → Fin r) :
    ∑ a, (∏ j, e (I j) (a j)) * iterated_derivation_value X v t y a =
      ∑ κ : Fin m → Fin r, (∏ j, Matrix.mulVec e (X.derivation_eval_quotient v (f (κ j))) (I j)) *
        (X.ι (subset_coordinate_term t k T) *
          ∑ b, y b * X.ι (exists_eventual_affine_exponent (fun j => ∑ a, C (κ j) a • v a) (witness_monomial_polynomial t k T b))) := by
  set M : Matrix (Fin r) (Fin r) X.K := Matrix.of (fun a q => v a (f q) / f q) with hM
  have h_le_66 : M * C = 1 := mul_eq_one_comm.1 hC
  set s : Matrix (Fin r) (Fin r) 𝒮.𝔸.L := e * M.map X.ι with hs
  have hs' : ∀ I' q, s I' q = Matrix.mulVec e (X.derivation_eval_quotient v (f q)) I' := by
    intro I' q
    simp [hs, hM, Matrix.mul_apply, Matrix.mulVec, dotProduct, MonicPolynomialSystem.derivation_eval_quotient]
  have he : e = s * C.map X.ι := by
    rw [hs, Matrix.mul_assoc, ← Matrix.map_mul, h_le_66, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  calc ∑ a, (∏ j, e (I j) (a j)) * iterated_derivation_value X v t y a
      = ∑ a, (∏ j, (s * C.map X.ι) (I j) (a j)) * iterated_derivation_value X v t y a := by rw [← he]
    _ = _ := by
      rw [sum_prod_matrix_mul]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [moment_vanishing_relation leading X t ht v y hei_109 C T κ]
      simp only [hs']

theorem evaluation_of_indexed_polynomial {𝒮 : SmoothHomogeneousPresentation}
    (exists_mvpolynomial_of_bivariate : ∀ (τ : Type) (u : τ → 𝒮.𝔸.L) (F : MvPolynomial τ ℤ), ∀ᶠ i in (𝒮.U : Filter ℕ),
      𝒮.𝔸.val i (MvPolynomial.aeval u F) = MvPolynomial.aeval (fun q => 𝒮.𝔸.val i (u q)) F)
    {m r n k : ℕ} (P : (Fin m → Fin r) → Fin m → 𝒮.𝔸.L) (G : 𝒮.𝔸.L) (Y : (Fin n → Fin k) → 𝒮.𝔸.L)
    (W : (Fin m → Fin r) → (Fin n → Fin k) → 𝒮.𝔸.L) :
    ∀ᶠ i in (𝒮.U : Filter ℕ), 𝒮.𝔸.val i (∑ κ, (∏ j, P κ j) * (G * ∑ b, Y b * W κ b)) =
      ∑ κ, (∏ j, 𝒮.𝔸.val i (P κ j)) * (𝒮.𝔸.val i G * ∑ b, 𝒮.𝔸.val i (Y b) * 𝒮.𝔸.val i (W κ b)) := by
  let u : ((Fin m → Fin r) × Fin m) ⊕ (Unit ⊕ ((Fin n → Fin k) ⊕ ((Fin m → Fin r) × (Fin n → Fin k)))) →
      𝒮.𝔸.L := Sum.elim (fun p => P p.1 p.2) (Sum.elim (fun _ => G) (Sum.elim Y fun p => W p.1 p.2))
  let F : MvPolynomial (((Fin m → Fin r) × Fin m) ⊕ (Unit ⊕ ((Fin n → Fin k) ⊕ ((Fin m → Fin r) × (Fin n → Fin k)))))
      ℤ := ∑ κ : Fin m → Fin r, (∏ j, MvPolynomial.X (Sum.inl (κ, j))) *
        (MvPolynomial.X (Sum.inr (Sum.inl ())) * ∑ b : Fin n → Fin k, MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl b))) *
          MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (κ, b)))))
  have h1 : MvPolynomial.aeval u F = ∑ κ, (∏ j, P κ j) * (G * ∑ b, Y b * W κ b) := by
    simp [F, u, map_sum, map_prod, map_mul]
  filter_upwards [exists_mvpolynomial_of_bivariate _ u F] with i hi
  rw [← h1, hi]
  simp [F, u, map_sum, map_prod, map_mul]

theorem valuation_eval_coordinate_identity {𝒮 : SmoothHomogeneousPresentation}
    (exists_mvpolynomial_of_bivariate : ∀ (τ : Type) (u : τ → 𝒮.𝔸.L) (F : MvPolynomial τ ℤ), ∀ᶠ i in (𝒮.U : Filter ℕ),
      𝒮.𝔸.val i (MvPolynomial.aeval u F) = MvPolynomial.aeval (fun q => 𝒮.𝔸.val i (u q)) F)
    {n : ℕ} (A B : Fin n → 𝒮.𝔸.L) (T : Finset (Fin n)) (p q : Fin n → ℕ) :
    ∀ᶠ i in (𝒮.U : Filter ℕ), 𝒮.𝔸.val i (∏ j, if j ∈ T then A j ^ p j else B j ^ q j) =
      ∏ j, if j ∈ T then 𝒮.𝔸.val i (A j) ^ p j else 𝒮.𝔸.val i (B j) ^ q j := by
  let u : Fin n ⊕ Fin n → 𝒮.𝔸.L := Sum.elim A B
  let F : MvPolynomial (Fin n ⊕ Fin n) ℤ :=
    ∏ j, if j ∈ T then MvPolynomial.X (Sum.inl j) ^ p j else MvPolynomial.X (Sum.inr j) ^ q j
  have h1 : ∀ (R : Type) [CommRing R] (u' : Fin n ⊕ Fin n → R), MvPolynomial.aeval u' F =
      ∏ j, if j ∈ T then u' (Sum.inl j) ^ p j else u' (Sum.inr j) ^ q j := by
    intro R _ u'
    simp only [F, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> simp
  filter_upwards [exists_mvpolynomial_of_bivariate _ u F] with i hi
  have e1 := h1 _ u
  have e2 := h1 _ fun q => 𝒮.𝔸.val i (u q)
  simp only [u, Sum.elim_inl, Sum.elim_inr] at e1 e2
  rw [← e1, hi, e2]

theorem solution_mul (w : AbsoluteValue ℚ ℝ) (a b : ℝ) : etale_solution_of_coarsening w a * etale_solution_of_coarsening w b = etale_solution_of_coarsening w (a * b) := by
  unfold etale_solution_of_coarsening
  split_ifs <;> simp

theorem absolute_value_bound_nonneg (w : AbsoluteValue ℚ ℝ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ etale_solution_of_coarsening w a := by
  unfold etale_solution_of_coarsening
  split_ifs <;> linarith

theorem absolute_value_sum_le_card_factor {σ : Type} (w : AbsoluteValue ℚ ℝ) (s : Finset σ) (g : σ → ℚ) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ x ∈ s, w (g x) ≤ B) : w (∑ x ∈ s, g x) ≤ etale_solution_of_coarsening w s.card * B := by
  classical
  unfold etale_solution_of_coarsening
  split_ifs with hna
  · rw [one_mul]
    induction s using Finset.induction_on with
    | empty => simp [hB]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (hna _ _).trans (max_le (h a (Finset.mem_insert_self a s))
        (ih fun x hx => h x (Finset.mem_insert_of_mem hx)))
  · calc w (∑ x ∈ s, g x) ≤ ∑ x ∈ s, w (g x) := w.sum_le s g
      _ ≤ ∑ _x ∈ s, B := Finset.sum_le_sum h
      _ = s.card * B := by rw [Finset.sum_const, nsmul_eq_mul]

theorem absolute_value_polynomial_sum_bound (w : AbsoluteValue ℚ ℝ) {m r n k : ℕ} (P : (Fin m → Fin r) → Fin m → ℚ) (G : ℚ)
    (Y : (Fin n → Fin k) → ℚ) (W : (Fin m → Fin r) → (Fin n → Fin k) → ℚ) (β γ Q : ℝ) (hβ : 0 ≤ β)
    (hγ : 0 ≤ γ) (hQ : 0 ≤ Q) (hP : ∀ κ j, w (P κ j) ≤ β) (hY : ∀ b, w (Y b) ≤ γ)
    (hW : ∀ κ b, w (W κ b) ≤ Q) :
    w (∑ κ, (∏ j, P κ j) * (G * ∑ b, Y b * W κ b)) ≤
      etale_solution_of_coarsening w ((Fintype.card (Fin m → Fin r) : ℝ) * Fintype.card (Fin n → Fin k)) * (β ^ m * γ) * (w G * Q) := by
  have inner : ∀ κ, w ((∏ j, P κ j) * (G * ∑ b, Y b * W κ b)) ≤
      β ^ m * (w G * (etale_solution_of_coarsening w (Fintype.card (Fin n → Fin k)) * (γ * Q))) := by
    intro κ
    rw [map_mul, map_mul, map_prod]
    have h1 : ∏ j, w (P κ j) ≤ β ^ m := by
      calc ∏ j, w (P κ j) ≤ ∏ _j : Fin m, β :=
            Finset.prod_le_prod₀ (fun j _ => w.nonneg _) fun j _ => hP κ j
        _ = β ^ m := by simp
    have h2 : w (∑ b, Y b * W κ b) ≤ etale_solution_of_coarsening w (Fintype.card (Fin n → Fin k)) * (γ * Q) := by
      have := absolute_value_sum_le_card_factor w Finset.univ (fun b => Y b * W κ b) (γ * Q) (mul_nonneg hγ hQ)
        fun b _ => by rw [map_mul]; exact mul_le_mul (hY b) (hW κ b) (w.nonneg _) hγ
      rw [Finset.card_univ] at this
      exact this
    exact mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (w.nonneg _))
      (mul_nonneg (w.nonneg _) (w.nonneg _)) (pow_nonneg hβ _)
  have := absolute_value_sum_le_card_factor w Finset.univ _ _ (mul_nonneg (pow_nonneg hβ m) (mul_nonneg (w.nonneg G)
    (mul_nonneg (absolute_value_bound_nonneg w (Nat.cast_nonneg _)) (mul_nonneg hγ hQ)))) fun κ _ => inner κ
  rw [Finset.card_univ] at this
  calc _ ≤ _ := this
    _ = _ := by rw [← solution_mul]; ring

theorem bound_pow_mul_eq_shift (𝒮 : SmoothHomogeneousPresentation) (lam : ℝ) (m k i : ℕ) (w : Option Nat.Primes) :
    bound 𝒮 lam i w ^ m * bound 𝒮 (-(k : ℝ)) i w = bound 𝒮 (m * lam - k) i w ^ 1 := by
  cases w with
  | none =>
    simp only [bound, Option.elim, pow_one]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  | some q => simp [bound]

theorem finite_support_and_log_height_bounds (exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws) {x : ℚ} (hx : x ≠ 0) :
    (Function.support fun w => Real.log (max 1 (rational_place_norm w x))).Finite ∧ 0 ≤ rational_absolute_size x ∧
      rational_absolute_size x ≤ 2 * ht x := by
  obtain ⟨com_102, -, height_bound_prod⟩ := exists_finsupp_finite_place_exponents
  obtain ⟨hfin, -, hle⟩ := height_bound_prod x hx
  have hpos : ∀ w, 0 < rational_place_norm w x := fun w => by rw [← com_102]; exact (exists_alg_closed_valuation_extension w).pos hx
  have hsub : (Function.support fun w => Real.log (max 1 (rational_place_norm w x))) ⊆
      Function.support fun w => Real.log (rational_place_norm w x) := by
    intro w hw h0
    apply hw
    rcases Real.log_eq_zero.1 h0 with h | h | h
    · exact absurd h (hpos w).ne'
    · simp only [h, max_self, Real.log_one]
    · linarith [hpos w]
  have h_loc_13710 := hfin.subset hsub
  refine ⟨h_loc_13710, finsum_nonneg fun w => Real.log_nonneg (le_max_left _ _), le_trans ?_ hle⟩
  have h1 : (Function.support fun w => Real.log (max 1 (rational_place_norm w x))) ⊆ hfin.toFinset := by
    rw [Set.Finite.coe_toFinset]; exact hsub
  have h2 : (Function.support fun w => |Real.log (rational_place_norm w x)|) ⊆ hfin.toFinset := by
    rw [Set.Finite.coe_toFinset]
    intro w hw
    simpa [Function.mem_support] using hw
  unfold rational_absolute_size
  rw [finsum_eq_sum_of_support_subset _ h1, finsum_eq_sum_of_support_subset _ h2]
  refine Finset.sum_le_sum fun w _ => ?_
  rcases le_total (rational_place_norm w x) 1 with h | h
  · rw [max_eq_left h, Real.log_one]; exact abs_nonneg _
  · rw [max_eq_right h]; exact le_abs_self _

theorem exists_normalized_log_limit (exists_finsupp_finite_place_exponents : AbsoluteValueExtensionLaws) (𝒮 : SmoothHomogeneousPresentation) {x : 𝒮.𝔸.L}
    (hx : ∀ᶠ i in (𝒮.U : Filter ℕ), 𝒮.𝔸.val i x ≠ 0) :
    ∃ h : ℝ, Tendsto (fun i => rational_absolute_size (𝒮.𝔸.val i x) / 𝒮.J i) 𝒮.U (nhds h) := by
  obtain ⟨C, hC⟩ := 𝒮.𝔸.bounded x
  have blo_104 : ∀ᶠ i in (𝒮.U : Filter ℕ), 0 < 𝒮.J i := 𝒮.tendsto.eventually_gt_atTop 0
  have hmem : ∀ᶠ i in (𝒮.U : Filter ℕ), rational_absolute_size (𝒮.𝔸.val i x) / 𝒮.J i ∈ Set.Icc 0 (2 * C) := by
    filter_upwards [hx, hC, blo_104] with i hi h_loc_17455 hJi
    obtain ⟨-, h0, h1⟩ := finite_support_and_log_height_bounds exists_finsupp_finite_place_exponents hi
    exact ⟨div_nonneg h0 hJi.le, (div_le_iff₀ hJi).2 (by linarith)⟩
  obtain ⟨h, -, hh⟩ := isCompact_Icc.ultrafilter_le_nhds
    (𝒮.U.map fun i => rational_absolute_size (𝒮.𝔸.val i x) / 𝒮.J i)
    (by rw [Filter.le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]; exact hmem)
  exact ⟨h, by rwa [Ultrafilter.coe_map] at hh⟩

theorem finite_support_and_finsum_linear {α : Type} {n : ℕ} (F : α → ℝ) (G : Fin n → α → ℝ) (p q : ℝ)
    (hF : (Function.support F).Finite) (hG : ∀ j, (Function.support (G j)).Finite) :
    (Function.support fun a => p * F a + q * ∑ j, G j a).Finite ∧
      ∑ᶠ a, (p * F a + q * ∑ j, G j a) = p * ∑ᶠ a, F a + q * ∑ j, ∑ᶠ a, G j a := by
  classical
  let P : Finset α := hF.toFinset ∪ Finset.univ.biUnion fun j => (hG j).toFinset
  have h_loc_4848 : Function.support F ⊆ P := fun a ha => by
    simp only [P, Finset.coe_union, Set.mem_union, Finset.mem_coe, Set.Finite.mem_toFinset]; exact Or.inl ha
  have h_loc_7162 : ∀ j, Function.support (G j) ⊆ P := fun j a ha => by
    simp only [P, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_univ,
      true_and, Set.Finite.mem_toFinset]
    exact Or.inr ⟨j, ha⟩
  have h_le_6846 : (Function.support fun a => p * F a + q * ∑ j, G j a) ⊆ P := by
    intro a ha
    by_contra hn
    apply ha
    have h1 : F a = 0 := by by_contra h; exact hn (h_loc_4848 h)
    have h2 : ∀ j, G j a = 0 := fun j => by by_contra h; exact hn (h_loc_7162 j h)
    simp [h1, h2]
  refine ⟨P.finite_toSet.subset h_le_6846, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ h_le_6846, finsum_eq_sum_of_support_subset _ h_loc_4848]
  rw [Finset.sum_congr rfl fun j _ => finsum_eq_sum_of_support_subset _ (h_loc_7162 j)]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]

theorem bound_pos_1 (𝒮 : SmoothHomogeneousPresentation) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : 0 < bound 𝒮 μ i w := by
  cases w <;> simp [bound, Real.exp_pos]

end Order

open w_arith.V.weighted_order_bound.MatrixImplicationChain.Order in
theorem absolute_value_polynomial_criterion : polynomial_degree_condition_65 := by
  intro values exists_finsupp_finite_place_exponents prime_absolute_value_condition_5 prime_abs_value_condition_1 leading stationary evaluation_at_injective_places 𝒮 X n t ht
  classical
  obtain ⟨-, -, h_loc_16709, h_ne_zero_1148, -, -, h_arg_7950, -⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  have h_loc_5752 : ∀ w x, exists_alg_closed_valuation_extension w x = rational_place_norm w x := exists_finsupp_finite_place_exponents.1
  have htne : ∀ j, ∀ᶠ i in (𝒮.U : Filter ℕ), 𝒮.𝔸.val i (X.ι (t j)) ≠ 0 :=
    fun j => h_ne_zero_1148 _ ((map_ne_zero X.ι).2 (ht j))
  choose h hh using fun j => exists_normalized_log_limit exists_finsupp_finite_place_exponents 𝒮 (htne j)
  refine ⟨1 + ∑ j, h j, ?_⟩
  intro Φ r k m v lam y hΦ hme_109 h_loc_24452 hy hei_109 eva_108
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hη : (0 : ℝ) < ε / 2 ^ m := by positivity
  obtain ⟨Φ₁, hΦ₁, hsub, h_loc_21743⟩ := stationary 𝒮 X Φ r v (-lam) hΦ hme_109 h_loc_24452 _ hη
  obtain ⟨e, he, h_loc_20222⟩ := h_loc_24452 Φ₁ hΦ₁ hsub
  obtain ⟨I, hI⟩ := exists_nonzero_tensor_transform e he (iterated_derivation_value X v t y) eva_108
  let S : Finset X.K :=
    Finset.univ.image fun p : Finset (Fin n) × (Fin n → Fin k) => witness_monomial_polynomial t k p.1 p.2
  obtain ⟨Φ', c, h_analytic_55, h_loc_2927, h_loc_23654⟩ := evaluation_at_injective_places 𝒮 X Φ₁ S r m v hΦ₁ hme_109
  obtain ⟨hv₁, h_arg_6432⟩ := prime_absolute_value_condition_5 𝒮 X Φ₁ (Fin r) v r v hΦ₁ hme_109 hme_109 rfl
  obtain ⟨hv', h_loc_13659⟩ := prime_absolute_value_condition_5 𝒮 X Φ' (Fin r) v r v h_analytic_55 hme_109 hme_109 rfl
  have hE := Filter.eventually_all.2 fun a => (h_loc_20222 a : _)
  have hT := Filter.eventually_all.2 htne
  have hinv : ∀ᶠ i in (𝒮.U : Filter ℕ), ∀ j,
      𝒮.𝔸.val i (X.ι ((t j)⁻¹)) = (𝒮.𝔸.val i (X.ι (t j)))⁻¹ :=
    Filter.eventually_all.2 fun j => by simpa only [map_inv₀] using h_loc_16709 (X.ι (t j))
  have hx : ∀ᶠ i in (𝒮.U : Filter ℕ), ∀ p : Finset (Fin n) × (Fin n → Fin k),
      𝒮.𝔸.val i (X.ι (witness_monomial_polynomial t k p.1 p.2)) = ∏ j, if j ∈ p.1 then
        𝒮.𝔸.val i (X.ι ((t j)⁻¹)) ^ (k - (p.2 j : ℕ)) else 𝒮.𝔸.val i (X.ι (t j)) ^ (p.2 j : ℕ) :=
    Filter.eventually_all.2 fun p => by
      have e1 : X.ι (witness_monomial_polynomial t k p.1 p.2) = ∏ j, if j ∈ p.1 then X.ι ((t j)⁻¹) ^ (k - (p.2 j : ℕ))
          else X.ι (t j) ^ (p.2 j : ℕ) := by
        simp only [witness_monomial_polynomial, map_prod]
        exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp [map_pow]
      rw [e1]
      exact valuation_eval_coordinate_identity h_arg_7950 (fun j => X.ι ((t j)⁻¹)) (fun j => X.ι (t j)) p.1
        (fun j => k - (p.2 j : ℕ)) fun j => p.2 j
  have hg : ∀ᶠ i in (𝒮.U : Filter ℕ), ∀ T : Finset (Fin n),
      𝒮.𝔸.val i (X.ι (subset_coordinate_term t k T)) =
        ∏ j, if j ∈ T then 𝒮.𝔸.val i (X.ι (t j)) ^ k else 𝒮.𝔸.val i (X.ι 1) ^ 0 :=
    Filter.eventually_all.2 fun T => by
      have e1 : X.ι (subset_coordinate_term t k T) = ∏ j, if j ∈ T then X.ι (t j) ^ k else X.ι 1 ^ 0 := by
        simp only [subset_coordinate_term, map_prod]
        exact Finset.prod_congr rfl fun j _ => by split_ifs <;> simp [map_pow]
      rw [e1]
      exact valuation_eval_coordinate_identity h_arg_7950 (fun j => X.ι (t j)) (fun _ => X.ι 1) T (fun _ => k) fun _ => 0
  have hz : ∀ᶠ i in (𝒮.U : Filter ℕ), ∀ p : (Fin r → Φ₁) × Finset (Fin n),
      𝒮.𝔸.val i (∑ κ : Fin m → Fin r, (∏ j, Matrix.mulVec e (X.derivation_eval_quotient v (p.1 (κ j) : X.K)) (I j)) *
        (X.ι (subset_coordinate_term t k p.2) * ∑ b, y b * X.ι (exists_eventual_affine_exponent (fun j => ∑ a, c (fun q => (p.1 q : X.K)) (κ j) a • v a)
          (witness_monomial_polynomial t k p.2 b)))) =
      ∑ κ : Fin m → Fin r, (∏ j, 𝒮.𝔸.val i (Matrix.mulVec e (X.derivation_eval_quotient v (p.1 (κ j) : X.K)) (I j))) *
        (𝒮.𝔸.val i (X.ι (subset_coordinate_term t k p.2)) * ∑ b, 𝒮.𝔸.val i (y b) * 𝒮.𝔸.val i
          (X.ι (exists_eventual_affine_exponent (fun j => ∑ a, c (fun q => (p.1 q : X.K)) (κ j) a • v a) (witness_monomial_polynomial t k p.2 b)))) :=
    Filter.eventually_all.2 fun p => evaluation_of_indexed_polynomial h_arg_7950
      (fun κ j => Matrix.mulVec e (X.derivation_eval_quotient v (p.1 (κ j) : X.K)) (I j)) (X.ι (subset_coordinate_term t k p.2)) y
      fun κ b => X.ι (exists_eventual_affine_exponent (fun j => ∑ a, c (fun q => (p.1 q : X.K)) (κ j) a • v a) (witness_monomial_polynomial t k p.2 b))
  let a : ℕ → Option Nat.Primes → ℝ := fun i w => hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ₁ (derivation_coordinates X v) i w) ^ 2 ^ m
  let a' : ℕ → Option Nat.Primes → ℝ := fun i w => hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ' (derivation_coordinates X v) i w) ^ 2 ^ m *
    ∏ j, max 1 (rational_place_norm w (𝒮.𝔸.val i (X.ι (t j)))) ^ k
  let N : ℝ := (Fintype.card (Fin m → Fin r) : ℝ) * Fintype.card (Fin n → Fin k)
  have hM : ∀ i w, 0 < ∏ j, max 1 (rational_place_norm w (𝒮.𝔸.val i (X.ι (t j)))) ^ k :=
    fun i w => Finset.prod_pos fun j _ => pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _
  have h_loc_24996 : ∀ i, (∀ w, 0 < hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ' (derivation_coordinates X v) i w)) →
      (fun w => Real.log (a' i w)) = fun w => ((2 ^ m : ℕ) : ℝ) *
        Real.log (hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ' (derivation_coordinates X v) i w)) +
          (k : ℝ) * ∑ j, Real.log (max 1 (rational_place_norm w (𝒮.𝔸.val i (X.ι (t j))))) := by
    intro i hpos
    funext w
    simp only [a']
    rw [Real.log_mul (pow_ne_zero _ (hpos w).ne') (hM i w).ne', Real.log_pow,
      Real.log_prod fun j _ => (pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) _).ne']
    simp only [Real.log_pow, Finset.mul_sum]
  have hloc : ∀ᶠ i in (𝒮.U : Filter ℕ), (Function.support fun w => Real.log (a i w)).Finite ∧
      (Function.support fun w => Real.log (a' i w)).Finite ∧ ∀ w, 0 < a i w ∧ 0 < a' i w ∧
        rational_place_norm w (𝒮.𝔸.val i (∑ α, (∏ j, e (I j) (α j)) * iterated_derivation_value X v t y α)) * a i w ≤
          etale_solution_of_coarsening (exists_alg_closed_valuation_extension w) N * bound 𝒮 ((m : ℝ) * lam - k) i w ^ 1 * a' i w := by
    filter_upwards [hE, h_loc_23654, hy, hv₁, hv', hT, hinv, hx, hg, hz] with i hE h_loc_23654 hy hv₁ hv' hT hinv hx hg hz
    refine ⟨?_, ?_, fun w => ?_⟩
    · refine hv₁.2.subset fun w hw => ?_
      simp only [a, Function.mem_support, Real.log_pow] at hw ⊢
      exact fun h0 => hw (by rw [h0, mul_zero])
    · rw [h_loc_24996 i hv'.1]
      exact (finite_support_and_finsum_linear _ _ _ _ hv'.2 fun j => (finite_support_and_log_height_bounds exists_finsupp_finite_place_exponents (hT j)).1).1
    obtain ⟨f, hf, hcf, hW⟩ := h_loc_23654 w
    have hV₁ := hv₁.1 w
    have hV' := hv'.1 w
    refine ⟨pow_pos hV₁ _, mul_pos (pow_pos hV' _) (hM i w), ?_⟩
    let T : Finset (Fin n) := Finset.univ.filter fun j => 1 < rational_place_norm w (𝒮.𝔸.val i (X.ι (t j)))
    have h_loc_11827 : ∀ j, j ∈ T ↔ 1 < rational_place_norm w (𝒮.𝔸.val i (X.ι (t j))) := fun j => by simp [T]
    have h_loc_12834 : ∀ x, 0 ≤ rational_place_norm w x := fun x => by rw [← h_loc_5752]; exact (exists_alg_closed_valuation_extension w).nonneg _
    have h_le_8727 : ∀ b : Fin n → Fin k, rational_place_norm w (𝒮.𝔸.val i (X.ι (witness_monomial_polynomial t k T b))) ≤ 1 := by
      intro b
      rw [hx (T, b), ← h_loc_5752, map_prod]
      refine Finset.prod_le_one₀ (fun j _ => (exists_alg_closed_valuation_extension w).nonneg _) fun j _ => ?_
      split_ifs with hj
      · rw [map_pow, hinv j, map_inv₀, h_loc_5752]
        have h1 := (h_loc_11827 j).1 hj
        exact pow_le_one₀ (inv_nonneg.2 (h_loc_12834 _)) (inv_le_one_of_one_le₀ h1.le)
      · rw [map_pow, h_loc_5752]
        exact pow_le_one₀ (h_loc_12834 _) (not_lt.1 fun h1 => hj ((h_loc_11827 j).2 h1))
    have hG : exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (X.ι (subset_coordinate_term t k T))) =
        ∏ j, max 1 (rational_place_norm w (𝒮.𝔸.val i (X.ι (t j)))) ^ k := by
      rw [hg T, map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs with hj
      · rw [map_pow, h_loc_5752, max_eq_right ((h_loc_11827 j).1 hj).le]
      · rw [pow_zero, map_one, max_eq_left (not_lt.1 fun h1 => hj ((h_loc_11827 j).2 h1)), one_pow]
    have h_le_5096 : ∀ (κ : Fin m → Fin r) (b : Fin n → Fin k),
        exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (X.ι (exists_eventual_affine_exponent (fun j => ∑ a, c f (κ j) a • v a) (witness_monomial_polynomial t k T b)))) ≤
          hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ' (derivation_coordinates X v) i w) ^ 2 ^ m /
            hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ₁ (derivation_coordinates X v) i w) ^ 2 ^ m := by
      intro κ b
      rw [le_div_iff₀ (pow_pos hV₁ _), h_loc_5752]
      exact hW _ (Finset.mem_image.2 ⟨(T, b), Finset.mem_univ _, rfl⟩) (h_le_8727 b) κ
    have hP : ∀ (κ : Fin m → Fin r) j,
        exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (Matrix.mulVec e (X.derivation_eval_quotient v (f (κ j))) (I j))) ≤ bound 𝒮 lam i w := by
      intro κ j
      rw [h_loc_5752]
      exact hE (I j) w (f (κ j)) (hf (κ j)).1 (hf (κ j)).2
    have hY : ∀ b, exists_alg_closed_valuation_extension w (𝒮.𝔸.val i (y b)) ≤ bound 𝒮 (-(k : ℝ)) i w := fun b => by
      rw [h_loc_5752]; exact hy w b
    have hb := absolute_value_polynomial_sum_bound (exists_alg_closed_valuation_extension w)
      (fun κ j => 𝒮.𝔸.val i (Matrix.mulVec e (X.derivation_eval_quotient v (f (κ j))) (I j)))
      (𝒮.𝔸.val i (X.ι (subset_coordinate_term t k T))) (fun b => 𝒮.𝔸.val i (y b))
      (fun κ b => 𝒮.𝔸.val i (X.ι (exists_eventual_affine_exponent (fun j => ∑ a, c f (κ j) a • v a) (witness_monomial_polynomial t k T b))))
      _ _ _ (bound_pos_1 𝒮 lam i w).le (bound_pos_1 𝒮 _ i w).le
      (div_nonneg (pow_nonneg hV'.le _) (pow_nonneg hV₁.le _)) hP hY h_le_5096
    rw [hG] at hb
    have h_loc_11065 : 𝒮.𝔸.val i (∑ α, (∏ j, e (I j) (α j)) * iterated_derivation_value X v t y α) =
        ∑ κ : Fin m → Fin r, (∏ j, 𝒮.𝔸.val i (Matrix.mulVec e (X.derivation_eval_quotient v (f (κ j))) (I j))) *
          (𝒮.𝔸.val i (X.ι (subset_coordinate_term t k T)) * ∑ b, 𝒮.𝔸.val i (y b) *
            𝒮.𝔸.val i (X.ι (exists_eventual_affine_exponent (fun j => ∑ a, c f (κ j) a • v a) (witness_monomial_polynomial t k T b)))) :=
      (congrArg (𝒮.𝔸.val i) (moment_vanishing_estimate leading X t ht v y hei_109 e f (c f) hcf T I)).trans
        (hz (fun q => ⟨f q, (hf q).1⟩, T))
    have hq : hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ' (derivation_coordinates X v) i w) ^ 2 ^ m /
        hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ₁ (derivation_coordinates X v) i w) ^ 2 ^ m *
          hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ₁ (derivation_coordinates X v) i w) ^ 2 ^ m =
        hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ' (derivation_coordinates X v) i w) ^ 2 ^ m := div_mul_cancel₀ _ (pow_pos hV₁ _).ne'
    show rational_place_norm w _ * hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ₁ (derivation_coordinates X v) i w) ^ 2 ^ m ≤
      etale_solution_of_coarsening (exists_alg_closed_valuation_extension w) N * bound 𝒮 ((m : ℝ) * lam - k) i w ^ 1 *
        (hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ' (derivation_coordinates X v) i w) ^ 2 ^ m *
          ∏ j, max 1 (rational_place_norm w (𝒮.𝔸.val i (X.ι (t j)))) ^ k)
    rw [← h_loc_5752, h_loc_11065, ← bound_pow_mul_eq_shift]
    calc _ ≤ _ := mul_le_mul_of_nonneg_right hb (pow_nonneg hV₁.le _)
      _ = etale_solution_of_coarsening (exists_alg_closed_valuation_extension w) N * (bound 𝒮 lam i w ^ m * bound 𝒮 (-(k : ℝ)) i w) *
          (∏ j, max 1 (rational_place_norm w (𝒮.𝔸.val i (X.ι (t j)))) ^ k) *
            (hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ' (derivation_coordinates X v) i w) ^ 2 ^ m /
              hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ₁ (derivation_coordinates X v) i w) ^ 2 ^ m *
                hilbert_growth_and_card_bound (exists_alg_closed_valuation_extension w) (exists_complementary_rank_minor X Φ₁ (derivation_coordinates X v) i w) ^ 2 ^ m) := by ring
      _ = _ := by rw [hq]; ring
  have ha : Tendsto (fun i => (∑ᶠ w, Real.log (a i w)) / 𝒮.J i) 𝒮.U
      (nhds (((2 ^ m : ℕ) : ℝ) * X.compact_chart_density_gluing Φ₁ (X.derivation_eval_quotient v))) := by
    have e1 : (fun i => (∑ᶠ w, Real.log (a i w)) / 𝒮.J i) =
        fun i => ((2 ^ m : ℕ) : ℝ) * (derivation_height X Φ₁ v i / 𝒮.J i) := by
      funext i
      simp only [a, Real.log_pow, derivation_height]
      rw [← mul_finsum]
      ring
    rw [e1]
    exact h_arg_6432.const_mul _
  have ha' : Tendsto (fun i => (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i) 𝒮.U
      (nhds (((2 ^ m : ℕ) : ℝ) * X.compact_chart_density_gluing Φ' (X.derivation_eval_quotient v) + k * ∑ j, h j)) := by
    have h_loc_18619 := (h_loc_13659.const_mul (((2 ^ m : ℕ) : ℝ))).add
      ((tendsto_finsetSum Finset.univ fun j _ => hh j).const_mul (k : ℝ))
    refine h_loc_18619.congr' ?_
    filter_upwards [hv', hT] with i hv' hT
    rw [h_loc_24996 i hv'.1, (finite_support_and_finsum_linear _ _ _ _ hv'.2 fun j => (finite_support_and_log_height_bounds exists_finsupp_finite_place_exponents (hT j)).1).2]
    simp only [derivation_height, rational_absolute_size]
    rw [← Finset.sum_div]
    ring
  have key := prime_abs_value_condition_1 𝒮 a a' _ _ ((m : ℝ) * lam - k) N 1 _ hI hloc ha ha'
  have hs := h_loc_21743 Φ' h_analytic_55 h_loc_2927
  push_cast at key
  have h2 := mul_le_mul_of_nonneg_left hs (by positivity : (0 : ℝ) ≤ 2 ^ m)
  have h3 : (2 : ℝ) ^ m * (ε / 2 ^ m) = ε := by field_simp
  rw [mul_add, h3] at h2
  rw [mul_add, mul_one]
  linarith

end w_arith.V.weighted_order_bound.MatrixImplicationChain
