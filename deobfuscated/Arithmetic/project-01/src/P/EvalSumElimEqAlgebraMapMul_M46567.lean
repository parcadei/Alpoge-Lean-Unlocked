import P.IsForm_M79279

set_option autoImplicit false
noncomputable section
open MvPolynomial Set SmoothHypersurfaces_1

namespace ProjectiveVarieties_1.B.finite_complex_tuple_condition
section one
variable {N n c : ℕ} {A K : Type} [CommRing A] [Field K]

def det_eq_vandermonde_sum {R : Type} [CommRing R] (w : Fin (n + 1) → Fin N → R) (T : Fin (n + 1) → Fin N) : R := (Matrix.of fun a b => w a (T b)).det
def bounded_weighted_family_estimate {R : Type} [CommRing R] (φ : A →+* R) (x : Fin N → R) (G : Fin c → is_polynomial_map N A) (κ : Fin c → Fin N) (μ : Fin (n + 1) → Fin N) : Fin (n + 1) → Fin N → R :=
  fun a j => eval₂ φ x (idempotent_lift_bound G κ (μ a) (X j))

theorem weighted_determinant_map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (φ : A →+* R) (x : Fin N → R) (G : Fin c → is_polynomial_map N A) (κ : Fin c → Fin N) (μ T : Fin (n + 1) → Fin N) :
    f (det_eq_vandermonde_sum (bounded_weighted_family_estimate φ x G κ μ) T) = det_eq_vandermonde_sum (bounded_weighted_family_estimate (f.comp φ) (f ∘ x) G κ μ) T := by
  rw [det_eq_vandermonde_sum, RingHom.map_det]
  exact congrArg _ (Matrix.ext fun a b => eval₂_comp_left f φ x _)

theorem jacobian_minor_criterion (cr : linear_system_solution_quot_size_bound) (φ : A →+* K) (x : Fin N → K) (G : Fin c → is_polynomial_map N A) {κ : Fin c → Fin N} {μ : Fin (n + 1) → Fin N} (inj : Function.Injective μ)
    (h : ∀ j, j ∉ range κ ↔ j ∈ range μ) (m0 : eval₂ φ x (row_100 G id κ) ≠ 0) (w : Fin (n + 1) → Fin N → K) (t : ∀ a i, ∑ j, eval₂ φ x (pderiv j (G i)) * w a j = 0)
    (T : Fin (n + 1) → Fin N) : eval₂ φ x (row_100 G id κ) ^ (n + 1) * det_eq_vandermonde_sum w T = det_eq_vandermonde_sum w μ * det_eq_vandermonde_sum (bounded_weighted_family_estimate φ x G κ μ) T := by
  have em : eval₂ φ x (row_100 G id κ) = (Matrix.of fun i j => eval₂ φ x (pderiv (κ j) (G i))).det := RingHom.map_det (eval₂Hom φ x) _
  have coordinate_evaluation_condition : Function.Injective κ := fun a b e => by_contra fun u => m0 (em.trans (Matrix.det_zero_of_column_eq u fun i => by simp only [Matrix.of_apply, e]))
  have key : ∀ a j, eval₂ φ x (row_100 G id κ) * w a j - ∑ b, w a (μ b) * bounded_weighted_family_estimate φ x G κ μ b j = 0 := fun a => by
    have off : ∀ j ∉ range κ, eval₂ φ x (row_100 G id κ) * w a j - ∑ b, w a (μ b) * bounded_weighted_family_estimate φ x G κ μ b j = 0 := fun j u => by
      obtain ⟨b, rfl⟩ := (h j).1 u
      rw [Finset.sum_eq_single b (fun b' _ v => by rw [bounded_weighted_family_estimate, (cr N c A G κ _).2.2.1 _ u, ite_eq_right fun e => v (inj e).symm, eval₂_zero, mul_zero]) (by simp), bounded_weighted_family_estimate,
        (cr N c A G κ _).2.2.1 _ u, ite_eq_left rfl, mul_comm, sub_self]
    have z : ∀ b i, ∑ j, eval₂ φ x (pderiv j (G i)) * bounded_weighted_family_estimate φ x G κ μ b j = 0 := fun b i => by
      have := congrArg (eval₂Hom φ x) (((cr N c A G κ (μ b)).1 (G i)).symm.trans ((cr N c A G κ (μ b)).2.1 i))
      simpa only [map_sum, map_mul, map_zero, coe_eval₂Hom, bounded_weighted_family_estimate] using this
    have := Matrix.eq_zero_of_mulVec_eq_zero (em ▸ m0) (v := fun s => eval₂ φ x (row_100 G id κ) * w a (κ s) - ∑ b, w a (μ b) * bounded_weighted_family_estimate φ x G κ μ b (κ s)) (funext fun i => by
      refine (Fintype.sum_of_injective κ coordinate_evaluation_condition _ (fun j => eval₂ φ x (pderiv j (G i)) * (eval₂ φ x (row_100 G id κ) * w a j - ∑ b, w a (μ b) * bounded_weighted_family_estimate φ x G κ μ b j))
        (fun j u => mul_eq_zero_of_right _ (off j u)) fun _ => rfl).trans ?_
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, mul_left_comm (eval₂ φ x (pderiv _ _))]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, t, z, mul_zero, Finset.sum_const_zero, sub_self, Pi.zero_apply])
    intro j
    by_cases u : j ∈ range κ
    · obtain ⟨s, rfl⟩ := u
      exact congrFun this s
    · exact off j u
  rw [det_eq_vandermonde_sum, det_eq_vandermonde_sum, det_eq_vandermonde_sum, ← Matrix.det_mul, ← Fintype.card_fin (n + 1) |> congrArg (eval₂ φ x (row_100 G id κ) ^ ·), ← Matrix.det_smul]
  exact congrArg _ (Matrix.ext fun a b => sub_eq_zero.1 (key a (T b)))

theorem inj {l : Fin N} {S : Fin n → Fin N} {κ : Fin (N - (n + 1)) → Fin N} (le : n + 1 ≤ N) (h : ∀ i, i ∈ range κ ↔ i ≠ l ∧ i ∉ range S) :
    Function.Injective (Fin.cons l S : Fin (n + 1) → Fin N) ∧ ∀ j, j ∉ range κ ↔ j ∈ range (Fin.cons l S : Fin (n + 1) → Fin N) := by
  have a : ∀ j, j ∉ range κ ↔ j ∈ range (Fin.cons l S : Fin (n + 1) → Fin N) := fun j => by
    rw [h, Fin.range_cons, mem_insert_iff]
    tauto
  refine ⟨((Fintype.bijective_iff_surjective_and_card (Sum.elim (Fin.cons l S : Fin (n + 1) → Fin N) κ)).2 ⟨fun j => ?_, by simp [le]⟩).1.comp Sum.inl_injective, a⟩
  by_cases u : j ∈ range κ
  · exact u.elim fun s e => ⟨.inr s, e⟩
  · exact ((a j).1 u).elim fun s e => ⟨.inl s, e⟩

theorem eval_sum_elim_eq_algebra_map_mul {r : ℕ} (M : Fin r × Fin n → Fin r × Fin n → K) (h : ∀ u v, u.1 ≠ v.1 → M u v = 0) : (Matrix.of M).det = ∏ i, (Matrix.of fun a b => M (i, a) (i, b)).det := by
  rw [← Matrix.det_blockDiagonal, ← Matrix.det_submatrix_equiv_self (Equiv.prodComm _ _)]
  refine congrArg _ (Matrix.ext fun ⟨a, i⟩ ⟨b, j⟩ => ?_)
  rcases eq_or_ne i j with rfl | u
  · exact (Matrix.blockDiagonal_apply_eq (fun i => Matrix.of fun a b => M (i, a) (i, b)) a b i).symm
  · exact (h _ _ u).trans (Matrix.blockDiagonal_apply_ne (fun i => Matrix.of fun a b => M (i, a) (i, b)) a b u).symm

variable {k : Type} [Field k] [Algebra k K]
def valuation_le_pow_of_mem_pow (D : Fin n → Derivation k K K) (x : Fin N → K) : Fin (n + 1) → Fin N → K := Fin.cons x fun a j => D a (x j)

theorem exists_polynomial_of_unit_derivative (D : Fin n → Derivation k K K) (x : Fin N → K) {l : Fin N} (x0 : x l ≠ 0) (S : Fin n → Fin N) :
    det_eq_vandermonde_sum (valuation_le_pow_of_mem_pow D x) (Fin.cons l S) = x l ^ (n + 1) * (Matrix.of fun a b => D a (x (S b) / x l)).det := by
  have a : (Matrix.of fun a b => D a (x (S b) / x l)).det = det_eq_vandermonde_sum (valuation_le_pow_of_mem_pow D fun j => x j / x l) (Fin.cons l S) := by
    rw [det_eq_vandermonde_sum, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp only [valuation_le_pow_of_mem_pow, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, div_self x0, Derivation.map_one_eq_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul]
    rfl
  rw [a, det_eq_vandermonde_sum, det_eq_vandermonde_sum, ← Fintype.card_fin (n + 1) |> congrArg (x l ^ ·), ← Matrix.det_smul]
  refine Matrix.det_eq_of_forall_row_eq_smul_add_const (Fin.cons 0 fun a => D a (x l) / x l) 0 rfl fun a b => ?_
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  generalize (Fin.cons l S : Fin (n + 1) → Fin N) b = j
  cases a using Fin.cases with
  | zero => simp [valuation_le_pow_of_mem_pow, mul_div_cancel₀ _ x0]
  | succ a =>
    have := (D a).leibniz (x l) (x j / x l)
    rw [mul_div_cancel₀ _ x0, smul_eq_mul, smul_eq_mul] at this
    simp only [valuation_le_pow_of_mem_pow, Fin.cons_succ, Fin.cons_zero, this]
    field_simp

theorem sum_eval_partial_derivatives (D : Fin n → Derivation k K K) (φ : A →+* K) (h : ∀ a c, D a (φ c) = 0) (x : Fin N → K) {f : is_polynomial_map N A} {d : ℕ} (hf : f.IsHomogeneous d) (z : eval₂ φ x f = 0)
    (a : Fin (n + 1)) : ∑ j, eval₂ φ x (pderiv j f) * valuation_le_pow_of_mem_pow D x a j = 0 := by
  cases a using Fin.cases with
  | zero =>
    have := congrArg (eval₂Hom φ x) hf.sum_X_mul_pderiv
    simp only [map_sum, map_mul, map_nsmul, coe_eval₂Hom, eval₂_X, z, smul_zero] at this
    exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans this
  | succ a =>
    have e : ∀ g : is_polynomial_map N A, ∑ j, eval₂ φ x (pderiv j g) * D a (x j) = D a (eval₂ φ x g) := fun g => by
      induction g using MvPolynomial.induction_on with
      | C b => simp [h]
      | add p q hp hq => simp only [map_add, eval₂_add, add_mul, Finset.sum_add_distrib, hp, hq]
      | mul_X p i hp =>
        simp only [Derivation.leibniz, smul_eq_mul, eval₂_add, eval₂_mul, eval₂_X, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum, hp]
        rw [Finset.sum_eq_single i (fun j _ u => by rw [pderiv_X_of_ne u.symm, eval₂_zero, zero_mul]) (by simp), pderiv_X_self, eval₂_one, one_mul]
    exact (e f).trans (by rw [z, map_zero])

theorem scaled_from_cols_weight_le (φ : A →+* K) {f : is_polynomial_map N A} {d : ℕ} (h : f.IsHomogeneous d) (t : K) (x : Fin N → K) : eval₂ φ (t • x) f = t ^ d * eval₂ φ x f := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α m => ?_
  have : ∑ i ∈ α.support, α i = d := by simpa [Finsupp.weight_apply, Finsupp.sum] using h (mem_support_iff.1 m)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]
  ring

theorem local_number_field_estimate {B J : Type} [CommRing B] (f : A →+* B) (G : J → is_polynomial_map N A) (ι : Fin c → J) (κ : Fin c → Fin N) : row_100 (eval_eq_zero_of_aeval_eq_zero_of_indep f G) ι κ = map f (row_100 G ι κ) := by
  rw [row_100, row_100, RingHom.map_det]
  exact congrArg _ (Matrix.ext fun a b => pderiv_map)

theorem eventually_norm_sub_fderiv_le_second_variable {I : Type} [Fintype I] (B : I → ℝ) (c : I → ℕ) : ∃ (B' : ℝ) (c' : ℕ), ∀ T : ℝ, 1 ≤ T → 0 ≤ B' * T ^ c' ∧ ∀ i, B i * T ^ c i ≤ B' * T ^ c' :=
  ⟨∑ i, |B i|, ∑ i, c i, fun T h => ⟨by positivity, fun i => mul_le_mul ((le_abs_self _).trans (Finset.single_le_sum (f := fun i => |B i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
    (pow_le_pow_right₀ h (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))) (by positivity) (by positivity)⟩⟩

theorem fin {u m a μ a' b b' : ℂ} {t B : ℝ} (m0 : m ≠ 0) (h1 : m * a = μ * a') (h2 : m * b = μ * b') (l : ‖b‖ ≤ t) (t0 : 0 < t) (constantZero_1 : 0 ≤ B) (h : ‖u * a'‖ * t ≤ B * ‖b'‖) : ‖u * a‖ ≤ B := by
  refine le_of_mul_le_mul_right (le_of_mul_le_mul_left ?_ (norm_pos_iff.2 m0)) t0
  calc ‖m‖ * (‖u * a‖ * t) = ‖μ‖ * (‖u * a'‖ * t) := by rw [← mul_assoc, ← mul_assoc, ← norm_mul, ← norm_mul, mul_left_comm, h1, mul_left_comm]
    _ ≤ ‖μ‖ * (B * ‖b'‖) := mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = ‖m‖ * (B * ‖b‖) := by rw [mul_left_comm, ← norm_mul, ← h2, norm_mul, mul_left_comm]
    _ ≤ _ := by gcongr
end one
section two
variable {k K : Type} [Field k] [Field K] [Algebra k K]
theorem valuation_criterion_for_integrality (dom : BoundedArithmeticTheta) [Algebra k ℂ] {R ι κ : Type} [CommRing R] [Algebra k R] [Finite ι] [Finite κ] (ρ : R →ₐ[k] K) (y : ι → R) (f : R) (g : κ → R)
    (h : ∀ O : ValuationSubring K, Over k O → (∀ i, ρ (y i) ∈ O) → ∃ j, O.valuation (ρ f) ≤ O.valuation (ρ (g j))) :
    ∃ (B : ℝ) (c : ℕ), ∀ (χ : R →ₐ[k] ℂ) (T : ℝ), (∀ q, ρ q = 0 → χ q = 0) → 1 ≤ T → (∀ i, ‖χ (y i)‖ ≤ T) → ∃ j, ‖χ f‖ ≤ B * T ^ c * ‖χ (g j)‖ := by
  obtain ⟨B, c, hB⟩ := dom k K ι κ _ _ _ h
  refine ⟨B, c, fun χ T z T1 hT => ?_⟩
  obtain ⟨φ, e⟩ : ∃ φ : ρ.range →ₐ[k] ℂ, ∀ q, φ (ρ.rangeRestrict q) = χ q :=
    ⟨AlgHom.liftOfSurjective _ ρ.rangeRestrict_surjective χ fun q u => z q (congrArg Subtype.val u), fun q => AlgHom.liftOfSurjective_apply _ _ _ _ q⟩
  simpa only [e] using hB ρ.range φ (fun i => ρ.rangeRestrict (y i)) (ρ.rangeRestrict f) (fun j => ρ.rangeRestrict (g j)) T (fun _ => rfl) rfl (fun _ => rfl) T1 (by simpa only [e] using hT)

theorem derivation_bound_of_polynomial_system (unit_of_sub_mem_nonunits : exists_unit_derivation_minor_1) {N n d r p : ℕ} {E A J : Type} [Field E] [CommRing A] [Fintype J] [Algebra E K] {f : A →+* E} {G : J → is_polynomial_map N A} {x : Fin r → Fin N → K}
    {D : Fin p ⊕ Fin r × Fin n → Derivation k K K} {ω : K} (exists_invariant_of_bounded_degree : DifferentialPointConfiguration d (eval_eq_zero_of_aeval_eq_zero_of_indep f G) x D ω) (exists_valuation_comparison_family : polynomial_family_bounds n d 0 0 G) {O : ValuationSubring K} (hO : ∀ a, (algebraMap E K).comp f a ∈ O)
    (int : valuation_derivative_bound (algebraMap E K) (eval_eq_zero_of_aeval_eq_zero_of_indep f G) x D 1 ω O) {t : Fin r → K} (t0 : ∀ i, t i ≠ 0) (s : Fin r → Fin N) : ∃ T : Fin r → Fin (n + 1) → Fin N,
      O.valuation (ω * ∏ i, (t i • x i) (s i) ^ (n + 1)) ≤ O.valuation (∏ i, det_eq_vandermonde_sum (valuation_le_pow_of_mem_pow (fun a => D (.inr (i, a))) (t i • x i)) (T i)) := by
  choose l hl using fun i => @Finite.exists_max _ _ _ ⟨s i⟩ _ fun j => O.valuation (x i j)
  have x0 : ∀ i, x i (l i) ≠ 0 := fun i e => (exists_invariant_of_bounded_degree.on i).1 (funext fun j => O.valuation.zero_iff.1 (le_zero_iff.1 ((hl i j).trans_eq (by rw [e, map_zero]))))
  have m : ∀ i j, x i j / x i (l i) ∈ O := fun i j => (O.valuation_le_one_iff _).1 (by rw [map_div₀]; exact div_le_one_of_le₀ (hl i j) zero_le)
  have ev : ∀ i (g : is_polynomial_map N A), O.subtype (eval₂ (((algebraMap E K).comp f).codRestrict O hO) (fun j => ⟨_, m i j⟩) g) = eval₂ (algebraMap E K) ((x i (l i))⁻¹ • x i) (map f g) := fun i g =>
    (eval₂_comp_left _ _ _ _).trans ((congrArg (eval₂ _ · g) (funext fun j => div_eq_inv_mul _ _)).trans (eval₂_map f _ (algebraMap E K) g).symm)
  obtain ⟨h1, -, e, γ, can⟩ := exists_valuation_comparison_family
  choose S ι κ _ u c using fun i => unit_of_sub_mem_nonunits N n 0 0 e d A O J (((algebraMap E K).comp f).codRestrict O hO) G γ (l i) (fun j => ⟨_, m i j⟩) h1 can (Subtype.ext (div_self (x0 i))) fun j =>
    Subtype.ext ((ev i _).trans ((scaled_from_cols_weight_le _ ((h1 j).map f) _ _).trans (mul_eq_zero_of_right _ ((exists_invariant_of_bounded_degree.on i).2 _ (Ideal.subset_span ⟨j, rfl⟩)))))
  have a := int l S ι κ fun i => ⟨c i, x0 i, m i, by rw [local_number_field_estimate, ← ev]; exact (O.valuation_eq_one_iff _).1 (u i)⟩
  rw [pow_one, eval_sum_elim_eq_algebra_map_mul _ fun u v w => by rw [Derivation.leibniz_div, exists_invariant_of_bounded_degree.eval_sum_elim_eq_algebra_map_mul u _ _ w, exists_invariant_of_bounded_degree.eval_sum_elim_eq_algebra_map_mul u _ _ w, smul_zero, smul_zero, sub_zero, smul_zero]] at a
  refine ⟨fun i => Fin.cons (l i) (S i), ?_⟩
  rw [Finset.prod_congr rfl fun i _ => exists_polynomial_of_unit_derivative _ (t i • x i) (mul_ne_zero (t0 i) (x0 i)) (S i), Finset.prod_mul_distrib, map_mul, map_mul, mul_comm, map_prod, map_prod]
  refine mul_le_mul' (Finset.prod_le_prod fun i _ => ?_) (a.trans_eq (congrArg _ (Finset.prod_congr rfl fun i _ => congrArg _ (Matrix.ext fun a b => congrArg _ (mul_div_mul_left _ _ (t0 i)).symm))))
  simp only [Pi.smul_apply, smul_eq_mul, map_pow, map_mul]
  exact pow_le_pow_left' (mul_le_mul' le_rfl (hl i _)) _

variable {σ : ValuativeRankOneBounds} {A : Type} [CommRing A] [Algebra k A] (P : CompatibleCoordinateModel σ A) (β : Fin σ.q)
def exists_congruent_lift_of_small_coordinates : Option (Fin σ.r × Fin σ.N) → is_polynomial_map σ.N' A := fun s => s.elim (P.u β) fun v => P.ψ β v.1 v.2
def lie_representation_of_adjoint_generation (φ : A →ₐ[k] K) (w : Fin σ.N' → K) : MvPolynomial (Option (Fin σ.r × Fin σ.N)) A →ₐ[k] K :=
  aevalTower φ fun s => eval₂ (φ : A →+* K) w (exists_congruent_lift_of_small_coordinates P β s) / eval₂ (φ : A →+* K) w (P.h β)
variable (φ : A →ₐ[k] K) (w : Fin σ.N' → K)
theorem eval_comp_const : (lie_representation_of_adjoint_generation P β φ w).toRingHom.comp C = (φ : A →+* K) := RingHom.ext fun _ => aevalTower_C _ _ _
theorem representation_comp_vars (i : Fin σ.r) : ((lie_representation_of_adjoint_generation P β φ w).toRingHom ∘ fun j => X (some (i, j))) = P.field_range_le_of_ratios_generate (φ : A →+* K) β w i := funext fun _ => aevalTower_X _ _ _
theorem coordinate_matrix_linear_map_2 (i : Fin σ.r) (f : is_polynomial_map σ.N A) : lie_representation_of_adjoint_generation P β φ w (eval₂ C (fun j => X (some (i, j))) f) = eval₂ (φ : A →+* K) (P.field_range_le_of_ratios_generate (φ : A →+* K) β w i) f :=
  (eval₂_comp_left (lie_representation_of_adjoint_generation P β φ w).toRingHom C (fun j => X (some (i, j))) f).trans (by rw [eval_comp_const, representation_comp_vars])
theorem lie_representation_prod {c : ℕ} (G : Fin σ.r → Fin c → is_polynomial_map σ.N A) (κ : Fin σ.r → Fin c → Fin σ.N) (μ T : Fin σ.r → Fin (σ.n + 1) → Fin σ.N) :
    lie_representation_of_adjoint_generation P β φ w (∏ i, det_eq_vandermonde_sum (bounded_weighted_family_estimate C (fun j => X (some (i, j))) (G i) (κ i) (μ i)) (T i)) = ∏ i, det_eq_vandermonde_sum (bounded_weighted_family_estimate (φ : A →+* K) (P.field_range_le_of_ratios_generate (φ : A →+* K) β w i) (G i) (κ i) (μ i)) (T i) :=
  (map_prod _ _ _).trans (Finset.prod_congr rfl fun i _ => (weighted_determinant_map (lie_representation_of_adjoint_generation P β φ w).toRingHom C (fun j => X (some (i, j))) (G i) (κ i) (μ i) (T i)).trans (by rw [eval_comp_const, representation_comp_vars]))
theorem eval_extra_variable_mul (g : MvPolynomial (Option (Fin σ.r × Fin σ.N)) A) (s : Fin σ.r → Fin σ.N) : lie_representation_of_adjoint_generation P β φ w (X none * g * ∏ i, X (some (i, s i)) ^ (σ.n + 1)) =
    eval₂ (φ : A →+* K) w (P.u β) / eval₂ (φ : A →+* K) w (P.h β) * lie_representation_of_adjoint_generation P β φ w g * ∏ i, P.field_range_le_of_ratios_generate (φ : A →+* K) β w i (s i) ^ (σ.n + 1) := by
  simp only [map_mul, map_prod, map_pow, lie_representation_of_adjoint_generation, aevalTower_X]
  rfl
end two
def AutomorphyMetricCompatibility : Prop := ∀ (k L A : Type) [Field k] [Field L] [CommRing A] [Algebra k L] [Algebra k ℂ] [Algebra k A] (σ : ValuativeRankOneBounds) (P : CompatibleCoordinateModel σ A) β (j : A →ₐ[k] L) z (φ : A →ₐ[k] ℂ) w,
  (P.h β).IsHomogeneous σ.e → (∀ s, (exists_congruent_lift_of_small_coordinates P β s).IsHomogeneous σ.e) → eval₂ (j : A →+* L) z (P.h β) ≠ 0 → eval₂ (φ : A →+* ℂ) w (P.h β) ≠ 0 →
    (∀ f m, f.IsHomogeneous m → eval₂ (j : A →+* L) z f = 0 → eval₂ (φ : A →+* ℂ) w f = 0) → ∀ Q, lie_representation_of_adjoint_generation P β j z Q = 0 → lie_representation_of_adjoint_generation P β φ w Q = 0

theorem exists_quartic_duplication_matrix (fs : finite_witness_for_polynomial_family_bounds) (adjoin_bound_of_polynomial_relation : valuation_comparison_condition_8) (exists_computable_phase_bound : witt_growth_condition) (unit_of_sub_mem_nonunits : exists_unit_derivation_minor_1) (cr : linear_system_solution_quot_size_bound) (exists_bounded_integer_kernel_generators : AutomorphyMetricCompatibility) (dom : BoundedArithmeticTheta) : form_valuation_extension_condition := by
  classical
  intro k E L J _ _ _ _ _ _ _ _ _ n r m p infinite_place_bounds_1 τ δ y A₀ η D ω hb hr hg N d N' d' q e' q' l S G x x₂ G' P P₂ z exists_invariant_of_bounded_degree hp hp₂
  clear hp₂
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨T, ThetaTransformationLaw, hT⟩ := fs _ _ _ _ _ E _ G' hp.pro_100
  obtain ⟨T', h_arg_2481, hT'⟩ := fs _ _ _ _ _ E _ G exists_invariant_of_bounded_degree.pro_100
  refine ⟨T ∪ T', ThetaTransformationLaw.union h_arg_2481, fun A τ₁ y₁ G₁ group_eq P₁ P₃ _ root_coroot_compatibility_3 _ hy hG hG' hP _ ⟨⟨G₀, e₀, f₀⟩, int⟩ => ?_⟩
  have weighted_polynomial_degree : Function.Injective (A.val : A →+* E) := Subtype.val_injective
  have cont_diff_at_smul_fderiv_apply := (hT A _ group_eq weighted_polynomial_degree (fun t ht => ⟨⟨t, root_coroot_compatibility_3 (.inl ht)⟩, rfl⟩) hG').2.1
  obtain ⟨h1, -, e₁, γ, can⟩ := hT' A _ G₁ weighted_polynomial_degree (fun t ht => ⟨⟨t, root_coroot_compatibility_3 (.inr ht)⟩, rfl⟩) hG
  subst hP hG' e₀
  obtain ⟨j, hj⟩ : ∃ j : A →ₐ[k] L, (j : A →+* L) = (algebraMap E L).comp (A.val : A →+* E) := ⟨(IsScalarTower.toAlgHom k E L).comp A.val, rfl⟩
  have period_pairing_sequence {M : ℕ} (w : Fin M → L) (f : is_polynomial_map M A) : eval₂ (algebraMap E L) w (map (A.val : A →+* E) f) = eval₂ (j : A →+* L) w f := hj ▸ eval₂_map _ _ _ _
  have kill : ∀ u c, D (.inr u) ((j : A →+* L) c) = 0 := fun u c => hj ▸ (((adjoin_bound_of_polynomial_relation k L).2.2 E).2 p τ δ hb.basis hb.dual (D (.inr u)) c).trans
    (Finset.sum_eq_zero fun a _ => mul_eq_zero_of_right _ ((hg.dual (.inr u) (.inl a)).trans (ite_eq_right Sum.inr_ne_inl)))
  have p1 : ∀ (K : Type) [Field K] (φ : A →+* K) β w i, eval₂ φ w (P₁.h β) ≠ 0 → P₁.field_range_le_of_ratios_generate φ β w i (l β i) = 1 := fun K _ φ β w i u =>
    (congrArg (eval₂ φ w · / _) (map_injective _ weighted_polynomial_degree ((hp.hom β).2.2 i).1)).trans (div_self u)
  have val : ∀ β, P₁.h β ≠ 0 → eval₂ (j : A →+* L) z (P₁.h β) ≠ 0 ∧ (∀ i, P₁.field_range_le_of_ratios_generate (j : A →+* L) β z i = (x i (l β i))⁻¹ • x i) ∧ eval₂ (j : A →+* L) z (P₁.u β) / eval₂ (j : A →+* L) z (P₁.h β) *
      (Matrix.of fun u v : Fin r × Fin n => D (.inr u) (P₁.field_range_le_of_ratios_generate (j : A →+* L) β z v.1 (S β v.1 v.2))).det = ω := fun β u => by
    have := hp.val β fun v => u (map_injective _ weighted_polynomial_degree (v.trans (map_zero _).symm))
    have e : (P₁.eval_eq_zero_of_aeval_eq_zero_of_indep (A.val : A →+* E)).field_range_le_of_ratios_generate (algebraMap E L) β z = P₁.field_range_le_of_ratios_generate (j : A →+* L) β z := funext fun i => funext fun a => congrArg₂ _ (period_pairing_sequence _ _) (period_pairing_sequence _ _)
    rw [e] at this
    exact ⟨period_pairing_sequence z _ ▸ this.1, this.2.1, (congrArg (· * _) (congrArg₂ _ (period_pairing_sequence _ _) (period_pairing_sequence _ _))).symm.trans this.2.2⟩
  have ker : ∀ β (φ : A →ₐ[k] ℂ) w, power_series_evaluation_condition (gen group_eq) (φ : A →+* ℂ) w → eval₂ (φ : A →+* ℂ) w (P₁.h β) ≠ 0 → ∀ Q, lie_representation_of_adjoint_generation P₁ β j z Q = 0 → lie_representation_of_adjoint_generation P₁ β φ w Q = 0 := fun β φ w g wei_121 =>
    exists_bounded_integer_kernel_generators k L A _ P₁ β j z φ w (.of_map weighted_polynomial_degree (hp.hom β).1) (by
      rintro (_ | s)
      exacts [.of_map weighted_polynomial_degree (hp.hom β).2.1, .of_map weighted_polynomial_degree (((hp.hom β).2.2 s.1).2 _)]) (val β fun u => wei_121 (by rw [u, eval₂_zero])).1 wei_121 fun f _ f1 map_ring_bifiltration_exp_mul_exp =>
        exists_computable_phase_bound _ _ A E _ _ group_eq f weighted_polynomial_degree cont_diff_at_smul_fderiv_apply ((hp.tangent_finrank_eq_trdeg_of_adjoin_eq_top.2 _ _ (f1.map _)).2 ((period_pairing_sequence z f).trans map_ring_bifiltration_exp_mul_exp)) ℂ φ w g
  have on : ∀ β, P₁.h β ≠ 0 → ∀ i a, eval₂ (j : A →+* L) (P₁.field_range_le_of_ratios_generate (j : A →+* L) β z i) (G₁ a) = 0 := fun β u i a => by
    rw [(val β u).2.1, scaled_from_cols_weight_le _ (h1 a), ← period_pairing_sequence]
    exact mul_eq_zero_of_right _ ((exists_invariant_of_bounded_degree.on i).2 _ (Ideal.subset_span ⟨a, (congrFun hG a).symm⟩))
  have one : ∀ s : Fin q × (Fin r → Fin (n + 1) → Fin N) × (Fin r → Fin (N - (n + 1)) → J) × (Fin r → Fin (N - (n + 1)) → Fin N) × (Fin r → Fin N), ∃ (B : ℝ) (c : ℕ),
      ∀ (φ : A →ₐ[k] ℂ) w (R : ℝ), power_series_evaluation_condition (gen group_eq) (φ : A →+* ℂ) w → eval₂ (φ : A →+* ℂ) w (P₁.h s.1) ≠ 0 → 1 ≤ R → (∀ i, ‖φ (y₁ i)‖ ≤ R) →
        (∀ i, (Function.Injective (s.2.1 i) ∧ ∀ a, a ∉ range (s.2.2.2.1 i) ↔ a ∈ range (s.2.1 i)) ∧
          eval₂ (φ : A →+* ℂ) (P₁.field_range_le_of_ratios_generate (φ : A →+* ℂ) s.1 w i) (row_100 (G₁ ∘ s.2.2.1 i) id (s.2.2.2.1 i)) ≠ 0) → ∃ T : Fin r → Fin (n + 1) → Fin N,
        ‖eval₂ (φ : A →+* ℂ) w (P₁.u s.1) / eval₂ (φ : A →+* ℂ) w (P₁.h s.1) * (∏ i, det_eq_vandermonde_sum (bounded_weighted_family_estimate (φ : A →+* ℂ) (P₁.field_range_le_of_ratios_generate (φ : A →+* ℂ) s.1 w i) (G₁ ∘ s.2.2.1 i) (s.2.2.2.1 i) (s.2.1 i))
          (Fin.cons (l s.1 i) (S s.1 i))) * ∏ i, P₁.field_range_le_of_ratios_generate (φ : A →+* ℂ) s.1 w i (s.2.2.2.2 i) ^ (n + 1)‖ ≤
            B * R ^ c * ‖∏ i, det_eq_vandermonde_sum (bounded_weighted_family_estimate (φ : A →+* ℂ) (P₁.field_range_le_of_ratios_generate (φ : A →+* ℂ) s.1 w i) (G₁ ∘ s.2.2.1 i) (s.2.2.2.1 i) (s.2.1 i)) (T i)‖ := by
    rintro ⟨β, μ, ι, κ, s⟩
    by_cases g_of_lefschetz_and_symmetric_operators : P₁.h β ≠ 0 ∧ ∀ i, (Function.Injective (μ i) ∧ ∀ a, a ∉ range (κ i) ↔ a ∈ range (μ i)) ∧ eval₂ (j : A →+* L) (P₁.field_range_le_of_ratios_generate (j : A →+* L) β z i) (row_100 (G₁ ∘ ι i) id (κ i)) ≠ 0
    swap
    · exact ⟨0, 0, fun φ w R g wei_121 _ _ h => (g_of_lefschetz_and_symmetric_operators ⟨fun u => wei_121 (by rw [u, eval₂_zero]), fun i => ⟨(h i).1, fun u => (h i).2
        ((coordinate_matrix_linear_map_2 P₁ β φ w i _).symm.trans (ker β φ w g wei_121 _ ((coordinate_matrix_linear_map_2 P₁ β j z i _).trans u)))⟩⟩).elim⟩
    obtain ⟨h0, g_of_lefschetz_and_symmetric_operators⟩ := g_of_lefschetz_and_symmetric_operators
    obtain ⟨v1, v2, v3⟩ := val β h0
    obtain ⟨B, c, hB⟩ := valuation_criterion_for_integrality dom (lie_representation_of_adjoint_generation P₁ β j z) (fun i => C (y₁ i)) (X none * (∏ i, det_eq_vandermonde_sum (bounded_weighted_family_estimate C (fun a => X (some (i, a))) (G₁ ∘ ι i) (κ i) (μ i)) (Fin.cons (l β i) (S β i))) *
      ∏ i, X (some (i, s i)) ^ (n + 1)) (fun T : Fin r → Fin (n + 1) → Fin N => ∏ i, det_eq_vandermonde_sum (bounded_weighted_family_estimate C (fun a => X (some (i, a))) (G₁ ∘ ι i) (κ i) (μ i)) (T i)) fun O pairing_eq_zero_of_weight_sum_ne_zero_1 yo => by
        have h_mem_90 : ∀ i, algebraMap E L (y i) ∈ O := fun i => hy i ▸ (RingHom.congr_fun ((eval_comp_const P₁ β j z).trans hj) (y₁ i)) ▸ yo i
        have t0 : ∀ i, (x i (l β i))⁻¹ ≠ 0 := fun i u => one_ne_zero ((p1 L _ β z i v1).symm.trans (by rw [v2, u, zero_smul, Pi.zero_apply]))
        obtain ⟨T, hT⟩ := derivation_bound_of_polynomial_system unit_of_sub_mem_nonunits exists_invariant_of_bounded_degree f₀ (fun a => Algebra.adjoin_induction (s := range y) (p := fun a _ => algebraMap E L a ∈ O) (fun _ ⟨i, e⟩ => e ▸ h_mem_90 i)
          (fun c => IsScalarTower.algebraMap_apply k E L c ▸ pairing_eq_zero_of_weight_sum_ne_zero_1 c) (fun _ _ _ _ a b => map_add (algebraMap E L) _ _ ▸ add_mem a b)
          (fun _ _ _ _ a b => map_mul (algebraMap E L) _ _ ▸ mul_mem a b) (hr.gen.le a.2)) (int O pairing_eq_zero_of_weight_sum_ne_zero_1 h_mem_90) t0 s
        simp only [← v2] at hT
        refine ⟨T, ?_⟩
        rw [(eval_extra_variable_mul P₁ β j z _ s).trans (congrArg (_ * · * _) (lie_representation_prod P₁ β j z _ κ μ _)), lie_representation_prod P₁ β j z _ κ μ T]
        have exists_integral_regular_representation := fun T : Fin r → Fin (n + 1) → Fin N => (Finset.prod_mul_distrib.symm.trans (Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) =>
          jacobian_minor_criterion cr _ _ _ (g_of_lefschetz_and_symmetric_operators i).1.1 (g_of_lefschetz_and_symmetric_operators i).1.2 (g_of_lefschetz_and_symmetric_operators i).2 _ (fun a b => sum_eval_partial_derivatives (fun a => D (.inr (i, a))) _ (fun a => kill _) _ (h1 _) (on β h0 i (ι i b)) a) (T i))).trans Finset.prod_mul_distrib
        rw [eval_sum_elim_eq_algebra_map_mul _ fun u v w => by rw [v2, Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, Derivation.leibniz_div, exists_invariant_of_bounded_degree.eval_sum_elim_eq_algebra_map_mul u _ _ w, exists_invariant_of_bounded_degree.eval_sum_elim_eq_algebra_map_mul u _ _ w, smul_zero, smul_zero, sub_zero, smul_zero],
          Finset.prod_congr rfl fun i _ => ((exists_polynomial_of_unit_derivative (fun a => D (.inr (i, a))) _ ((p1 L _ β z i v1).trans_ne one_ne_zero) (S β i)).trans (by
            simp only [p1 L _ β z i v1, one_pow, one_mul, div_one])).symm] at v3
        have shifted_commutator_sandwich_eq_zero := exists_integral_regular_representation fun i => Fin.cons (l β i) (S β i)
        have mu_ne_zero := left_ne_zero_of_mul (shifted_commutator_sandwich_eq_zero ▸ mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero (n + 1) (g_of_lefschetz_and_symmetric_operators i).2) (right_ne_zero_of_mul (v3 ▸ hg.ne)))
        refine le_of_mul_le_mul_left ?_ ((O.valuation.pos_iff).2 mu_ne_zero)
        rw [← map_mul, ← map_mul, ← exists_integral_regular_representation T, ← mul_assoc, mul_left_comm, ← shifted_commutator_sandwich_eq_zero, mul_left_comm, v3, mul_assoc, map_mul, map_mul O.valuation (∏ i, _ ^ (n + 1))]
        exact mul_le_mul' le_rfl hT
    refine ⟨B, c, fun φ w R g wei_121 maximal_valuation_difference hR _ => (hB (lie_representation_of_adjoint_generation P₁ β φ w) R (ker β φ w g wei_121) maximal_valuation_difference fun i => (congrArg norm (RingHom.congr_fun (eval_comp_const P₁ β φ w) (y₁ i))).trans_le (hR i)).imp fun T h => ?_⟩
    rwa [(eval_extra_variable_mul P₁ β φ w _ s).trans (congrArg (_ * · * _) (lie_representation_prod P₁ β φ w _ κ μ _)), lie_representation_prod P₁ β φ w _ κ μ T] at h
  choose B c hB using one
  obtain ⟨B', c', hu⟩ := eventually_norm_sub_fderiv_le_second_variable B c
  refine ⟨B', c', fun φ R maximal_valuation_difference hR w g β wei_121 v wed_100 => ?_⟩
  have z0 : ∀ i a, eval₂ (φ : A →+* ℂ) (P₁.field_range_le_of_ratios_generate (φ : A →+* ℂ) β w i) (G₁ a) = 0 := fun i a =>
    (coordinate_matrix_linear_map_2 P₁ β φ w i _).symm.trans (ker β φ w g wei_121 _ ((coordinate_matrix_linear_map_2 P₁ β j z i _).trans (on β (fun u => wei_121 (by rw [u, eval₂_zero])) i a)))
  have n0 : ∀ i, P₁.field_range_le_of_ratios_generate (φ : A →+* ℂ) β w i ≠ 0 := fun i u => one_ne_zero ((p1 ℂ _ β w i wei_121).symm.trans (congrFun u _))
  choose S₀ ι κ _ u cp using fun i => unit_of_sub_mem_nonunits N n 0 0 e₁ d A ℂ J (φ : A →+* ℂ) G₁ γ (l β i) _ h1 can (p1 ℂ _ β w i wei_121) (z0 i)
  have le : Fin r → n + 1 ≤ N := fun i => by
    obtain ⟨b, -, li, -⟩ := can.2 ℂ (φ : A →+* ℂ) _ (n0 i) (Ideal.span_le.2 (range_subset_iff.2 (z0 i)) : gen G₁ ≤ RingHom.ker (eval₂Hom _ _))
    simpa using li.fintype_card_le_finrank
  choose s hs using fun i => @Finite.exists_max _ _ _ ⟨l β i⟩ _ fun a => ‖P₁.field_range_le_of_ratios_generate (φ : A →+* ℂ) β w i a‖
  obtain ⟨T, h⟩ := hB ⟨β, fun i => Fin.cons (l β i) (S₀ i), ι, κ, s⟩ φ w R g wei_121 maximal_valuation_difference hR fun i => ⟨inj (le i) (cp i), (u i).ne_zero⟩
  have exists_integral_regular_representation := fun T : Fin r → Fin (n + 1) → Fin N => (Finset.prod_mul_distrib.symm.trans (Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) =>
    jacobian_minor_criterion cr _ _ (G₁ ∘ ι i) (inj (le i) (cp i)).1 (inj (le i) (cp i)).2 (u i).ne_zero (v i) (fun a b => (wed_100 i).1 a _ (Ideal.subset_span ⟨_, rfl⟩)) (T i))).trans Finset.prod_mul_distrib
  refine fin (t := ∏ i, ‖P₁.field_range_le_of_ratios_generate (φ : A →+* ℂ) β w i‖ ^ (n + 1)) (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (u i).ne_zero) (exists_integral_regular_representation fun i => Fin.cons (l β i) (S β i)) (exists_integral_regular_representation T)
    ((norm_prod _ _).trans_le (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (wed_100 i).2 (T i))) (Finset.prod_pos fun i _ => pow_pos (norm_pos_iff.2 (n0 i)) _) (hu R maximal_valuation_difference).1
    (le_trans (le_of_le_of_eq (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (norm_mul _ _).symm) (h.trans (mul_le_mul_of_nonneg_right ((hu R maximal_valuation_difference).2 _) (norm_nonneg _))))
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => (pow_le_pow_left₀ (norm_nonneg _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 (hs i)) _).trans_eq (norm_pow _ _).symm

end ProjectiveVarieties_1.B.finite_complex_tuple_condition
