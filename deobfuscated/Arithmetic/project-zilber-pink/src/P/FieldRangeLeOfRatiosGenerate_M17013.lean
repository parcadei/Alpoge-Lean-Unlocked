import P.EvalProductCoeffRelation_M08029
import P.TrdegOfIndependentCoordinatePolynomial_M63759

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix Complex SiegelGeometry SiegelGeometry.number_field_prime_condition_16 Topology
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem level_presentation_criterion {κ : Type} (t : κ → ℝ) {O : Set (κ → ℝ)} (h : O ∈ 𝓝 t) : ∃ φ : ℝ →ₗ[ℚ] ℚ, (fun k => (φ (t k) : ℝ)) ∈ O := by
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  let F : (Module.Basis.ofVectorSpaceIndex ℚ ℝ → ℝ) → κ → ℝ := fun c k => (B.repr (t k)).sum fun j q => q • c j
  have c : Continuous F := continuous_pi fun k => continuous_finset_sum _ fun j _ => by fun_prop
  have e : F B = t := funext fun k => B.linearCombination_repr (t k)
  obtain ⟨q, a⟩ := (DenseRange.piMap fun _ => Rat.denseRange_cast (𝕜 := ℝ)).mem_nhds (c.continuousAt.preimage_mem_nhds (e ▸ h))
  refine ⟨B.constr ℚ q, ?_⟩
  convert a using 2 with k
  simp [F, Module.Basis.constr_apply, Finsupp.sum, Rat.smul_def]
omit [DecidableEq ι] in
theorem symmetric_nearby_matrices_pos_def {H : Matrix ι ι ℝ} (h : H.PosDef) : ∀ᶠ A in 𝓝 H, Aᵀ = A → A.PosDef := by
  have := (isCompact_sphere (0 : ι → ℝ) 1).eventually_forall_of_forall_eventually (x₀ := H)
    (P := fun A x => 0 < x ⬝ᵥ A *ᵥ x) fun x hx => (continuous_const.continuousAt.eventually_lt
      (continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)).continuousAt
      (by simpa using h.dotProduct_mulVec_pos (x := x) (by rintro rfl; simp at hx)))
  refine this.mono fun A a s => PosDef.of_dotProduct_mulVec_pos s fun x n => ?_
  have p := norm_pos_iff.2 n
  have := a (‖x‖⁻¹ • x) (by simp [norm_smul, p.ne'])
  rw [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at this
  exact (mul_pos_iff_of_pos_left (inv_pos.2 p)).1 ((mul_pos_iff_of_pos_left (inv_pos.2 p)).1 this)
theorem field_range_le_of_ratios_generate {g : ℕ} {X : upper_half_plane_relation g ℝ} (h : X * X = -1) (p : (-(J (Fin g) ℝ * X)).PosDef) : ∃ τ ∈ exi_130 g, complex_of_rooted_direction_system τ = X := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, X = fromBlocks a b c d := ⟨_, _, _, _, X.fromBlocks_toBlocks.symm⟩
  have e : -(J (Fin g) ℝ * fromBlocks a b c d) = fromBlocks c d (-a) (-b) := by simp [J, fromBlocks_multiply, fromBlocks_neg]
  rw [e] at p
  have pc : c.PosDef := p.submatrix Sum.inl_injective
  have u := pc.det_pos.ne'.isUnit
  have s1 : cᵀ = c := pc.1
  have s2 : dᵀ = -a := (isHermitian_fromBlocks_iff.1 p.1).2.1
  rw [fromBlocks_multiply, ← fromBlocks_one, fromBlocks_neg, fromBlocks_inj, neg_zero] at h
  have e1 : d = -(c * (a * c⁻¹)) := by
    rw [← mul_assoc, eq_neg_of_add_eq_zero_left h.2.2.1, neg_mul, neg_neg, mul_nonsing_inv_cancel_right _ _ u]
  have e2 : (a * c⁻¹)ᵀ = a * c⁻¹ := by
    rw [transpose_mul, transpose_nonsing_inv, s1, ← neg_neg aᵀ, ← transpose_neg, ← s2, transpose_transpose, e1, neg_neg,
      nonsing_inv_mul_cancel_left _ _ u]
  have spe_100 : c⁻¹ᵀ = c⁻¹ := pc.inv.1
  obtain ⟨τ, r, i⟩ : ∃ τ : WittCoordinateLift g, τ.map re = a * c⁻¹ ∧ τ.map im = c⁻¹ := ⟨Matrix.of fun i j => ⟨_, _⟩, rfl, rfl⟩
  refine ⟨τ, ⟨Matrix.ext fun k l => Complex.ext ?_ ?_, i ▸ pc.inv⟩, ?_⟩
  · rw [← r] at e2; exact congrFun (congrFun e2 k) l
  · rw [← i] at spe_100; exact congrFun (congrFun spe_100 k) l
  rw [complex_of_rooted_direction_system, r, i, nonsing_inv_nonsing_inv _ u, nonsing_inv_mul_cancel_right _ _ u, ← e1, ← mul_assoc,
    eq_sub_of_add_eq h.1, sub_mul, mul_nonsing_inv_cancel_right _ _ u]
  simp

def matrix_conj_alg_hom {R a b : Type} [CommRing R] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (Q : Matrix a b R)
    (Q' : Matrix b a R) (h1 : Q * Q' = 1) (h2 : Q' * Q = 1) : Matrix a a R →ₐ[R] Matrix b b R :=
  AlgHom.ofLinearMap
    { toFun x := Q' * x * Q
      map_add' x y := by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' c x := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
    (by change Q' * (1 : Matrix a a R) * Q = 1; rw [Matrix.mul_one, h2]) fun x y => by
      change Q' * (x * y) * Q = Q' * x * Q * (Q' * y * Q)
      rw [Matrix.mul_assoc _ Q, ← Matrix.mul_assoc Q, ← Matrix.mul_assoc Q, h1, Matrix.one_mul]
      simp only [Matrix.mul_assoc]
abbrev map_mod_principal {a b : Type} (R : Type) [Field R] [CharZero R] (A : Matrix a b ℚ) : Matrix a b R := A.map Rat.cast
theorem map_mod_principal_mul {a b c : Type} [Fintype b] (R : Type) [Field R] [CharZero R] (A : Matrix a b ℚ) (B : Matrix b c ℚ) :
    map_mod_principal R (A * B) = map_mod_principal R A * map_mod_principal R B := Matrix.map_mul (f := Rat.castHom R)
theorem map_rat_matrix_one {a : Type} [DecidableEq a] (R : Type) [Field R] [CharZero R] : map_mod_principal R (1 : Matrix a a ℚ) = 1 :=
  Matrix.map_one _ Rat.cast_zero Rat.cast_one
theorem rational_matrix_base_change_self {a b : Type} (A : Matrix a b ℚ) : map_mod_principal ℚ A = A := rfl
structure NaturalMatrixEmbedding (S : Matrix ι ι ℚ) (G : ℕ) where
  Ψ : ∀ (R : Type) [Field R] [CharZero R], Matrix ι ι R →ₐ[R] upper_half_plane_relation G R
  map : ∀ (R : Type) [Field R] [CharZero R] x, map_mod_principal R (Ψ ℚ x) = Ψ R (map_mod_principal R x)
  inj : ∀ (R : Type) [Field R] [CharZero R], Function.Injective (Ψ R)
  sp : ∀ x, xᵀ * S + S * x = 0 → PlaceSpecialization (Ψ ℚ x)
  pos : ∀ x, (-(map_mod_principal ℝ S * x)).PosDef → (-(J (Fin G) ℝ * Ψ ℝ x)).PosDef
theorem matrix_induction_rational_smul {K : Type} [Field K] [CharZero K] {P : Matrix ι ι K → Prop} (add : ∀ x y, P x → P y → P (x + y))
    (h : ∀ (c : K) x, P (c • map_mod_principal K x)) (x : Matrix ι ι K) : P x :=
  Matrix.induction_on' x (by simpa using h 0 0) add fun i j c => by
    convert h c (single i j 1); ext a b; simp [single_apply, apply_ite (Rat.cast : ℚ → K)]
theorem satisfies_polynomial_system_1.pow_mul_mem_of_span_mul_le {a b K : Type} [Field K] [CharZero K] {x : Matrix a b ℚ} (h : satisfies_polynomial_system_1 x) (Γ : Subring K) (i : a) (j : b) :
    map_mod_principal K x i j ∈ Γ := by
  obtain ⟨n, e⟩ := h i j
  change ((x i j : ℚ) : K) ∈ Γ
  rw [← e, eq_intCast, Rat.cast_intCast]; exact intCast_mem Γ n
theorem exists_map_of_aeval_eq_zero_iff (S S' : Matrix ι ι ℚ) (z : satisfies_polynomial_system_1 S) (h : Sᵀ = -S) (hi : S' * S = 1) : ∃ E : NaturalMatrixEmbedding S (4 * Fintype.card ι),
    ∀ (K : Type) [Field K] [CharZero K] (Γ : Subring K), ∀ x ∈ Γ.matrix, map_mod_principal K S * x * map_mod_principal K S' ∈ Γ.matrix → E.Ψ K x ∈ Γ.matrix := by
  obtain ⟨G, Q, Q', bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, -, -, -, -, -, -, T, T', u, v, ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates⟩, normal_level_polynomial_bound⟩ := exists_period_isogeny_data_1 S S' z h hi
  obtain rfl : G = 4 * Fintype.card ι := by
    have t1 := trace_mul_comm Q Q'
    rw [bracket_quadratic_form_le, definable_formula_exists_arrays, trace_one, trace_one, Nat.cast_inj] at t1
    simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin] at t1
    omega
  have r1 : ∀ (R : Type) [Field R] [CharZero R], map_mod_principal R Q * map_mod_principal R Q' = 1 := fun R _ _ => by rw [← map_mod_principal_mul, bracket_quadratic_form_le, map_rat_matrix_one]
  let e := Equiv.refl (ι × scalar_condition_1)
  have j : ∀ (R : Type) [Field R] [CharZero R] x, J _ R * (map_mod_principal R Q' * det_linear_evaluations_eq_det_mul_det e R x * map_mod_principal R Q) =
      (map_mod_principal R Q)ᵀ * det_linear_evaluations_eq_det_mul_det e R (map_mod_principal R S * x) * map_mod_principal R Q := fun R _ _ x => by
    rw [← Matrix.map_J _ (Rat.castHom R), ← eva_104, map_mul, ← map_coordinate_derivative_equivariant e _ Rat.cast_zero]
    change map_mod_principal R (Qᵀ * det_linear_evaluations_eq_det_mul_det e ℚ S * Q) * _ = _
    rw [map_mod_principal_mul, map_mod_principal_mul, Matrix.mul_assoc _ (map_mod_principal R Q), ← Matrix.mul_assoc (map_mod_principal R Q), ← Matrix.mul_assoc (map_mod_principal R Q), r1,
      Matrix.one_mul]
    simp only [Matrix.mul_assoc]; rfl
  refine ⟨⟨fun R _ _ => (matrix_conj_alg_hom (map_mod_principal R Q) (map_mod_principal R Q') (r1 R) (by rw [← map_mod_principal_mul, definable_formula_exists_arrays, map_rat_matrix_one])).comp (det_linear_evaluations_eq_det_mul_det e R), fun R _ _ x => ?_,
    fun R _ _ x y a => block_embedding_injective e (fun _ => .inl 0) ?_, fun x a => ?_, fun x a => ?_⟩, fun K _ _ Γ x a b => ?_⟩
  · change map_mod_principal R (Q' * det_linear_evaluations_eq_det_mul_det e ℚ x * Q) = map_mod_principal R Q' * det_linear_evaluations_eq_det_mul_det e R (map_mod_principal R x) * map_mod_principal R Q
    rw [map_mod_principal_mul, map_mod_principal_mul, ← map_coordinate_derivative_equivariant e _ Rat.cast_zero]
  · have := congrArg (map_mod_principal R Q * · * map_mod_principal R Q') (show map_mod_principal R Q' * det_linear_evaluations_eq_det_mul_det e R x * map_mod_principal R Q = map_mod_principal R Q' * det_linear_evaluations_eq_det_mul_det e R y * map_mod_principal R Q from a)
    simpa only [← Matrix.mul_assoc, r1, Matrix.one_mul, Matrix.mul_assoc _ (map_mod_principal R Q), Matrix.mul_one] using this
  · change (map_mod_principal ℚ Q' * det_linear_evaluations_eq_det_mul_det e ℚ x * map_mod_principal ℚ Q)ᵀ * _ + _ * (map_mod_principal ℚ Q' * det_linear_evaluations_eq_det_mul_det e ℚ x * map_mod_principal ℚ Q) = 0
    have : (S * x)ᵀ = S * x := by rw [transpose_mul, h, mul_neg, neg_eq_of_add_eq_zero_right a]
    rw [add_eq_zero_iff_neg_eq, ← mul_neg, ← J_transpose, ← transpose_mul, j, transpose_mul, transpose_mul, transpose_reindex_1, rational_matrix_base_change_self S, this,
      transpose_transpose, Matrix.mul_assoc]
  · change (-(_ * (map_mod_principal ℝ Q' * det_linear_evaluations_eq_det_mul_det e ℝ x * map_mod_principal ℝ Q))).PosDef
    rw [j, ← Matrix.neg_mul, ← Matrix.mul_neg, ← map_neg]
    exact (block_embedding_pos_def e a).conjTranspose_mul_mul_same (Function.LeftInverse.injective (g := (map_mod_principal ℝ Q').mulVec) fun v =>
      (mulVec_mulVec v _ (map_mod_principal ℝ Q)).trans (by rw [← map_mod_principal_mul, definable_formula_exists_arrays, map_rat_matrix_one, one_mulVec]))
  · have : map_mod_principal K Q' * det_linear_evaluations_eq_det_mul_det e K x * map_mod_principal K Q = map_mod_principal K T' * ((map_mod_principal K S * x * map_mod_principal K S') ⊗ₖ map_mod_principal K u + x ⊗ₖ map_mod_principal K v) * map_mod_principal K T := by
      clear a b
      induction x using matrix_induction_rational_smul with
      | add x y p q =>
        rw [map_add, Matrix.mul_add, Matrix.add_mul, p, q, ← Matrix.add_mul, ← Matrix.mul_add, mul_add, add_mul, add_kronecker,
          add_kronecker, add_add_add_comm]
      | h c x =>
        simp only [map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_kronecker, ← smul_add]
        rw [← map_coordinate_derivative_equivariant e _ Rat.cast_zero, ← map_mod_principal_mul, ← map_mod_principal_mul, show Q' * det_linear_evaluations_eq_det_mul_det e ℚ x * Q = _ from normal_level_polynomial_bound x, map_mod_principal_mul, map_mod_principal_mul, ← map_mod_principal_mul K S,
          ← map_mod_principal_mul K (S * x)]
        congr 3; ext; simp
    change map_mod_principal K Q' * det_linear_evaluations_eq_det_mul_det e K x * map_mod_principal K Q ∈ _
    rw [this]
    exact fun i j => Γ.sum_mem fun k _ => Γ.mul_mem (Γ.sum_mem fun l _ => Γ.mul_mem (determinant_product_equations_of_fintype.pow_mul_mem_of_span_mul_le Γ _ _) (Γ.add_mem
      (Γ.mul_mem (b _ _) (unit_equation_ratio_height_le.pow_mul_mem_of_span_mul_le Γ _ _)) (Γ.mul_mem (a _ _) (four_tuple_coordinates.pow_mul_mem_of_span_mul_le Γ _ _)))) (map_zeta_ratio_inv_action.pow_mul_mem_of_span_mul_le Γ _ _)

end finite_scale_index.ClosedProjectiveEmbedding
