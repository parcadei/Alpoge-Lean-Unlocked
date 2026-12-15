module

public import P.DerivationRankRelationLinearEquations_M88242

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

section Descent

variable {σ : Type} (K : Subfield ℂ)

private theorem map_mem_of_monomials_mem {f : MvPolynomial σ ℂ →ₗ[ℂ] ℂ} (hf : ∀ m, f (monomial m 1) ∈ K)
    {P : MvPolynomial σ ℂ} (hP : ∀ m, P.coeff m ∈ K) : f P ∈ K := by
  rw [P.as_sum, map_sum]
  refine K.sum_mem fun m _ => ?_
  have : monomial m (P.coeff m) = P.coeff m • monomial m (1 : ℂ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [this, map_smul, smul_eq_mul]
  exact K.mul_mem (hP m) (hf m)

open Classical in
private def basis_coordinate {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W) (x : ℂ) (β : Fin n) :
    K :=
  if hx : x ∈ W then w.repr ⟨x, hx⟩ β else 0

private theorem basis_coordinate_zero {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    (β : Fin n) : basis_coordinate K w 0 β = 0 := by
  simp only [basis_coordinate, W.zero_mem, dite_true]
  have : (⟨0, W.zero_mem⟩ : W) = 0 := rfl
  rw [this, map_zero, Finsupp.zero_apply]

private theorem sum_basis_mul_coord {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W) {x : ℂ}
    (hx : x ∈ W) : ∑ β, (w β : ℂ) * (basis_coordinate K w x β : ℂ) = x := by
  have h := congrArg (fun y : W => (y : ℂ)) (w.sum_repr ⟨x, hx⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h
  conv_rhs => rw [← h]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [basis_coordinate, hx, dite_true]
  rw [mul_comm]
  rfl

private def basis_component_polynomial {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    (P : MvPolynomial σ ℂ) (β : Fin n) : MvPolynomial σ ℂ :=
  ∑ m ∈ P.support, monomial m (basis_coordinate K w (P.coeff m) β : ℂ)

private theorem coeff_coordinate_polynomial {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    (P : MvPolynomial σ ℂ) (β : Fin n) (m : σ →₀ ℕ) :
    (basis_component_polynomial K w P β).coeff m = basis_coordinate K w (P.coeff m) β := by
  classical
  rw [basis_component_polynomial, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, basis_coordinate_zero]; rfl

private theorem polynomial_basis_reconstruction {W : Submodule K ℂ} {n : ℕ} (w : Module.Basis (Fin n) K W)
    {P : MvPolynomial σ ℂ} (hP : ∀ m, P.coeff m ∈ W) :
    ∑ β, (w β : ℂ) • basis_component_polynomial K w P β = P := by
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [coeff_sum]
  simp only [coeff_smul, smul_eq_mul, coeff_coordinate_polynomial]
  exact sum_basis_mul_coord K w (hP m)

private theorem linear_relation_descent {ι : Type}
    (ℓ : ι → (MvPolynomial σ ℂ × MvPolynomial σ ℂ) →ₗ[ℂ] ℂ)
    (hℓ : ∀ i m, ℓ i (monomial m 1, 0) ∈ K ∧ ℓ i (0, monomial m 1) ∈ K)
    (lam : (MvPolynomial σ ℂ × MvPolynomial σ ℂ) →ₗ[ℂ] ℂ) {A B : MvPolynomial σ ℂ}
    (hAB : ∀ i, ℓ i (A, B) = 0) (homogeneous_pred : lam (A, B) ≠ 0) :
    ∃ A' B' : MvPolynomial σ ℂ, (∀ m, A'.coeff m ∈ K) ∧ (∀ m, B'.coeff m ∈ K) ∧
      (∀ m, A'.coeff m ≠ 0 → A.coeff m ≠ 0) ∧ (∀ m, B'.coeff m ≠ 0 → B.coeff m ≠ 0) ∧
      (∀ i, ℓ i (A', B') = 0) ∧ lam (A', B') ≠ 0 := by
  classical
  let S : Finset ℂ := A.support.image A.coeff ∪ B.support.image B.coeff
  let W : Submodule K ℂ := Submodule.span K (S : Set ℂ)
  have hW : ∀ (P : MvPolynomial σ ℂ), (P = A ∨ P = B) → ∀ m, P.coeff m ∈ W := by
    intro P hP m
    by_cases hm : m ∈ P.support
    · refine Submodule.subset_span ?_
      rcases hP with rfl | rfl
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hm)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hm)
    · rw [notMem_support_iff.mp hm]; exact W.zero_mem
  let w := Module.finBasis K W
  have hind : LinearIndependent K (fun β => (w β : ℂ)) :=
    w.linearIndependent.map' W.subtype W.ker_subtype
  have hsum : ∀ f : (MvPolynomial σ ℂ × MvPolynomial σ ℂ) →ₗ[ℂ] ℂ,
      f (A, B) = ∑ β, (w β : ℂ) * f (basis_component_polynomial K w A β, basis_component_polynomial K w B β) := by
    intro f
    have hA := polynomial_basis_reconstruction K w (hW A (Or.inl rfl))
    have hB := polynomial_basis_reconstruction K w (hW B (Or.inr rfl))
    have : (A, B) = ∑ β, (w β : ℂ) • (basis_component_polynomial K w A β, basis_component_polynomial K w B β) := by
      ext1
      · rw [Prod.fst_sum]; simp only [Prod.smul_fst]; exact hA.symm
      · rw [Prod.snd_sum]; simp only [Prod.smul_snd]; exact hB.symm
    conv_lhs => rw [this]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  have h_ne_zero_255 : ∀ (P : MvPolynomial σ ℂ) β m, (basis_component_polynomial K w P β).coeff m ∈ K := by
    intro P β m
    rw [coeff_coordinate_polynomial]
    exact (basis_coordinate K w (P.coeff m) β).2
  have com_102 : ∀ i β, ℓ i (basis_component_polynomial K w A β, basis_component_polynomial K w B β) ∈ K := by
    intro i β
    have hsplit : ℓ i (basis_component_polynomial K w A β, basis_component_polynomial K w B β) =
        (ℓ i ∘ₗ LinearMap.inl ℂ _ _) (basis_component_polynomial K w A β) +
          (ℓ i ∘ₗ LinearMap.inr ℂ _ _) (basis_component_polynomial K w B β) := by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [hsplit]
    exact K.add_mem (map_mem_of_monomials_mem K (fun m => (hℓ i m).1) (h_ne_zero_255 A β))
      (map_mem_of_monomials_mem K (fun m => (hℓ i m).2) (h_ne_zero_255 B β))
  have hme_100 : ∀ i β, ℓ i (basis_component_polynomial K w A β, basis_component_polynomial K w B β) = 0 := by
    intro i
    have hz : ∑ β, (⟨ℓ i (basis_component_polynomial K w A β, basis_component_polynomial K w B β), com_102 i β⟩ : K) •
        (w β : ℂ) = 0 := by
      rw [← hAB i, hsum (ℓ i)]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Subfield.smul_def, smul_eq_mul, mul_comm]
    have h0 := Fintype.linearIndependent_iff.mp hind _ hz
    intro β
    exact congrArg Subtype.val (h0 β)
  obtain ⟨β, -, hβ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum lam ▸ homogeneous_pred)
  refine ⟨basis_component_polynomial K w A β, basis_component_polynomial K w B β, h_ne_zero_255 A β, h_ne_zero_255 B β, ?_, ?_,
    fun i => hme_100 i β, right_ne_zero_of_mul hβ⟩
  · intro m hm h
    rw [coeff_coordinate_polynomial, h, basis_coordinate_zero] at hm
    exact hm rfl
  · intro m hm h
    rw [coeff_coordinate_polynomial, h, basis_coordinate_zero] at hm
    exact hm rfl

end Descent

theorem level_polynomial_condition_3 (h : derivation_rank_relation_linear_equations g M) :
    genus_level_field_condition g M := by
  intro hM τ _ I b A B d e hA hB local_valuation_transfer_of_variable_family z hz _
  obtain ⟨ι, ℓ, hℓ, hiff⟩ := h hM I b
  let lam : (MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ ×
      MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) →ₗ[ℂ] ℂ :=
    (MvPolynomial.aeval (theta_coordinate_pair_1 M τ z)).toLinearMap ∘ₗ LinearMap.snd ℂ _ _
  have homogeneous_pred : ∀ P Q, lam (P, Q) = eval (theta_coordinate_pair_1 M τ z) Q := by
    intro P Q
    simp [lam]
  obtain ⟨A', B', h_arg_13164, h_inj_92, h_arg_11977, h_le_3040, hme_100, eva_108⟩ :=
    linear_relation_descent (coefficient_field M) ℓ hℓ lam ((hiff A B).mp local_valuation_transfer_of_variable_family)
      (by rw [homogeneous_pred]; exact hz)
  refine ⟨A', B', h_arg_13164, h_inj_92, ⟨fun m hm => hA.1 (h_arg_11977 m hm), fun m hm => hA.2 (h_arg_11977 m hm)⟩,
    ⟨fun m hm => hB.1 (h_le_3040 m hm), fun m hm => hB.2 (h_le_3040 m hm)⟩, (hiff A' B').mpr hme_100, ?_⟩
  rwa [homogeneous_pred] at eva_108


section Linear

variable {σ : Type}

private theorem sum_coeff_eq_sum_superset (f : (σ →₀ ℕ) → ℂ) (P : MvPolynomial σ ℂ) {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : ∑ m ∈ P.support, P.coeff m * f m = ∑ m ∈ s, P.coeff m * f m :=
  Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.mp hm, zero_mul]

private def monomial_functional (f : (σ →₀ ℕ) → ℂ) : MvPolynomial σ ℂ →ₗ[ℂ] ℂ where
  toFun P := ∑ m ∈ P.support, P.coeff m * f m
  map_add' P Q := by
    classical
    rw [sum_coeff_eq_sum_superset f (P + Q) (support_add (p := P) (q := Q)),
      sum_coeff_eq_sum_superset f P Finset.subset_union_left, sum_coeff_eq_sum_superset f Q Finset.subset_union_right,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [show (P + Q).coeff m = P.coeff m + Q.coeff m from by simp, add_mul]
  map_smul' r P := by
    rw [sum_coeff_eq_sum_superset f (r • P) (support_smul (a := r) (f := P)), RingHom.id_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_smul, smul_eq_mul, mul_assoc]

private theorem linear_form_eq_support_sum (f : (σ →₀ ℕ) → ℂ) (P : MvPolynomial σ ℂ) :
    monomial_functional f P = ∑ m ∈ P.support, P.coeff m * f m := rfl

private theorem linear_form_monomial (f : (σ →₀ ℕ) → ℂ) (m : σ →₀ ℕ) :
    monomial_functional f (monomial m 1) = f m := by
  classical
  rw [linear_form_eq_support_sum, sum_coeff_eq_sum_superset f _ (support_monomial_subset (s := m) (a := (1 : ℂ))),
    Finset.sum_singleton]
  simp

private theorem exists_ne_zero_of_linear_form {f : (σ →₀ ℕ) → ℂ} {P : MvPolynomial σ ℂ}
    (h : monomial_functional f P ≠ 0) : ∃ m, f m ≠ 0 := by
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨m, right_ne_zero_of_mul hm⟩

private theorem eval_eq_sum_support (x : σ → ℂ) (P : MvPolynomial σ ℂ) :
    eval x P = ∑ m ∈ P.support, P.coeff m * eval x (monomial m 1) := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← smul_eval, smul_monomial, smul_eq_mul, mul_one]

end Linear


section NormalizedMomentBounds

private def level_coordinate_matrix {R : Type} [CommRing R] (I : Option (Fin g) → Der_100 g M) :
    Matrix (Option (Fin g)) (Option (Fin g)) (MvPolynomial (level_coordinate_space g M) R) :=
  Matrix.of fun s t => t.elim (X (Sum.inl (Sum.inr (I s)))) fun j => X (Sum.inr (I s, j))

private def modular_polynomial_value_1 {R : Type} [CommRing R] (I : Option (Fin g) → Der_100 g M)
    (b : Der_100 g M) : MvPolynomial (level_coordinate_space g M) R :=
  X (Sum.inl (Sum.inl b)) ^ 2 * X (Sum.inl (Sum.inr (I none))) ^ (g + 1)

private theorem coeff_map_mem_subfield {τ : Type} (K : Subfield ℂ) (P : MvPolynomial τ K)
    (m : τ →₀ ℕ) : (MvPolynomial.map K.subtype P).coeff m ∈ K := by
  rw [coeff_map]
  exact (P.coeff m).2

private theorem map_frame_polynomial (K : Subfield ℂ) (I : Option (Fin g) → Der_100 g M) :
    MvPolynomial.map K.subtype (level_coordinate_matrix (R := K) I).det = (level_coordinate_matrix (R := ℂ) I).det := by
  rw [RingHom.map_det]
  congr 1
  ext s t
  cases t <;> simp [level_coordinate_matrix]

private theorem map_augmented_frame_polynomial (K : Subfield ℂ) (I : Option (Fin g) → Der_100 g M)
    (b : Der_100 g M) :
    MvPolynomial.map K.subtype (modular_polynomial_value_1 (R := K) I b) = modular_polynomial_value_1 (R := ℂ) I b := by
  simp [modular_polynomial_value_1]

private theorem eval_frame_polynomial (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (I : Option (Fin g) → Der_100 g M) :
    eval (level_theta_coordinates M τ z) (level_coordinate_matrix (R := ℂ) I).det * (2 * Real.pi * Complex.I) ^ g =
      period_frame_value M τ z I := by
  have h_loc_10413 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  let v : Option (Fin g) → ℂ := fun t => t.elim 1 fun _ => 2 * Real.pi * Complex.I
  have wed_100 : ∏ t, v t = (2 * Real.pi * Complex.I) ^ g := by
    rw [Fintype.prod_option]
    simp [v]
  rw [RingHom.map_det, ← wed_100, mul_comm, ← Matrix.det_mul_row]
  unfold period_frame_value
  congr 1
  ext s t
  cases t with
  | none => simp [v, level_coordinate_matrix, level_theta_coordinates, theta_coordinate_pair_1]
  | some j =>
    simp only [v, level_coordinate_matrix, level_theta_coordinates, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.of_apply, Option.elim, eval_X, Sum.elim_inr, theta_coordinate_derivative]
    rw [mul_div_cancel₀ _ h_loc_10413]

end NormalizedMomentBounds

theorem frame_polynomial_criterion : polynomial_locus_condition_1 := by
  intro g M parabolic_lie_automorphism_exp_of_nilpotent_ad h_loc_3002 huniq hM I b
  let K := coefficient_field M
  let D : MvPolynomial (level_coordinate_space g M) ℂ := (level_coordinate_matrix (R := ℂ) I).det
  let Y : MvPolynomial (level_coordinate_space g M) ℂ := modular_polynomial_value_1 (R := ℂ) I b
  let exists_polynomial_lift_with_support : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ →ₗ[ℂ]
      MvPolynomial (level_coordinate_space g M) ℂ := (rename Sum.inl).toLinearMap
  let h_loc_20461 : (MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ ×
      MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) →ₗ[ℂ]
        MvPolynomial (level_coordinate_space g M) ℂ :=
    LinearMap.mulRight ℂ D ∘ₗ exists_polynomial_lift_with_support ∘ₗ LinearMap.snd ℂ _ _ -
      LinearMap.mulRight ℂ Y ∘ₗ exists_polynomial_lift_with_support ∘ₗ LinearMap.fst ℂ _ _
  have hQ : ∀ A B, h_loc_20461 (A, B) = rename Sum.inl B * D - rename Sum.inl A * Y := fun _ _ => rfl
  let ℓ : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ) →
      (MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ ×
        MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ) →ₗ[ℂ] ℂ := fun TorsionActionCompatibility =>
    monomial_functional (fun m => theta_monomial_value m TorsionActionCompatibility.1 TorsionActionCompatibility.2) ∘ₗ h_loc_20461
  have hℓ : ∀ TorsionActionCompatibility A B, ℓ TorsionActionCompatibility (A, B) = evaluate_level_polynomial (h_loc_20461 (A, B)) TorsionActionCompatibility.1 TorsionActionCompatibility.2 := fun _ _ _ => rfl
  have h_monic_17 : ∀ (TorsionActionCompatibility : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ)) m, monomial_functional (fun m => theta_monomial_value m TorsionActionCompatibility.1 TorsionActionCompatibility.2)
      (monomial m 1) ∈ K := fun TorsionActionCompatibility m => by
    rw [linear_form_monomial]; exact (h_loc_3002 hM m TorsionActionCompatibility.1 TorsionActionCompatibility.2).1
  refine ⟨_, ℓ, fun TorsionActionCompatibility m => ⟨?_, ?_⟩, fun A B => ?_⟩
  · show monomial_functional _ (h_loc_20461 (monomial m 1, 0)) ∈ K
    have : h_loc_20461 (monomial m 1, 0) = MvPolynomial.map K.subtype
        (-(rename Sum.inl (monomial m 1) * modular_polynomial_value_1 (R := K) I b)) := by
      simp [hQ, Y, map_rename, map_augmented_frame_polynomial]
    rw [this]
    exact map_mem_of_monomials_mem K (h_monic_17 TorsionActionCompatibility) (coeff_map_mem_subfield K _)
  · show monomial_functional _ (h_loc_20461 (0, monomial m 1)) ∈ K
    have : h_loc_20461 (0, monomial m 1) = MvPolynomial.map K.subtype
        (rename Sum.inl (monomial m 1) * (level_coordinate_matrix (R := K) I).det) := by
      simp [hQ, D, map_rename, map_frame_polynomial]
    rw [this]
    exact map_mem_of_monomials_mem K (h_monic_17 TorsionActionCompatibility) (coeff_map_mem_subfield K _)
  have h_loc_10413 : (2 * Real.pi * Complex.I) ^ g ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero)
  have heval : ∀ τ z, eval (level_theta_coordinates M τ z) (h_loc_20461 (A, B)) * (2 * Real.pi * Complex.I) ^ g =
      eval (theta_coordinate_pair_1 M τ z) B * period_frame_value M τ z I -
        (2 * Real.pi * Complex.I) ^ g * eval (theta_coordinate_pair_1 M τ z) A * theta_value_at_level M τ b ^ 2 *
          the_102 M τ z (I none) ^ (g + 1) := by
    intro τ z
    rw [← eval_frame_polynomial τ z I, hQ]
    have h_loc_25116 : ∀ P : MvPolynomial (Der_100 g M ⊕ Der_100 g M) ℂ,
        eval (level_theta_coordinates M τ z) (rename Sum.inl P) = eval (theta_coordinate_pair_1 M τ z) P := by
      intro P
      rw [eval_rename]
      rfl
    rw [map_sub, map_mul, map_mul, h_loc_25116, h_loc_25116]
    simp only [D, Y, modular_polynomial_value_1, map_mul, map_pow, eval_X, level_theta_coordinates, Sum.elim_inl, theta_coordinate_pair_1,
      Sum.elim_inr]
    ring
  have h_iff_14 : derivation_rank_relation M I b A B ↔ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ →
      ∀ z : Fin g → ℂ, eval (level_theta_coordinates M τ z) (h_loc_20461 (A, B)) = 0 := by
    refine forall_congr' fun τ => forall_congr' fun _ => forall_congr' fun z => ?_
    have hz := heval τ z
    constructor
    · intro h
      rw [h, sub_self] at hz
      exact (mul_eq_zero.mp hz).resolve_right h_loc_10413
    · intro h
      rw [h, zero_mul] at hz
      exact (sub_eq_zero.mp hz.symm)
  rw [h_iff_14]
  constructor
  · intro local_valuation_transfer_of_variable_family
    have h0 := huniq (M ^ 2) (fun TorsionActionCompatibility => ℓ TorsionActionCompatibility (A, B)) (pow_pos hM 2) (fun TorsionActionCompatibility hAv => ?_)
      (fun τ z hτ => by
        have := parabolic_lie_automorphism_exp_of_nilpotent_ad hM (h_loc_20461 (A, B)) τ z hτ
        rw [local_valuation_transfer_of_variable_family τ hτ z] at this
        exact this)
    · exact fun TorsionActionCompatibility => congrFun h0 TorsionActionCompatibility
    · obtain ⟨m, hm⟩ := exists_ne_zero_of_linear_form hAv
      exact (h_loc_3002 hM m TorsionActionCompatibility.1 TorsionActionCompatibility.2).2 hm
  · intro h0 τ hτ z
    have h := (parabolic_lie_automorphism_exp_of_nilpotent_ad hM (h_loc_20461 (A, B)) τ z hτ).2
    have hz : ∀ TorsionActionCompatibility : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
        evaluate_level_polynomial (h_loc_20461 (A, B)) TorsionActionCompatibility.1 TorsionActionCompatibility.2 * period_quadratic_phase TorsionActionCompatibility.1 TorsionActionCompatibility.2 τ z = 0 := by
      intro TorsionActionCompatibility
      rw [← hℓ, h0 TorsionActionCompatibility, zero_mul]
    simp only [hz] at h
    exact h.unique hasSum_zero

theorem polynomial_condition_of_matrix_uniqueness (parabolic_lie_automorphism_exp_of_nilpotent_ad : level_theta_polynomial_expansion g M)
    (h_loc_3002 : polynomial_size_condition g M) (huniq : genus_polynomial_condition g) :
    genus_level_field_condition g M :=
  level_polynomial_condition_3 (frame_polynomial_criterion g M parabolic_lie_automorphism_exp_of_nilpotent_ad h_loc_3002 huniq)

end w_arith.AbelianHeights_1
