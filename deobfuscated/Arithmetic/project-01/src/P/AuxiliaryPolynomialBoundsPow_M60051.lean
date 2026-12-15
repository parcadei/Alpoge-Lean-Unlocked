import P.TorusApproximationOfLinearMaps_M98642
import P.ExistsAlgebraicallyClosedLift_M91419

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K is_dependent_over_set Matrix

variable {g : ℕ}

private def auxiliary_polynomial_bounds_pow (g : ℕ) : (Fin g ⊕ Fin g → ℚ) ≃ₗ[ℚ] auxiliary_index_type (Fin g) := LinearEquiv.sumArrowLequivProdArrow _ _ ℚ ℚ

private theorem period_coordinate_eq_matrix_mul_vec (Ω : Matrix (Fin g) (Fin g) ℂ) (x) :
    eve_101 Ω (chain_of_injective_reindexing (auxiliary_polynomial_bounds_pow g x)) = period_matrix_1 Ω *ᵥ ((↑) ∘ x) := by
  rw [fromCols_mulVec, one_mulVec]
  rfl

private theorem pairing_eq_negative_symplectic_form (x y) : auxiliary_polynomial_substitution_1 (auxiliary_polynomial_bounds_pow g x) (auxiliary_polynomial_bounds_pow g y) = x ⬝ᵥ -J (Fin g) ℚ *ᵥ y := by
  rw [neg_mulVec, J, fromBlocks_mulVec]
  simp [auxiliary_polynomial_bounds_pow, auxiliary_polynomial_substitution_1, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem adjoint_membership_iff_integral_coordinates {x} : auxiliary_polynomial_bounds_pow g x ∈ NondegenerateAdjointRepresentation _ ↔ ∃ m : _ → ℤ, x = (↑) ∘ m := by
  simp only [funext_iff, Function.comp_apply, ← Classical.skolem (p := fun i (z : ℤ) => x i = z)]
  simp [NondegenerateAdjointRepresentation, auxiliary_polynomial_bounds_pow, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff, eq_comm]

theorem proper_idempotent_condition {Ω N : Matrix (Fin g) (Fin g) ℂ} (h_mem_2487 : Adj_101 Ω) {p : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin g)}
    (linear : ∀ a, eve_101 Ω (chain_of_injective_reindexing (p a)) = N *ᵥ eve_101 Ω (chain_of_injective_reindexing a)) (idempotent : ∀ a, p (p a) = p a) (proper : p ≠ .id)
    {d : ℕ} (d₀ : d ≠ 0) (integral : ∀ l ∈ NondegenerateAdjointRepresentation _, d • p l ∈ NondegenerateAdjointRepresentation _) :
    ∃ h < g, ∃ (W : Matrix (Fin h) (Fin h) ℂ) (M : Matrix (Fin g) (Fin h) ℂ) (φ : auxiliary_index_type (Fin h) →ₗ[ℚ] auxiliary_index_type (Fin g))
      (ψ : auxiliary_index_type (Fin g) →ₗ[ℚ] auxiliary_index_type (Fin h)), Adj_101 W ∧ (∀ a, eve_101 Ω (chain_of_injective_reindexing (φ a)) = M *ᵥ eve_101 W (chain_of_injective_reindexing a)) ∧
      (∀ a b, auxiliary_polynomial_substitution_1 (φ a) (φ b) = auxiliary_polynomial_substitution_1 a b) ∧ (∀ a, φ (ψ a) = p a) ∧ (∀ a, ψ (φ a) = a) ∧ ∀ a, φ a ∈ NondegenerateAdjointRepresentation _ → a ∈ NondegenerateAdjointRepresentation _ := by
  have cast {α β : Type} [Fintype β] (X : Matrix α β ℚ) (x : β → ℚ) :
      ((↑) : ℚ → ℂ) ∘ (X *ᵥ x) = X.map (↑) *ᵥ ((↑) ∘ x) := by
    ext; simp [mulVec, dotProduct]
  obtain ⟨E, hE⟩ : ∃ E : Matrix _ _ ℚ, ∀ x, auxiliary_polynomial_bounds_pow g (E *ᵥ x) = p (auxiliary_polynomial_bounds_pow g x) :=
    ⟨LinearMap.toMatrix' ((auxiliary_polynomial_bounds_pow g).symm.conj p), fun x => by simp [LinearEquiv.conj_apply]⟩
  choose m hm using fun i => (adjoint_membership_iff_integral_coordinates (x := d • E *ᵥ ((↑) ∘ (Pi.single i 1 : _ → ℤ)))).1 (by
    rw [map_nsmul, hE]; exact integral _ (adjoint_membership_iff_integral_coordinates.2 ⟨_, rfl⟩))
  have he : (of fun a b => m b a).map (↑) = (d : ℚ) • E := by
    ext a b
    simpa [mulVec, dotProduct, Pi.single_apply] using (congrFun (hm b) a).symm
  generalize (of fun a b => m b a) = e at he
  have block_sum_equiv : E * E = E := ext_iff_mulVec.2 fun x => (auxiliary_polynomial_bounds_pow g).injective (by rw [← mulVec_mulVec, hE, hE, idempotent])
  obtain ⟨h, le, W, M, Φ, Ψ, hW, period, form, range, inv, int⟩ := period_matrix_of_scaled_idempotent (Rat.castHom ℂ)
    (N := N) (e := e) h_mem_2487 (Int.natCast_ne_zero.2 d₀) (Matrix.map_injective (Int.cast_injective (α := ℚ)) (by
      change (Int.castRingHom ℚ).mapMatrix _ = (Int.castRingHom ℚ).mapMatrix _
      rw [map_mul, natCast_zsmul, map_nsmul, show (Int.castRingHom ℚ).mapMatrix e = _ from he, Matrix.smul_mul,
        Matrix.mul_smul, block_sum_equiv, Nat.cast_smul_eq_nsmul])) (by
      have : period_matrix_1 Ω * E.map ((↑) : ℚ → ℂ) = N * period_matrix_1 Ω := by
        ext a b
        have := linear (auxiliary_polynomial_bounds_pow g (Pi.single b 1))
        rw [← hE, period_coordinate_eq_matrix_mul_vec, period_coordinate_eq_matrix_mul_vec, cast, mulVec_mulVec, mulVec_mulVec, show ((↑) : ℚ → ℂ) ∘ Pi.single b 1 =
          Pi.single b 1 by ext; simp [Pi.single_apply, apply_ite], mulVec_single_one, mulVec_single_one] at this
        exact congrFun this a
      rw [← this, ← Matrix.mul_smul]
      congr 1
      ext a b
      simpa using congrArg ((↑) : ℚ → ℂ) (congrFun₂ he a b))
  replace range : Φ * Ψ = E := smul_right_injective _ (Nat.cast_ne_zero (R := ℚ).2 d₀) (range.trans he)
  refine ⟨h, le.lt_of_ne ?_, W, M, auxiliary_polynomial_bounds_pow g ∘ₗ Φ.mulVecLin ∘ₗ (auxiliary_polynomial_bounds_pow h).symm,
    auxiliary_polynomial_bounds_pow h ∘ₗ Ψ.mulVecLin ∘ₗ (auxiliary_polynomial_bounds_pow g).symm, hW, (auxiliary_polynomial_bounds_pow h).surjective.forall.2 fun x => ?_,
    (auxiliary_polynomial_bounds_pow h).surjective.forall₂.2 fun x y => ?_, (auxiliary_polynomial_bounds_pow g).surjective.forall.2 fun x => by simp [range, hE],
    fun a => by simp [inv], (auxiliary_polynomial_bounds_pow h).surjective.forall.2 fun x hx => ?_⟩
  · rintro rfl
    refine proper (LinearMap.ext ((auxiliary_polynomial_bounds_pow h).surjective.forall.2 fun x => ?_))
    rw [← hE, ← range, mul_eq_one_comm.1 inv, one_mulVec, LinearMap.id_apply]
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, mulVecLin_apply, period_coordinate_eq_matrix_mul_vec,
      cast, mulVec_mulVec]
    exact congrArg (· *ᵥ _) period
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, mulVecLin_apply, pairing_eq_negative_symplectic_form]
    rw [← form, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  · obtain ⟨n, hn⟩ := (adjoint_membership_iff_integral_coordinates (x := Φ *ᵥ x)).1 (by simpa using hx)
    exact adjoint_membership_iff_integral_coordinates.2 (int x n hn)

theorem exists_descended_action {G A B : Type} [Monoid G] [AddCommGroup A] [AddCommGroup B] (ρ : G →* AddMonoid.End B)
    {ι : A →+ B} (inj : Function.Injective ι) (der_100 : ∀ σ a, ∃ a', ι a' = ρ σ (ι a)) :
    ∃ ρ' : G →* AddMonoid.End A, ∀ σ a, ι (ρ' σ a) = ρ σ (ι a) := by
  choose u hu using der_100
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (u σ) fun a b => inj (by simp only [map_add, hu]),
    AddMonoidHom.ext fun a => inj ((hu 1 a).trans (by rw [map_one]; rfl))⟩,
    fun σ τ => AddMonoidHom.ext fun a => inj ((hu _ a).trans (by
      rw [map_mul]; exact ((hu σ _).trans (congrArg _ (hu τ a))).symm))⟩, hu⟩

theorem number_field_condition_holds_4 : number_field_condition_27 := by
  intro g k c Γ X p c₀ hp
  obtain ⟨N, hN⟩ := hp.linear
  have integral (l) (hl : l ∈ NondegenerateAdjointRepresentation (Fin g)) : (c * k) • p l ∈ NondegenerateAdjointRepresentation _ := by
    rw [mul_smul, ← map_nsmul]
    exact X.le (hp.denominator _ (X.exponent l hl))
  obtain ⟨h, lt, W, M, φ, ψ, hW, linear, isometry, range, inv, int⟩ :=
    proper_idempotent_condition X.exi_130 hN hp.idempotent hp.proper (mul_ne_zero c₀ X.ne_zero) integral
  have keep (a) : p (φ a) = φ a := by rw [← range, inv]
  let L := X.lattice.comap φ.toAddMonoidHom
  let ι := QuotientAddGroup.map L X.lattice φ.toAddMonoidHom le_rfl
  have hι (a : auxiliary_index_type (Fin h)) : ι a = φ a := rfl
  have inj : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun y => QuotientAddGroup.induction_on y fun a z =>
    (QuotientAddGroup.eq_zero_iff a).2 ((QuotientAddGroup.eq_zero_iff (φ a)).1 z)
  obtain ⟨u, hu⟩ := exists_descended_action X.action inj fun σ y => QuotientAddGroup.induction_on y fun a =>
    (hp.der_100 σ (φ a)).elim fun a' e => ⟨ψ a', by rw [hι, hι, range, ← e, keep]⟩
  have law (σ) := X.torus_approximation_of_linear_maps hW (φ := fun _ : Unit => φ) (fun _ => ⟨M, linear⟩) (by simpa using isometry) (L := L)
    one_ne_zero (fun a ha _ => (one_smul ℕ (φ a)).symm ▸ ha) σ (u := u σ) fun a a' e _ => by
      rw [one_smul, one_smul, ← hι, ← hι, ← hu, e]
  refine ⟨h, lt, ⟨W, L, u, hW, mul_ne_zero (mul_ne_zero X.ne_zero X.ne_zero) c₀, fun a ha => int a (X.le ha),
    fun l hl => ?_, fun σ => (law σ).1, fun σ => (law σ).2⟩, (Set.encard_le_encard ?_).trans (Set.encard_image_le ι _)⟩
  · change φ _ ∈ X.lattice
    rw [map_nsmul, mul_assoc, mul_comm k c, mul_smul]
    refine X.exponent _ (mem_of_integral_substitutions fun m hm => (exists_integer_substitution (int ((c * k) • ψ m) ?_) hl).imp fun z hz => ?_)
    · rw [map_nsmul, range]
      exact integral m hm
    · rw [← hz, ← isometry, map_nsmul, range, auxiliary_substitution_nsmul_left, hp.adjoint, keep, substitution_smul_right]
  · rintro y ⟨hy, a, rfl⟩
    exact ⟨ψ a, fun σ => inj (by rw [hu, hι, range, hy σ]), by rw [hι, range]⟩

end NumberFieldEmbeddings_1
