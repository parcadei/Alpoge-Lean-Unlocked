import Mathlib
import P.TrdegOfIndependentCoordinatePolynomial_M43630

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition
open Matrix
open E (Equ_100)

section h_arg_5672
variable {n n₁ : ℕ}

theorem ad_single_one (L : IntegralLieBracket n) (R : Type) [CommRing R] (i : Fin n) :
    ad L R (Pi.single i 1) = (L.c i).map (Int.cast : ℤ → R) := by
  simp [ad, Pi.single_apply]

theorem mem_centroid_iff_commutes (L : IntegralLieBracket n) {R : Type} [Field R] {T : transform_compatible n R} :
    T ∈ exists_common_valuation_denominator L R ↔ ∀ i, T * (L.c i).map (Int.cast : ℤ → R) = (L.c i).map (Int.cast : ℤ → R) * T := by
  constructor
  · intro h i
    have h' : ∀ x, T * ad L R x = ad L R x * T := h
    have := h' (Pi.single i 1)
    rwa [ad_single_one] at this
  · intro h
    show ∀ x, T * ad L R x = ad L R x * T
    intro x
    simp only [ad, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h]

theorem ad_centroid_apply (L : IntegralLieBracket n) {R : Type} [Field R] {T : transform_compatible n R} (hT : T ∈ exists_common_valuation_denominator L R) (x : complex_coordinate_condition n R) :
    ad L R (T *ᵥ x) = T * ad L R x := by
  have hT' : ∀ y, T * ad L R y = ad L R y * T := hT
  refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
  simp only [Matrix.toLin'_apply]
  calc ad L R (T *ᵥ x) *ᵥ y = -(ad L R y *ᵥ (T *ᵥ x)) := finite_scale_index.L.ad_mul_vec_eq_neg_swap _ _
    _ = -((ad L R y * T) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    _ = -((T * ad L R y) *ᵥ x) := by rw [hT' y]
    _ = -(T *ᵥ (ad L R y *ᵥ x)) := by rw [Matrix.mulVec_mulVec]
    _ = -(T *ᵥ (-(ad L R x *ᵥ y))) := by rw [finite_scale_index.L.ad_mul_vec_eq_neg_swap y x]
    _ = (T * ad L R x) *ᵥ y := by rw [Matrix.mulVec_neg, neg_neg, Matrix.mulVec_mulVec]

theorem centroid_mul_comm {L : IntegralLieBracket n} {J₀ : complex_coordinate_condition n ℝ} (h : J₀ ∈ homogeneous_system_of_integral_extension L) {R : Type} [Field R] [CharZero R]
    {T S : transform_compatible n R} (hT : T ∈ exists_common_valuation_denominator L R) (hS : S ∈ exists_common_valuation_denominator L R) : T * S = S * T := by
  have hT' : ∀ y, T * ad L R y = ad L R y * T := hT
  have hS' : ∀ y, S * ad L R y = ad L R y * S := hS
  have hT'' : ∀ y M, T * (ad L R y * M) = ad L R y * (T * M) := fun y M => by rw [← mul_assoc, hT', mul_assoc]
  have hS'' : ∀ y M, S * (ad L R y * M) = ad L R y * (S * M) := fun y M => by rw [← mul_assoc, hS', mul_assoc]
  have hD : T * S - S * T ∈ exists_common_valuation_denominator L R := by
    show ∀ y, (T * S - S * T) * ad L R y = ad L R y * (T * S - S * T)
    intro y
    simp only [sub_mul, mul_sub, mul_assoc, hS', hT', hT'', hS'']
  have h0 : ∀ x, (T * S - S * T) *ᵥ x = 0 := fun x => finite_scale_index.L.eq_zero_of_ad_eq_zero h (by
    rw [ad_centroid_apply L hD, sub_mul, mul_assoc, hS' x, ← mul_assoc, ← ad_centroid_apply L hT, mul_assoc, ← ad_centroid_apply L hT, hS',
      sub_self])
  exact sub_eq_zero.1 (Matrix.toLin'.injective (LinearMap.ext fun x => by
    rw [Matrix.toLin'_apply, h0 x, map_zero, LinearMap.zero_apply]))

theorem map_matrix_mul_1 {a b c : Type} [Fintype b] (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) (B : Matrix b c ℂ) :
    (A * B).map σ = A.map σ * B.map σ := Matrix.map_mul (f := (σ : ℂ →+* ℂ))

theorem matrix_map_symm_map {a b : Type} (σ : ℂ ≃+* ℂ) (A : Matrix a b ℂ) : (A.map σ.symm).map σ = A := by
  ext i j; simp

theorem matrix_map_complex_smul {a b : Type} (σ : ℂ ≃+* ℂ) (z : ℂ) (A : Matrix a b ℂ) : (z • A).map σ = σ z • A.map σ := by
  ext i j; simp

theorem map_ad_aut (L : IntegralLieBracket n) (σ : ℂ ≃+* ℂ) (x : complex_coordinate_condition n ℂ) :
    (ad L ℂ x).map σ = ad L ℂ (fun i => σ (x i)) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem matrix_map_int_cast_fixed {a b : Type} (σ : ℂ ≃+* ℂ) (A : Matrix a b ℤ) : (finite_type_countable_fibre_relations ℂ A).map σ = finite_type_countable_fibre_relations ℂ A := by
  ext i j; simp [finite_type_countable_fibre_relations]

theorem map_mem_denominator_algebra (L : IntegralLieBracket n) (σ : ℂ ≃+* ℂ) {T : transform_compatible n ℂ} (hT : T ∈ exists_common_valuation_denominator L ℂ) : T.map σ ∈ exists_common_valuation_denominator L ℂ := by
  have hT' : ∀ y, T * ad L ℂ y = ad L ℂ y * T := hT
  show ∀ x, T.map σ * ad L ℂ x = ad L ℂ x * T.map σ
  intro x
  have e : ad L ℂ x = (ad L ℂ (fun i => σ.symm (x i))).map σ := by rw [map_ad_aut]; simp
  rw [e, ← map_matrix_mul_1, ← map_matrix_mul_1, hT']

structure ProjectionFactorization (L : IntegralLieBracket n) (L₁ : IntegralLieBracket n₁) (J : Matrix (Fin n₁) (Fin n) ℂ) (J' : Matrix (Fin n) (Fin n₁) ℂ)
    (ε : transform_compatible n ℂ) : Prop where
  a : J' * J = ε
  b : J * ε = J
  c : ε * J' = J'
  d : J * J' ∈ exists_common_valuation_denominator L₁ ℂ
  e : ∀ ω ∈ exists_common_valuation_denominator L₁ ℂ, ∃ z : ℂ, ω * J = z • J
  f : ∀ x, ad L₁ ℂ (J *ᵥ x) = J * ad L ℂ x * J'
  g : ε ∈ exists_common_valuation_denominator L ℂ

variable {L : IntegralLieBracket n} {L₁ : IntegralLieBracket n₁} {J : Matrix (Fin n₁) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin n₁) ℂ} {ε : transform_compatible n ℂ}

theorem ProjectionFactorization.exists_ring_maps_with_nilpotent_images (h : ProjectionFactorization L L₁ J J' ε) (σ : ℂ ≃+* ℂ) : ProjectionFactorization L L₁ (J.map σ) (J'.map σ) (ε.map σ) where
  a := by rw [← map_matrix_mul_1, h.a]
  b := by rw [← map_matrix_mul_1, h.b]
  c := by rw [← map_matrix_mul_1, h.c]
  d := by rw [← map_matrix_mul_1]; exact map_mem_denominator_algebra L₁ σ h.d
  e ω hω := by
    obtain ⟨z, hz⟩ := h.e (ω.map σ.symm) (map_mem_denominator_algebra L₁ σ.symm hω)
    refine ⟨σ z, ?_⟩
    have h1 := congrArg (fun M => M.map σ) hz
    simp only [map_matrix_mul_1, matrix_map_symm_map, matrix_map_complex_smul] at h1
    exact h1
  f x := by
    have h1 := congrArg (fun M => M.map σ) (h.f (fun i => σ.symm (x i)))
    simp only [map_matrix_mul_1, map_ad_aut] at h1
    have e1 : (fun i => σ ((J *ᵥ fun i => σ.symm (x i)) i)) = J.map σ *ᵥ x := by
      ext i; simp [Matrix.mulVec, dotProduct, map_sum]
    have e2 : (fun i => σ (σ.symm (x i))) = x := by ext i; simp
    rw [e1, e2] at h1
    exact h1
  g := map_mem_denominator_algebra L σ h.g

theorem ProjectionFactorization.projection_mul_absorb (h : ProjectionFactorization L L₁ J J' ε) : J' * (J * J') = J' := by rw [← Matrix.mul_assoc, h.a, h.c]

theorem ProjectionFactorization.projection_sandwich (h : ProjectionFactorization L L₁ J J' ε) : J * J' * J = J := by rw [Matrix.mul_assoc, h.a, h.b]

theorem ProjectionFactorization.eval_product_coeff_relation (h : ProjectionFactorization L L₁ J J' ε) : ε * ε = ε := by
  calc ε * ε = (J' * J) * ε := by rw [h.a]
    _ = J' * (J * ε) := Matrix.mul_assoc _ _ _
    _ = ε := by rw [h.b, h.a]

theorem ProjectionFactorization.e' (h : ProjectionFactorization L L₁ J J' ε) {y₁ : complex_coordinate_condition n₁ ℝ} (hL₁ : y₁ ∈ homogeneous_system_of_integral_extension L₁) {ω : transform_compatible n₁ ℂ} (hω : ω ∈ exists_common_valuation_denominator L₁ ℂ) {z : ℂ}
    (hz : ω * J = z • J) : J' * ω = z • J' := by
  calc J' * ω = (J' * (J * J')) * ω := by rw [h.projection_mul_absorb]
    _ = J' * (ω * (J * J')) := by rw [Matrix.mul_assoc, centroid_mul_comm hL₁ h.d hω]
    _ = J' * ((ω * J) * J') := by rw [Matrix.mul_assoc ω]
    _ = z • (J' * (J * J')) := by rw [hz, Matrix.smul_mul, Matrix.mul_smul]
    _ = z • J' := by rw [h.projection_mul_absorb]
end h_arg_5672

section h_arg_1015
variable {n n₁ : ℕ}

theorem map_ad_embedding (L : IntegralLieBracket n) {K : Type} [Field K] (κ : K →+* ℂ) (x : complex_coordinate_condition n K) :
    (ad L K x).map κ = ad L ℂ (fun i => κ (x i)) := by
  ext i j; simp [ad, Matrix.sum_apply, map_sum]

theorem map_mem_extended_matrix_space (L : IntegralLieBracket n) {K : Type} [Field K] (κ : K →+* ℂ) {T : transform_compatible n K} (hT : T ∈ exists_common_valuation_denominator L K) :
    T.map κ ∈ exists_common_valuation_denominator L ℂ := by
  rw [mem_centroid_iff_commutes] at hT ⊢
  intro i
  have h1 := congrArg (fun M => M.map κ) (hT i)
  simp only [Matrix.map_mul (f := κ)] at h1
  have e : ((L.c i).map (Int.cast : ℤ → K)).map κ = (L.c i).map (Int.cast : ℤ → ℂ) := by ext; simp
  rw [e] at h1
  exact h1

theorem commute_of_commute_rational_matrices (L : IntegralLieBracket n) {T : transform_compatible n ℂ} (hT : T ∈ exists_common_valuation_denominator L ℂ) {M : transform_compatible n ℂ}
    (hM : ∀ ω : transform_compatible n ℚ, ω ∈ exists_common_valuation_denominator L ℚ → M * ω.map (Rat.cast : ℚ → ℂ) = ω.map (Rat.cast : ℚ → ℂ) * M) : M * T = T * M := by
  classical
  let B := Module.Basis.ofVectorSpace ℚ ℂ
  let f : Module.Basis.ofVectorSpaceIndex ℚ ℂ → transform_compatible n ℚ := fun b => T.map (fun z => B.repr z b)
  have key : ∀ b (z : ℂ) (m : ℤ), B.repr (z * (m : ℂ)) b = B.repr z b * m := fun b z m => by
    have : z * (m : ℂ) = ((m : ℚ)) • z := by rw [Rat.smul_def]; push_cast; ring
    rw [this, map_smul]; simp [mul_comm]
  have commutator_of_weight_vector : ∀ b (z : ℂ) (m : ℤ), B.repr ((m : ℂ) * z) b = m * B.repr z b := fun b z m => by
    rw [mul_comm, key, mul_comm]
  have hf : ∀ b, f b ∈ exists_common_valuation_denominator L ℚ := fun b => by
    rw [mem_centroid_iff_commutes] at hT ⊢
    intro i
    ext p q
    have h1 := congrArg (fun M : transform_compatible n ℂ => B.repr (M p q) b) (hT i)
    simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply, key, commutator_of_weight_vector] at h1
    simpa [f, Matrix.mul_apply] using h1
  let S : Finset (Module.Basis.ofVectorSpaceIndex ℚ ℂ) := Finset.univ.biUnion fun p : Fin n × Fin n => (B.repr (T p.1 p.2)).support
  have hT' : T = ∑ b ∈ S, (B b : ℂ) • (f b).map (Rat.cast : ℚ → ℂ) := by
    ext p q
    have hsub : (B.repr (T p q)).support ⊆ S := fun b hb => Finset.mem_biUnion.2 ⟨(p, q), Finset.mem_univ _, hb⟩
    have h1 := B.linearCombination_repr (T p q)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hsub (fun i a => a • B i) (fun _ _ => zero_smul _ _)] at h1
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, f]
    conv_lhs => rw [← h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Rat.smul_def, mul_comm]
  rw [hT', Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, hM _ (hf b)]

theorem rational_matrix_mem_centralizer {D : IsHypersurfacePresentation} {O : transform_compatible D.n ℤ} (h : E.matrix_sequence_congruence D ⊤ O) (R : Type) [Field R] : finite_type_countable_fibre_relations R O ∈ exists_common_valuation_denominator D.L R := by
  have int_109 : ∀ i, O * D.L.c i = D.L.c i * O := fun i => by
    ext p j
    have e0 : (D.L.c i).map (Int.cast : ℤ → ℤ) = D.L.c i := by ext; simp
    have h1 := (h (Pi.single i 1) Submodule.mem_top).2 (Pi.single j 1) Submodule.mem_top
    rw [ad_single_one, e0, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one,
      Matrix.mulVec_single_one] at h1
    have h2 := congrFun h1 p
    simpa [Matrix.col_apply, Matrix.transpose_apply] using h2
  rw [mem_centroid_iff_commutes]
  intro i
  have e : (O * D.L.c i).map (Int.castRingHom R) = (D.L.c i * O).map (Int.castRingHom R) := by rw [int_109 i]
  rw [Matrix.map_mul, Matrix.map_mul] at e
  exact e

theorem int_cast_matrix_mul_2 {a b c : Type} [Fintype b] (R : Type) [CommRing R] (A : Matrix a b ℤ) (B : Matrix b c ℤ) :
    finite_type_countable_fibre_relations R (A * B) = finite_type_countable_fibre_relations R A * finite_type_countable_fibre_relations R B := Matrix.map_mul (f := Int.castRingHom R)

theorem commuting_projector_eigenvalue_identity (P O K' : transform_compatible n₁ ℂ) (ι' h_arg_6315 : Matrix (Fin n₁) (Fin n) ℂ) (k : transform_compatible n ℂ) (X : Matrix (Fin n) (Fin n₁) ℂ)
    (z : ℂ) (h_loc_11310 : P * O = O * P) (h_loc_25131 : P * ι' = h_arg_6315) (hz : O * h_arg_6315 = z • h_arg_6315) (hK : K' * h_arg_6315 = h_arg_6315 * k) :
    P * (O * ι' * k * X) = K' * (P * (O * ι' * X)) := by
  calc P * (O * ι' * k * X) = (P * O) * ι' * k * X := by simp only [Matrix.mul_assoc]
    _ = O * (P * ι') * k * X := by rw [h_loc_11310]; simp only [Matrix.mul_assoc]
    _ = (O * h_arg_6315) * k * X := by rw [h_loc_25131]
    _ = z • (h_arg_6315 * k * X) := by rw [hz]; simp only [Matrix.smul_mul]
    _ = z • (K' * h_arg_6315 * X) := by rw [hK]
    _ = K' * ((O * h_arg_6315) * X) := by rw [hz]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    _ = K' * (O * (P * ι') * X) := by rw [h_loc_25131]
    _ = K' * (P * (O * ι' * X)) := by
        rw [show P * (O * ι' * X) = O * (P * ι') * X by
          rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc P O, h_loc_11310]; simp only [Matrix.mul_assoc]]
end h_arg_1015

section h_arg_5989
variable {D D₁ : IsHypersurfacePresentation} {F : Equ_100} {ε : transform_compatible D.n ℂ} {q : ℕ} (b : Int_101 D D₁ F ε q)

theorem projection_factorization_of_mem (hε : ε ∈ exists_common_valuation_denominator D.L ℂ) : ProjectionFactorization D.L D₁.L b.J b.J' ε :=
  ⟨b.sec_103.1, b.sec_103.2.1, b.sec_103.2.2.1, b.sec_103.2.2.2.2.1, b.sec_103.2.2.2.2.2.1, b.sec_103.2.2.2.2.2.2, hε⟩

theorem mapped_projection_product (σ : ℂ ≃+* ℂ) : b.J.map σ * b.J'.map σ * finite_type_countable_fibre_relations ℂ b.ι = b.J.map σ := by
  have h1 := congrArg (fun M => M.map σ) b.sec_103.2.2.2.1
  simp only [map_matrix_mul_1, matrix_map_int_cast_fixed] at h1
  exact h1

theorem conjugate_projection_mul_inclusion (hε : ε ∈ exists_common_valuation_denominator D.L ℂ) (σ : ℂ ≃+* ℂ) : b.J'.map σ * finite_type_countable_fibre_relations ℂ b.ι = ε.map σ := by
  have h := (projection_factorization_of_mem b hε).exists_ring_maps_with_nilpotent_images σ
  calc b.J'.map σ * finite_type_countable_fibre_relations ℂ b.ι = (b.J'.map σ * (b.J.map σ * b.J'.map σ)) * finite_type_countable_fibre_relations ℂ b.ι := by rw [h.projection_mul_absorb]
    _ = b.J'.map σ * (b.J.map σ * b.J'.map σ * finite_type_countable_fibre_relations ℂ b.ι) := by simp only [Matrix.mul_assoc]
    _ = ε.map σ := by rw [mapped_projection_product, h.a]

theorem sum_cast_triple_products_eq_one : ∑ i, finite_type_countable_fibre_relations ℂ (b.O i) * finite_type_countable_fibre_relations ℂ b.ι * finite_type_countable_fibre_relations ℂ (b.X i) = 1 := by
  have h1 := congrArg (fun M => M.map (Int.cast : ℤ → ℂ)) b.one.1
  ext p q
  have h2 := congrFun (congrFun h1 p) q
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, finite_type_countable_fibre_relations] at h2 ⊢
  push_cast at h2
  exact h2

theorem sum_cast_products_eq_one (K : Type) [Field K] : ∑ i, finite_type_countable_fibre_relations K (b.O i * b.ι) * finite_type_countable_fibre_relations K (b.X i) = 1 := by
  have h1 := congrArg (fun M => M.map (Int.cast : ℤ → K)) b.one.1
  ext p q
  have h2 := congrFun (congrFun h1 p) q
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, finite_type_countable_fibre_relations] at h2 ⊢
  push_cast at h2 ⊢
  exact h2

theorem exists_matching_orthogonal_embedding (ρ : ℂ ≃+* ℂ) : ∃ τ₀ ∈ b.s, characters_agree_on_domain F ρ τ₀ ∧ (∀ t ∈ b.s, characters_agree_on_domain F ρ t → t = τ₀) ∧ b.J.map ρ = b.J.map τ₀ ∧
    b.J'.map ρ = b.J'.map τ₀ ∧ ∀ τ ∈ b.s, τ ≠ τ₀ → b.J'.map ρ * b.J.map τ = 0 := by
  obtain ⟨τ₀, ⟨h0s, h_loc_11541⟩, hu⟩ := (b.rat.2.2.2.2.1 ρ).2
  refine ⟨τ₀, h0s, h_loc_11541, fun t ht ha => hu t ⟨ht, ha⟩, ?_, ?_, ?_⟩
  · ext i j; exact h_loc_11541 _ (b.rat.1 i j)
  · ext i j; exact h_loc_11541 _ (b.rat.2.1 i j)
  · intro τ hτ eva_108
    have hna : ¬ characters_agree_on_domain F (τ.trans ρ.symm) (.refl ℂ) := fun h_le_4758 => eva_108 (hu τ ⟨hτ, fun z hz => by
      have := h_le_4758 z hz
      simp only [RingEquiv.trans_apply, RingEquiv.refl_apply] at this
      rw [show ρ z = ρ (ρ.symm (τ z)) by rw [this], RingEquiv.apply_symm_apply]⟩)
    have h1 := congrArg (fun M => M.map ρ) ((b.rat.2.2.2.2.1 (τ.trans ρ.symm)).1 hna)
    simp only [map_matrix_mul_1] at h1
    have e : (b.J.map (τ.trans ρ.symm)).map ρ = b.J.map τ := by ext; simp
    rw [e] at h1
    simpa using h1

theorem distinct_conjugate_blocks_orthogonal {σ : ℂ ≃+* ℂ} (hσ : σ ∈ b.s) : ∀ τ ∈ b.s, τ ≠ σ → b.J'.map σ * b.J.map τ = 0 := by
  obtain ⟨τ₀, _, -, hu, -, -, ho⟩ := exists_matching_orthogonal_embedding b σ
  have e := hu σ hσ (fun _ _ => rfl)
  subst e
  exact ho
end h_arg_5989

section assemble_conjugate_matrix
variable {D D₁ : IsHypersurfacePresentation} {F : Equ_100} {ε : transform_compatible D.n ℂ} {q : ℕ} (b : Int_101 D D₁ F ε q)

def assemble_conjugate_matrix (kf : (ℂ ≃+* ℂ) → transform_compatible D.n ℂ) : transform_compatible D₁.n ℂ := ∑ σ ∈ b.s, b.J.map σ * kf σ * b.J'.map σ

include b in
theorem projector_defined_over_coordinates : matrix_defined_over_coordinates F ε := fun i j => by
  rw [← b.sec_103.1, Matrix.mul_apply]
  exact IntermediateField.sum_mem _ fun r _ => IntermediateField.mul_mem _ (b.rat.2.1 i r) (b.rat.1 r j)

variable (hε : ε ∈ exists_common_valuation_denominator D.L ℂ)
include hε

theorem extension_eq_constant_assembly (k : transform_compatible D.n ℂ) (hk : ∀ T ∈ exists_common_valuation_denominator D.L ℂ, k * T = T * k) : b.ext ℂ k = assemble_conjugate_matrix b fun _ => k := by
  have hs : ∑ σ ∈ b.s, (b.J * b.J').map σ = 1 := b.rat.2.2.2.2.2
  have eve_101 : ∀ σ ∈ b.s, (b.J * b.J').map σ * b.ext ℂ k = b.J.map σ * k * b.J'.map σ := by
    intro σ _
    have h := (projection_factorization_of_mem b hε).exists_ring_maps_with_nilpotent_images σ
    have hP : (b.J * b.J').map σ = b.J.map σ * b.J'.map σ := map_matrix_mul_1 _ _ _
    have hK : b.J.map σ * k * b.J'.map σ * b.J.map σ = b.J.map σ * k := by
      rw [Matrix.mul_assoc (b.J.map σ * k), h.a, Matrix.mul_assoc, hk _ h.g, ← Matrix.mul_assoc, h.b]
    have h_loc_25131 := mapped_projection_product b σ
    rw [hP]
    unfold Int_101.ext
    rw [Matrix.mul_sum]
    have term : ∀ i, b.J.map σ * b.J'.map σ * (finite_type_countable_fibre_relations ℂ (b.O i * b.ι) * k * finite_type_countable_fibre_relations ℂ (b.X i)) =
        b.J.map σ * k * b.J'.map σ * (b.J.map σ * b.J'.map σ * (finite_type_countable_fibre_relations ℂ (b.O i) * finite_type_countable_fibre_relations ℂ b.ι * finite_type_countable_fibre_relations ℂ (b.X i))) := fun i => by
      obtain ⟨z, hz⟩ := h.e _ (rational_matrix_mem_centralizer (b.one.2 i) ℂ)
      rw [int_cast_matrix_mul_2]
      exact commuting_projector_eigenvalue_identity _ _ _ _ _ k _ z (centroid_mul_comm D₁.mem h.d (rational_matrix_mem_centralizer (b.one.2 i) ℂ)) h_loc_25131 hz hK
    rw [Finset.sum_congr rfl fun i _ => term i, ← Matrix.mul_sum, ← Matrix.mul_sum, sum_cast_triple_products_eq_one, Matrix.mul_one,
      ← Matrix.mul_assoc, hK]
  calc b.ext ℂ k = (∑ σ ∈ b.s, (b.J * b.J').map σ) * b.ext ℂ k := by rw [hs, Matrix.one_mul]
    _ = assemble_conjugate_matrix b (fun _ => k) := by rw [Matrix.sum_mul]; exact Finset.sum_congr rfl eve_101

variable (kf : (ℂ ≃+* ℂ) → transform_compatible D.n ℂ)

theorem assemble_mul_inclusion {τ : ℂ ≃+* ℂ} (hτ : τ ∈ b.s) : assemble_conjugate_matrix b kf * b.J.map τ = b.J.map τ * kf τ * ε.map τ := by
  unfold assemble_conjugate_matrix
  rw [Matrix.sum_mul, Finset.sum_eq_single τ]
  · rw [Matrix.mul_assoc (b.J.map τ * kf τ), ((projection_factorization_of_mem b hε).exists_ring_maps_with_nilpotent_images τ).a]
  · intro σ hσ eva_108
    rw [Matrix.mul_assoc (b.J.map σ * kf σ), distinct_conjugate_blocks_orthogonal b hσ τ hτ (Ne.symm eva_108), Matrix.mul_zero]
  · intro h; exact absurd hτ h

theorem assemble_conjugate_intertwines (hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ) (ρ : ℂ ≃+* ℂ) :
    ∃ τ₀ ∈ b.s, characters_agree_on_domain F ρ τ₀ ∧ b.J'.map ρ * assemble_conjugate_matrix b kf = kf τ₀ * b.J'.map ρ := by
  obtain ⟨τ₀, h0, ha, -, blo_104, hJ', ho⟩ := exists_matching_orthogonal_embedding b ρ
  have h := (projection_factorization_of_mem b hε).exists_ring_maps_with_nilpotent_images τ₀
  have h_lt_774 : ε.map ρ = ε.map τ₀ := by ext i j; exact ha _ (projector_defined_over_coordinates b i j)
  refine ⟨τ₀, h0, ha, ?_⟩
  unfold assemble_conjugate_matrix
  rw [Matrix.mul_sum, Finset.sum_eq_single τ₀]
  · rw [hJ', ← Matrix.mul_assoc, ← Matrix.mul_assoc, h.a, ← hk _ h0, Matrix.mul_assoc, h.c]
  · intro σ hσ eva_108
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ho σ hσ eva_108, Matrix.zero_mul, Matrix.zero_mul]
  · intro h; exact absurd h0 h

theorem projection_mul_assemble (hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ) {σ : ℂ ≃+* ℂ} (hσ : σ ∈ b.s) :
    b.J'.map σ * assemble_conjugate_matrix b kf = kf σ * b.J'.map σ := by
  obtain ⟨τ₀, h0, ha, e⟩ := assemble_conjugate_intertwines b hε kf hk σ
  obtain ⟨t, -, -, hu, -⟩ := exists_matching_orthogonal_embedding b σ
  have e1 := hu σ hσ (fun _ _ => rfl)
  have e2 := hu τ₀ h0 ha
  rw [e, e2.trans e1.symm]

theorem commute_assemble {T : transform_compatible D₁.n ℂ} (hT : T ∈ exists_common_valuation_denominator D₁.L ℂ) : T * assemble_conjugate_matrix b kf = assemble_conjugate_matrix b kf * T := by
  unfold assemble_conjugate_matrix
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h := (projection_factorization_of_mem b hε).exists_ring_maps_with_nilpotent_images σ
  obtain ⟨z, hz⟩ := h.e T hT
  have hz' := h.e' D₁.mem hT hz
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hz, Matrix.mul_assoc (b.J.map σ * kf σ) (b.J'.map σ) T, hz']
  simp only [Matrix.smul_mul, Matrix.mul_smul]

theorem assemble_mul (kf' : (ℂ ≃+* ℂ) → transform_compatible D.n ℂ) (hk' : ∀ σ ∈ b.s, kf' σ * ε.map σ = ε.map σ * kf' σ) :
    assemble_conjugate_matrix b kf * assemble_conjugate_matrix b kf' = assemble_conjugate_matrix b (fun σ => kf σ * kf' σ) := by
  calc assemble_conjugate_matrix b kf * assemble_conjugate_matrix b kf' = ∑ σ ∈ b.s, b.J.map σ * kf σ * b.J'.map σ * assemble_conjugate_matrix b kf' := Matrix.sum_mul _ _ _
    _ = ∑ σ ∈ b.s, b.J.map σ * kf σ * (b.J'.map σ * assemble_conjugate_matrix b kf') := by simp only [Matrix.mul_assoc]
    _ = ∑ σ ∈ b.s, b.J.map σ * kf σ * (kf' σ * b.J'.map σ) :=
        Finset.sum_congr rfl fun σ hσ => by rw [projection_mul_assemble b hε kf' hk' hσ]
    _ = assemble_conjugate_matrix b (fun σ => kf σ * kf' σ) := by unfold assemble_conjugate_matrix; simp only [Matrix.mul_assoc]

theorem assemble_intertwines_ad (hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ)
    (hH : ∀ σ ∈ b.s, ∀ a, kf σ * ad D.L ℂ a = ad D.L ℂ (kf σ *ᵥ a) * kf σ) (y : complex_coordinate_condition D₁.n ℂ) :
    assemble_conjugate_matrix b kf * ad D₁.L ℂ y = ad D₁.L ℂ (assemble_conjugate_matrix b kf *ᵥ y) * assemble_conjugate_matrix b kf := by
  have hy : y = ∑ τ ∈ b.s, b.J.map τ *ᵥ (b.J'.map τ *ᵥ y) := by
    conv_lhs => rw [← Matrix.one_mulVec y, ← b.rat.2.2.2.2.2]
    rw [Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_matrix_mul_1, ← Matrix.mulVec_mulVec]
  have one : ∀ τ ∈ b.s, ∀ a, assemble_conjugate_matrix b kf * ad D₁.L ℂ (b.J.map τ *ᵥ a) =
      ad D₁.L ℂ (assemble_conjugate_matrix b kf *ᵥ (b.J.map τ *ᵥ a)) * assemble_conjugate_matrix b kf := by
    intro τ hτ a
    have h := (projection_factorization_of_mem b hε).exists_ring_maps_with_nilpotent_images τ
    have wed_100 : assemble_conjugate_matrix b kf *ᵥ (b.J.map τ *ᵥ a) = b.J.map τ *ᵥ (kf τ *ᵥ (ε.map τ *ᵥ a)) := by
      rw [Matrix.mulVec_mulVec, assemble_mul_inclusion b hε kf hτ, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [wed_100]
    calc assemble_conjugate_matrix b kf * ad D₁.L ℂ (b.J.map τ *ᵥ a) = b.J.map τ * kf τ * ε.map τ * ad D.L ℂ a * b.J'.map τ := by
          rw [h.f, ← Matrix.mul_assoc, ← Matrix.mul_assoc, assemble_mul_inclusion b hε kf hτ]
      _ = b.J.map τ * (kf τ * ad D.L ℂ (ε.map τ *ᵥ a)) * b.J'.map τ := by
          simp only [ad_centroid_apply D.L h.g, Matrix.mul_assoc]
      _ = b.J.map τ * ad D.L ℂ (kf τ *ᵥ (ε.map τ *ᵥ a)) * (kf τ * b.J'.map τ) := by
          rw [hH τ hτ]; simp only [Matrix.mul_assoc]
      _ = b.J.map τ * ad D.L ℂ (kf τ *ᵥ (ε.map τ *ᵥ a)) * (b.J'.map τ * assemble_conjugate_matrix b kf) := by
          rw [projection_mul_assemble b hε kf hk hτ]
      _ = ad D₁.L ℂ (b.J.map τ *ᵥ (kf τ *ᵥ (ε.map τ *ᵥ a))) * assemble_conjugate_matrix b kf := by
          simp only [h.f, Matrix.mul_assoc]
  rw [hy, finite_scale_index.L.ad_sum_1, Matrix.mulVec_sum, finite_scale_index.L.ad_sum_1, Matrix.mul_sum, Matrix.sum_mul]
  exact Finset.sum_congr rfl fun τ hτ => one τ hτ _

theorem assembled_constant_mul_inclusion (k : transform_compatible D.n ℂ) (hk : ∀ T ∈ exists_common_valuation_denominator D.L ℂ, k * T = T * k) :
    assemble_conjugate_matrix b (fun _ => k) * finite_type_countable_fibre_relations ℂ b.ι = finite_type_countable_fibre_relations ℂ b.ι * k := by
  calc assemble_conjugate_matrix b (fun _ => k) * finite_type_countable_fibre_relations ℂ b.ι = ∑ σ ∈ b.s, b.J.map σ * k := by
        unfold assemble_conjugate_matrix
        rw [Matrix.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have h := (projection_factorization_of_mem b hε).exists_ring_maps_with_nilpotent_images σ
        rw [Matrix.mul_assoc (b.J.map σ * k), conjugate_projection_mul_inclusion b hε, Matrix.mul_assoc, hk _ h.g, ← Matrix.mul_assoc, h.b]
    _ = (∑ σ ∈ b.s, (b.J * b.J').map σ) * finite_type_countable_fibre_relations ℂ b.ι * k := by
        rw [Matrix.sum_mul, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [map_matrix_mul_1, mapped_projection_product]
    _ = finite_type_countable_fibre_relations ℂ b.ι * k := by rw [b.rat.2.2.2.2.2, Matrix.one_mul]
end assemble_conjugate_matrix

section embedded_transform
variable {n n₁ : ℕ} {L : IntegralLieBracket n} {L₁ : IntegralLieBracket n₁} {J : Matrix (Fin n₁) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin n₁) ℂ}
  {ε : transform_compatible n ℂ}

def embedded_transform (J : Matrix (Fin n₁) (Fin n) ℂ) (J' : Matrix (Fin n) (Fin n₁) ℂ) (ε : transform_compatible n ℂ) (k : transform_compatible n₁ ℂ) : transform_compatible n ℂ :=
  J' * k * J + (1 - ε)

theorem ProjectionFactorization.blo_104 (h : ProjectionFactorization L L₁ J J' ε) : J * (1 - ε) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, h.b, sub_self]
theorem ProjectionFactorization.one_sub_projection_mul_eq_zero (h : ProjectionFactorization L L₁ J J' ε) : (1 - ε) * J' = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, h.c, sub_self]
theorem ProjectionFactorization.complement_idempotent_of_factorization (h : ProjectionFactorization L L₁ J J' ε) : (1 - ε) * (1 - ε) = 1 - ε := by
  rw [sub_mul, one_mul, mul_sub, mul_one, h.eval_product_coeff_relation, sub_self, sub_zero]
theorem ProjectionFactorization.projection_factor_idempotent (h : ProjectionFactorization L L₁ J J' ε) : ε * (1 - ε) = 0 := by rw [mul_sub, mul_one, h.eval_product_coeff_relation, sub_self]
theorem ProjectionFactorization.one_sub_commutes_ad (h : ProjectionFactorization L L₁ J J' ε) : ∀ x, (1 - ε) * ad L ℂ x = ad L ℂ x * (1 - ε) := fun x => by
  rw [sub_mul, mul_sub, one_mul, mul_one, (h.g : ∀ x, ε * ad L ℂ x = ad L ℂ x * ε) x]

variable (h : ProjectionFactorization L L₁ J J' ε) {k : transform_compatible n₁ ℂ} (ultrafilter_prime_weight : k * (J * J') = (J * J') * k)
include h

include ultrafilter_prime_weight in
theorem projection_intertwines_extension : J' * k = embedded_transform J J' ε k * J' := by
  calc J' * k = J' * (J * J') * k := by rw [h.projection_mul_absorb]
    _ = J' * (k * (J * J')) := by rw [ultrafilter_prime_weight]; simp only [Matrix.mul_assoc]
    _ = embedded_transform J J' ε k * J' := by
        unfold embedded_transform
        rw [Matrix.add_mul, h.one_sub_projection_mul_eq_zero, add_zero]
        simp only [Matrix.mul_assoc]

theorem extension_fixes_complement : embedded_transform J J' ε k * (1 - ε) = 1 - ε := by
  unfold embedded_transform
  rw [add_mul, Matrix.mul_assoc (J' * k) J (1 - ε), h.blo_104, Matrix.mul_zero, zero_add, h.complement_idempotent_of_factorization]

include ultrafilter_prime_weight in
theorem extend_mul_1 (k' : transform_compatible n₁ ℂ) : embedded_transform J J' ε k * embedded_transform J J' ε k' = embedded_transform J J' ε (k * k') := by
  unfold embedded_transform
  have e1 : J' * k * J * (J' * k' * J) = J' * (k * k') * J := by
    calc J' * k * J * (J' * k' * J) = J' * (k * (J * J')) * k' * J := by simp only [Matrix.mul_assoc]
      _ = J' * (J * J') * k * k' * J := by rw [ultrafilter_prime_weight]; simp only [Matrix.mul_assoc]
      _ = J' * (k * k') * J := by rw [h.projection_mul_absorb]; simp only [Matrix.mul_assoc]
  have coordinate_height_bound_one : J' * k * J * (1 - ε) = 0 := by rw [Matrix.mul_assoc (J' * k) J, h.blo_104, Matrix.mul_zero]
  have hz2 : (1 - ε) * (J' * k' * J) = 0 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.one_sub_projection_mul_eq_zero, Matrix.zero_mul, Matrix.zero_mul]
  rw [add_mul, mul_add, mul_add, e1, coordinate_height_bound_one, hz2, h.complement_idempotent_of_factorization, add_zero, zero_add]

theorem extend_one_2 : embedded_transform J J' ε 1 = 1 := by
  unfold embedded_transform
  rw [Matrix.mul_one, h.a, add_sub_cancel]

include ultrafilter_prime_weight in
theorem extend_intertwines_ad (hH : ∀ a, k * ad L₁ ℂ a = ad L₁ ℂ (k *ᵥ a) * k) (a : complex_coordinate_condition n ℂ) :
    embedded_transform J J' ε k * ad L ℂ a = ad L ℂ (embedded_transform J J' ε k *ᵥ a) * embedded_transform J J' ε k := by
  have hg : ∀ x, ε * ad L ℂ x = ad L ℂ x * ε := h.g
  have one_sub_commutes_ad : (1 - ε) ∈ exists_common_valuation_denominator L ℂ := h.one_sub_commutes_ad
  set b' := J' *ᵥ (k *ᵥ (J *ᵥ a)) with hb'
  have h_loc_6259 : embedded_transform J J' ε k *ᵥ a = b' + (1 - ε) *ᵥ a := by
    unfold embedded_transform
    rw [Matrix.add_mulVec, hb']
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have h_loc_13515 : J *ᵥ b' = k *ᵥ (J *ᵥ a) := by
    have e : J * (J' * (k * J)) = k * J := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← ultrafilter_prime_weight, Matrix.mul_assoc, h.projection_sandwich]
    rw [hb']
    simp only [Matrix.mulVec_mulVec, e]
  have h_le_5051 : ε *ᵥ b' = b' := by
    rw [hb']
    simp only [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, h.c]
  have h_loc_18772 : ε * ad L ℂ b' = ad L ℂ b' := by rw [← ad_centroid_apply L h.g, h_le_5051]
  have hAε : J * ad L ℂ a * ε = J * ad L ℂ a := by
    rw [Matrix.mul_assoc, ← hg a, ← Matrix.mul_assoc, h.b]
  have e1 : J * ad L ℂ b' * J' * k = k * J * ad L ℂ a * J' := by
    calc J * ad L ℂ b' * J' * k = ad L₁ ℂ (J *ᵥ b') * k := by rw [h.f]
      _ = ad L₁ ℂ (k *ᵥ (J *ᵥ a)) * k := by rw [h_loc_13515]
      _ = k * ad L₁ ℂ (J *ᵥ a) := (hH _).symm
      _ = k * J * ad L ℂ a * J' := by rw [h.f]; simp only [Matrix.mul_assoc]
  have key : ad L ℂ b' * (J' * k * J) = J' * k * J * ad L ℂ a := by
    calc ad L ℂ b' * (J' * k * J) = ε * ad L ℂ b' * (J' * k * J) := by rw [h_loc_18772]
      _ = J' * (J * ad L ℂ b' * J' * k) * J := by rw [← h.a]; simp only [Matrix.mul_assoc]
      _ = J' * (k * J * ad L ℂ a * J') * J := by rw [e1]
      _ = J' * k * (J * ad L ℂ a * ε) := by rw [← h.a]; simp only [Matrix.mul_assoc]
      _ = J' * k * J * ad L ℂ a := by rw [hAε]; simp only [Matrix.mul_assoc]
  have h_loc_24222 : ad L ℂ b' * (1 - ε) = 0 := by
    calc ad L ℂ b' * (1 - ε) = ε * ad L ℂ b' * (1 - ε) := by rw [h_loc_18772]
      _ = ad L ℂ b' * ε * (1 - ε) := by rw [hg b']
      _ = 0 := by rw [mul_assoc, h.projection_factor_idempotent, mul_zero]
  have matrix_submodule_bound_combined : (1 - ε) * ad L ℂ a * (J' * k * J) = 0 := by
    rw [h.one_sub_commutes_ad a, mul_assoc, ← Matrix.mul_assoc (1 - ε) (J' * k) J, ← Matrix.mul_assoc (1 - ε) J' k, h.one_sub_projection_mul_eq_zero,
      Matrix.zero_mul, Matrix.zero_mul, mul_zero]
  have integral_base_of_positive_level : (1 - ε) * ad L ℂ a * (1 - ε) = (1 - ε) * ad L ℂ a := by rw [h.one_sub_commutes_ad a, mul_assoc, h.complement_idempotent_of_factorization]
  have h_loc_6751 : ad L ℂ (embedded_transform J J' ε k *ᵥ a) = ad L ℂ b' + (1 - ε) * ad L ℂ a := by
    rw [h_loc_6259, finite_scale_index.L.ad_add_3, ad_centroid_apply L one_sub_commutes_ad]
  rw [h_loc_6751]
  show (J' * k * J + (1 - ε)) * ad L ℂ a = (ad L ℂ b' + (1 - ε) * ad L ℂ a) * (J' * k * J + (1 - ε))
  calc (J' * k * J + (1 - ε)) * ad L ℂ a = J' * k * J * ad L ℂ a + (1 - ε) * ad L ℂ a := add_mul _ _ _
    _ = ad L ℂ b' * (J' * k * J) + ad L ℂ b' * (1 - ε) +
        ((1 - ε) * ad L ℂ a * (J' * k * J) + (1 - ε) * ad L ℂ a * (1 - ε)) := by
        rw [key, h_loc_24222, matrix_submodule_bound_combined, integral_base_of_positive_level, add_zero, zero_add]
    _ = (ad L ℂ b' + (1 - ε) * ad L ℂ a) * (J' * k * J + (1 - ε)) := by rw [add_mul, mul_add, mul_add]

theorem exists_scalar_action_on_projector {y₀ : complex_coordinate_condition n ℝ} (hL : y₀ ∈ homogeneous_system_of_integral_extension L) {y₁ : complex_coordinate_condition n₁ ℝ} (hL₁ : y₁ ∈ homogeneous_system_of_integral_extension L₁) {T : transform_compatible n ℂ} (hT : T ∈ exists_common_valuation_denominator L ℂ) :
    ∃ z : ℂ, T * ε = z • ε := by
  have h_le_1534 : T * ε = ε * T := centroid_mul_comm hL hT h.g
  have hT' : ∀ x, T * ad L ℂ x = ad L ℂ x * T := hT
  have hg : ∀ x, ε * ad L ℂ x = ad L ℂ x * ε := h.g
  have hP : ∀ x, J * J' * ad L₁ ℂ x = ad L₁ ℂ x * (J * J') := h.d
  have h_loc_3705 : (1 - J * J') ∈ exists_common_valuation_denominator L₁ ℂ := fun x => by rw [sub_mul, mul_sub, one_mul, mul_one, hP x]
  have h_le_5294 : ∀ x, (1 - J * J') * ad L₁ ℂ x = ad L₁ ℂ x * (1 - J * J') := h_loc_3705
  have map_zeta_ratio_inv_action : J * T * J' * (1 - J * J') = 0 := by
    rw [mul_sub, mul_one, Matrix.mul_assoc (J * T) J' (J * J'), h.projection_mul_absorb, sub_self]
  have determinant_product_equations_of_fintype : (1 - J * J') * (J * T * J') = 0 := by
    have e : J * J' * (J * T * J') = J * T * J' := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h.projection_sandwich]
    rw [sub_mul, one_mul, e, sub_self]
  have hc : ∀ c, J * T * J' * (J * ad L ℂ c * J') = J * ad L ℂ c * J' * (J * T * J') := fun c => by
    calc J * T * J' * (J * ad L ℂ c * J') = J * (T * (ε * ad L ℂ c)) * J' := by
          rw [← h.a]; simp only [Matrix.mul_assoc]
      _ = J * (ad L ℂ c * (ε * T)) * J' := by
          rw [hg c, ← mul_assoc, hT' c, mul_assoc, ← h_le_1534, h_le_1534]
      _ = J * ad L ℂ c * J' * (J * T * J') := by rw [← h.a]; simp only [Matrix.mul_assoc]
  have hT₁ : J * T * J' ∈ exists_common_valuation_denominator L₁ ℂ := by
    show ∀ y, J * T * J' * ad L₁ ℂ y = ad L₁ ℂ y * (J * T * J')
    intro y
    have hy : ad L₁ ℂ y = J * ad L ℂ (J' *ᵥ y) * J' + (1 - J * J') * ad L₁ ℂ y := by
      rw [← h.f, ← ad_centroid_apply L₁ h_loc_3705, ← finite_scale_index.L.ad_add_3, Matrix.mulVec_mulVec, sub_mulVec, one_mulVec, add_sub_cancel]
    rw [hy, mul_add, add_mul, hc, ← mul_assoc, map_zeta_ratio_inv_action, zero_mul, h_le_5294 y, mul_assoc, determinant_product_equations_of_fintype, mul_zero]
  obtain ⟨z, hz⟩ := h.e _ hT₁
  refine ⟨z, ?_⟩
  have e2 : J' * (J * T * J' * J) = T * ε := by
    calc J' * (J * T * J' * J) = (J' * J) * T * (J' * J) := by simp only [Matrix.mul_assoc]
      _ = T * ε := by rw [h.a, ← h_le_1534, mul_assoc, h.eval_product_coeff_relation]
  rw [← e2, hz, Matrix.mul_smul, h.a]

theorem commute_extend {y₀ : complex_coordinate_condition n ℝ} (hL : y₀ ∈ homogeneous_system_of_integral_extension L) {y₁ : complex_coordinate_condition n₁ ℝ} (hL₁ : y₁ ∈ homogeneous_system_of_integral_extension L₁) {T : transform_compatible n ℂ} (hT : T ∈ exists_common_valuation_denominator L ℂ) :
    T * embedded_transform J J' ε k = embedded_transform J J' ε k * T := by
  obtain ⟨z, hz⟩ := exists_scalar_action_on_projector h hL hL₁ hT
  have h_le_1534 : T * ε = ε * T := centroid_mul_comm hL hT h.g
  have h_loc_12744 : T * J' = z • J' := by rw [← h.c, ← Matrix.mul_assoc, hz, Matrix.smul_mul]
  have admissible_polynomial_condition_1 : J * T = z • J := by rw [← h.b, Matrix.mul_assoc, ← h_le_1534, hz, Matrix.mul_smul]
  unfold embedded_transform
  rw [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, h_le_1534, ← Matrix.mul_assoc T (J' * k) J,
    ← Matrix.mul_assoc T J' k, h_loc_12744, Matrix.mul_assoc (J' * k) J T, admissible_polynomial_condition_1]
  simp only [Matrix.smul_mul, Matrix.mul_smul]
end embedded_transform

section h_arg_6168
variable {n : ℕ}

theorem lie_automorphism_iff_basis {L : IntegralLieBracket n} {R : Type} [CommRing R] {g : transform_compatible n R} :
    finite_scale_index.L.SurjectiveParabolicLieEndomorphism L g ↔ ∀ i, g * (L.c i).map (Int.cast : ℤ → R) = ad L R (g *ᵥ Pi.single i 1) * g := by
  constructor
  · intro h i
    have h' : ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g := h
    have := h' (Pi.single i 1)
    rwa [ad_single_one] at this
  · intro h
    show ∀ x, g * ad L R x = ad L R (g *ᵥ x) * g
    intro x
    have e1 : x = ∑ i, x i • (Pi.single i 1 : Fin n → R) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    calc g * ad L R x = g * ad L R (∑ i, x i • Pi.single i 1) := by rw [← e1]
      _ = ∑ i, x i • (g * (L.c i).map (Int.cast : ℤ → R)) := by
          rw [finite_scale_index.L.ad_sum_1, Finset.mul_sum]; simp only [finite_scale_index.L.ad_smul_of_comm_ring, ad_single_one, Matrix.mul_smul]
      _ = ∑ i, x i • (ad L R (g *ᵥ Pi.single i 1) * g) := by simp only [h]
      _ = ad L R (g *ᵥ ∑ i, x i • Pi.single i 1) * g := by
          rw [Matrix.mulVec_sum, finite_scale_index.L.ad_sum_1, Finset.sum_mul]
          simp only [Matrix.mulVec_smul, finite_scale_index.L.ad_smul_of_comm_ring, Matrix.smul_mul]
      _ = ad L R (g *ᵥ x) * g := by rw [← e1]

theorem map_mul_vec_single {K : Type} [Field K] (κ : K →+* ℂ) (g : transform_compatible n K) (i : Fin n) :
    (fun j => κ ((g *ᵥ Pi.single i 1) j)) = g.map κ *ᵥ Pi.single i 1 := by
  ext j
  rw [RingHom.map_mulVec]
  congr 1
  ext m
  by_cases hm : m = i
  · subst hm; simp
  · simp [Pi.single_apply, hm]

theorem lie_automorphism_of_map {L : IntegralLieBracket n} {K : Type} [Field K] (κ : K →+* ℂ) {g : transform_compatible n K}
    (h : ∀ y, g.map κ * ad L ℂ y = ad L ℂ (g.map κ *ᵥ y) * g.map κ) : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L g := by
  rw [lie_automorphism_iff_basis]
  intro i
  refine Matrix.map_injective κ.injective ?_
  simp only [Matrix.map_mul (f := κ), map_ad_embedding]
  have e1 : ((L.c i).map (Int.cast : ℤ → K)).map κ = (L.c i).map (Int.cast : ℤ → ℂ) := by ext; simp
  rw [e1, map_mul_vec_single, ← ad_single_one L ℂ i]
  exact h _

theorem map_intertwines_ad_1 {L : IntegralLieBracket n} {K : Type} [Field K] (κ : K →+* ℂ) {g : transform_compatible n K} (h : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L g) :
    ∀ y, g.map κ * ad L ℂ y = ad L ℂ (g.map κ *ᵥ y) * g.map κ := by
  have hC : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L (g.map κ) := by
    rw [lie_automorphism_iff_basis] at h ⊢
    intro i
    have h1 := congrArg (fun M => M.map κ) (h i)
    simp only [Matrix.map_mul (f := κ), map_ad_embedding] at h1
    have e1 : ((L.c i).map (Int.cast : ℤ → K)).map κ = (L.c i).map (Int.cast : ℤ → ℂ) := by ext; simp
    rw [e1, map_mul_vec_single] at h1
    exact h1
  exact hC

theorem commute_of_map {L : IntegralLieBracket n} {K : Type} [Field K] (κ : K →+* ℂ) {g : transform_compatible n K}
    (h : ∀ T ∈ exists_common_valuation_denominator L ℂ, T * g.map κ = g.map κ * T) : ∀ T ∈ exists_common_valuation_denominator L K, T * g = g * T := fun T hT =>
  Matrix.map_injective κ.injective (by simp only [Matrix.map_mul (f := κ)]; exact h _ (map_mem_extended_matrix_space L κ hT))

theorem map_commutes_with_centroid (L : IntegralLieBracket n) (K : Type) [Field K] (κ : K →+* ℂ) {k : transform_compatible n K}
    (hk : ∀ T ∈ exists_common_valuation_denominator L K, T * k = k * T) : ∀ T ∈ exists_common_valuation_denominator L ℂ, k.map κ * T = T * k.map κ := by
  haveI : CharZero K := RingHom.charZero κ
  intro T hT
  refine commute_of_commute_rational_matrices L hT fun ω hω => ?_
  have h_loc_16475 : ω.map (Rat.cast : ℚ → K) ∈ exists_common_valuation_denominator L K := by
    rw [mem_centroid_iff_commutes] at hω ⊢
    intro i
    have h1 := congrArg (fun M => M.map (Rat.castHom K)) (hω i)
    simp only [Matrix.map_mul (f := Rat.castHom K)] at h1
    have e : ((L.c i).map (Int.cast : ℤ → ℚ)).map (Rat.castHom K) = (L.c i).map (Int.cast : ℤ → K) := by ext; simp
    rw [e] at h1
    exact h1
  have h1 := congrArg (fun M => M.map κ) (hk _ h_loc_16475)
  simp only [Matrix.map_mul (f := κ)] at h1
  have e : (ω.map (Rat.cast : ℚ → K)).map κ = ω.map (Rat.cast : ℚ → ℂ) := by ext; simp
  rw [e] at h1
  exact h1.symm

theorem transform_commutes {L : IntegralLieBracket n} {K : Type} [Field K] {g : GL (Fin n) K} (hg : g ∈ G L K) :
    finite_scale_index.L.SurjectiveParabolicLieEndomorphism L (g : transform_compatible n K) ∧ finite_scale_index.L.SurjectiveParabolicLieEndomorphism L ((g⁻¹ : GL (Fin n) K) : transform_compatible n K) ∧ (∀ T ∈ exists_common_valuation_denominator L K, T * (g : transform_compatible n K) = g * T) ∧
      ∀ T ∈ exists_common_valuation_denominator L K, T * ((g⁻¹ : GL (Fin n) K) : transform_compatible n K) = (g⁻¹ : GL (Fin n) K) * T := by
  obtain ⟨h1, h2⟩ := Subgroup.mem_inf.1 hg
  obtain ⟨a1, a2⟩ := (Submonoid.mem_units_iff _ _).1 h1
  obtain ⟨c1, c2⟩ := (Submonoid.mem_units_iff _ _).1 h2
  exact ⟨a1, a2, Submonoid.mem_centralizer_iff.1 c1, Submonoid.mem_centralizer_iff.1 c2⟩

theorem commutes_with_denominator_algebra {L : IntegralLieBracket n} {K : Type} [Field K] (g : GL (Fin n) K) (a1 : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L (g : transform_compatible n K))
    (a2 : finite_scale_index.L.SurjectiveParabolicLieEndomorphism L ((g⁻¹ : GL (Fin n) K) : transform_compatible n K)) (c1 : ∀ T ∈ exists_common_valuation_denominator L K, T * (g : transform_compatible n K) = g * T)
    (c2 : ∀ T ∈ exists_common_valuation_denominator L K, T * ((g⁻¹ : GL (Fin n) K) : transform_compatible n K) = (g⁻¹ : GL (Fin n) K) * T) : g ∈ G L K :=
  Subgroup.mem_inf.2 ⟨(Submonoid.mem_units_iff _ _).2 ⟨a1, a2⟩,
    (Submonoid.mem_units_iff _ _).2 ⟨Submonoid.mem_centralizer_iff.2 c1, Submonoid.mem_centralizer_iff.2 c2⟩⟩
end h_arg_6168

section extension_hom
variable {D D₁ : IsHypersurfacePresentation} {F : Equ_100} {ε : transform_compatible D.n ℂ} {q : ℕ} (b : Int_101 D D₁ F ε q)

theorem map_extension {K : Type} [Field K] (κ : K →+* ℂ) (k : transform_compatible D.n K) : (b.ext K k).map κ = b.ext ℂ (k.map κ) := by
  ext p r
  simp only [Int_101.ext, Matrix.map_apply, Matrix.sum_apply, Matrix.mul_apply, finite_type_countable_fibre_relations, map_sum, map_mul, map_intCast]

theorem map_int_cast_matrix {K : Type} [Field K] (κ : K →+* ℂ) {a c : Type} (A : Matrix a c ℤ) : (finite_type_countable_fibre_relations K A).map κ = finite_type_countable_fibre_relations ℂ A := by
  ext; simp [finite_type_countable_fibre_relations]

theorem ext_one (K : Type) [Field K] : b.ext K 1 = 1 := by
  unfold Int_101.ext
  simp only [Matrix.mul_one]
  exact sum_cast_products_eq_one b K

variable (hε : ε ∈ exists_common_valuation_denominator D.L ℂ) (K : Type) [Field K] (κ : K →+* ℂ)
include hε κ

theorem ext_mul_of_commute {k k' : transform_compatible D.n K} (hk : ∀ T ∈ exists_common_valuation_denominator D.L K, T * k = k * T) (hk' : ∀ T ∈ exists_common_valuation_denominator D.L K, T * k' = k' * T) :
    b.ext K k * b.ext K k' = b.ext K (k * k') := by
  have c1 := map_commutes_with_centroid D.L K κ hk
  have c2 := map_commutes_with_centroid D.L K κ hk'
  have curve_point_vanishing_of_fiber_hypotheses : ∀ T ∈ exists_common_valuation_denominator D.L ℂ, (k.map κ * k'.map κ) * T = T * (k.map κ * k'.map κ) := fun T hT => by
    rw [mul_assoc, c2 T hT, ← mul_assoc, c1 T hT, mul_assoc]
  refine Matrix.map_injective κ.injective ?_
  simp only [Matrix.map_mul (f := κ), map_extension]
  rw [extension_eq_constant_assembly b hε _ c1, extension_eq_constant_assembly b hε _ c2, extension_eq_constant_assembly b hε _ curve_point_vanishing_of_fiber_hypotheses,
    assemble_mul b hε _ _ (fun σ _ => c2 _ ((projection_factorization_of_mem b hε).exists_ring_maps_with_nilpotent_images σ).g)]

theorem lie_automorphism_ext {k : transform_compatible D.n K} (hk : ∀ T ∈ exists_common_valuation_denominator D.L K, T * k = k * T) (hH : finite_scale_index.L.SurjectiveParabolicLieEndomorphism D.L k) :
    finite_scale_index.L.SurjectiveParabolicLieEndomorphism D₁.L (b.ext K k) :=
  lie_automorphism_of_map κ (fun y => by
    have c1 := map_commutes_with_centroid D.L K κ hk
    rw [map_extension, extension_eq_constant_assembly b hε _ c1]
    exact assemble_intertwines_ad b hε _ (fun σ _ => c1 _ ((projection_factorization_of_mem b hε).exists_ring_maps_with_nilpotent_images σ).g) (fun σ _ => map_intertwines_ad_1 κ hH) y)

theorem centralizes_ext {k : transform_compatible D.n K} (hk : ∀ T ∈ exists_common_valuation_denominator D.L K, T * k = k * T) :
    ∀ T ∈ exists_common_valuation_denominator D₁.L K, T * b.ext K k = b.ext K k * T :=
  commute_of_map κ (fun T hT => by
    rw [map_extension, extension_eq_constant_assembly b hε _ (map_commutes_with_centroid D.L K κ hk)]
    exact commute_assemble b hε _ hT)

theorem extension_mul_inclusion {k : transform_compatible D.n K} (hk : ∀ T ∈ exists_common_valuation_denominator D.L K, T * k = k * T) :
    b.ext K k * finite_type_countable_fibre_relations K b.ι = finite_type_countable_fibre_relations K b.ι * k := by
  refine Matrix.map_injective κ.injective ?_
  simp only [Matrix.map_mul (f := κ), map_extension, map_int_cast_matrix]
  rw [extension_eq_constant_assembly b hε _ (map_commutes_with_centroid D.L K κ hk)]
  exact assembled_constant_mul_inclusion b hε _ (map_commutes_with_centroid D.L K κ hk)

theorem conjugate_projection_intertwines_extension {k : transform_compatible D.n K} (hk : ∀ T ∈ exists_common_valuation_denominator D.L K, T * k = k * T) (σ : ℂ ≃+* ℂ) :
    b.J'.map σ * (b.ext K k).map κ = k.map κ * b.J'.map σ := by
  have c1 := map_commutes_with_centroid D.L K κ hk
  rw [map_extension, extension_eq_constant_assembly b hε _ c1]
  obtain ⟨τ₀, -, -, e⟩ := assemble_conjugate_intertwines b hε (fun _ => k.map κ) (fun σ _ => c1 _ ((projection_factorization_of_mem b hε).exists_ring_maps_with_nilpotent_images σ).g) σ
  exact e

def extension_hom : G D.L K →* G D₁.L K where
  toFun k := ⟨⟨b.ext K k.1.1, b.ext K (k⁻¹).1.1,
      by
        have e : k.1.1 * (k⁻¹).1.1 = 1 := k.1.mul_inv
        rw [ext_mul_of_commute b hε K κ (transform_commutes k.2).2.2.1 (transform_commutes k⁻¹.2).2.2.1, e, ext_one],
      by
        have e : (k⁻¹).1.1 * k.1.1 = 1 := k.1.inv_mul
        rw [ext_mul_of_commute b hε K κ (transform_commutes k⁻¹.2).2.2.1 (transform_commutes k.2).2.2.1, e, ext_one]⟩,
    commutes_with_denominator_algebra _ (lie_automorphism_ext b hε K κ (transform_commutes k.2).2.2.1 (transform_commutes k.2).1)
      (lie_automorphism_ext b hε K κ (transform_commutes k⁻¹.2).2.2.1 (transform_commutes k⁻¹.2).1)
      (centralizes_ext b hε K κ (transform_commutes k.2).2.2.1) (centralizes_ext b hε K κ (transform_commutes k⁻¹.2).2.2.1)⟩
  map_one' := Subtype.ext (Units.ext (ext_one b K))
  map_mul' k k' := Subtype.ext (Units.ext (ext_mul_of_commute b hε K κ (transform_commutes k.2).2.2.1 (transform_commutes k'.2).2.2.1).symm)

theorem exists_intertwining_group_map : ∃ Φ : G D.L K →* G D₁.L K, ∀ k, (Φ k).1.1 = b.ext K k.1.1 ∧
    (Φ k).1.1 * finite_type_countable_fibre_relations K b.ι = finite_type_countable_fibre_relations K b.ι * k.1.1 ∧
      ∀ σ : ℂ ≃+* ℂ, b.J'.map σ * (Φ k).1.1.map κ = k.1.1.map κ * b.J'.map σ :=
  ⟨extension_hom b hε K κ, fun k => ⟨rfl, extension_mul_inclusion b hε K κ (transform_commutes k.2).2.2.1,
    fun σ => conjugate_projection_intertwines_extension b hε K κ (transform_commutes k.2).2.2.1 σ⟩⟩
end extension_hom

section h_arg_10254
variable {D D₁ : IsHypersurfacePresentation} {F : Equ_100} {ε : transform_compatible D.n ℂ} {q : ℕ} (b : Int_101 D D₁ F ε q) (hε : ε ∈ exists_common_valuation_denominator D.L ℂ)
include hε

theorem exists_group_lift_fixing_complement (σ : ℂ ≃+* ℂ) (k : GL (Fin D₁.n) ℂ) (hk : k ∈ G D₁.L ℂ) : ∃ k₀ ∈ G D.L ℂ,
    b.J'.map σ * k.1 = k₀.1 * b.J'.map σ ∧ k₀.1 * (1 - ε.map σ) = 1 - ε.map σ := by
  have h := (projection_factorization_of_mem b hε).exists_ring_maps_with_nilpotent_images σ
  obtain ⟨a1, a2, c1, c2⟩ := transform_commutes hk
  have ultrafilter_prime_weight : (k : transform_compatible D₁.n ℂ) * (b.J.map σ * b.J'.map σ) = (b.J.map σ * b.J'.map σ) * (k : transform_compatible D₁.n ℂ) :=
    (c1 _ h.d).symm
  have hkP' : ((k⁻¹ : GL (Fin D₁.n) ℂ) : transform_compatible D₁.n ℂ) * (b.J.map σ * b.J'.map σ) =
      (b.J.map σ * b.J'.map σ) * ((k⁻¹ : GL (Fin D₁.n) ℂ) : transform_compatible D₁.n ℂ) := (c2 _ h.d).symm
  let k₀ : GL (Fin D.n) ℂ := ⟨embedded_transform (b.J.map σ) (b.J'.map σ) (ε.map σ) (k : transform_compatible D₁.n ℂ),
    embedded_transform (b.J.map σ) (b.J'.map σ) (ε.map σ) ((k⁻¹ : GL (Fin D₁.n) ℂ) : transform_compatible D₁.n ℂ),
    by rw [extend_mul_1 h ultrafilter_prime_weight, k.mul_inv, extend_one_2 h],
    by rw [extend_mul_1 h hkP', k.inv_mul, extend_one_2 h]⟩
  refine ⟨k₀, commutes_with_denominator_algebra _ (fun a => extend_intertwines_ad h ultrafilter_prime_weight a1 a) (fun a => extend_intertwines_ad h hkP' a2 a)
    (fun T hT => commute_extend h D.mem D₁.mem hT) (fun T hT => commute_extend h D.mem D₁.mem hT), projection_intertwines_extension h ultrafilter_prime_weight, extension_fixes_complement h⟩
end h_arg_10254

section exists_rat_of_fixed_by_aut
open IntermediateField

theorem exists_complex_aut_extending {A : Type} [Field A] [Algebra A ℂ] {t : Set ℂ} (ht : IsTranscendenceBasis A ((↑) : t → ℂ))
    (e : Algebra.adjoin A (Set.range ((↑) : t → ℂ)) ≃+* Algebra.adjoin A (Set.range ((↑) : t → ℂ))) :
    ∃ σ : ℂ ≃+* ℂ, ∀ s, σ (algebraMap _ ℂ s) = algebraMap _ ℂ (e s) := by
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis ((↑) : t → ℂ) ht
  exact ⟨IsAlgClosure.equivOfEquiv ℂ ℂ e, fun s => IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ e s⟩

theorem exists_complex_automorphism_extending_3 {A : Type} [Field A] [Algebra A ℂ] {t : Set ℂ} (ht : IsTranscendenceBasis A ((↑) : t → ℂ))
    (α : A ≃+* A) : ∃ σ : ℂ ≃+* ℂ, ∀ a : A, σ (algebraMap A ℂ a) = algebraMap A ℂ (α a) := by
  let e := (ht.1.aevalEquiv.symm.toRingEquiv.trans (MvPolynomial.mapEquiv (↥t) α)).trans ht.1.aevalEquiv.toRingEquiv
  obtain ⟨σ, hσ⟩ := exists_complex_aut_extending ht e
  refine ⟨σ, fun a => ?_⟩
  have h1 := hσ (algebraMap A _ a)
  have e1 : e (algebraMap A _ a) = algebraMap A _ (α a) := by
    simp only [e, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes,
      MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
    rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    try rfl
  rw [e1, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h1
  exact h1

theorem exists_polynomial_translation_equiv {ι : Type} (A : Type) [CommRing A] (i₀ : ι) :
    ∃ φ : MvPolynomial ι A ≃ₐ[A] MvPolynomial ι A, φ (MvPolynomial.X i₀) = MvPolynomial.X i₀ + 1 := by
  classical
  let f : ι → MvPolynomial ι A := fun i => MvPolynomial.X i + if i = i₀ then 1 else 0
  let g : ι → MvPolynomial ι A := fun i => MvPolynomial.X i - if i = i₀ then 1 else 0
  refine ⟨AlgEquiv.ofAlgHom (MvPolynomial.aeval f) (MvPolynomial.aeval g) ?_ ?_, ?_⟩
  · apply MvPolynomial.algHom_ext; intro i
    by_cases h : i = i₀ <;> simp [f, g, h]
  · apply MvPolynomial.algHom_ext; intro i
    by_cases h : i = i₀ <;> simp [f, g, h]
  · simp [f]

theorem exists_automorphism_translating_basis_element {A : Type} [Field A] [Algebra A ℂ] {t : Set ℂ} (ht : IsTranscendenceBasis A ((↑) : t → ℂ))
    {z : ℂ} (hz : z ∈ t) : ∃ σ : ℂ ≃+* ℂ, σ z = z + 1 := by
  obtain ⟨φ, hφ⟩ := exists_polynomial_translation_equiv (ι := t) A ⟨z, hz⟩
  let e := (ht.1.aevalEquiv.symm.toRingEquiv.trans φ.toRingEquiv).trans ht.1.aevalEquiv.toRingEquiv
  obtain ⟨σ, hσ⟩ := exists_complex_aut_extending ht e
  refine ⟨σ, ?_⟩
  have hX : algebraMap _ ℂ (ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩)) = z := by
    rw [ht.1.algebraMap_aevalEquiv, MvPolynomial.aeval_X]
  have h1 := hσ (ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩))
  have e1 : e (ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩)) = ht.1.aevalEquiv (MvPolynomial.X ⟨z, hz⟩ + 1) := by
    simp only [e, RingEquiv.trans_apply, AlgEquiv.toRingEquiv_eq_coe, AlgEquiv.coe_ringEquiv, AlgEquiv.symm_apply_apply, hφ]
  rw [e1, hX] at h1
  simpa only [map_add, map_one, hX] using h1

theorem exists_algebraic_automorphism_moving_element {z : ℂ} (hz : IsAlgebraic ℚ z) (hr : ∀ r : ℚ, (r : ℂ) ≠ z) :
    ∃ α : algebraicClosure ℚ ℂ ≃+* algebraicClosure ℚ ℂ,
      α ⟨z, mem_algebraicClosure_iff.2 hz⟩ ≠ ⟨z, mem_algebraicClosure_iff.2 hz⟩ := by
  classical
  set A := algebraicClosure ℚ ℂ
  set a : A := ⟨z, mem_algebraicClosure_iff.2 hz⟩
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have h_loc_6706 : IsIntegral ℚ z := hz.isIntegral
  have hm : minpoly ℚ a = minpoly ℚ z :=
    (minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ A ℂ) (algebraMap A ℂ).injective a).symm
  have exists_weighted_homogeneous_monic_relation : 2 ≤ (minpoly ℚ z).natDegree := by
    have h1 := minpoly.natDegree_pos h_loc_6706
    have h2 : (minpoly ℚ z).natDegree ≠ 1 := fun h => by
      obtain ⟨r, hr'⟩ := minpoly.natDegree_eq_one_iff.1 h
      exact hr r (by rw [← hr']; simp)
    omega
  have hsep : (minpoly ℚ z).Separable := (minpoly.irreducible h_loc_6706).separable
  have h_loc_18939 : ((minpoly ℚ z).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hcard := Polynomial.card_rootSet_eq_natDegree (K := ℂ) hsep h_loc_18939
  have h_mem_1337 : z ∈ (minpoly ℚ z).rootSet ℂ := by
    rw [Polynomial.mem_rootSet]; exact ⟨minpoly.ne_zero h_loc_6706, minpoly.aeval ℚ z⟩
  obtain ⟨⟨z', hz'⟩, eva_108⟩ := Fintype.exists_ne_of_one_lt_card
    (by convert (show 1 < Fintype.card ↥((minpoly ℚ z).rootSet ℂ) by rw [hcard]; omega))
    (⟨z, h_mem_1337⟩ : ↥((minpoly ℚ z).rootSet ℂ))
  have hne' : z' ≠ z := fun h => eva_108 (Subtype.ext h)
  rw [Polynomial.mem_rootSet] at hz'
  have h_loc_15214 : IsAlgebraic ℚ z' := ⟨minpoly ℚ z, hz'.1, hz'.2⟩
  set a' : A := ⟨z', mem_algebraicClosure_iff.2 h_loc_15214⟩
  have h_mem_808 : a' ∈ (minpoly ℚ a).aroots A := by
    rw [hm, Polynomial.mem_aroots]
    refine ⟨hz'.1, ?_⟩
    apply (algebraMap A ℂ).injective
    rw [map_zero, ← Polynomial.aeval_algebraMap_apply]
    exact hz'.2
  let ϕ : ℚ⟮a⟯ →ₐ[ℚ] A := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨a', h_mem_808⟩
  let ψ : A →ₐ[ℚ] A := ϕ.liftNormal A
  have hψ : ψ a = a' := by
    have h1 := AlgHom.liftNormal_commutes ϕ A (AdjoinSimple.gen ℚ a)
    rw [AdjoinSimple.algebraMap_gen, algHomAdjoinIntegralEquiv_symm_apply_gen] at h1
    exact h1
  have hbij : Function.Bijective ψ := Algebra.IsAlgebraic.algHom_bijective ψ
  refine ⟨(AlgEquiv.ofBijective ψ hbij).toRingEquiv, ?_⟩
  show ψ a ≠ a
  rw [hψ]
  intro h
  exact hne' (congrArg Subtype.val h)

theorem exists_rat_of_fixed_by_aut (z : ℂ) (hz : ∀ τ : ℂ ≃+* ℂ, τ z = z) : ∃ r : ℚ, (r : ℂ) = z := by
  by_contra hr
  push_neg at hr
  by_cases halg : IsAlgebraic ℚ z
  · obtain ⟨α, hα⟩ := exists_algebraic_automorphism_moving_element halg hr
    obtain ⟨t, ht⟩ := exists_isTranscendenceBasis (algebraicClosure ℚ ℂ) ℂ
    obtain ⟨σ, hσ⟩ := exists_complex_automorphism_extending_3 ht α
    have h1 := hσ ⟨z, mem_algebraicClosure_iff.2 halg⟩
    have e0 : algebraMap (algebraicClosure ℚ ℂ) ℂ ⟨z, mem_algebraicClosure_iff.2 halg⟩ = z := rfl
    rw [e0, hz] at h1
    exact hα (Subtype.ext h1.symm)
  · have hT : Transcendental (algebraicClosure ℚ ℂ) z := Transcendental.algebraicClosure halg
    have hs : AlgebraicIndepOn (algebraicClosure ℚ ℂ) id ({z} : Set ℂ) :=
      (algebraicIndependent_singleton_iff (R := algebraicClosure ℚ ℂ)
        (x := fun i : ({z} : Set ℂ) => id (i : ℂ)) ⟨z, rfl⟩).2 hT
    obtain ⟨t, hzt, ht⟩ := exists_isTranscendenceBasis_superset hs
    obtain ⟨σ, hσ⟩ := exists_automorphism_translating_basis_element ht (hzt rfl)
    rw [hz] at hσ
    have h1 : (1 : ℂ) = 0 := by linear_combination -hσ
    exact one_ne_zero h1
end exists_rat_of_fixed_by_aut

section h_arg_11070
variable {D D₁ : IsHypersurfacePresentation} {F : Equ_100} {ε : transform_compatible D.n ℂ} {q : ℕ} (b : Int_101 D D₁ F ε q)

noncomputable def induced_complex_automorphism (ρ : ℂ ≃+* ℂ) : ℂ ≃+* ℂ := Classical.choose (exists_matching_orthogonal_embedding b ρ)

theorem character_representative_unique (ρ : ℂ ≃+* ℂ) : induced_complex_automorphism b ρ ∈ b.s ∧ characters_agree_on_domain F ρ (induced_complex_automorphism b ρ) ∧ ∀ t ∈ b.s, characters_agree_on_domain F ρ t → t = induced_complex_automorphism b ρ :=
  have h := Classical.choose_spec (exists_matching_orthogonal_embedding b ρ)
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem conjugate_matrix_sum_invariant (M : transform_compatible D₁.n ℂ) (hM : matrix_defined_over_coordinates F M) (τ : ℂ ≃+* ℂ) :
    (∑ σ ∈ b.s, M.map σ).map τ = ∑ σ ∈ b.s, M.map σ := by
  have e1 : (∑ σ ∈ b.s, M.map σ).map τ = ∑ σ ∈ b.s, M.map (σ.trans τ) := by
    ext p r; simp [Matrix.sum_apply, map_sum]
  rw [e1]
  refine Finset.sum_nbij' (fun σ => induced_complex_automorphism b (σ.trans τ)) (fun σ => induced_complex_automorphism b (σ.trans τ.symm))
    (fun σ _ => (character_representative_unique b _).1) (fun σ _ => (character_representative_unique b _).1) ?_ ?_ ?_
  · intro σ hσ
    obtain ⟨-, ha, -⟩ := character_representative_unique b (σ.trans τ)
    obtain ⟨-, -, hu⟩ := character_representative_unique b ((induced_complex_automorphism b (σ.trans τ)).trans τ.symm)
    exact (hu σ hσ fun z hz => by simp only [RingEquiv.trans_apply]; rw [← ha z hz]; simp).symm
  · intro σ hσ
    obtain ⟨-, ha, -⟩ := character_representative_unique b (σ.trans τ.symm)
    obtain ⟨-, -, hu⟩ := character_representative_unique b ((induced_complex_automorphism b (σ.trans τ.symm)).trans τ)
    exact (hu σ hσ fun z hz => by simp only [RingEquiv.trans_apply]; rw [← ha z hz]; simp).symm
  · intro σ _
    obtain ⟨-, ha, -⟩ := character_representative_unique b (σ.trans τ)
    ext p r
    exact ha _ (hM p r)

theorem block_product_defined_over_coordinates {A₀ : transform_compatible D.n ℂ} (hA : matrix_defined_over_coordinates F A₀) : matrix_defined_over_coordinates F (b.J * A₀ * b.J') := fun i j => by
  simp only [Matrix.mul_apply]
  exact IntermediateField.sum_mem _ fun r _ => IntermediateField.mul_mem _
    (IntermediateField.sum_mem _ fun t _ => IntermediateField.mul_mem _ (b.rat.1 i t) (hA t r)) (b.rat.2.1 r j)

theorem assemble_conjugates_eq_sum (A₀ : transform_compatible D.n ℂ) : assemble_conjugate_matrix b (fun σ => A₀.map σ) = ∑ σ ∈ b.s, (b.J * A₀ * b.J').map σ := by
  unfold assemble_conjugate_matrix; simp only [map_matrix_mul_1]

theorem assemble_identity_eq_one : assemble_conjugate_matrix b (fun _ => 1) = 1 := by
  unfold assemble_conjugate_matrix
  rw [← b.rat.2.2.2.2.2]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Matrix.mul_one, map_matrix_mul_1]

theorem exists_rational_matrix_of_invariant {n : ℕ} (Y : transform_compatible n ℂ) (hY : ∀ τ : ℂ ≃+* ℂ, Y.map τ = Y) :
    ∃ h_loc_15866 : transform_compatible n ℚ, h_loc_15866.map (Rat.cast : ℚ → ℂ) = Y := by
  choose f hf using fun p r => exists_rat_of_fixed_by_aut (Y p r) (fun τ => congrFun (congrFun (hY τ) p) r)
  exact ⟨Matrix.of f, by ext p r; exact hf p r⟩

variable (hε : ε ∈ exists_common_valuation_denominator D.L ℂ)
include hε

theorem exists_matrix_descent_of_defined_over (A₀ : GL (Fin D.n) ℂ) (hA₀ : A₀ ∈ G D.L ℂ) (hF : matrix_defined_over_coordinates F A₀.1) : ∃ A, b.bounded_lattice_pairs_of_mem A A₀.1 := by
  obtain ⟨a1, a2, c1, c2⟩ := transform_commutes hA₀
  set kf : (ℂ ≃+* ℂ) → transform_compatible D.n ℂ := fun σ => A₀.1.map σ with hkf
  set kf' : (ℂ ≃+* ℂ) → transform_compatible D.n ℂ := fun σ => (A₀⁻¹ : GL (Fin D.n) ℂ).1.map σ with h_arg_898
  have hk : ∀ σ ∈ b.s, kf σ * ε.map σ = ε.map σ * kf σ := fun σ _ => by
    have := congrArg (fun M => M.map σ) (c1 ε hε)
    simp only [map_matrix_mul_1] at this
    exact this.symm
  have hk' : ∀ σ ∈ b.s, kf' σ * ε.map σ = ε.map σ * kf' σ := fun σ _ => by
    have := congrArg (fun M => M.map σ) (c2 ε hε)
    simp only [map_matrix_mul_1] at this
    exact this.symm
  have hH : ∀ σ ∈ b.s, ∀ a, kf σ * ad D.L ℂ a = ad D.L ℂ (kf σ *ᵥ a) * kf σ := fun σ _ =>
    map_intertwines_ad_1 (σ : ℂ →+* ℂ) a1
  have hY : ∀ τ : ℂ ≃+* ℂ, (assemble_conjugate_matrix b kf).map τ = assemble_conjugate_matrix b kf := fun τ => by
    rw [hkf, assemble_conjugates_eq_sum]; exact conjugate_matrix_sum_invariant b _ (block_product_defined_over_coordinates b hF) τ
  obtain ⟨h_loc_15866, h_loc_4191⟩ := exists_rational_matrix_of_invariant _ hY
  have h_loc_8319 : h_loc_15866.map (Rat.castHom ℂ) = assemble_conjugate_matrix b kf := h_loc_4191
  have h_loc_7458 : assemble_conjugate_matrix b kf * assemble_conjugate_matrix b kf' = 1 := by
    rw [assemble_mul b hε kf kf' hk']
    have e : (fun σ => kf σ * kf' σ) = fun _ => (1 : transform_compatible D.n ℂ) := by
      funext σ
      rw [hkf, h_arg_898]
      simp only
      rw [← map_matrix_mul_1, show (A₀ : transform_compatible D.n ℂ) * (A₀⁻¹ : GL (Fin D.n) ℂ) = 1 from A₀.mul_inv]
      ext i j; simp [Matrix.one_apply]
    rw [e, assemble_identity_eq_one]
  have dif_105 : IsUnit h_loc_15866.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    have h1 := congrArg Matrix.det h_loc_7458
    have hd : (h_loc_15866.map (Rat.castHom ℂ)).det = (Rat.castHom ℂ) h_loc_15866.det := (RingHom.map_det (Rat.castHom ℂ) h_loc_15866).symm
    rw [Matrix.det_mul, Matrix.det_one, ← h_loc_8319, hd, h0, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  have h_loc_10250 : finite_scale_index.L.SurjectiveParabolicLieEndomorphism D₁.L h_loc_15866 := lie_automorphism_of_map (Rat.castHom ℂ) (fun y => by
    rw [h_loc_8319]; exact assemble_intertwines_ad b hε kf hk hH y)
  have center_eq_comap_1 : ∀ T ∈ exists_common_valuation_denominator D₁.L ℚ, T * h_loc_15866 = h_loc_15866 * T := commute_of_map (Rat.castHom ℂ) (fun T hT => by
    rw [h_loc_8319]; exact commute_assemble b hε kf hT)
  refine ⟨Matrix.nonsingInvUnit h_loc_15866 dif_105, commutes_with_denominator_algebra _ h_loc_10250 (finite_scale_index.L.SurjectiveParabolicLieEndomorphism.exi_104 h_loc_10250 (Matrix.mul_nonsing_inv h_loc_15866 dif_105)) center_eq_comap_1
    (fun T hT => ?_), ?_⟩
  · show T * h_loc_15866⁻¹ = h_loc_15866⁻¹ * T
    calc T * h_loc_15866⁻¹ = h_loc_15866⁻¹ * (h_loc_15866 * T) * h_loc_15866⁻¹ := by rw [← mul_assoc, Matrix.nonsing_inv_mul _ dif_105, one_mul]
      _ = h_loc_15866⁻¹ * (T * h_loc_15866) * h_loc_15866⁻¹ := by rw [center_eq_comap_1 T   hT]
      _ = h_loc_15866⁻¹ * T := by rw [mul_assoc, mul_assoc,               Matrix.mul_nonsing_inv _ dif_105, mul_one]
  · show b.J' * h_loc_15866.map (Rat.cast : ℚ → ℂ) = A₀.1 * b.J'
    rw [h_loc_4191]
    obtain ⟨τ₀, -, ha, e⟩ := assemble_conjugate_intertwines b hε kf hk (RingEquiv.refl ℂ)
    have e1 : b.J'.map (RingEquiv.refl ℂ) = b.J' := by ext; simp
    have e2 : kf τ₀ = A₀.1 := by ext i j; exact (ha _ (hF i j)).symm
    rw [e1, e2] at e
    exact e
end h_arg_11070

theorem intermediate_field_matrix_condition_holds : intermediate_field_matrix_condition_4 := by
  unfold intermediate_field_matrix_condition_4 derivation_tower_condition
  intro D D₁ F ε q b hε
  exact ⟨fun K _ κ => exists_intertwining_group_map b hε K κ, fun A₀ hA₀ hF => exists_matrix_descent_of_defined_over b hε A₀ hA₀ hF,
    fun σ k hk => exists_group_lift_fixing_complement b hε σ k hk⟩

end finite_scale_index.finitary_prime_condition
