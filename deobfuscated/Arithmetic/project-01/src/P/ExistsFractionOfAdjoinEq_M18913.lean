import P.ExistsBoundedRadicalCertificate_M02337
set_option autoImplicit false
noncomputable section
open Filter Topology Matrix
open scoped InnerProductSpace

namespace SmoothHypersurfaces_1.centralizes_rational_vector
namespace adjoint_translation_formula
variable {S : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] {r : ℕ}

theorem exists_fraction_of_adjoin_eq (p q : Submodule ℂ S) [FiniteDimensional ℂ q] (T : Module.End ℂ S) (hm : ∀ u ∈ p, T u ∈ q) (hi : ∀ u ∈ p, T u = 0 → u = 0) :
    Module.finrank ℂ p ≤ Module.finrank ℂ q :=
  LinearMap.finrank_le_finrank_of_injective (f := T.restrict hm) (by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u, hu⟩ h
    exact Subtype.ext (hi u hu (congrArg Subtype.val h)))

theorem ex (H : Module.End ℂ S) [FiniteDimensional ℂ (LinearMap.range H)] (ha : ∀ u v, ⟪H u, v⟫_ℂ = ⟪u, H v⟫_ℂ) (hi : ∀ u, H (H u) = H u) :
    ∃ b : Fin (Module.finrank ℂ (LinearMap.range H)) → S, Orthonormal ℂ b ∧ ∀ u, H u = ∑ i, ⟪b i, u⟫_ℂ • b i := by
  let e := stdOrthonormalBasis ℂ (LinearMap.range H)
  refine ⟨fun i => (e i : S), e.orthonormal.comp_linearIsometry (LinearMap.range H).subtypeₗᵢ, fun u => ?_⟩
  have h1 := congrArg Subtype.val (e.sum_repr' ⟨H u, u, rfl⟩)
  rw [Submodule.coe_sum] at h1
  refine h1.symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  obtain ⟨z, hz⟩ := (e i).2
  have h2 : H (e i : S) = e i := by rw [← hz, hi]
  rw [Submodule.coe_smul, Submodule.coe_inner]
  change ⟪(e i : S), H u⟫_ℂ • (e i : S) = _
  rw [← ha, h2]

theorem co {b : Fin r → S} (o : Orthonormal ℂ b) (β : Fin r → ℂ) (i : Fin r) : ⟪b i, ∑ j, β j • b j⟫_ℂ = β i := o.inner_right_fintype β i

theorem galois_valuation_estimate {b : Fin r → S} (o : Orthonormal ℂ b) (β : Fin r → ℂ) : ‖∑ j, β j • b j‖ ^ 2 = ∑ j, ‖β j‖ ^ 2 := by
  have h : ⟪∑ j, β j • b j, ∑ j, β j • b j⟫_ℂ = ∑ j, ((‖β j‖ ^ 2 : ℝ) : ℂ) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, co o, Complex.conj_mul']
    push_cast
    rfl
  rw [inner_self_eq_norm_sq_to_K] at h
  have h' : ((‖∑ j, β j • b j‖ ^ 2 : ℝ) : ℂ) = ((∑ j, ‖β j‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, ← h]
    push_cast
    rfl
  exact_mod_cast h'

theorem projection_sum_smul_eq_self {H : Module.End ℂ S} {b : Fin r → S} (o : Orthonormal ℂ b) (f : ∀ u, H u = ∑ i, ⟪b i, u⟫_ℂ • b i) (β : Fin r → ℂ) :
    H (∑ j, β j • b j) = ∑ j, β j • b j := by
  rw [f]
  exact Finset.sum_congr rfl fun i _ => by rw [co o]

theorem projection_inverse_identities {H : Module.End ℂ S} {b : Fin r → S} (o : Orthonormal ℂ b) (f : ∀ u, H u = ∑ i, ⟪b i, u⟫_ℂ • b i) (j : Fin r) : H (b j) = b j := by
  rw [f, Finset.sum_eq_single j (fun i _ hi => by rw [o.inner_eq_zero hi, zero_smul]) (by simp), orthonormal_iff_ite.1 o j j]
  simp

theorem sum_sq_norm_inner_matrix_mul_vec_eq {H : Module.End ℂ S} {b₁ : Fin r → S} (o : Orthonormal ℂ b₁) (f : ∀ u, H u = ∑ i, ⟪b₁ i, u⟫_ℂ • b₁ i) (b : Fin r → S) (T : Module.End ℂ S)
    (β : Fin r → ℂ) : ∑ i, ‖((Matrix.of fun i j => ⟪b₁ i, T (b j)⟫_ℂ) *ᵥ β) i‖ ^ 2 = ‖H (T (∑ j, β j • b j))‖ ^ 2 := by
  rw [f, galois_valuation_estimate o]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [map_sum, inner_sum]
  change ∑ j, ⟪b₁ i, T (b j)⟫_ℂ * β j = _
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, inner_smul_right, mul_comm]

theorem thi_100 {H : Module.End ℂ S} {b₁ : Fin r → S} (f : ∀ u, H u = ∑ i, ⟪b₁ i, u⟫_ℂ • b₁ i) (y : Module.End ℂ S) (v u : Fin r → S)
    (wed_100 : ∀ i, H (v i) = v i) (hu : ∀ j, H (u j) = u j) (i j : Fin r) :
    ((Matrix.of fun k i => ⟪b₁ k, v i⟫_ℂ)ᴴ * (Matrix.of fun k l => ⟪b₁ k, y (b₁ l)⟫_ℂ) * (Matrix.of fun l j => ⟪b₁ l, u j⟫_ℂ)) i j = ⟪v i, y (u j)⟫_ℂ := by
  have e : ⟪v i, y (u j)⟫_ℂ = ⟪∑ k, ⟪b₁ k, v i⟫_ℂ • b₁ k, y (∑ l, ⟪b₁ l, u j⟫_ℂ • b₁ l)⟫_ℂ := by rw [← f, ← f, wed_100, hu]
  rw [e, map_sum, inner_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_smul, inner_smul_right, sum_inner, Matrix.mul_apply, mul_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_left]
  rfl

theorem tendsto_of_flat_valuation_transfer {b : Fin r → S} (o : Orthonormal ℂ b) : (Matrix.of fun k l => ⟪b k, (1 : Module.End ℂ S) (b l)⟫_ℂ) = 1 := by
  ext k l
  rw [Matrix.one_apply]
  exact orthonormal_iff_ite.1 o k l

theorem matrix_reduction_of_auxiliary_bounds (b : Fin r → S) {x x' : Module.End ℂ S} (a : ∀ u v, ⟪x u, v⟫_ℂ = ⟪u, x' v⟫_ℂ) :
    (Matrix.of fun i j => ⟪b i, x (b j)⟫_ℂ)ᴴ = Matrix.of fun i j => ⟪b i, x' (b j)⟫_ℂ := by
  ext i j
  rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, ← a]
  exact inner_conj_symm _ _

theorem exists_idempotent_of_prime_components (h : ConePolynomialSystem S) (u : S) : h.H (h.H u) = h.H u := by
  have sp : h.H u + (h.D (h.D' (h.G u)) + h.D' (h.D (h.G u))) = u := LinearMap.congr_fun h.split u
  have a1 : h.H (h.D (h.D' (h.G u))) = 0 := LinearMap.congr_fun h.HD _
  have a2 : h.H (h.D' (h.D (h.G u))) = 0 := LinearMap.congr_fun h.mul_deriv_eq_zero _
  have := congrArg h.H sp
  rwa [map_add, map_add, a1, a2, add_zero, add_zero] at this
end adjoint_translation_formula
open adjoint_translation_formula

theorem frames_of_group_norm_conditions : submodule_norm_condition → submodule_norm_bound → submodule_norm_bound_1 → Fra_100 := by
  intro hE hN hP S _ _
  refine ⟨fun h r hr => ?_, fun h h₁ P P' x x' A A' δ N => ?_⟩
  · subst hr
    have := h.fin
    exact ex h.H h.split_lie_quotient_2 (exists_idempotent_of_prime_components h)
  obtain ⟨⟨U, hU⟩, inj⟩ := hE S h h₁ P P' x x' A A' δ N
  obtain ⟨⟨V, hV⟩, -⟩ := hE S h.flat_condition_transpose h₁.flat_condition_transpose P' P (-x') (-x) A' A δ N.flat_condition_transpose
  have pair := fun β β' (hβ : h.H β = β) (hβ' : h.H β' = β') => hP S h h₁ P P' x x' A A' δ N β β' (U β) (V β') hβ hβ' (hU β hβ).1 (hV β' hβ').1
  have hV2 : ∀ β, h.H β = β → h₁.H (V β) = V β := fun β hβ => (hV β hβ).2
  have mem : ∀ (g : ConePolynomialSystem S), ∀ u ∈ LinearMap.range g.H, g.H u = u := by
    rintro g _ ⟨z, rfl⟩
    exact exists_idempotent_of_prime_components g z
  have pair_eq_code_of_equality := h.fin
  have f1 := h₁.fin
  refine ⟨le_antisymm (exists_fraction_of_adjoin_eq _ _ h.H (fun u _ => ⟨u, rfl⟩) fun u hu => inj u (mem h₁ u hu))
    (exists_fraction_of_adjoin_eq _ _ U (fun u hu => ⟨U u, (hU u (mem h u hu)).2⟩) fun u hu h0 => ?_), fun r b b₁ hb hb₁ => ?_⟩
  · have := (pair u u (mem h u hu) (mem h u hu)).1
    rw [h0, inner_zero_right] at this
    exact inner_self_eq_zero.1 this.symm
  obtain ⟨o, f⟩ := hb
  obtain ⟨o₁, f₁⟩ := hb₁
  have key := fun y => thi_100 f₁ y (fun i => V (b i)) (fun j => U (b j)) (fun i => hV2 _ (projection_inverse_identities o f i)) fun j => (hU _ (projection_inverse_identities o f j)).2
  have tr : (exists_invertible_matrix_of_embeddings b x)ᴴ = exists_invertible_matrix_of_embeddings b x' := matrix_reduction_of_auxiliary_bounds b N.shift.adj
  have n1 : ∀ (T : Module.End ℂ S) β, exists_bounded_radical_certificate (exists_invertible_matrix_of_embeddings b T *ᵥ β) = ‖h.H (T (∑ j, β j • b j))‖ ^ 2 := fun T β => sum_sq_norm_inner_matrix_mul_vec_eq o f b T β
  have power_growth_estimate_of_le_pow : ∀ (T : Module.End ℂ S) β, exists_bounded_radical_certificate ((Matrix.of fun i j => ⟪b₁ i, T (b j)⟫_ℂ) *ᵥ β) = ‖h₁.H (T (∑ j, β j • b j))‖ ^ 2 := fun T β => sum_sq_norm_inner_matrix_mul_vec_eq o₁ f₁ b T β
  have polynomial_bound_by_sixth_power : ∀ β, exists_bounded_radical_certificate β = ‖∑ j, β j • b j‖ ^ 2 := fun β => (galois_valuation_estimate o β).symm
  refine ⟨Matrix.of fun l j => ⟪b₁ l, U (b j)⟫_ℂ, Matrix.of fun k i => ⟪b₁ k, V (b i)⟫_ℂ, ⟨?_, fun β => ?_, fun β => ?_⟩, fun y c hy hc i j => ?_⟩
  · ext i j
    have := key 1 i j
    rw [tendsto_of_flat_valuation_transfer o₁, Matrix.mul_one] at this
    refine this.trans ((pair _ _ (projection_inverse_identities o f j) (projection_inverse_identities o f i)).1.trans ?_)
    rw [Matrix.one_apply]
    exact orthonormal_iff_ite.1 o i j
  · rw [tr, power_growth_estimate_of_le_pow, n1, n1, polynomial_bound_by_sixth_power β, (hU _ (projection_sum_smul_eq_self o f β)).2]
    exact hN S h h₁ P P' x x' A A' δ N _ _ (projection_sum_smul_eq_self o f β) (hU _ (projection_sum_smul_eq_self o f β)).1
  · rw [tr, power_growth_estimate_of_le_pow, n1, n1, polynomial_bound_by_sixth_power β, hV2 _ (projection_sum_smul_eq_self o f β)]
    have : ‖V (∑ j, β j • b j)‖ ^ 2 ≤ ‖∑ j, β j • b j‖ ^ 2 + ‖h.H (-x (∑ j, β j • b j))‖ ^ 2 - ‖h.H (-x' (∑ j, β j • b j))‖ ^ 2 +
        20 * δ ^ 3 * ‖∑ j, β j • b j‖ ^ 2 := hN S h.flat_condition_transpose h₁.flat_condition_transpose P' P (-x') (-x) A' A δ N.flat_condition_transpose _ _ (projection_sum_smul_eq_self o f β) (hV _ (projection_sum_smul_eq_self o f β)).1
    rwa [map_neg, map_neg, norm_neg, norm_neg] at this
  · have := (pair _ _ (projection_inverse_identities o f j) (projection_inverse_identities o f i)).2 y c hy hc
    rw [o.1 i, o.1 j, mul_one, mul_one, ← key y i j] at this
    exact this
end SmoothHypersurfaces_1.centralizes_rational_vector
