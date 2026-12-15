import P.AnalyticLocalSection_M94713

set_option autoImplicit false
noncomputable section
open MvPolynomial

namespace ProjectiveVarieties_1.C.continuous_derivative_condition_5

theorem transcendence_under_algebraic_extension {k R : Type} [Field k] [Field R] [Algebra k R] {n : ℕ} (h : Algebra.trdeg k R = n) :
    ∃ z : Fin n → R, IsTranscendenceBasis k z := by
  obtain ⟨ι, z, b⟩ := exists_isTranscendenceBasis' k R
  obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 (b.cardinalMk_eq_trdeg.trans h)
  exact ⟨z ∘ e.symm, b.comp_equiv e.symm⟩

variable {N d : ℕ} {K L J : Type} [Field K] [Field L]

theorem exists_prime_le_of_derivative_det_not_mem (φ : K →+* L) (G : J → is_polynomial_map N L) (h : ∀ j α, (G j).coeff α ∈ Set.range φ) (hG : ∀ j, (G j).IsHomogeneous d) :
    ∃ G₀ : J → is_polynomial_map N K, eval_eq_zero_of_aeval_eq_zero_of_indep φ G₀ = G ∧ ∀ j, (G₀ j).IsHomogeneous d := by
  have : ∀ j, G j ∈ Set.range (map φ) := fun j => mem_range_map_iff_coeffs_subset.2 fun c m => by
    obtain ⟨α, -, rfl⟩ := mem_coeffs_iff.1 m
    exact h j α
  choose G₀ e using this
  exact ⟨G₀, _root_.funext e, fun j => IsHomogeneous.of_map φ.injective (e j ▸ hG j)⟩

theorem thi_100 [Fintype J] (fb : analytic_section_coordinate_condition) (gb : polynomial_system_jacobian_and_base_change) (φ : K →+* L) (G : J → is_polynomial_map N K) (h : (exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep φ G))).IsPrime) :
    (exists_nsmul_mem_lattice_span (gen G)).IsPrime := by
  let _ := φ.toAlgebra
  rw [((gb N K J G).2.2.2 L φ).1] at h
  have h1 : ((exists_nsmul_mem_lattice_span (gen G)).map (map (algebraMap K L))).IsPrime := (fb N K L _).2.1 ▸ h
  rw [← (fb N K L (exists_nsmul_mem_lattice_span (gen G))).1]
  exact Ideal.comap_isPrime _ _

theorem map_polynomial_family_comp {A B B' : Type} [CommRing A] [CommRing B] [CommRing B'] (f : A →+* B) (g : B →+* B') (G : J → is_polynomial_map N A) :
    eval_eq_zero_of_aeval_eq_zero_of_indep g (eval_eq_zero_of_aeval_eq_zero_of_indep f G) = eval_eq_zero_of_aeval_eq_zero_of_indep (g.comp f) G := _root_.funext fun j => map_map f g (G j)

theorem pro_100 [CharZero K] [Fintype J] (invariant_eq_prod_one_sub_sq : polynomial_bounds_over_fraction_field) {n a b : ℕ} (φ : K →+* L) (G : J → is_polynomial_map N K)
    (hG : ∀ j, (G j).IsHomogeneous d) (h : polynomial_family_bounds n d a b (eval_eq_zero_of_aeval_eq_zero_of_indep φ G)) : polynomial_family_bounds n d a b G := by
  obtain ⟨u, u0, hu⟩ := invariant_eq_prod_one_sub_sq N n d a b K K J G hG
  have h1 := hu L φ ((map_ne_zero φ).2 u0) h
  rwa [show eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap K K) G = G from _root_.funext fun j => map_id (G j)] at h1

theorem lift [Algebra K ℂ] : ∃ φ : AlgebraicClosure K →+* ℂ, φ.comp (algebraMap K _) = algebraMap K ℂ :=
  ⟨(IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ), (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).comp_algebraMap⟩

end ProjectiveVarieties_1.C.continuous_derivative_condition_5
