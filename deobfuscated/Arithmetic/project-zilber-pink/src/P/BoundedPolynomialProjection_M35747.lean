import P.BoundedProductRing_M58395
import P.EventuallyNormSubFderivLeSecondVariabl_M99276
import P.ExistsComplementaryRankMinor_M08780

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.extended_lie_algebra.IntegralCoordinates_1
open Matrix MvPolynomial finite_scale_index.integral_matrix_polynomial_bound finite_scale_index.valuation_matrix_subring finite_scale_index.valuation_matrix_subring.P
variable {A A' B Q R R' S S' ι Ω Ω' : Type} [CommRing A] [CommRing A'] [CommRing B] [CommRing Q] [CommRing R] [CommRing R'] [CommRing S]
  [CommRing S'] {n N : ℕ}

def smooth_transition_chain_rule (φ : R →+* A) (d : DualDerivationBasis R) : R →+ A := .mk' (fun a => φ (d a)) fun a b => by rw [map_add, map_add]
theorem transition_arithmetic_compatible (φ : R →+* A) (d : DualDerivationBasis R) : ArithmeticCompatibility φ (smooth_transition_chain_rule φ d) := fun a b => by simp [smooth_transition_chain_rule, mul_comm]
def bounded_polynomial_projection (φ : R →+* A) (d : DualDerivationBasis A) : R →+ A := .mk' (fun a => d (φ a)) fun a b => by rw [map_add, map_add]
theorem projection_arithmetic_compatible (φ : R →+* A) (d : DualDerivationBasis A) : ArithmeticCompatibility φ (bounded_polynomial_projection φ d) := fun a b => by simp [bounded_polynomial_projection, mul_comm]
section
variable (integral_ring_principle : valuation_derivative_bound_1)
include integral_ring_principle
theorem exists_ring_amalgam (ψ : S →+* R) (ψ' : S →+* R') (τ : Ω → R) (τ' : Ω → R') : ∃ (Q : Type) (_ : CommRing Q) (η : R →+* Q) (η' : R' →+* Q),
    η.comp ψ = η'.comp ψ' ∧ (∀ o, η (τ o) = η' (τ' o)) ∧ η.range ⊔ η'.range = ⊤ ∧ (∀ (A : Type) [CommRing A] (ξ : R →+* A) (coordinate_values : R' →+* A),
      ξ.comp ψ = coordinate_values.comp ψ' → (∀ o, ξ (τ o) = coordinate_values (τ' o)) → ∃ ζ : Q →+* A, ζ.comp η = ξ ∧ ζ.comp η' = coordinate_values) ∧ ∀ δ δ', ArithmeticCompatibility η δ → ArithmeticCompatibility η' δ' →
      (∀ a, δ (ψ a) = δ' (ψ' a)) → (∀ o, δ (τ o) = δ' (τ' o)) → ∃ d : DualDerivationBasis Q, (∀ a, d (η a) = δ a) ∧ ∀ a, d (η' a) = δ' a := by
  obtain ⟨Q, _, η, η', e, g, -, -, u, d⟩ := integral_ring_principle _ R R' (eval₂Hom ψ τ) (eval₂Hom ψ' τ')
  have x : ∀ o, η (τ o) = η' (τ' o) := fun o => by simpa using RingHom.congr_fun e (X o)
  refine ⟨Q, _, η, η', RingHom.ext fun a => by simpa using RingHom.congr_fun e (C a), x, g, fun A _ ξ coordinate_values a b => u A ξ coordinate_values
    (ringHom_ext (fun r => by simpa using RingHom.congr_fun a r) fun o => by simpa using b o), fun δ δ' l l' a b => d δ δ' l l' fun f => ?_⟩
  induction f using MvPolynomial.induction_on with
  | C r => simpa using a r
  | add f g h k => simp only [map_add, h, k]
  | mul_X f o h => rw [map_mul (eval₂Hom ψ τ), map_mul (eval₂Hom ψ' τ'), l, l', h, eval₂Hom_X', eval₂Hom_X', b, x, show η _ = η' _ from RingHom.congr_fun e f]
theorem exists_common_ring_extension (ψ : S →+* R) (μ : S →+* B) (ψ' : S' →+* R') (μ' : S' →+* B) (τ : Ω → R) (σ : Ω → B) (τ' : Ω' → R') (σ' : Ω' → B) :
    ∃ (Q : Type) (_ : CommRing Q) (η : R →+* Q) (β : B →+* Q) (η' : R' →+* Q), η.comp ψ = β.comp μ ∧ η'.comp ψ' = β.comp μ' ∧
      (∀ o, η (τ o) = β (σ o)) ∧ (∀ o, η' (τ' o) = β (σ' o)) ∧ η.range ⊔ β.range ⊔ η'.range = ⊤ ∧
      (∀ (ξ : R →+* ℂ) (z : B →+* ℂ) (coordinate_values : R' →+* ℂ), ξ.comp ψ = z.comp μ → coordinate_values.comp ψ' = z.comp μ' → (∀ o, ξ (τ o) = z (σ o)) →
        (∀ o, coordinate_values (τ' o) = z (σ' o)) → ∃ ζ : Q →+* ℂ, ζ.comp η = ξ ∧ ζ.comp β = z ∧ ζ.comp η' = coordinate_values) ∧
      ∀ (d : DualDerivationBasis R) (D : DualDerivationBasis B) δ', ArithmeticCompatibility η' δ' → (∀ a, δ' (ψ' a) = β (D (μ' a))) →
        (∀ o, d (τ o) = 0 ∧ D (σ o) = 0) → (∀ o, δ' (τ' o) = 0 ∧ D (σ' o) = 0) →
          (∀ a, ∃ b, d (ψ a) = ψ b ∧ D (μ a) = μ b) → ∃ e : DualDerivationBasis Q, (∀ a, e (η a) = η (d a)) ∧ (∀ a, e (β a) = β (D a)) ∧ ∀ a, e (η' a) = δ' a := by
  obtain ⟨Q₁, _, η, β, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack⟩ := exists_ring_amalgam integral_ring_principle ψ μ τ σ
  obtain ⟨Q, _, θ, η', evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩ := exists_ring_amalgam integral_ring_principle (β.comp μ') ψ' (β ∘ σ') τ'
  refine ⟨Q, _, θ.comp η, θ.comp β, η', congrArg θ.comp a1, evr_100.symm, fun o => congrArg θ (a2 o), fun o => (blm_100 o).symm, ?_,
    fun ξ z coordinate_values c c' t t' => ?_, fun d D δ' l c' t t' c => ?_⟩
  · rw [← RingHom.map_range, ← RingHom.map_range, ← Subring.map_sup, a3, ← RingHom.range_eq_map, def_100]
  · obtain ⟨ζ, rfl, rfl⟩ := le_one_sub_inv_mul _ ξ z c t
    obtain ⟨ζ, rfl, rfl⟩ := par_102 _ ζ coordinate_values c'.symm fun o => (t' o).symm
    exact ⟨ζ, rfl, rfl, rfl⟩
  obtain ⟨e, u, v⟩ := iterate_two_pow_le_ack _ _ (transition_arithmetic_compatible η d) (transition_arithmetic_compatible β D) (fun a => let ⟨b, x, y⟩ := c a
    (congrArg η x).trans ((RingHom.congr_fun a1 b).trans (congrArg β y).symm)) fun o => by simp [smooth_transition_chain_rule, t o]
  obtain ⟨e', u', v'⟩ := auxiliary_height_bound _ δ' (transition_arithmetic_compatible θ e) l (fun a => (congrArg θ (v _)).trans (c' a).symm) fun o => by simp [smooth_transition_chain_rule, v, t' o]
  exact ⟨e', fun a => (u' _).trans (congrArg θ (u a)), fun a => (u' _).trans (congrArg θ (v a)), v'⟩
theorem is_integral_of_bounded_theta_hom {F : Type} [Field F] {t : Fin n → R} (h : BoundedThetaHom t) (w : R →+* F) (k : Subfield F) (m : ∀ i, w (t i) ∈ k) (r : R) :
    IsIntegral k (w r) := by
  obtain ⟨Q, _, η, η', -, -, e, -, u, -⟩ := integral_ring_principle _ k R (eval₂Hom (Int.castRingHom k) fun i => ⟨_, m i⟩) (eval₂Hom (Int.castRingHom R) t)
  obtain ⟨ζ, a, rfl⟩ := u F k.subtype w (ringHom_ext' (RingHom.ext_int _ _) fun i => by simp)
  obtain ⟨P, b, c⟩ := integral_of_etale_field (e h) (η' r)
  exact ⟨P, b, by rw [show algebraMap k F = _ from a.symm, RingHom.comp_apply, ← Polynomial.hom_eval₂, c, map_zero]⟩
end

variable {P : BoundedMatrixComparison A N n} {P' : BoundedMatrixComparison A' N n} {φ : A →+* B} {φ' : A' →+* B} {D : Fin n → DualDerivationBasis B} {c : transform_compatible N B}
theorem map_ad_comp_coordinates (β : B →+* R) (x : complex_coordinate_condition N B) : (P.ad φ x).map β = P.ad (β.comp φ) (β ∘ x) := map_matrix_relation_combine β _ x
theorem map_derivation_matrix_eq_sum (β : B →+* R) (d : DualDerivationBasis B) : (P.estimate_of_single_depth_weight φ d).map β = ∑ j, β (d (φ (P.t j))) • (P.Γ j).map (β.comp φ) := by
  ext a b; simp [BoundedMatrixComparison.estimate_of_single_depth_weight, Matrix.sum_apply]
theorem lie_comparison_of_projections {pr : ι → B →+* R} (inj : ∀ b, (∀ i, pr i b = 0) → b = 0) {D' : Fin n → DualDerivationBasis R} (h : ∀ i l b, pr i (D l b) = D' l (pr i b))
    (u : IsUnit c) (m : ∀ i, P.DifferentialLieComparison ((pr i).comp φ) P' ((pr i).comp φ') D' (c.map (pr i))) : P.DifferentialLieComparison φ P' φ' D c := by
  have e : ∀ {a b : B}, (∀ i, pr i a = pr i b) → a = b := fun k => sub_eq_zero.1 (inj _ fun i => by rw [map_sub, k, sub_self])
  have e' : ∀ {κ κ' : Type} {a b : Matrix κ κ' B}, (∀ i, a.map (pr i) = b.map (pr i)) → a = b := fun k =>
    Matrix.ext fun a b => e fun i => congrFun₂ (k i) a b
  refine ⟨fun l => ⟨fun a => e fun i => (h i l _).trans (((m i).ext l).1 a), fun a => e fun i => ?_⟩, ⟨u, fun x => e' fun i => ?_⟩,
    funext fun a => e fun i => congrFun (f := pr i ∘ _) (g := pr i ∘ _) ?_ a, fun l => e' fun i => ?_, e' fun i => ?_⟩
  · simpa only [map_sum, map_mul, h, RingHom.comp_apply] using ((m i).ext l).2 a
  · rw [Matrix.map_mul, Matrix.map_mul, map_ad_comp_coordinates, map_ad_comp_coordinates, map_matrix_mul_vec_1]; exact (m i).lie.2 _
  · have : pr i ∘ (c *ᵥ (φ ∘ P.h) - φ' ∘ P'.h) = c.map (pr i) *ᵥ ((pr i).comp φ ∘ P.h) - (pr i).comp φ' ∘ P'.h :=
      funext fun a => (map_sub _ _ _).trans (congrArg (· - _) (congrFun (map_matrix_mul_vec_1 _ _ _) a))
    rw [map_matrix_mul_vec_1, map_ad_comp_coordinates, this]; exact (m i).adjoint_sub_eq_smul_imaginary_unit
  · rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, map_derivation_matrix_eq_sum]
    simp only [h]
    exact (congrArg (· + _) (Matrix.ext fun a b => h i l _)).trans ((m i).flat l)
  · rw [Matrix.map_mul, Matrix.map_mul]
    exact (m i).jac.trans (congrArg (· * _) (Matrix.ext fun a b => (h i b _).symm))
theorem derivations_mem_subring (ok : P.AffineRelationSystem) (u : IsUnit (2 : A)) (m : P.DifferentialLieComparison φ P' φ' D c) {T : Subring B} (h : ∀ a, φ a ∈ T) (h' : ∀ a, φ' a ∈ T)
    (k : ∀ a b, c a b ∈ T) (l : Fin n) : (∀ b, D l (φ' (P'.t b)) ∈ T) ∧ ∀ a b, D l (c a b) ∈ T := by
  obtain ⟨r, e⟩ := box_residue.representation_mul_inv ok u
  have j : ∀ b, D l (φ' (P'.t b)) ∈ T := fun b => by
    have := matrix_mul_entry_mem_subring (matrix_mul_entry_mem_subring (c := P'.l.map φ') (fun _ _ => h' _) k) (c' := r.map φ) (fun _ _ => h _) b l
    rwa [m.jac, Matrix.mul_assoc, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one] at this
  refine ⟨j, fun a b => (congrArg (· ∈ T) (congrFun₂ (eq_sub_of_add_eq (m.flat l)) a b)).mpr <| sub_mem (matrix_mul_entry_mem_subring (fun a b => ?_) k a b)
    (matrix_mul_entry_mem_subring k (fun _ _ => h _) a b)⟩
  rw [BoundedMatrixComparison.estimate_of_single_depth_weight, Matrix.sum_apply]
  exact sum_mem fun i _ => mul_mem (j i) (h' _)
theorem derivation_comparison_of_basis_expansion {s : ValuativeRankOneBounds} [Fintype ι] {P : BoundedMatrixComparison A s.N n} {g : transform_compatible s.N B} {d : ι → DualDerivationBasis B} {a : ι → complex_coordinate_condition s.N B} (h : ∀ l, PeriodGrowthBounds P φ g (d l) (a l))
    {η : B →+* Q} {δ : DualDerivationBasis Q} {c : ι → Q} (k : ∀ f, δ (η f) = ∑ l, c l * η (d l f)) :
    PeriodGrowthBounds P (η.comp φ) (g.map η) δ (∑ l, c l • fun r => η (a l r)) := by
  refine ⟨fun x => ?_, ?_⟩
  · simp only [RingHom.comp_apply, k, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => by rw [(h l).1 x]; simp only [map_sum, map_mul, Finset.mul_sum, mul_assoc]
  have e : P.estimate_of_single_depth_weight (η.comp φ) δ = ∑ l, c l • (P.estimate_of_single_depth_weight φ (d l)).map η := by
    simp only [map_derivation_matrix_eq_sum, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [BoundedMatrixComparison.estimate_of_single_depth_weight, RingHom.comp_apply, k, Finset.sum_smul]
  rw [e, show (g.map η).map δ = ∑ l, c l • (g.map (d l)).map η from Matrix.ext fun i j => by simp [k, Matrix.sum_apply], L.ad_sum_1,
    Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [L.ad_smul_of_comm_ring, mul_smul_comm, smul_mul_assoc, ← smul_add, ← Matrix.map_mul, ← Matrix.map_add _ (map_add η), (h l).2, Matrix.map_mul, map_matrix_ad]
  rfl
theorem period_isogeny_map_1 {s : ValuativeRankOneBounds} (h : PeriodIsogenyData s A) (φ : A →+* B) : PeriodIsogenyData s B := ⟨map_ofNat φ 2 ▸ h.1.map φ, by
  rw [show scaled_mul_mem_filtration s.L B = φ.mapMatrix (scaled_mul_mem_filtration s.L A) from Matrix.ext fun _ _ => (map_intCast φ _).symm, ← φ.map_det]; exact h.2.map φ⟩
theorem map_matrix_inv_of_unit (u : IsUnit c) (β : B →+* R) : c⁻¹.map β = (c.map β)⁻¹ := (inv_eq_left_inv (by
  rw [← Matrix.map_mul, nonsing_inv_mul _ ((isUnit_iff_isUnit_det c).1 u), Matrix.map_one _ (map_zero β) (map_one β)])).symm
theorem exists_commuting_isometry_fixing_base {m : ℕ} {E : Matrix (Fin N) (Fin m) ℂ} (h : E.rank = N) : ∃ X : Matrix (Fin m) (Fin N) ℂ, E * X = 1 :=
  mulVec_surjective_iff_exists_right_inverse.1 (LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq (S := LinearMap.range E.mulVecLin) (h.trans (Module.finrank_fin_fun ℂ).symm)))
theorem exists_compatible_derivation_extension {s : ValuativeRankOneBounds} {T : Subring Q} {c : transform_compatible s.N T} {c' : transform_compatible s.N Q} {q : ℕ} (e : c.map T.subtype = (q : Q) • c') :
    (RingBifiltration c' → scaled_matrix_condition s 1 c' → RingBifiltration c ∧ scaled_matrix_condition s (q : T) c) ∧ ∀ (d : DualDerivationBasis T) (d' : DualDerivationBasis Q) a a', (∀ b, (d b).1 = d' b) →
      c'.map d' + c' * ad s.L Q (T.subtype ∘ a) = ad s.L Q (T.subtype ∘ a') * c' → c.map d + c * ad s.L T a = ad s.L T a' * c := by
  refine ⟨fun f l => ⟨fun a b h => Subtype.ext ((congrFun₂ e a b).trans (by rw [Matrix.smul_apply, f a b h, smul_zero]; rfl)),
    fun x => Matrix.map_injective T.subtype_injective ?_⟩, fun d d' a a' h k => Matrix.map_injective T.subtype_injective ?_⟩ <;> beta_reduce
  · rw [Matrix.map_smul' _ _ _ (map_mul _), Matrix.map_mul, Matrix.map_mul, map_matrix_ad, map_matrix_ad, map_matrix_mul_vec_1, e, map_natCast, smul_mulVec, L.ad_smul_of_comm_ring,
      smul_mul_assoc, smul_mul_assoc, mul_smul_comm, ← l, one_smul]
  rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, map_matrix_ad, map_matrix_ad, e, smul_mul_assoc, mul_smul_comm, ← k, smul_add]
  exact congrArg (· + _) (Matrix.ext fun i j => (h _).trans ((congrArg d' (congrFun₂ e i j)).trans (by simp)))

end finite_scale_index.extended_lie_algebra.IntegralCoordinates_1
