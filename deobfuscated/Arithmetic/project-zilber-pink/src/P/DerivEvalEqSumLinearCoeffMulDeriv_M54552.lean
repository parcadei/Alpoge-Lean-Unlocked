import P.DistLeOfRareResidueError_M21189
import P.ExistsBoundedCounterexampleCondition_M04601
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.analytic_slice_decomposition
open Matrix MvPowerSeries BoundedLieFiltration
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)

variable {n l p : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A : Type} [CommRing A]

theorem derivation_map_matrix_mul (d : Derivation ℤ A A) (M N : transform_compatible n A) : (M * N).map d = M.map d * N + M * N.map d := by
  ext i j
  simp [mul_apply, Finset.sum_add_distrib, mul_comm, add_comm]
theorem has_deriv_at_matrix_mul_vec (d : Derivation ℤ A A) (M : transform_compatible n A) (v : complex_coordinate_condition n A) : d ∘ (M *ᵥ v) = M.map d *ᵥ v + M *ᵥ (d ∘ v) := by
  ext i
  simp [mulVec, dotProduct, Finset.sum_add_distrib, mul_comm, add_comm]
theorem map_ad_derivation (d : Derivation ℤ A A) (v : complex_coordinate_condition n A) : (ad H.L A v).map d = ad H.L A (d ∘ v) := by
  ext i j
  simp [ad_entry, mul_comm]
theorem matrix_mul_entry_mem {I : Ideal A} {M : transform_compatible n A} (h : ∀ i j, M i j ∈ I) (P Q : transform_compatible n A) (i j) : (P * (M * Q)) i j ∈ I := by
  simp only [Matrix.mul_apply]
  exact sum_mem fun _ _ => I.mul_mem_left _ (sum_mem fun _ _ => I.mul_mem_right _ (h _ _))
theorem scaled_complexity_mul_powers (d : DualDerivationBasis A) (a b : A) : d (a * b) = a * d b + b * d a := d.leibniz a b
theorem derivation_one_eq_zero (d : DualDerivationBasis A) : d 1 = 0 := d.map_one_eq_zero
theorem derivation_pow (d : DualDerivationBasis A) (a : A) (k : ℕ) : d (a ^ k) = k * (a ^ (k - 1) * d a) := by
  rw [d.leibniz_pow, nsmul_eq_mul, smul_eq_mul]
def dual_basis_of_derivation_1 {R : Type} [CommRing R] [Algebra R A] (d : Derivation R A A) : DualDerivationBasis A := d.restrictScalars ℤ
variable (p H μ A) in
def theta_relation_value : transform_compatible n A := diagonal fun i => (p : A) ^ (1 + H.wt i ⬝ᵥ μ).toNat
theorem theta_relation_mul_eq_prime_sq_smul (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) : theta_relation_value p H μ A * bounded_bilinear_relation_complexity p H μ A = (p : A) ^ 2 • 1 := by
  rw [theta_relation_value, bounded_bilinear_relation_complexity, diagonal_mul_diagonal, smul_one_eq_diagonal]
  congr 1
  ext i
  have := abs_le.1 (w i)
  rw [← pow_add]; congr 1; omega

variable {m : ℕ}
def deriv_eval_eq_sum_linear_coeff_mul_deriv (i : Fin m) : DualDerivationBasis (BasePointFreeForms m A) := dual_basis_of_derivation_1 (pderiv i)
theorem deriv_const_eq_zero (i : Fin m) (c : A) : deriv_eval_eq_sum_linear_coeff_mul_deriv i (C c : BasePointFreeForms m A) = 0 := pderiv_C
variable {φ₀ : A →+* A} {φ : BasePointFreeForms m A →+* BasePointFreeForms m A} (h : is_frobenius_lift p φ₀ φ) (hp : p.Prime)
include h hp
theorem homogeneous_fraction_mem_local_relation (i) : φ (X i) ∈ power_series_ideal (Fin m) A := h.2.2.1 i ▸ Ideal.pow_mem_of_mem _ (variable_mem_neg_weight i) _ hp.pos
theorem map_ideal_power_mem {k} {f : BasePointFreeForms m A} (a : f ∈ power_series_ideal (Fin m) A ^ k) : φ f ∈ power_series_ideal (Fin m) A ^ k :=
  map_mem_ideal_pow (Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact homogeneous_fraction_mem_local_relation h hp i)) a
theorem derivation_eval_chain_rule (d : DualDerivationBasis (BasePointFreeForms m A)) (h0 : ∀ c, d (C c) = 0) (f) : d (φ f) = ∑ i, d (φ (X i)) * φ (deriv_eval_eq_sum_linear_coeff_mul_deriv i f) :=
  value_direct_sum_ge_log_card inferInstance φ (homogeneous_fraction_mem_local_relation h hp) d (fun c => by rw [h.2.2.2, h0]) f
omit h hp

theorem derivation_triple (fb : ComplexMatrixHypotheses) : ideal_condition_6 := fun n l H s => (fb n l H s).imp fun c hc => ⟨hc.1, fun Λ p μ hp cp w m R _ a ok A _ m' R' _ a'
    Λ' m'' φ₀ φ x x' G G' Γ h_loc_15063 h f f' adjoint_commutator_estimate => by
  have affine_lie_morphism_of_torsion_fixed := lift hp h.2.1 h.2.2.1 h.2.2.2
  have F := (((hc.2 Λ p μ hp cp w m R a ok _ φ x (generic_point_degree_comparison h.1) affine_lie_morphism_of_torsion_fixed).2 G f).2.1)
  obtain ⟨⟨g, hg, e⟩, F', -⟩ := (hc.2 Λ' p μ hp cp w m' R' a' h_loc_15063 _ φ x' (generic_point_degree_comparison h.1) affine_lie_morphism_of_torsion_fixed).2 G' f'
  let θ : DualDerivationBasis (BasePointFreeForms m'' A) → transform_compatible n (BasePointFreeForms m'' A) := fun d => Γ.map d + Γ * ad H.L _ (∑ j, d (x (a.t j)) • fun c => x (a.A j c)) -
    ad H.L _ (∑ j, d (x' (a'.t j)) • fun c => x' (a'.A j c)) * Γ
  have om : ∀ (d : DualDerivationBasis (BasePointFreeForms m'' A)), (∀ c, d (C c) = 0) → ∀ {k} (t : Fin k → BasePointFreeForms m'' A) (B : Fin k → complex_coordinate_condition n (BasePointFreeForms m'' A)),
      ad H.L _ (∑ j, d (φ (t j)) • fun c => φ (B j c)) =
        ∑ i, d (φ (X i)) • (ad H.L _ (∑ j, deriv_eval_eq_sum_linear_coeff_mul_deriv i (t j) • fun c => B j c)).map φ := fun d h0 k t B => by
    simp only [← map_matrix_ad, ← L.ad_smul_of_comm_ring, ← L.ad_sum_1]
    congr 1
    ext1 c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [derivation_eval_chain_rule h hp d h0 (t j), Finset.sum_mul]
    simp only [mul_assoc]
  have key : ∀ d : DualDerivationBasis (BasePointFreeForms m'' A), (∀ c, d (C c) = 0) → G' * θ d = (∑ i, d (φ (X i)) • (θ (deriv_eval_eq_sum_linear_coeff_mul_deriv i)).map φ) * G := fun d h0 => by
    have e1 := congrArg (·.map d) adjoint_commutator_estimate
    have e2 := F d
    have spe_100 := F' d
    simp only [derivation_map_matrix_mul] at e1
    simp only [differential_transform_compatible, RingHom.comp_apply] at e2 spe_100
    have finite_prime_condition_of_max_valuation_diff : ∑ i, d (φ (X i)) • (θ (deriv_eval_eq_sum_linear_coeff_mul_deriv i)).map φ = (Γ.map φ).map d +
        Γ.map φ * ad H.L _ (∑ j, d (φ (x (a.t j))) • fun c => φ (x (a.A j c))) -
        ad H.L _ (∑ j, d (φ (x' (a'.t j))) • fun c => φ (x' (a'.A j c))) * Γ.map φ := by
      rw [om d h0, om d h0, show (Γ.map φ).map d = ∑ i, d (φ (X i)) • (Γ.map (deriv_eval_eq_sum_linear_coeff_mul_deriv i)).map φ from Matrix.ext fun i j => by
        simpa [Matrix.sum_apply] using derivation_eval_chain_rule h hp d h0 (Γ i j), Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [θ, ← RingHom.mapMatrix_apply φ, map_sub, map_add, map_mul, smul_sub, smul_add, mul_smul_comm, smul_mul_assoc]
    rw [finite_prime_condition_of_max_valuation_diff]
    simp only [θ]
    replace adjoint_commutator_estimate : _ = _ := adjoint_commutator_estimate
    generalize ad H.L _ (∑ j, d (x (a.t j)) • fun c => x (a.A j c)) = u at *
    generalize ad H.L _ (∑ j, d (φ (x' (a'.t j))) • fun c => φ (x' (a'.A j c))) = v at *
    linear_combination (norm := noncomm_ring) e1 + adjoint_commutator_estimate * u + Γ.map φ * e2 - spe_100 * Γ - v * adjoint_commutator_estimate
  have all : ∀ k, ∀ d : DualDerivationBasis (BasePointFreeForms m'' A), (∀ c, d (C c) = 0) → ∀ i j, θ d i j ∈ power_series_ideal (Fin m'') A ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      refine fun d h0 i j => mem_ideal_power_of_constant_mul_mem (h.1.1.pow 2) ?_
      have := matrix_mul_entry_mem (I := power_series_ideal (Fin m'') A ^ (k + 1)) (M := ∑ i, d (φ (X i)) • (θ (deriv_eval_eq_sum_linear_coeff_mul_deriv i)).map φ) (fun i j => by
        rw [Matrix.sum_apply]
        refine sum_mem fun q _ => frame_valuation_bound_2 ?_ (map_ideal_power_mem h hp (ih _ (deriv_const_eq_zero q) i j))
        rw [h.2.2.1, derivation_pow]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _
          (Ideal.pow_mem_of_mem _ (variable_mem_neg_weight q) _ (by have := hp.two_le; omega))))
        (g⁻¹ * theta_relation_value p H μ _) G i j
      rwa [← key d h0, e, ← mul_assoc, mul_assoc g⁻¹, ← mul_assoc (theta_relation_value p H μ _), theta_relation_mul_eq_prime_sq_smul w, smul_mul_assoc, one_mul,
        mul_smul_comm, nonsing_inv_mul _ (analytic_at_det_of_entries hg), smul_mul_assoc, one_mul, Matrix.smul_apply, smul_eq_mul,
        ← map_natCast (C : A →+* BasePointFreeForms m'' A), ← map_pow] at this
  exact fun d h0 => sub_eq_zero.1 (Matrix.ext fun i j => eq_zero_of_forall_pow_dvd inferInstance fun k => all k d h0 i j)⟩

end finite_scale_index.RankedValueSpace.analytic_slice_decomposition
