import P.AdjointRelationOfTraceSqEq_M47199
import P.ExistsResidueSpecialization_M20525

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace finite_scale_index.monomial_parameter_count_condition.K
open Matrix Polynomial finite_scale_index.L
open Lie (exists_integral_commutator_expansion ProductFieldAutomorphism)
open NormedSpace (exp)
open IntegralExtensions (GeneratedDegreeBound CompatibleLevelCorrespondences)
open has_prescribed_valuation_exponents (bou_100 One)
variable {D : IsHypersurfacePresentation} {μ : complex_coordinate_condition D.n ℂ} {n k d : ℕ} {R : transform_compatible d (GeneratedDegreeBound D.n ℂ)} {hypersurface_presentation_inr : complex_coordinate_condition D.n ℂ →ₗ[ℂ] transform_compatible d ℂ} {P P' W W' : transform_compatible D.n ℂ}

def valuation_bound_weighted_family (R : transform_compatible d (GeneratedDegreeBound n ℂ)) (g : transform_compatible n ℂ) : ℕ ⊕ ℕ → ℂ := Sum.elim (fun j => (g ^ j).trace) fun j => (R.map (aeval_tower_eq_eval_map · g) ^ j).trace
def bilinear_indexed_matrix (J : Fin d → Fin k → Fin n) : ℕ ⊕ ℕ → MvPolynomial (Fin n) ℂ :=
  Sum.elim (fun j => ∑ i, .X i ^ j) fun j => ∑ s, (∏ l, .X (J s l)) ^ j
def rel (T : Set (Fin n → ℤ)) : Ideal (MvPolynomial (Fin n) ℂ) :=
  .span {f | ∃ m m' : Fin n → ℕ, (fun i => (m i : ℤ) - m' i) ∈ T ∧ f = ∏ i, .X i ^ m i - ∏ i, .X i ^ m' i}
theorem exists_polynomial_eval_weighted_family (R : transform_compatible d (GeneratedDegreeBound n ℂ)) (F : MvPolynomial (ℕ ⊕ ℕ) ℂ) : ∃ Q, ∀ g, aeval_tower_eq_eval_map Q g = F.eval (valuation_bound_weighted_family R g) :=
  have k : ∀ {d} (M : transform_compatible d (GeneratedDegreeBound n ℂ)) g (j : ℕ), aeval_tower_eq_eval_map (M ^ j).trace g = (M.map (aeval_tower_eq_eval_map · g) ^ j).trace := fun M g j =>
    (AddMonoidHom.map_trace (MvPolynomial.eval _) _).trans (congrArg trace (map_pow (RingHom.mapMatrix _) M j))
  ⟨F.aeval (Sum.elim (fun j => (of (fun a b => .X (a, b)) ^ j).trace) fun j => (R ^ j).trace), fun g =>
    (MvPolynomial.comp_aeval_apply _ (MvPolynomial.aeval _) F).trans (congrArg (F.eval ·) (funext (Sum.forall.2
      ⟨fun j => (k _ g j).trans (congrArg (fun M : transform_compatible n ℂ => (M ^ j).trace) (Matrix.ext fun _ _ => by simp [aeval_tower_eq_eval_map])), k R g⟩)))⟩
theorem residue_intertwining {A : transform_compatible n ℂ} {B : transform_compatible d ℂ} {G : Matrix (Fin n) (Fin d) ℂ} (h : A * G = G * B) (z : ℂ) : residue_factors_through_zmod A z * G = G * residue_factors_through_zmod B z := by
  simp only [residue_factors_through_zmod, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, pow_intertwine h, h,
    Matrix.one_mul, Matrix.mul_one]
theorem residue_neg_eq_residue_inv (A : transform_compatible n ℂ) (z : ℂ) : residue_factors_through_zmod (-A) z = residue_factors_through_zmod A z⁻¹ := by
  simp only [residue_factors_through_zmod, neg_sq, inv_inv, sub_neg_eq_add, ← sub_eq_add_neg, add_right_comm]

section
variable (r : LieRepresentationData D.L μ k R hypersurface_presentation_inr)
include r
theorem exists_scalar_of_mem_annihilator : R.map (aeval_tower_eq_eval_map · 1) = 1 := by simpa only [ad_zero_2, map_zero, NormedSpace.exp_zero] using r.ex 0
theorem weighted_family_mul_invariant (m : W ∈ LieEndomorphismCompatibility D.L) (m' : W' ∈ LieEndomorphismCompatibility D.L) (w : W * W' = 1) {g : transform_compatible D.n ℂ} (a : g ∈ LieEndomorphismCompatibility D.L) : valuation_bound_weighted_family R (W' * g * W) = valuation_bound_weighted_family R g := by
  have k : ∀ {d} {W W' : transform_compatible d ℂ}, W * W' = 1 → ∀ g (j : ℕ), ((W' * g * W) ^ j).trace = (g ^ j).trace := fun w g j =>
    (congrArg trace (Units.conj_pow' ⟨_, _, w, mul_eq_one_comm.1 w⟩ g j)).trans
      ((trace_mul_cycle _ _ _).trans (congrArg trace ((congrArg (· * _) w).trans (one_mul _))))
  refine funext (Sum.forall.2 ⟨k w g, fun j => ?_⟩)
  rw [valuation_bound_weighted_family, r.mul _ (mul_mem m' a), r.mul _ m']
  exact k ((r.mul _ m _).symm.trans (w ▸ exists_scalar_of_mem_annihilator r)) _ j
variable (u : P' * P = 1) {g : complex_coordinate_condition D.n ℂ} (m : P * diagonal g * P' ∈ LieEndomorphismCompatibility D.L)
include u m
theorem isolate_weight_component : ∃ (S S' : transform_compatible d ℂ) (J : Fin d → Fin k → Fin D.n), S' * S = 1 ∧
    R.map (aeval_tower_eq_eval_map · (P * diagonal g * P')) = S * diagonal (fun s => ∏ l, g (J s l)) * S' ∧
    ∀ s, MvPolynomial.eval g (bilinear_indexed_matrix J s) = valuation_bound_weighted_family R (P * diagonal g * P') s := by
  obtain ⟨S, S', b, v, e, f⟩ := exists_rational_shift_diagonal (s := Finset.univ.image fun J : Fin k → Fin D.n => ∏ l, g (J l)) ((r.wt P P' g 0 _ 0 u m
    (ad_zero_2.trans (map_zero (coefficient_bound_of_algebraic_independence u)).symm) fun J => (eval_prod _ _ _).trans ((Finset.prod_eq_zero (Finset.mem_image_of_mem _
      (Finset.mem_univ J)) (by simp [eval_prod])).trans (by simp))).trans (map_zero hypersurface_presentation_inr))
  choose J _ blo_104 using fun s => Finset.mem_image.1 (f s)
  obtain rfl := funext blo_104
  refine ⟨S, S', J, v, e, Sum.forall.2 ⟨fun j => ?_, fun j => ?_⟩⟩ <;> simp [valuation_bound_weighted_family, bilinear_indexed_matrix, e, total_degree_pow_le_of_mul_le u, total_degree_pow_le_of_mul_le v, trace_conjugate_diagonal u, trace_conjugate_diagonal v]
theorem differential_bound_of_chart_power {S S' : transform_compatible d ℂ} {J : Fin d → Fin k → Fin D.n} (v : S' * S = 1)
    (e : R.map (aeval_tower_eq_eval_map · (P * diagonal g * P')) = S * diagonal (fun s => ∏ l, g (J s l)) * S') {w : complex_coordinate_condition D.n ℤ} {h : complex_coordinate_condition D.n ℂ}
    (a : ad D.L ℂ h = P * diagonal (fun i => (w i : ℂ)) * P') (f : ∀ m m' : Fin D.n → ℕ, ∏ i, g i ^ m i = ∏ i, g i ^ m' i →
      ∏ i, Complex.exp (w i) ^ m i = ∏ i, Complex.exp (w i) ^ m' i) :
    (k : ℂ) ∈ spectrum ℂ (hypersurface_presentation_inr h) ↔ ∃ s, ∏ l, Complex.exp (w (J s l)) = Complex.exp k := by
  have exists_common_period_mod_ideal : (fun J : Fin k → Fin D.n => ∑ l, (w (J l) : ℂ)).FactorsThrough fun J => ∏ l, g (J l) := fun J J' e => by
    have := (compare_compatible_matrix_images J).trans ((f _ _ ((compare_compatible_matrix_images J).symm.trans (e.trans (compare_compatible_matrix_images J')))).trans (compare_compatible_matrix_images J').symm)
    simp only [← Complex.exp_sum, ← Int.cast_sum] at this ⊢
    rw [injective_complex_exp_int this]
  obtain ⟨q, hq⟩ := separately_polynomial_bound .univ (fun J : Fin k → Fin D.n => ∏ l, g (J l)) 
    (Function.extend (fun J : Fin k → Fin D.n => ∏ l, g (J l)) (fun J => ∑ l, (w (J l) : ℂ)) 0)
  replace hq := fun J => (hq J (Finset.mem_univ J)).trans (exists_common_period_mod_ideal.extend_apply _ J)
  rw [← r.wt P P' g _ q h u m a hq, e, aeval_conjugate_diagonal v, symplectic_similitude_identity v]
  simp only [hq, ← Complex.exp_sum, ← Int.cast_sum, ← Int.cast_natCast (R := ℂ) k]
  exact exists_congr fun s => ⟨congrArg _, fun e => congrArg _ (injective_complex_exp_int e)⟩
theorem addition_formula_derivatives (a : assemble_complex_blocks D.L μ) {N : ℕ} (t : ∀ m m' : Fin D.n → ℕ, (∏ i, g i ^ m i) ^ N = (∏ i, g i ^ m' i) ^ N →
    ∏ i, g i ^ m i = ∏ i, g i ^ m' i) : ∃ J : Fin d → Fin k → Fin D.n,
    (∀ s, MvPolynomial.eval g (bilinear_indexed_matrix J s) = valuation_bound_weighted_family R (P * diagonal g * P') s) ∧ ∀ x : complex_coordinate_condition D.n ℂ, (∀ m m' : Fin D.n → ℕ,
      ∏ i, g i ^ m i = ∏ i, g i ^ m' i → ∏ i, x i ^ m i = ∏ i, x i ^ m' i) →
      (∀ s, MvPolynomial.eval x (bilinear_indexed_matrix J s) = valuation_bound_weighted_family R (exp (ad D.L ℂ μ)) s) → ∃ h, RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) μ h ∧ ∀ W W' Q,
        (∀ i, aeval_tower_eq_eval_map Q (W * ((P * diagonal g * P') ^ N) ^ i * W') = 0) → ∀ z, z ≠ 0 → aeval_tower_eq_eval_map Q (W * residue_factors_through_zmod (ad D.L ℂ h) z * W') = 0 := by
  obtain ⟨S, S', J, v, e, f⟩ := isolate_weight_component r u m
  refine ⟨J, f, fun x b c => ?_⟩
  obtain ⟨P₀, h_loc_5920, w, u₀, e₀, tez_100⟩ := exists_diagonalization_signed_units a
  have m₀ := exp_ad_mem_lie_endomorphisms μ
  rw [e₀, exp_conjugate_diagonal u₀] at m₀ c
  obtain ⟨S₀, S₀', J₀, v₀, e₁, f₀⟩ := isolate_weight_component r u₀ m₀
  obtain ⟨p1, p2⟩ := dot_product_pos_of_intertwining (a := x) (b := fun i => Complex.exp (w i)) fun j => by simpa [bilinear_indexed_matrix] using (c (.inl j)).trans (f₀ _).symm
  choose π hπ using p2
  obtain rfl := funext hπ
  have z : ∀ m m' : Fin D.n → ℕ, ∏ i, g i ^ m i = ∏ i, g i ^ m' i → ∑ i, m i * w (π i) = ∑ i, m' i * w (π i) := fun m m' k =>
    injective_complex_exp_int (by simpa only [Int.cast_sum, Complex.exp_sum, Int.cast_mul, Int.cast_natCast, Complex.exp_nat_mul] using b m m' k)
  obtain ⟨h, common_divisor_coordinates⟩ := tor u (c := fun i => w (π i)) (split_frame_polynomial_bound m).1 fun i j l k => by
    have := z (Pi.single i 1 + Pi.single j 1) (Pi.single l 1) (by
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]; simpa [Pi.single_apply] using k)
    exact_mod_cast (by simpa [add_mul, Finset.sum_add_distrib, Pi.single_apply] using this : w (π i) + w (π j) = w (π l))
  refine ⟨h, r.top.2 h ?_ ?_ ((differential_bound_of_chart_power r u m v e common_divisor_coordinates.symm b).2 ?_), fun W W' Q k y frame_residual => ?_⟩
  · rw [assemble_complex_blocks, ← common_divisor_coordinates, total_degree_pow_le_of_mul_le u]
    exact congrArg (coefficient_bound_of_algebraic_independence u) (funext fun i => by rcases tez_100 (π i) with e | e | e <;> norm_num [e])
  · rw [← common_divisor_coordinates, e₀, total_degree_pow_le_of_mul_le u, total_degree_pow_le_of_mul_le u₀, trace_conjugate_diagonal u, trace_conjugate_diagonal u₀]
    simpa only [injective_complex_exp_int.extend_apply, Pi.pow_apply] using p1 (Function.extend (fun i : ℤ => Complex.exp i) (fun i => (i : ℂ) ^ 2) 0)
  · obtain ⟨s, e⟩ := (differential_bound_of_chart_power r u₀ m₀ v₀ e₁ e₀ fun _ _ => id).1 r.top.1
    exact e ▸ (dot_product_pos_of_intertwining (a := fun s => ∏ l, Complex.exp (w (J₀ s l))) (b := fun s => ∏ l, Complex.exp (w (π (J s l)))) fun j => by
      simpa [bilinear_indexed_matrix] using (f₀ (.inr j)).trans (c _).symm).2 s
  have : residue_factors_through_zmod (ad D.L ℂ h) y = P * diagonal (fun i => Complex.exp (w (π i) * Complex.log y)) * P' := by
    rw [← common_divisor_coordinates, show P * _ * P' = coefficient_bound_of_algebraic_independence u fun i => w (π i) from rfl, residue_factors_through_zmod, ← map_one (coefficient_bound_of_algebraic_independence u)]
    simp only [← map_pow, ← map_add, ← map_sub, ← map_smul]
    exact congrArg (coefficient_bound_of_algebraic_independence u) (funext fun i => by
      rcases tez_100 (π i) with e | e | e <;> simp [e, Complex.exp_neg, Complex.exp_log frame_residual] <;> ring)
  rw [this, ← mul_assoc, ← mul_assoc, mul_assoc _ P']
  refine exists_bounded_galois_extension (b := g ^ N) (fun m m' k => ?_) fun j => by
    simp only [total_degree_pow_le_of_mul_le u] at k; simpa only [mul_assoc, aeval_tower_eq_eval_map] using k j
  simp only [← Complex.exp_nat_mul, ← Complex.exp_sum, ← mul_assoc, ← Finset.sum_mul]
  exact_mod_cast congrArg (fun i : ℤ => Complex.exp (i * Complex.log y)) (z m m' (t m m' (by
    simpa only [← Finset.prod_pow, Pi.pow_apply, pow_right_comm _ N] using k)))
end

def wei_130 {p : ℕ} [Fact p.Prime] (j : ℚ_[p] →+* ℂ) : transform_compatible n ℤ_[p] →+* transform_compatible n ℂ := (j.comp PadicInt.Coe.ringHom).mapMatrix
theorem map_ad_intertwining {A : Type} [CommRing A] (φ : A →+* ℂ) {L : IntegralLieBracket n} {L' : IntegralLieBracket d} {g : Matrix (Fin d) (Fin n) A}
    (h : ∀ x, g * ad L A x = ad L' A (g *ᵥ x) * g) (x : complex_coordinate_condition n ℂ) : g.map φ * ad L ℂ x = ad L' ℂ (g.map φ *ᵥ x) * g.map φ := by
  rw [← Finset.univ_sum_single x, mulVec_sum, ad_sum_1, ad_sum_1, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_one (x i), ← smul_eq_mul, Pi.single_smul', mulVec_smul, ad_smul_of_comm_ring, ad_smul_of_comm_ring, Matrix.mul_smul, Matrix.smul_mul]
  refine congrArg _ (Matrix.ext fun a b => ?_)
  simpa [ad, Matrix.mul_apply, Matrix.sum_apply, Pi.single_apply] using congrArg φ (congrFun₂ (h (Pi.single i 1)) a b)

theorem ev_aeval {σ τ : Type} (x : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (F : MvPolynomial σ ℂ) :
    (F.aeval f).eval x = F.eval fun s => (f s).eval x := MvPolynomial.comp_aeval_apply _ (MvPolynomial.aeval x) F
theorem product_automorphism_map_padic {p : ℕ} [Fact p.Prime] (j : ℚ_[p] →+* ℂ) {a : transform_compatible D.n ℤ_[p]} (h : ProductFieldAutomorphism D.L a) : ProductFieldAutomorphism D.L (map_padic_matrix_to_complex j a) :=
  show ProductFieldAutomorphism D.L (wei_130 j a) from ⟨h.1.map _, map_ad_intertwining _ h.2⟩
theorem mem_base_of_mem_dvr_localizations : polynomial_integrality := fun fin ty mul_le_small_rpow tan sum_range_mul_projector ex rep inr cls matrix_condition_of_eq_one S exists_residue_matrix_witness even_theta_relations_of_arithmetic_data D complexity_select_option r₀ _ r2 y k cont_diff_at_smul_fderiv_apply hk l fl symmetric_lift_of_box => by
  classical
  obtain ⟨c, r, k₁, tendsto_inv_pow_at_top_zero, f1, exists_residue_matrix_witness⟩ := exists_residue_matrix_witness D complexity_select_option r₀ r2 y k cont_diff_at_smul_fderiv_apply hk
  obtain ⟨p, h_loc_17176, j, θ, ε, -, h1, h2⟩ := even_theta_relations_of_arithmetic_data D complexity_select_option y k hk 1 one_pos
  obtain ⟨-, E, f2, hE⟩ := fin D _ k y hk (p ^ 2) (pow_pos h_loc_17176.1.pos 2)
  obtain ⟨ρ, a1, a2⟩ := matrix_condition_of_eq_one D _ k y p hk
  obtain ⟨ρ', a3, -⟩ := matrix_condition_of_eq_one D _ k y l hk
  have pair_eq_code_of_equality := hk.2.1
  have c0 := rational_and_local_matrix_data_symm ((ex D).2.1 y hk.1).2
  obtain ⟨μ, e, lift_compatibility_of_intertwining, sg⟩ : ∃ μ, ε • Complex.I • block_mem_lie_algebra_iff D.y₀ = μ ∧ assemble_complex_blocks D.L μ ∧ (μ = exists_bounded_conjugate_cocharacter D.y₀ ∨ -μ = exists_bounded_conjugate_cocharacter D.y₀) := by
    rcases Int.units_eq_one_or ε with rfl | rfl
    exacts [⟨_, by simp [exists_bounded_conjugate_cocharacter], complex_blocks_neg (cocharacter_block_condition D.mem), .inr (neg_neg _)⟩, ⟨_, by simp [exists_bounded_conjugate_cocharacter], cocharacter_block_condition D.mem, .inl rfl⟩]
  rw [e] at h1
  suffices ∃ h, RationalAndLocalMatrixData (exists_integral_commutator_expansion D.L ℂ) μ h ∧ ∀ Q, (∀ σ a, bou_100 k σ → CompatibleLevelCorrespondences (S.C D) σ y y a → aeval_tower_eq_eval_map Q (map_padic_matrix_to_complex symmetric_lift_of_box a) = 0) → ∀ z, z ≠ 0 →
      aeval_tower_eq_eval_map Q (residue_factors_through_zmod (ad D.L ℂ h) z) = 0 from let ⟨h, a, b⟩ := this; sg.elim (fun e => ⟨h, c0.trans (e ▸ a), b⟩) fun e =>
    ⟨-h, c0.trans (e ▸ local_matrix_data_neg a), fun Q q z z0 => by rw [ad_neg_2, residue_neg_eq_residue_inv]; exact b Q q _ (inv_ne_zero z0)⟩
  obtain ⟨κ, d, R, hypersurface_presentation_inr, exists_finite_level_representatives⟩ := rep D μ lift_compatibility_of_intertwining
  by_contra polynomial_family_relation_of_det_bound
  choose F constraint_indicator_product joint_observable_filtration using fun τ : Set (Fin D.n → ℤ) × (Fin d → Fin κ → Fin D.n) => show ∃ F : MvPolynomial _ ℂ,
      F.eval (valuation_bound_weighted_family R (exp (ad D.L ℂ μ))) ≠ 0 ∧ (F.aeval (bilinear_indexed_matrix τ.2) ∈ rel τ.1 ∨ ∃ x, (∀ f ∈ rel τ.1, MvPolynomial.eval x f = 0) ∧
        ∀ s, MvPolynomial.eval x (bilinear_indexed_matrix τ.2 s) = valuation_bound_weighted_family R (exp (ad D.L ℂ μ)) s) from by_contra fun z => z ⟨1, by simp, .inr
    (sum_range_mul_projector _ _ _ _ (fun _ => rfl) fun F a => by_contra fun b => z ⟨F, b, .inl a⟩)⟩
  obtain ⟨Q, hQ⟩ := exists_polynomial_eval_weighted_family R (∏ τ ∈ (ty D.n c).toFinset ×ˢ .univ, F τ)
  have le : k ≤ k ⊔ k₁ ⊔ E := le_sup_left.trans le_sup_left
  have A : ∀ q (v : multivariate_polynomial_analytic_hypothesis.Pad_200 q), ¬ q ∣ r * p * l → One v (k ⊔ k₁ ⊔ E) → aeval_tower_eq_eval_map Q (map_padic_matrix_to_complex j (ρ v.σ)) = 0 := fun q v nd o => by
    obtain ⟨e, N, δ, e0, is_compatible_lie_extension, d1, d2, d3, analytic_complexity_bound⟩ := exists_residue_matrix_witness q v (fun h => nd ((h.mul_right _).mul_right _))
      (o.mono (le_sup_right.trans le_sup_left))
    have fx := (o.mono le).exists_base_coordinates_of_galois_stable_line
    obtain ⟨evr_100, blm_100, -, -⟩ := a1 _ fx
    obtain ⟨W, tez_100, twm_100⟩ := analytic_complexity_bound p j _ (fun h => nd (h ▸ (dvd_mul_left p r).mul_right l)) ((evr_100 _).2 rfl)
    obtain ⟨V, v1, v2⟩ := analytic_complexity_bound l symmetric_lift_of_box _ (fun h => nd (h ▸ dvd_mul_left l _)) (((a3 _ fx).1 _).2 rfl)
    obtain ⟨-, ⟨W', analytic_tensor_entry, w⟩, -⟩ := split_frame_polynomial_bound tez_100
    obtain ⟨v3, ⟨V', -, le_mul_pow_succ_of_div_le⟩, integer_height_one_prime⟩ := split_frame_polynomial_bound v1
    have mul_le_small_rpow := mul_le_small_rpow _ p j (ρ v.σ) fun a b => (two_mul_prime_dvd_prime_sq p).trans (by
      obtain ⟨u, m, c⟩ := (evr_100 _).2 rfl
      simpa [one_apply] using dvd_add (c 2 a b) (Int.cast_dvd_cast (α := ℤ_[p]) _ _ (hE _ u (o.mono le_sup_right).exists_base_coordinates_of_galois_stable_line m a b)))
    have m := inr D _ (product_automorphism_map_padic j blm_100) mul_le_small_rpow
    generalize map_padic_matrix_to_complex j (ρ v.σ) = γ at *
    obtain ⟨P₀, h_loc_5920, a, u₀, e₀, bounded_relation_complexity_of_section_coordinate⟩ := diagonalize_of_separable_annihilator (A := intermediate_field_of_polynomial_hypotheses δ) (d2.map (f := algebraMap ℚ ℂ)) (by
      rw [aeval_map_algebraMap]
      exact (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ _).trans ((congrArg _ (minpoly.aeval ℚ δ)).trans (map_zero _)))
    have a0 : ∀ i, a i ^ e ≠ 0 := fun i => pow_ne_zero _ fun z => spectrum.zero_notMem ℂ d1.1 (e₀ ▸ (symplectic_similitude_identity u₀ a).ge ⟨i, z⟩)
    have e1 : (W' * γ * W) ^ N = intermediate_field_of_polynomial_hypotheses δ ^ e := (Units.conj_pow' ⟨_, _, w, mul_eq_one_comm.1 w⟩ γ N).trans
      (show W' * _ * W = _ by rw [mul_assoc, ← twm_100, ← mul_assoc, mul_eq_one_comm.1 w, one_mul])
    obtain ⟨P, P', g, u, e2, pa⟩ := coordinate_derivative_of_simple_root u₀ is_compatible_lie_extension a0 (e1.trans (e₀ ▸ total_degree_pow_le_of_mul_le u₀ a e))
    choose π hπ using pa
    have symmetric_shear_conjugation : ∀ i, g i ≠ 0 := fun i z => a0 _ ((hπ i).trans (by rw [z, zero_pow is_compatible_lie_extension.ne']))
    have aeval_mem_span_of_quotient_span := prod_zpow_eq_one_of_finite_order mul_le_small_rpow symmetric_shear_conjugation fun i => (spectrum.units_conjugate' (u := ⟨_, _, w, mul_eq_one_comm.1 w⟩)).le
      ((congrArg (spectrum ℂ) e2).ge ((symplectic_similitude_identity u g).ge ⟨i, rfl⟩))
    have exists_uniform_valuation_bound_of_is_algebraic : ∀ (g : complex_coordinate_condition D.n ℂ) (ν : complex_coordinate_condition D.n ℤ) (N : ℕ), (∏ i, g i ^ ν i) ^ N = ∏ i, (g i ^ N) ^ ν i := fun g ν N => by
      rw [← Finset.prod_pow]; simp only [← _root_.zpow_natCast, ← _root_.zpow_mul, mul_comm]
    have definable_of_prime_presentations : ∀ ν : complex_coordinate_condition D.n ℤ, IsOfFinOrder (∏ i, a (π i) ^ ν i) ↔ ∏ i, g i ^ ν i = 1 := fun ν =>
      have e : (∏ i, a (π i) ^ ν i) ^ e = (∏ i, g i ^ ν i) ^ N := by simp only [exists_uniform_valuation_bound_of_is_algebraic, hπ]
      ⟨fun h => aeval_mem_span_of_quotient_span ν (.of_pow (e ▸ h.pow) is_compatible_lie_extension.ne'), fun h => isOfFinOrder_iff_pow_eq_one.2 ⟨_, e0, by rw [e, h, one_pow]⟩⟩
    obtain ⟨J, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := addition_formula_derivatives exists_finite_level_representatives u (e2 ▸ mul_mem (mul_mem analytic_tensor_entry m) tez_100) lift_compatibility_of_intertwining (N := N) fun s s' h => (prod_zpow_sub_eq_one_iff symmetric_shear_conjugation s s').1 (aeval_mem_span_of_quotient_span _
      (isOfFinOrder_iff_pow_eq_one.2 ⟨_, is_compatible_lie_extension, (exists_uniform_valuation_bound_of_is_algebraic _ _ _).trans ((prod_zpow_sub_eq_one_iff (fun i => pow_ne_zero N (symmetric_shear_conjugation i)) s s').2 (by
        simpa only [← Finset.prod_pow, pow_right_comm _ N] using h))⟩))
    rw [hQ, ← weighted_family_mul_invariant exists_finite_level_representatives tez_100 analytic_tensor_entry w m, e2, ← funext derivation_coordinate_eq_sum, map_prod]
    have mem := (ty D.n c).mem_toFinset.2 ⟨q, minpoly ℚ δ, fun i => a (π i), v.hp.1, (natDegree_le_of_dvd (minpoly_dvd_charpoly δ)
      δ.charpoly_monic.ne_zero).trans_eq (δ.charpoly_natDegree_eq_dim.trans (Fintype.card_fin _)), d3,
        fun i => mem_rootSet'.2 ((mem_roots'.1 (bounded_relation_complexity_of_section_coordinate _)).imp_right (eval_map_algebraMap _ _).symm.trans), rfl⟩
    refine Finset.prod_eq_zero (Finset.mk_mem_product mem (Finset.mem_univ J)) ?_
    rcases joint_observable_filtration ({ν | IsOfFinOrder (∏ i, a (π i) ^ ν i)}, J) with h | ⟨x, x1, deformed_anticommutator⟩
    · rw [← ev_aeval]
      refine RingHom.mem_ker.1 (Ideal.span_le.2 ?_ h)
      rintro _ ⟨s, s', h, rfl⟩
      simpa [sub_eq_zero] using (prod_zpow_sub_eq_one_iff symmetric_shear_conjugation s s').1 ((definable_of_prime_presentations _).1 h)
    obtain ⟨h, c1, c2⟩ := deriv_eq_sub_base_value x (fun s s' h => by
      simpa [sub_eq_zero] using x1 _ (Ideal.subset_span ⟨s, s', (definable_of_prime_presentations _).2 ((prod_zpow_sub_eq_one_iff symmetric_shear_conjugation s s').2 h), rfl⟩)) deformed_anticommutator
    refine (polynomial_family_relation_of_det_bound ⟨_, c1.trans (integer_height_one_prime h (exists_equal_ad_square_trace c1 lift_compatibility_of_intertwining).1), fun Q q z z0 => ?_⟩).elim
    rw [← mul_one (residue_factors_through_zmod _ z), ← le_mul_pow_succ_of_div_le, ← mul_assoc, residue_intertwining (v3 h).symm]
    refine c2 V V' Q (fun i => ?_) z z0
    rw [← e2, e1, ← pow_intertwine v2.symm, mul_assoc, le_mul_pow_succ_of_div_le, mul_one, ← pow_mul]
    exact (congrArg _ (map_pow (wei_130 symmetric_lift_of_box) _ _).symm).trans (q _ _ ((has_prescribed_valuation_exponents.projection_sum_smul_eq_self k).pow_mem fx _)
      (((a3 _ ((has_prescribed_valuation_exponents.projection_sum_smul_eq_self k).pow_mem fx _)).1 _).2 ((a3 _ fx).2.2.1 _).symm))
  have B := (tan _ p j {a | ∃ σ, bou_100 (k ⊔ k₁ ⊔ E) σ ∧ CompatibleLevelCorrespondences (S.C D) σ y y a} Q fun a ⟨σ, f, m⟩ => (tan _ p j
    {a | aeval_tower_eq_eval_map Q (map_padic_matrix_to_complex j a) = 0} Q fun _ => id).1 a fun i =>
      let ⟨q, v, evr_100, blm_100, def_100⟩ := a2 _ _ i σ inferInstance le (mul_pos (mul_pos tendsto_inv_pow_at_top_zero h_loc_17176.1.pos) fl.1.pos) f
      ⟨_, A q v evr_100 blm_100, ((a1 σ fun z h => f z (le h)).1 a).1 m ▸ def_100⟩).2 _
    (fun Q' h => h2 _ Q' inferInstance fun σ a f m => h a ⟨σ, f, m⟩) 1
  rw [hQ, one_smul, show valuation_bound_weighted_family R _ = valuation_bound_weighted_family R (exp (ad D.L ℂ μ)) from funext (Sum.forall.2 ⟨fun i => ?_, fun i => ?_⟩), map_prod] at B
  · exact Finset.prod_ne_zero_iff.2 (fun τ _ => constraint_indicator_product τ) B
  · simpa only [valuation_bound_weighted_family, Sum.elim_inl, Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul, ad_eq_structure_matrix] using cls D _ (matrix_to_derivation_polynomial D.L ℂ) θ μ ad_mul_vec_eq_commutator h1 i
  simpa only [valuation_bound_weighted_family, Sum.elim_inr, Nat.cast_smul_eq_nsmul, Matrix.exp_nsmul, exists_finite_level_representatives.ex] using cls D _ hypersurface_presentation_inr θ μ exists_finite_level_representatives.lie h1 i

end finite_scale_index.monomial_parameter_count_condition.K
